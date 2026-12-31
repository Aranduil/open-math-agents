import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

/-! Proof of Step 1: no vertex has residual degree 6 and ac = 2 when max pair degree is at most 8. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi cblk csz balScore nb S5 e5 phi2 IsChordlessCycle
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

/- Zero-bitwise 5-vertex decider and soundness proof for td M x = 1, rdeg = 6, ac = 2. -/

namespace Td1Decide

def c2 (n : Nat) : Nat := n * (n - 1) / 2
def b2n (b : Bool) : Nat := if b then 1 else 0

structure V5 where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  deriving DecidableEq

def V5.zero : V5 := ⟨0, 0, 0, 0, 0⟩
def V5.get (v : V5) : Nat → Nat
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | _ => v.x4
def V5.set (v : V5) (i x : Nat) : V5 :=
  match i with
  | 0 => { v with x0 := x }
  | 1 => { v with x1 := x }
  | 2 => { v with x2 := x }
  | 3 => { v with x3 := x }
  | _ => { v with x4 := x }
def V5.inc (v : V5) (i : Nat) : V5 :=
  match i with
  | 0 => { v with x0 := v.x0 + 1 }
  | 1 => { v with x1 := v.x1 + 1 }
  | 2 => { v with x2 := v.x2 + 1 }
  | 3 => { v with x3 := v.x3 + 1 }
  | _ => { v with x4 := v.x4 + 1 }

structure B5 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  deriving DecidableEq

def B5.false5 : B5 := ⟨false, false, false, false, false⟩
def B5.get (b : B5) : Nat → Bool
  | 0 => b.b0 | 1 => b.b1 | 2 => b.b2 | 3 => b.b3 | _ => b.b4
def B5.setT (b : B5) : Nat → B5
  | 0 => { b with b0 := true }
  | 1 => { b with b1 := true }
  | 2 => { b with b2 := true }
  | 3 => { b with b3 := true }
  | _ => { b with b4 := true }
def B5.cnt (b : B5) : Nat :=
  b2n b.b0 + b2n b.b1 + b2n b.b2 + b2n b.b3 + b2n b.b4
def B5.ovCnt (a b : B5) : Nat :=
  b2n (a.b0 && b.b0) + b2n (a.b1 && b.b1) + b2n (a.b2 && b.b2) +
  b2n (a.b3 && b.b3) + b2n (a.b4 && b.b4)
def B5.ofNat (m : Nat) : B5 :=
  ⟨m % 2 == 1, (m / 2) % 2 == 1, (m / 4) % 2 == 1, (m / 8) % 2 == 1, (m / 16) % 2 == 1⟩

structure B10 where
  e0 : Bool
  e1 : Bool
  e2 : Bool
  e3 : Bool
  e4 : Bool
  e5 : Bool
  e6 : Bool
  e7 : Bool
  e8 : Bool
  e9 : Bool
  deriving DecidableEq

def B10.false10 : B10 := ⟨false, false, false, false, false, false, false, false, false, false⟩
def B10.get (e : B10) : Nat → Bool
  | 0 => e.e0 | 1 => e.e1 | 2 => e.e2 | 3 => e.e3 | 4 => e.e4
  | 5 => e.e5 | 6 => e.e6 | 7 => e.e7 | 8 => e.e8 | _ => e.e9
def B10.setT (e : B10) : Nat → B10
  | 0 => { e with e0 := true } | 1 => { e with e1 := true }
  | 2 => { e with e2 := true } | 3 => { e with e3 := true }
  | 4 => { e with e4 := true } | 5 => { e with e5 := true }
  | 6 => { e with e6 := true } | 7 => { e with e7 := true }
  | 8 => { e with e8 := true } | _ => { e with e9 := true }

def degB10 (e : B10) : V5 :=
  ⟨b2n e.e0 + b2n e.e1 + b2n e.e2 + b2n e.e3,
   b2n e.e0 + b2n e.e4 + b2n e.e5 + b2n e.e6,
   b2n e.e1 + b2n e.e4 + b2n e.e7 + b2n e.e8,
   b2n e.e2 + b2n e.e5 + b2n e.e7 + b2n e.e9,
   b2n e.e3 + b2n e.e6 + b2n e.e8 + b2n e.e9⟩

structure UMat where
  u0 : B5
  u1 : B5
  u2 : B5
  deriving DecidableEq

def UMat.get (u : UMat) (w : Nat) : Nat → Bool
  | 0 => u.u0.get w | 1 => u.u1.get w | _ => u.u2.get w
def UMat.setT (u : UMat) (w : Nat) : Nat → UMat
  | 0 => { u with u0 := u.u0.setT w }
  | 1 => { u with u1 := u.u1.setT w }
  | _ => { u with u2 := u.u2.setT w }
def UMat.cntW (u : UMat) (w : Nat) : Nat :=
  b2n (u.u0.get w) + b2n (u.u1.get w) + b2n (u.u2.get w)
def UMat.shCnt (u : UMat) (i j : Nat) : Nat :=
  b2n (u.u0.get i && u.u0.get j) +
  b2n (u.u1.get i && u.u1.get j) +
  b2n (u.u2.get i && u.u2.get j)

def anyUp : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | n + 1, lo, f => f lo || anyUp n (lo + 1) f

def anyRange (lo hi : Nat) (f : Nat → Bool) : Bool :=
  if hi < lo then false else anyUp (hi + 1 - lo) lo f

def pairs5 : List (Nat × Nat × Nat) :=
  [(0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4), (4, 1, 2),
   (5, 1, 3), (6, 1, 4), (7, 2, 3), (8, 2, 4), (9, 3, 4)]

structure Ctx where
  i0Ge2  : Bool
  exactU : Bool
  qT1    : Bool
  a1     : Nat
  a2     : Nat
  t0Min  : Nat
  t1Min  : Nat
  t2Min  : Nat
  forbE  : B10
  baseU  : UMat
  tdMin  : V5
  qd     : V5

def checkTLoop (ctx : Ctx) (c2Bud hb a0 a1c a2c req0 req1 req2 : Nat) : Bool :=
  let t0Hi := if ctx.i0Ge2 then 4 else 0
  let t1Hi := if ctx.exactU then (if ctx.qT1 then 4 else 3) else 4
  let t2Hi := if ctx.exactU then 3 else 4
  let sA := a0 + a1c + a2c
  anyRange ctx.t0Min t0Hi fun t0 =>
    let c20 := c2 t0
    if c20 > c2Bud then false
    else anyRange ctx.t1Min t1Hi fun t1 =>
      let c21 := c20 + c2 t1
      if c21 > c2Bud then false
      else anyRange ctx.t2Min t2Hi fun t2 =>
        let c22 := c21 + c2 t2
        if c22 > c2Bud then false
        else
          let b0 := t0 + a0; let b1 := t1 + a1c; let b2 := t2 + a2c
          if b0 > 6 || b1 > 6 || b2 > 6 then false
          else
            let tt := t0 + t1 + t2
            let sc := max req0 b0 + max req1 b1 + max req2 b2
            let remQ := c2Bud - c22
            if tt + sc > hb then false
            else if 2 * sc > hb + sA + 2 * remQ then false
            else if !ctx.exactU then true
            else
              let q0 := (req0 - b0 + 1) / 2
              let q1 := (req1 - b1 + 1) / 2
              let q2 := (req2 - b2 + 1) / 2
              !(b0 + 2 * q0 > 6 || b1 + 2 * q1 > 6 || b2 + 2 * q2 > 6 ||
                q0 + q1 + q2 > remQ || 2 * tt + 2 * (q0 + q1 + q2) + sA > hb)

def checkCovZ (ctx : Ctx) (c2Bud hb : Nat) (pz eW rdZ uHi : V5) (uMat : UMat) (a0 a1c a2c : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, req0, req1, req2 =>
    if req0 > 6 || req1 > 6 || req2 > 6 then false
    else checkTLoop ctx c2Bud hb a0 a1c a2c req0 req1 req2
  | k + 1, req0, req1, req2 =>
    let w := 4 - k
    let pzw := pz.get w
    if pzw == 0 then checkCovZ ctx c2Bud hb pz eW rdZ uHi uMat a0 a1c a2c k req0 req1 req2
    else
      let need := rdZ.get w - eW.get w + pzw
      let z0 := !uMat.u0.get w; let z1 := !uMat.u1.get w; let z2 := !uMat.u2.get w
      let nZ := b2n z0 + b2n z1 + b2n z2
      let cap := if ctx.exactU then 0 else uHi.get w - pzw - uMat.cntW w
      if cap >= nZ then checkCovZ ctx c2Bud hb pz eW rdZ uHi uMat a0 a1c a2c k req0 req1 req2
      else if cap == 0 then
        checkCovZ ctx c2Bud hb pz eW rdZ uHi uMat a0 a1c a2c k
          (if z0 then max req0 need else req0) (if z1 then max req1 need else req1) (if z2 then max req2 need else req2)
      else if cap == 1 then
        (z0 && checkCovZ ctx c2Bud hb pz eW rdZ uHi uMat a0 a1c a2c k req0 (if z1 then max req1 need else req1) (if z2 then max req2 need else req2)) ||
        (z1 && checkCovZ ctx c2Bud hb pz eW rdZ uHi uMat a0 a1c a2c k (if z0 then max req0 need else req0) req1 (if z2 then max req2 need else req2)) ||
        (z2 && checkCovZ ctx c2Bud hb pz eW rdZ uHi uMat a0 a1c a2c k (if z0 then max req0 need else req0) (if z1 then max req1 need else req1) req2)
      else
        checkCovZ ctx c2Bud hb pz eW rdZ uHi uMat a0 a1c a2c k (max req0 need) req1 req2 ||
        checkCovZ ctx c2Bud hb pz eW rdZ uHi uMat a0 a1c a2c k req0 (max req1 need) req2 ||
        checkCovZ ctx c2Bud hb pz eW rdZ uHi uMat a0 a1c a2c k req0 req1 (max req2 need)

def checkEdgeOne (ew : B10) (pz rdZ uHi : V5) (uMat : UMat) (idx i j : Nat) : Bool :=
  if !ew.get idx then true
  else
    let sh := uMat.shCnt i j
    let pzi := pz.get i; let pzj := pz.get j
    let n1 := if pzi >= 1 && rdZ.get i == 5 then 7 + pzi + sh else 7 + sh
    let n2 := if pzj >= 1 && rdZ.get j == 5 then 7 + pzj + sh else 7 + sh
    uHi.get i + uHi.get j >= max n1 n2

def checkEdgesU (ew : B10) (pz rdZ uHi : V5) (uMat : UMat) : Bool :=
  checkEdgeOne ew pz rdZ uHi uMat 0 0 1 &&
  checkEdgeOne ew pz rdZ uHi uMat 1 0 2 &&
  checkEdgeOne ew pz rdZ uHi uMat 2 0 3 &&
  checkEdgeOne ew pz rdZ uHi uMat 3 0 4 &&
  checkEdgeOne ew pz rdZ uHi uMat 4 1 2 &&
  checkEdgeOne ew pz rdZ uHi uMat 5 1 3 &&
  checkEdgeOne ew pz rdZ uHi uMat 6 1 4 &&
  checkEdgeOne ew pz rdZ uHi uMat 7 2 3 &&
  checkEdgeOne ew pz rdZ uHi uMat 8 2 4 &&
  checkEdgeOne ew pz rdZ uHi uMat 9 3 4

def calcUHi (ctx : Ctx) (pz rdLo rdZ degAW aYWw : V5) (hasZ : B5) : Option V5 :=
  let one (w : Nat) : Nat :=
    let ba := if w == ctx.a1 || w == ctx.a2 then 1 else 0
    let pzw := pz.get w
    let acW := ba + pzw + degAW.get w + aYWw.get w
    let r := if pzw >= 1 then rdZ.get w else rdLo.get w
    let tdHi := (11 - r - ctx.qd.get w - acW) / 2
    if tdHi < ctx.tdMin.get w then 99
    else
      let uCap := min (if pzw >= 1 then 4 else 7) (acW + tdHi)
      if hasZ.get w then (if uCap < 4 then 99 else 4) else uCap
  let u0 := one 0; let u1 := one 1; let u2 := one 2; let u3 := one 3; let u4 := one 4
  if u0 == 99 || u1 == 99 || u2 == 99 || u3 == 99 || u4 == 99 then none
  else some ⟨u0, u1, u2, u3, u4⟩

def checkAYW (ctx : Ctx) (c2Bud hb : Nat) (ew : B10) (hasZ : B5) (pz eW rdLo rdZ degAW slack : V5) :
    List (Nat × Nat) → V5 → Nat → Nat → Nat → UMat → Bool
  | slots, aYWw, a0, a1c, a2c, uMat =>
    if a0 + a1c + a2c + 2 * (ctx.t0Min + ctx.t1Min + ctx.t2Min) > hb then false
    else match slots with
    | [] =>
      match calcUHi ctx pz rdLo rdZ degAW aYWw hasZ with
      | none => false
      | some uHi =>
        let okZ :=
          (pz.x0 == 0 || uMat.cntW 0 + pz.x0 <= uHi.x0) &&
          (pz.x1 == 0 || uMat.cntW 1 + pz.x1 <= uHi.x1) &&
          (pz.x2 == 0 || uMat.cntW 2 + pz.x2 <= uHi.x2) &&
          (pz.x3 == 0 || uMat.cntW 3 + pz.x3 <= uHi.x3) &&
          (pz.x4 == 0 || uMat.cntW 4 + pz.x4 <= uHi.x4)
        okZ && checkEdgesU ew pz rdZ uHi uMat &&
          checkCovZ ctx c2Bud hb pz eW rdZ uHi uMat a0 a1c a2c 5 0 0 0
    | (w, c) :: rest =>
      if checkAYW ctx c2Bud hb ew hasZ pz eW rdLo rdZ degAW slack rest aYWw a0 a1c a2c uMat then true
      else if aYWw.get w < slack.get w then
        let a0' := if c == 0 then a0 + 1 else a0
        let a1' := if c == 1 then a1c + 1 else a1c
        let a2' := if c == 2 then a2c + 1 else a2c
        checkAYW ctx c2Bud hb ew hasZ pz eW rdLo rdZ degAW slack rest (aYWw.inc w) a0' a1' a2' (uMat.setT w c)
      else false

def buildSlots (uMat : UMat) (slack : V5) : List (Nat × Nat) :=
  let addW (w : Nat) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
    if slack.get w == 0 then acc
    else
      let a := if !uMat.u2.get w then (w, 2) :: acc else acc
      let a := if !uMat.u1.get w then (w, 1) :: a else a
      if !uMat.u0.get w then (w, 0) :: a else a
  addW 0 (addW 1 (addW 2 (addW 3 (addW 4 []))))

def checkAW (ctx : Ctx) (c2Bud hb : Nat) (ew : B10) (hasZ : B5) (pz eW rdLo rdZ maxAc : V5) :
    List (Nat × Nat × Nat) → V5 → UMat → Bool
  | [], degAW, uMat =>
    let sl (w : Nat) : Nat :=
      let ba := if w == ctx.a1 || w == ctx.a2 then 1 else 0
      maxAc.get w - (ba + pz.get w + degAW.get w)
    let slack : V5 := ⟨sl 0, sl 1, sl 2, sl 3, sl 4⟩
    checkAYW ctx c2Bud hb ew hasZ pz eW rdLo rdZ degAW slack (buildSlots uMat slack) V5.zero 0 0 0 uMat
  | (_, i, j) :: rest, degAW, uMat =>
    if checkAW ctx c2Bud hb ew hasZ pz eW rdLo rdZ maxAc rest degAW uMat then true
    else
      let bai := if i == ctx.a1 || i == ctx.a2 then 1 else 0
      let baj := if j == ctx.a1 || j == ctx.a2 then 1 else 0
      if bai + pz.get i + degAW.get i + 1 <= maxAc.get i &&
         baj + pz.get j + degAW.get j + 1 <= maxAc.get j then
        let deg2 := (degAW.inc i).inc j
        if checkAW ctx c2Bud hb ew hasZ pz eW rdLo rdZ maxAc rest deg2 uMat then true
        else if !ctx.exactU then false
        else
          ((!uMat.u0.get i && !uMat.u0.get j) &&
            checkAW ctx c2Bud hb ew hasZ pz eW rdLo rdZ maxAc rest deg2 ((uMat.setT i 0).setT j 0)) ||
          ((!uMat.u1.get i && !uMat.u1.get j) &&
            checkAW ctx c2Bud hb ew hasZ pz eW rdLo rdZ maxAc rest deg2 ((uMat.setT i 1).setT j 1)) ||
          ((!uMat.u2.get i && !uMat.u2.get j) &&
            checkAW ctx c2Bud hb ew hasZ pz eW rdLo rdZ maxAc rest deg2 ((uMat.setT i 2).setT j 2))
      else false

def checkRd (ctx : Ctx) (c2Bud P : Nat) (ew : B10) (hasZ : B5) (pz eW rdLo rdHi : V5) :
    Nat → V5 → Bool
  | 0, rdZ =>
    let sumEY :=
      (if pz.x0 >= 1 then rdZ.x0 - eW.x0 else 0) +
      (if pz.x1 >= 1 then rdZ.x1 - eW.x1 else 0) +
      (if pz.x2 >= 1 then rdZ.x2 - eW.x2 else 0) +
      (if pz.x3 >= 1 then rdZ.x3 - eW.x3 else 0) +
      (if pz.x4 >= 1 then rdZ.x4 - eW.x4 else 0)
    if sumEY + 2 * (ctx.t0Min + ctx.t1Min + ctx.t2Min) > 12 + P then false
    else
      let hb := 12 + P - sumEY
      let mkMac (v : Nat) : Nat :=
        let r := if pz.get v >= 1 then rdZ.get v else rdLo.get v
        min (8 - r) (11 - r - 2 * ctx.tdMin.get v - ctx.qd.get v)
      let maxAc : V5 := ⟨mkMac 0, mkMac 1, mkMac 2, mkMac 3, mkMac 4⟩
      let mkU (v : Nat) : Nat :=
        if pz.get v >= 1 then
          if hasZ.get v then 4 else min 4 (11 - rdZ.get v - ctx.qd.get v - ctx.tdMin.get v)
        else min 7 (11 - rdLo.get v - ctx.qd.get v - ctx.tdMin.get v)
      let uHi0 : V5 := ⟨mkU 0, mkU 1, mkU 2, mkU 3, mkU 4⟩
      if !checkEdgesU ew pz rdZ uHi0 ctx.baseU then false
      else
        let awEdges := pairs5.filter fun (idx, i, j) =>
          !ctx.forbE.get idx && !ew.get idx &&
          ((if i == ctx.a1 || i == ctx.a2 then 1 else 0) + pz.get i < maxAc.get i) &&
          ((if j == ctx.a1 || j == ctx.a2 then 1 else 0) + pz.get j < maxAc.get j)
        checkAW ctx c2Bud hb ew hasZ pz eW rdLo rdZ maxAc awEdges V5.zero ctx.baseU
  | k + 1, rdZ =>
    let w := 4 - k
    if pz.get w == 0 then checkRd ctx c2Bud P ew hasZ pz eW rdLo rdHi k rdZ
    else anyRange (rdLo.get w) (rdHi.get w) fun r =>
      checkRd ctx c2Bud P ew hasZ pz eW rdLo rdHi k (rdZ.set w r)

def okCovFast (ctx : Ctx) (c2Bud hbMax remAYWMax : Nat) (pz eW rdLo uCap acSlack : V5) :
    Nat → Nat → Nat → Nat → Bool
  | 0, r0, r1, r2 =>
    if r0 > 6 || r1 > 6 || r2 > 6 then false
    else
      let tt := ctx.t0Min + ctx.t1Min + ctx.t2Min
      let sc := max r0 ctx.t0Min + max r1 ctx.t1Min + max r2 ctx.t2Min
      if tt + sc > hbMax then false
      else
        let remQ := c2Bud - (c2 ctx.t0Min + c2 ctx.t1Min + c2 ctx.t2Min)
        let sAUb0 :=
          min acSlack.x0 (3 - ctx.baseU.cntW 0) +
          min acSlack.x1 (3 - ctx.baseU.cntW 1) +
          min acSlack.x2 (3 - ctx.baseU.cntW 2) +
          min acSlack.x3 (3 - ctx.baseU.cntW 3) +
          min acSlack.x4 (3 - ctx.baseU.cntW 4)
        2 * sc <= hbMax + min remAYWMax sAUb0 + 2 * remQ
  | k + 1, r0, r1, r2 =>
    let w := 4 - k
    let pzw := pz.get w
    if pzw == 0 then okCovFast ctx c2Bud hbMax remAYWMax pz eW rdLo uCap acSlack k r0 r1 r2
    else
      let need := rdLo.get w - eW.get w + pzw
      let z0 := !ctx.baseU.u0.get w; let z1 := !ctx.baseU.u1.get w; let z2 := !ctx.baseU.u2.get w
      let nZ := b2n z0 + b2n z1 + b2n z2
      let uC := uCap.get w
      let uBase := ctx.baseU.cntW w
      if pzw + uBase > uC then false
      else
        let cap0 := uC - pzw - uBase
        let cap := if ctx.exactU then min cap0 (acSlack.get w) else cap0
        if cap >= nZ then okCovFast ctx c2Bud hbMax remAYWMax pz eW rdLo uCap acSlack k r0 r1 r2
        else if cap == 0 then
          okCovFast ctx c2Bud hbMax remAYWMax pz eW rdLo uCap acSlack k
            (if z0 then max r0 need else r0) (if z1 then max r1 need else r1) (if z2 then max r2 need else r2)
        else if cap == 1 then
          (z0 && okCovFast ctx c2Bud hbMax remAYWMax pz eW rdLo uCap acSlack k r0 (if z1 then max r1 need else r1) (if z2 then max r2 need else r2)) ||
          (z1 && okCovFast ctx c2Bud hbMax remAYWMax pz eW rdLo uCap acSlack k (if z0 then max r0 need else r0) r1 (if z2 then max r2 need else r2)) ||
          (z2 && okCovFast ctx c2Bud hbMax remAYWMax pz eW rdLo uCap acSlack k (if z0 then max r0 need else r0) (if z1 then max r1 need else r1) r2)
        else
          okCovFast ctx c2Bud hbMax remAYWMax pz eW rdLo uCap acSlack k (max r0 need) r1 r2 ||
          okCovFast ctx c2Bud hbMax remAYWMax pz eW rdLo uCap acSlack k r0 (max r1 need) r2 ||
          okCovFast ctx c2Bud hbMax remAYWMax pz eW rdLo uCap acSlack k r0 r1 (max r2 need)

def degNonV5 (forbE ew : B10) : V5 :=
  let o (idx : Nat) : Nat := if !forbE.get idx && !ew.get idx then 1 else 0
  let e0 := o 0; let e1 := o 1; let e2 := o 2; let e3 := o 3; let e4 := o 4
  let e5 := o 5; let e6 := o 6; let e7 := o 7; let e8 := o 8; let e9 := o 9
  ⟨e0 + e1 + e2 + e3, e0 + e4 + e5 + e6, e1 + e4 + e7 + e8, e2 + e5 + e7 + e9, e3 + e6 + e8 + e9⟩

def checkEwLeaf (ctx : Ctx) (c2Bud P : Nat) (pz : V5) (ew : B10) (hasZ : B5) (eW : V5) : Bool :=
  let mkB (w : Nat) : Nat × Nat :=
    let ba := if w == ctx.a1 || w == ctx.a2 then 1 else 0
    let pzw := pz.get w; let eww := eW.get w
    if pzw >= 1 then
      let rl := max 5 eww
      let rh := if hasZ.get w then 5
        else min 6 (min (8 - pzw - ba) (min (11 - pzw - ba - 2 * ctx.tdMin.get w - ctx.qd.get w) (eww + 6 - pzw)))
      (rl, rh)
    else (eww, min 6 (11 - ba - 2 * ctx.tdMin.get w - ctx.qd.get w))
  let b0 := mkB 0; let b1 := mkB 1; let b2 := mkB 2; let b3 := mkB 3; let b4 := mkB 4
  if b0.1 > b0.2 || b1.1 > b1.2 || b2.1 > b2.2 || b3.1 > b3.2 || b4.1 > b4.2 then false
  else
    let rdLo : V5 := ⟨b0.1, b1.1, b2.1, b3.1, b4.1⟩
    let rdHi : V5 := ⟨b0.2, b1.2, b2.2, b3.2, b4.2⟩
    let sumEYMin :=
      (if pz.x0 >= 1 then b0.1 - eW.x0 else 0) +
      (if pz.x1 >= 1 then b1.1 - eW.x1 else 0) +
      (if pz.x2 >= 1 then b2.1 - eW.x2 else 0) +
      (if pz.x3 >= 1 then b3.1 - eW.x3 else 0) +
      (if pz.x4 >= 1 then b4.1 - eW.x4 else 0)
    if sumEYMin + 2 * (ctx.t0Min + ctx.t1Min + ctx.t2Min) > 12 + P then false
    else
      let hbMax := 12 + P - sumEYMin
      let remAYWMax := hbMax - 2 * (ctx.t0Min + ctx.t1Min + ctx.t2Min)
      let dn := degNonV5 ctx.forbE ew
      let mkU (w : Nat) : Nat × Nat :=
        let ba := if w == ctx.a1 || w == ctx.a2 then 1 else 0
        let maxAcW := min (8 - rdLo.get w) (11 - rdLo.get w - 2 * ctx.tdMin.get w - ctx.qd.get w)
        let acCap := min maxAcW (ba + pz.get w + dn.get w + min (3 - ctx.baseU.cntW w) remAYWMax)
        let slW := acCap - (ba + pz.get w)
        let uC := min (if pz.get w >= 1 then 4 else 7) ((11 - rdLo.get w - ctx.qd.get w + acCap) / 2)
        if hasZ.get w then (if uC < 4 then 99 else 4, slW) else (uC, slW)
      let u0 := mkU 0; let u1 := mkU 1; let u2 := mkU 2; let u3 := mkU 3; let u4 := mkU 4
      if u0.1 == 99 || u1.1 == 99 || u2.1 == 99 || u3.1 == 99 || u4.1 == 99 then false
      else
        let uCap : V5 := ⟨u0.1, u1.1, u2.1, u3.1, u4.1⟩
        let acSlack : V5 := ⟨u0.2, u1.2, u2.2, u3.2, u4.2⟩
        checkEdgesU ew pz rdHi uCap ctx.baseU &&
          okCovFast ctx c2Bud hbMax remAYWMax pz eW rdLo uCap acSlack 5 0 0 0 &&
          checkRd ctx c2Bud P ew hasZ pz eW rdLo rdHi 5 V5.zero

def ewGuard (ctx : Ctx) (P : Nat) (pz eW remD : V5) : Bool :=
  let ey0 := if pz.x0 >= 1 then 5 - (eW.x0 + remD.x0) else 0
  let ey1 := if pz.x1 >= 1 then 5 - (eW.x1 + remD.x1) else 0
  let ey2 := if pz.x2 >= 1 then 5 - (eW.x2 + remD.x2) else 0
  let ey3 := if pz.x3 >= 1 then 5 - (eW.x3 + remD.x3) else 0
  let ey4 := if pz.x4 >= 1 then 5 - (eW.x4 + remD.x4) else 0
  (pz.x0 >= 1 && ey0 + pz.x0 > 6) || (pz.x1 >= 1 && ey1 + pz.x1 > 6) ||
  (pz.x2 >= 1 && ey2 + pz.x2 > 6) || (pz.x3 >= 1 && ey3 + pz.x3 > 6) ||
  (pz.x4 >= 1 && ey4 + pz.x4 > 6) ||
  ey0 + ey1 + ey2 + ey3 + ey4 + 2 * (ctx.t0Min + ctx.t1Min + ctx.t2Min) > 12 + P

def checkEwList (ctx : Ctx) (c2Bud P : Nat) (pz : V5) :
    List (Nat × Nat × Nat) → B10 → B5 → V5 → V5 → Bool
  | [], ew, hasZ, eW, remD =>
    if ewGuard ctx P pz eW remD then false else checkEwLeaf ctx c2Bud P pz ew hasZ eW
  | (idx, i, j) :: tl, ew, hasZ, eW, remD =>
    if ewGuard ctx P pz eW remD then false
    else
      let remD2 := (remD.set i (remD.get i - 1)).set j (remD.get j - 1)
      if checkEwList ctx c2Bud P pz tl ew hasZ eW remD2 then true
      else
        let hz2 := if pz.get i >= 1 && pz.get j >= 1 then (hasZ.setT i).setT j else hasZ
        checkEwList ctx c2Bud P pz tl (ew.setT idx) hz2 ((eW.inc i).inc j) remD2

def checkPzLeaf (ctx : Ctx) (rVal pMin : Nat) (degNF : V5) (pz : V5) (pSum : Nat) : Bool :=
  if pSum < pMin then false
  else
    let c2Bud := 3 * rVal + 2 * pSum - 33
    if c2 ctx.t0Min + c2 ctx.t1Min + c2 ctx.t2Min > c2Bud then false
    else
      let mkG (w : Nat) : Nat × Nat × Nat :=
        let ba := if w == ctx.a1 || w == ctx.a2 then 1 else 0
        let avC := 3 - ctx.baseU.cntW w
        let pzw := pz.get w
        if pzw >= 1 then
          let maxAc := min 3 (6 - 2 * ctx.tdMin.get w - ctx.qd.get w)
          let acCap := min maxAc (ba + pzw + degNF.get w + avC)
          (min 4 ((6 - ctx.qd.get w + acCap) / 2),
           min 6 (min (8 - pzw - ba) (11 - pzw - ba - 2 * ctx.tdMin.get w - ctx.qd.get w)),
           acCap - (ba + pzw))
        else
          let maxAc := min 7 (10 - 2 * ctx.tdMin.get w - ctx.qd.get w)
          let acCap := min maxAc (ba + (degNF.get w - 1) + avC)
          let maxAc0 := min 8 (11 - 2 * ctx.tdMin.get w - ctx.qd.get w)
          let acCap0 := min maxAc0 (ba + degNF.get w + avC)
          (min 7 ((10 - ctx.qd.get w + acCap) / 2), 6, acCap0 - ba)
      let g0 := mkG 0; let g1 := mkG 1; let g2 := mkG 2; let g3 := mkG 3; let g4 := mkG 4
      let uGlob : V5 := ⟨g0.1, g1.1, g2.1, g3.1, g4.1⟩
      let rdHi0 : V5 := ⟨g0.2.1, g1.2.1, g2.2.1, g3.2.1, g4.2.1⟩
      let acSl0 : V5 := ⟨g0.2.2, g1.2.2, g2.2.2, g3.2.2, g4.2.2⟩
      let av (idx i j : Nat) : Bool :=
        !ctx.forbE.get idx &&
        ((pz.get i >= 1 && pz.get j == 0) ||
         (pz.get j >= 1 && pz.get i == 0) ||
         (pz.get i == 1 && pz.get j == 1 &&
          ctx.tdMin.get i + ctx.qd.get i <= 2 && ctx.tdMin.get j + ctx.qd.get j <= 2)) &&
        (let sh0 := ctx.baseU.shCnt i j
         let n1 := if pz.get i >= 1 && rdHi0.get i == 5 then 7 + pz.get i + sh0 else 7 + sh0
         let n2 := if pz.get j >= 1 && rdHi0.get j == 5 then 7 + pz.get j + sh0 else 7 + sh0
         uGlob.get i + uGlob.get j >= max n1 n2)
      let avB : B10 := ⟨av 0 0 1, av 1 0 2, av 2 0 3, av 3 0 4, av 4 1 2,
                        av 5 1 3, av 6 1 4, av 7 2 3, av 8 2 4, av 9 3 4⟩
      let degAv : V5 := degB10 avB
      if ewGuard ctx pSum pz degAv V5.zero then false
      else
        let sumEY := (if pz.x0 >= 1 then 5 - degAv.x0 else 0) +
          (if pz.x1 >= 1 then 5 - degAv.x1 else 0) +
          (if pz.x2 >= 1 then 5 - degAv.x2 else 0) +
          (if pz.x3 >= 1 then 5 - degAv.x3 else 0) +
          (if pz.x4 >= 1 then 5 - degAv.x4 else 0)
        let hbUb := 12 + pSum - sumEY
        let remAYWUb := hbUb - 2 * (ctx.t0Min + ctx.t1Min + ctx.t2Min)
        let rdLoPre : V5 := ⟨max 5 degAv.x0, max 5 degAv.x1, max 5 degAv.x2, max 5 degAv.x3, max 5 degAv.x4⟩
        if !okCovFast ctx c2Bud hbUb remAYWUb pz degAv rdLoPre uGlob acSl0 5 0 0 0 then false
        else
          let availEw := pairs5.filter fun (idx, _, _) => avB.get idx
          checkEwList ctx c2Bud pSum pz availEw B10.false10 B5.false5 V5.zero degAv

def checkPzLoop (ctx : Ctx) (rVal pMin : Nat) (degNF pzHi : V5) : Nat → V5 → Nat → Nat → Bool
  | 0, pz, pSum, _ => checkPzLeaf ctx rVal pMin degNF pz pSum
  | k + 1, pz, pSum, remHi =>
    if pSum + remHi < pMin then false
    else
      let w := 4 - k
      let hi := pzHi.get w
      let rem2 := remHi - hi
      anyRange 0 hi fun v =>
        checkPzLoop ctx rVal pMin degNF pzHi k (pz.set w v) (pSum + v) rem2

def checkTripleMasks (tx4 i0Ge2 qT1 : Bool) (rVal : Nat) (m0 m1 m2 : B5) : Bool :=
  let a1 := if tx4 then 3 else 2
  let a2 := if tx4 then 4 else 3
  let txB : B5 := if tx4 then ⟨true, true, true, false, false⟩ else ⟨true, true, false, false, false⟩
  let exactU := (rVal == 10) || (!tx4 && rVal == 9 && i0Ge2)
  let num3 := if tx4 && rVal == 10 then 2 else if !tx4 && rVal == 9 && i0Ge2 then 1 else 0
  let tx4R9 := tx4 && rVal == 9 && !i0Ge2
  let pMin := max 1 ((33 - 3 * rVal + 1) / 2)
  let t0Min := if i0Ge2 then 3 - m0.cnt else 0
  let t1Min := (if qT1 then 4 else 3) - m1.cnt
  let t2Min := 3 - m2.cnt
  let fb (i j : Nat) : Bool :=
    (txB.get i && txB.get j) || (m0.get i && m0.get j) ||
    (m1.get i && m1.get j) || (m2.get i && m2.get j)
  let forbE : B10 := ⟨fb 0 1, fb 0 2, fb 0 3, fb 0 4, fb 1 2, fb 1 3, fb 1 4, fb 2 3, fb 2 4, fb 3 4⟩
  let u0 : B5 := ⟨txB.b0 || m0.b0, txB.b1 || m0.b1, txB.b2 || m0.b2, txB.b3 || m0.b3, txB.b4 || m0.b4⟩
  let u1 : B5 := ⟨0 == a1 || m1.b0, 1 == a1 || m1.b1, 2 == a1 || m1.b2, 3 == a1 || m1.b3, 4 == a1 || m1.b4⟩
  let u2 : B5 := ⟨0 == a2 || m2.b0, 1 == a2 || m2.b1, 2 == a2 || m2.b2, 3 == a2 || m2.b3, 4 == a2 || m2.b4⟩
  let baseU : UMat := ⟨u0, u1, u2⟩
  let mkInfo (w : Nat) : Nat × Nat × Nat :=
    let tdU := b2n (txB.get w) + b2n (m0.get w) + b2n (m1.get w) + b2n (m2.get w)
    let r1 := if tx4 && rVal == 10 && txB.get w then 2 else if tx4R9 && txB.get w then 1 else 0
    let r2 := if exactU && !qT1 && m1.get w then max r1 num3 else r1
    let tdR := if exactU && m2.get w then max r2 num3 else r2
    let tdM := tdU + tdR
    let qdw := (if tx4 && txB.get w then 1 else 0) + (if qT1 && m1.get w then 1 else 0)
    let ba := if w == a1 || w == a2 then 1 else 0
    let remAc := min 3 (6 - 2 * tdM - qdw) - ba
    let uLim := 4 - baseU.cntW w
    (tdM, qdw, min (min (3 - ba) remAc) uLim)
  let i0 := mkInfo 0; let i1 := mkInfo 1; let i2 := mkInfo 2; let i3 := mkInfo 3; let i4 := mkInfo 4
  let totHi := i0.2.2 + i1.2.2 + i2.2.2 + i3.2.2 + i4.2.2
  if totHi < pMin then false
  else
    let ctx : Ctx := {
      i0Ge2, exactU, qT1, a1, a2, t0Min, t1Min, t2Min, forbE, baseU,
      tdMin := ⟨i0.1, i1.1, i2.1, i3.1, i4.1⟩,
      qd := ⟨i0.2.1, i1.2.1, i2.2.1, i3.2.1, i4.2.1⟩ }
    let degNF := degNonV5 forbE B10.false10
    checkPzLoop ctx rVal pMin degNF ⟨i0.2.2, i1.2.2, i2.2.2, i3.2.2, i4.2.2⟩ 5 V5.zero 0 totHi

def allB5 : List B5 := (List.range 32).map B5.ofNat

def t0Cands (tx4 i0Ge2 : Bool) : List B5 :=
  let txB : B5 := if tx4 then ⟨true, true, true, false, false⟩ else ⟨true, true, false, false, false⟩
  if !i0Ge2 then [B5.false5]
  else allB5.filter fun m => m.ovCnt txB == 0 && m.cnt <= 4

def t1Cands (tx4 qT1 : Bool) : List B5 :=
  let a1 := if tx4 then 3 else 2
  let lim := if qT1 then 4 else 3
  allB5.filter fun m => !m.get a1 && !(if tx4 then (m.b1 || m.b2) else m.b1) && m.cnt <= lim

def t2Cands (tx4 : Bool) : List B5 :=
  let a2 := if tx4 then 4 else 3
  let txB : B5 := if tx4 then ⟨true, true, true, false, false⟩ else ⟨true, true, false, false, false⟩
  allB5.filter fun m => !m.get a2 && !(if tx4 then m.b2 else false) && m.ovCnt txB <= 1 && m.cnt <= 3

def checkM0 (tx4 i0Ge2 qT1 : Bool) (rVal : Nat) (m0 : B5) : Bool :=
  (t1Cands tx4 qT1).any fun m1 =>
    m0.ovCnt m1 <= 1 &&
    (t2Cands tx4).any fun m2 =>
      m0.ovCnt m2 <= 1 && m1.ovCnt m2 <= 1 &&
      checkTripleMasks tx4 i0Ge2 qT1 rVal m0 m1 m2

def checkCase (tx4 i0Ge2 qT1 : Bool) (rVal : Nat) : Bool :=
  (t0Cands tx4 i0Ge2).any (checkM0 tx4 i0Ge2 qT1 rVal)

-- ============================================================
-- Soundness proof
-- ============================================================

lemma anyUp_true {n lo x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x < lo + n) (hfx : f x = true) :
    anyUp n lo f = true := by
  induction n generalizing lo with
  | zero => omega
  | succ k ih =>
    unfold anyUp
    by_cases heq : lo = x
    · subst heq; simp [hfx]
    · rw [ih (by omega) (by omega), Bool.or_true]

lemma anyRange_true {lo hi x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hfx : f x = true) :
    anyRange lo hi f = true := by
  unfold anyRange
  have hnot : ¬ hi < lo := by omega
  simp only [hnot, ite_false]
  exact anyUp_true hlo (by omega) hfx

lemma c2_mono {a b : Nat} (h : a ≤ b) : c2 a ≤ c2 b := by
  unfold c2
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

lemma b5_mem_allB5 (b : B5) : b ∈ allB5 := by
  cases b with | mk b0 b1 b2 b3 b4 =>
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Concrete witness extracted from (L, M, c, A, x) with td M x = 1, rdeg = 6, ac = 2. -/
structure Td1W where
  tx4 : Bool
  i0Ge2 : Bool
  qT1 : Bool
  rVal : Nat
  m0 : B5
  m1 : B5
  m2 : B5
  pz : V5
  ew : B10      -- Z-incident remaining edges in W
  rd : V5
  ac : V5
  td : V5
  aW : B10      -- absorbed pairs inside W
  aWc0 : B10
  aWc1 : B10
  aWc2 : B10
  aYW : UMat    -- absorbed pairs between Y and W of colors 0,1,2
  uUx : UMat    -- actual membership of colors 0,1,2 in used c A (w i)
  t0Y : Nat
  t1Y : Nat
  t2Y : Nat
  ex0 : Nat
  ex1 : Nat
  ex2 : Nat
  q0 : Nat
  q1 : Nat
  q2 : Nat

def aWcAt (e : B10) (w : Nat) : Bool :=
  match w with
  | 0 => e.e0 || e.e1 || e.e2 || e.e3
  | 1 => e.e0 || e.e4 || e.e5 || e.e6
  | 2 => e.e1 || e.e4 || e.e7 || e.e8
  | 3 => e.e2 || e.e5 || e.e7 || e.e9
  | _ => e.e3 || e.e6 || e.e8 || e.e9

def Td1W.ctx (W : Td1W) : Ctx :=
  let a1 := if W.tx4 then 3 else 2
  let a2 := if W.tx4 then 4 else 3
  let txB : B5 := if W.tx4 then ⟨true, true, true, false, false⟩ else ⟨true, true, false, false, false⟩
  let exactU := (W.rVal == 10) || (!W.tx4 && W.rVal == 9 && W.i0Ge2)
  let num3 := if W.tx4 && W.rVal == 10 then 2 else if !W.tx4 && W.rVal == 9 && W.i0Ge2 then 1 else 0
  let tx4R9 := W.tx4 && W.rVal == 9 && !W.i0Ge2
  let t0Min := if W.i0Ge2 then 3 - W.m0.cnt else 0
  let t1Min := (if W.qT1 then 4 else 3) - W.m1.cnt
  let t2Min := 3 - W.m2.cnt
  let fb (i j : Nat) : Bool :=
    (txB.get i && txB.get j) || (W.m0.get i && W.m0.get j) ||
    (W.m1.get i && W.m1.get j) || (W.m2.get i && W.m2.get j)
  let forbE : B10 := ⟨fb 0 1, fb 0 2, fb 0 3, fb 0 4, fb 1 2, fb 1 3, fb 1 4, fb 2 3, fb 2 4, fb 3 4⟩
  let u0 : B5 := ⟨txB.b0 || W.m0.b0, txB.b1 || W.m0.b1, txB.b2 || W.m0.b2, txB.b3 || W.m0.b3, txB.b4 || W.m0.b4⟩
  let u1 : B5 := ⟨0 == a1 || W.m1.b0, 1 == a1 || W.m1.b1, 2 == a1 || W.m1.b2, 3 == a1 || W.m1.b3, 4 == a1 || W.m1.b4⟩
  let u2 : B5 := ⟨0 == a2 || W.m2.b0, 1 == a2 || W.m2.b1, 2 == a2 || W.m2.b2, 3 == a2 || W.m2.b3, 4 == a2 || W.m2.b4⟩
  let baseU : UMat := ⟨u0, u1, u2⟩
  let mkTd (w : Nat) : Nat :=
    let tdU := b2n (txB.get w) + b2n (W.m0.get w) + b2n (W.m1.get w) + b2n (W.m2.get w)
    let r1 := if W.tx4 && W.rVal == 10 && txB.get w then 2 else if tx4R9 && txB.get w then 1 else 0
    let r2 := if exactU && !W.qT1 && W.m1.get w then max r1 num3 else r1
    tdU + (if exactU && W.m2.get w then max r2 num3 else r2)
  let mkQd (w : Nat) : Nat :=
    (if W.tx4 && txB.get w then 1 else 0) + (if W.qT1 && W.m1.get w then 1 else 0)
  { i0Ge2 := W.i0Ge2, exactU, qT1 := W.qT1, a1, a2, t0Min, t1Min, t2Min, forbE, baseU,
    tdMin := ⟨mkTd 0, mkTd 1, mkTd 2, mkTd 3, mkTd 4⟩,
    qd := ⟨mkQd 0, mkQd 1, mkQd 2, mkQd 3, mkQd 4⟩ }

def Td1W.P (W : Td1W) : Nat := W.pz.x0 + W.pz.x1 + W.pz.x2 + W.pz.x3 + W.pz.x4

def Td1W.cov (W : Td1W) : Nat × Nat × Nat :=
  (W.t0Y + W.ex0 + 2 * W.q0 + W.aYW.u0.cnt,
   W.t1Y + W.ex1 + 2 * W.q1 + W.aYW.u1.cnt,
   W.t2Y + W.ex2 + 2 * W.q2 + W.aYW.u2.cnt)

def Td1W.Valid (W : Td1W) : Prop :=
  let ctx := W.ctx
  let eW := degB10 W.ew
  let degAW := degB10 W.aW
  let cov := W.cov
  -- 1. Masks in candidate lists & pairwise overlap ≤ 1
  W.m0 ∈ t0Cands W.tx4 W.i0Ge2 ∧
  W.m1 ∈ t1Cands W.tx4 W.qT1 ∧
  W.m2 ∈ t2Cands W.tx4 ∧
  W.m0.ovCnt W.m1 ≤ 1 ∧ W.m0.ovCnt W.m2 ≤ 1 ∧ W.m1.ovCnt W.m2 ≤ 1 ∧
  -- 2. Edge disjointness & Z-incidence of ew
  (∀ idx i j, (idx, i, j) ∈ pairs5 → W.ew.get idx = true →
    ctx.forbE.get idx = false ∧ (W.pz.get i ≥ 1 ∨ W.pz.get j ≥ 1)) ∧
  (∀ idx i j, (idx, i, j) ∈ pairs5 → W.aW.get idx = true →
    ctx.forbE.get idx = false ∧ W.ew.get idx = false) ∧
  (∀ idx, idx < 10 →
    (W.aWc0.get idx = true → W.aW.get idx = true) ∧
    (W.aWc1.get idx = true → W.aW.get idx = true) ∧
    (W.aWc2.get idx = true → W.aW.get idx = true) ∧
    !(W.aWc0.get idx && W.aWc1.get idx) ∧
    !(W.aWc0.get idx && W.aWc2.get idx) ∧
    !(W.aWc1.get idx && W.aWc2.get idx)) ∧
  -- 3. At each vertex w < 5: basic degree, ac, td, u, uUx bounds
  (∀ w < 5,
    let ba := if w == ctx.a1 || w == ctx.a2 then 1 else 0
    W.td.get w ≥ ctx.tdMin.get w ∧
    W.rd.get w ≤ 6 ∧
    W.rd.get w ≥ eW.get w ∧
    W.rd.get w + W.ac.get w ≤ 8 ∧
    W.rd.get w + W.ac.get w + 2 * W.td.get w + ctx.qd.get w ≤ 11 ∧
    W.ac.get w + W.td.get w ≤ 7 ∧
    W.ac.get w = ba + W.pz.get w + degAW.get w + W.aYW.cntW w ∧
    (W.pz.get w ≥ 1 →
      5 ≤ W.rd.get w ∧
      W.ac.get w + W.td.get w ≤ 4 ∧
      W.rd.get w - eW.get w + W.pz.get w ≤ 6 ∧
      W.uUx.cntW w + W.pz.get w ≤ W.ac.get w + W.td.get w)) ∧
  -- 4. uUx monotonicity, disjointness of baseU/aWc/aYW, and exactness when exactU
  (∀ w < 5, ∀ c < 3,
    (ctx.baseU.get w c = true → W.uUx.get w c = true) ∧
    (W.aYW.get w c = true → W.uUx.get w c = true ∧ ctx.baseU.get w c = false) ∧
    (ctx.baseU.get w c = true →
      (match c with | 0 => aWcAt W.aWc0 w | 1 => aWcAt W.aWc1 w | _ => aWcAt W.aWc2 w) = false) ∧
    (W.aYW.get w c = true →
      (match c with | 0 => aWcAt W.aWc0 w | 1 => aWcAt W.aWc1 w | _ => aWcAt W.aWc2 w) = false) ∧
    (ctx.exactU = true →
      W.uUx.get w c = (ctx.baseU.get w c || W.aYW.get w c ||
        (match c with | 0 => aWcAt W.aWc0 w | 1 => aWcAt W.aWc1 w | _ => aWcAt W.aWc2 w)))) ∧
  -- Properness of aWc0, aWc1, aWc2 at every vertex (no two edges of same color meet)
  (∀ idx₁ i₁ j₁ idx₂ i₂ j₂, (idx₁, i₁, j₁) ∈ pairs5 → (idx₂, i₂, j₂) ∈ pairs5 → idx₁ ≠ idx₂ →
    (i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂) →
    !(W.aWc0.get idx₁ && W.aWc0.get idx₂) ∧
    !(W.aWc1.get idx₁ && W.aWc1.get idx₂) ∧
    !(W.aWc2.get idx₁ && W.aWc2.get idx₂)) ∧
  -- 5. Edge constraints for ew
  (∀ idx i j, (idx, i, j) ∈ pairs5 → W.ew.get idx = true →
    let ui := W.ac.get i + W.td.get i
    let uj := W.ac.get j + W.td.get j
    let sh := W.uUx.shCnt i j
    ui + uj ≥ 7 + sh ∧
    (W.pz.get i ≥ 1 → W.rd.get i = 5 → ui + uj ≥ 7 + W.pz.get i + sh) ∧
    (W.pz.get j ≥ 1 → W.rd.get j = 5 → ui + uj ≥ 7 + W.pz.get j + sh) ∧
    (W.pz.get i ≥ 1 → W.pz.get j ≥ 1 →
      W.pz.get i = 1 ∧ W.pz.get j = 1 ∧ W.rd.get i = 5 ∧ W.rd.get j = 5 ∧ ui = 4 ∧ uj = 4)) ∧
  -- 6. Y-counts, mass bound, hcross bound, and cov lower bounds
  ctx.t0Min ≤ W.t0Y ∧ W.t0Y ≤ (if W.i0Ge2 then 4 else 0) ∧
  ctx.t1Min ≤ W.t1Y ∧ W.t1Y ≤ (if ctx.exactU then (if W.qT1 then 4 else 3) else 4) ∧
  ctx.t2Min ≤ W.t2Y ∧ W.t2Y ≤ (if ctx.exactU then 3 else 4) ∧
  (ctx.exactU = true → W.ex0 = 0 ∧ W.ex1 = 0 ∧ W.ex2 = 0) ∧
  cov.1 ≤ 6 ∧ cov.2.1 ≤ 6 ∧ cov.2.2 ≤ 6 ∧
  1 ≤ W.P ∧
  33 + c2 W.t0Y + c2 W.t1Y + c2 W.t2Y + W.q0 + W.q1 + W.q2 ≤ 3 * W.rVal + 2 * W.P ∧
  ((if W.pz.x0 ≥ 1 then W.rd.x0 - eW.x0 else 0) +
   (if W.pz.x1 ≥ 1 then W.rd.x1 - eW.x1 else 0) +
   (if W.pz.x2 ≥ 1 then W.rd.x2 - eW.x2 else 0) +
   (if W.pz.x3 ≥ 1 then W.rd.x3 - eW.x3 else 0) +
   (if W.pz.x4 ≥ 1 then W.rd.x4 - eW.x4 else 0)) +
  (W.t0Y + W.t1Y + W.t2Y + W.ex0 + W.ex1 + W.ex2) +
  (cov.1 + cov.2.1 + cov.2.2) ≤ 12 + W.P ∧
  (∀ w < 5, W.pz.get w ≥ 1 →
    (W.uUx.u0.get w = false → W.rd.get w - eW.get w + W.pz.get w ≤ cov.1) ∧
    (W.uUx.u1.get w = false → W.rd.get w - eW.get w + W.pz.get w ≤ cov.2.1) ∧
    (W.uUx.u2.get w = false → W.rd.get w - eW.get w + W.pz.get w ≤ cov.2.2))

-- Helper accessor lemmas for V5, B5, B10, UMat
lemma degB10_mono {a b : B10} (hle : ∀ i < 10, a.get i = true → b.get i = true) :
    ∀ w < 5, (degB10 a).get w ≤ (degB10 b).get w := by
  have h (i : Nat) (hi : i < 10) : b2n (a.get i) ≤ b2n (b.get i) := by
    cases ha : a.get i
    · simp [b2n]
    · simp [b2n, hle i hi ha]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega); have h8 := h 8 (by omega)
  have h9 := h 9 (by omega)
  simp only [B10.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro w hw
  match w, hw with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [degB10, V5.get]; omega

lemma degB10_le_degNonV5 {a f e : B10}
    (hle : ∀ i < 10, a.get i = true → f.get i = false ∧ e.get i = false) :
    ∀ w < 5, (degB10 a).get w ≤ (degNonV5 f e).get w := by
  have h (i : Nat) (hi : i < 10) :
      b2n (a.get i) ≤ (if !f.get i && !e.get i then 1 else 0) := by
    cases ha : a.get i
    · simp [b2n]
    · have hf := hle i hi ha; simp [b2n, hf.1, hf.2]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega); have h8 := h 8 (by omega)
  have h9 := h 9 (by omega)
  simp only [B10.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro w hw
  match w, hw with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [degB10, degNonV5, V5.get, B10.get]; omega

lemma degB10_add_le_degNonV5 {a e f : B10}
    (ha : ∀ i < 10, a.get i = true → f.get i = false ∧ e.get i = false)
    (he : ∀ i < 10, e.get i = true → f.get i = false) :
    ∀ w < 5, (degB10 a).get w + (degB10 e).get w ≤ (degNonV5 f B10.false10).get w := by
  have h (i : Nat) (hi : i < 10) :
      b2n (a.get i) + b2n (e.get i) ≤ (if !f.get i && !B10.false10.get i then 1 else 0) := by
    have hf10 : B10.false10.get i = false := by
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
    cases ha' : a.get i <;> cases he' : e.get i
    · simp [b2n]
    · simp [b2n, he i hi he', hf10]
    · simp [b2n, (ha i hi ha').1, hf10]
    · have hdis := (ha i hi ha').2; rw [he'] at hdis; exact absurd hdis (by decide)
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega); have h8 := h 8 (by omega)
  have h9 := h 9 (by omega)
  simp only [B10.get, B10.false10] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro w hw
  match w, hw with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [degB10, degNonV5, V5.get, B10.get, B10.false10]; omega

lemma v5_get_set_eq (v : V5) {i : Nat} (hi : i < 5) (x : Nat) : (v.set i x).get i = x := by
  match i with | 0 | 1 | 2 | 3 | 4 => rfl

lemma v5_get_set_ne (v : V5) {i j : Nat} (hi : i < 5) (hj : j < 5) (hne : i ≠ j) (x : Nat) :
    (v.set i x).get j = v.get j := by
  match i, j with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 4, 0 | 4, 1 | 4, 2 | 4, 3 => rfl
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact absurd rfl hne

lemma v5_get_inc_eq (v : V5) {i : Nat} (hi : i < 5) : (v.inc i).get i = v.get i + 1 := by
  match i with | 0 | 1 | 2 | 3 | 4 => rfl

lemma v5_get_inc_ne (v : V5) {i j : Nat} (hi : i < 5) (hj : j < 5) (hne : i ≠ j) :
    (v.inc i).get j = v.get j := by
  match i, j with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 4, 0 | 4, 1 | 4, 2 | 4, 3 => rfl
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact absurd rfl hne

lemma v5_ext {a b : V5} (h : ∀ w < 5, a.get w = b.get w) : a = b := by
  cases a; cases b
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega)
  simp only [V5.get] at h0 h1 h2 h3 h4
  congr

lemma b5_get_setT_eq (b : B5) {i : Nat} (hi : i < 5) : (b.setT i).get i = true := by
  match i with | 0 | 1 | 2 | 3 | 4 => rfl

lemma b5_get_setT_ne (b : B5) {i j : Nat} (hi : i < 5) (hj : j < 5) (hne : i ≠ j) :
    (b.setT i).get j = b.get j := by
  match i, j with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 4, 0 | 4, 1 | 4, 2 | 4, 3 => rfl
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact absurd rfl hne

lemma b5_ext {a b : B5} (h : ∀ w < 5, a.get w = b.get w) : a = b := by
  cases a; cases b
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega)
  simp only [B5.get] at h0 h1 h2 h3 h4
  congr

lemma b10_get_setT_eq (e : B10) {i : Nat} (hi : i < 10) : (e.setT i).get i = true := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl

lemma b10_get_setT_ne (e : B10) {i j : Nat} (hi : i < 10) (hj : j < 10) (hne : i ≠ j) :
    (e.setT i).get j = e.get j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 | 8, 8 | 9, 9 => exact absurd rfl hne
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, 9
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8 | 5, 9
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8 | 6, 9
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8 | 7, 9
  | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 9
  | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 => rfl

lemma b10_ext {a b : B10} (h : ∀ i < 10, a.get i = b.get i) : a = b := by
  cases a; cases b
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega); have h8 := h 8 (by omega)
  have h9 := h 9 (by omega)
  simp only [B10.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  congr

lemma umat_get_setT_eq (u : UMat) {w c : Nat} (hw : w < 5) (hc : c < 3) :
    (u.setT w c).get w c = true := by
  match c with
  | 0 => exact b5_get_setT_eq u.u0 hw
  | 1 => exact b5_get_setT_eq u.u1 hw
  | 2 => exact b5_get_setT_eq u.u2 hw

lemma umat_get_setT_ne (u : UMat) {w₁ c₁ w₂ c₂ : Nat}
    (hw₁ : w₁ < 5) (hc₁ : c₁ < 3) (hw₂ : w₂ < 5) (hc₂ : c₂ < 3)
    (hne : w₁ ≠ w₂ ∨ c₁ ≠ c₂) :
    (u.setT w₁ c₁).get w₂ c₂ = u.get w₂ c₂ := by
  match c₁, c₂ with
  | 0, 0 => exact b5_get_setT_ne u.u0 hw₁ hw₂ (hne.resolve_right (by omega))
  | 1, 1 => exact b5_get_setT_ne u.u1 hw₁ hw₂ (hne.resolve_right (by omega))
  | 2, 2 => exact b5_get_setT_ne u.u2 hw₁ hw₂ (hne.resolve_right (by omega))
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => rfl

lemma b2n_le_b2n {a b : Bool} (h : a = true → b = true) : b2n a ≤ b2n b := by
  cases a <;> cases b <;> simp_all [b2n]

lemma b2n_and_le {a1 a2 b1 b2 : Bool} (h1 : a1 = true → b1 = true) (h2 : a2 = true → b2 = true) :
    b2n (a1 && a2) ≤ b2n (b1 && b2) :=
  b2n_le_b2n fun h => by simp only [Bool.and_eq_true] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩

lemma b2n_gain_eq {a b : Bool} (h : a = true → b = true) :
    b2n a + b2n (!a && b) = b2n b := by
  cases a <;> cases b <;> simp_all [b2n]

lemma b2n_true : b2n true = 1 := rfl
lemma b2n_false : b2n false = 0 := rfl

lemma b2n_disj3 {a0 a1 a2 w : Bool}
    (h0 : a0 = true → w = true) (h1 : a1 = true → w = true) (h2 : a2 = true → w = true)
    (h01 : (!(a0 && a1)) = true) (h02 : (!(a0 && a2)) = true) (h12 : (!(a1 && a2)) = true) :
    b2n a0 + b2n a1 + b2n a2 ≤ b2n w := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases w <;> simp_all [b2n]

lemma umat_disj_cntW {u v : UMat} {w : Nat} (_hw : w < 5)
    (h : ∀ c < 3, u.get w c = true → v.get w c = false) :
    u.cntW w + v.cntW w ≤ 3 := by
  have h1 (a b : Bool) (hd : a = true → b = false) : b2n a + b2n b ≤ 1 := by
    cases a <;> cases b <;> simp_all [b2n]
  have d0 := h1 _ _ (h 0 (by omega))
  have d1 := h1 _ _ (h 1 (by omega))
  have d2 := h1 _ _ (h 2 (by omega))
  simp only [UMat.get] at d0 d1 d2
  unfold UMat.cntW; omega

lemma umat_le_cntW {u v : UMat} {w : Nat} (hw : w < 5)
    (h : ∀ c < 3, u.get w c = true → v.get w c = true) :
    u.cntW w ≤ v.cntW w := by
  unfold UMat.cntW
  have h0 := b2n_le_b2n (h 0 (by omega))
  have h1 := b2n_le_b2n (h 1 (by omega))
  have h2 := b2n_le_b2n (h 2 (by omega))
  exact Nat.add_le_add (Nat.add_le_add h0 h1) h2

lemma umat_le_shCnt {u v : UMat} {i j : Nat} (hi : i < 5) (hj : j < 5)
    (h : ∀ w < 5, ∀ c < 3, u.get w c = true → v.get w c = true) :
    u.shCnt i j ≤ v.shCnt i j := by
  unfold UMat.shCnt
  have h0 := b2n_and_le (h i hi 0 (by omega)) (h j hj 0 (by omega))
  have h1 := b2n_and_le (h i hi 1 (by omega)) (h j hj 1 (by omega))
  have h2 := b2n_and_le (h i hi 2 (by omega)) (h j hj 2 (by omega))
  exact Nat.add_le_add (Nat.add_le_add h0 h1) h2

-- 1. checkTLoop soundness
lemma checkTLoop_sound (W : Td1W) (h : W.Valid) {c2Bud hb req0 req1 req2 : Nat}
    (hc2 : 3 * W.rVal + 2 * W.P - 33 ≤ c2Bud)
    (hhb : (W.t0Y + W.t1Y + W.t2Y + W.ex0 + W.ex1 + W.ex2) +
           (W.cov.1 + W.cov.2.1 + W.cov.2.2) ≤ hb)
    (hr0 : req0 ≤ W.cov.1) (hr1 : req1 ≤ W.cov.2.1) (hr2 : req2 ≤ W.cov.2.2) :
    checkTLoop W.ctx c2Bud hb W.aYW.u0.cnt W.aYW.u1.cnt W.aYW.u2.cnt req0 req1 req2 = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    ht0lo, ht0hi, ht1lo, ht1hi, ht2lo, ht2hi, hex, hcov0, hcov1, hcov2, hP1, hmass, _, _⟩ := h
  unfold checkTLoop
  refine anyRange_true ht0lo ht0hi ?_
  have hc20 : c2 W.t0Y ≤ c2Bud := by omega
  simp only [show ¬(c2 W.t0Y > c2Bud) by omega, ite_false]
  refine anyRange_true ht1lo ht1hi ?_
  have hc21 : c2 W.t0Y + c2 W.t1Y ≤ c2Bud := by omega
  simp only [show ¬(c2 W.t0Y + c2 W.t1Y > c2Bud) by omega, ite_false]
  refine anyRange_true ht2lo ht2hi ?_
  have hc22 : c2 W.t0Y + c2 W.t1Y + c2 W.t2Y ≤ c2Bud := by omega
  simp only [show ¬(c2 W.t0Y + c2 W.t1Y + c2 W.t2Y > c2Bud) by omega, ite_false]
  dsimp only [Td1W.cov] at hr0 hr1 hr2 hcov0 hcov1 hcov2 hhb
  have hb0 : W.t0Y + W.aYW.u0.cnt ≤ 6 := by omega
  have hb1 : W.t1Y + W.aYW.u1.cnt ≤ 6 := by omega
  have hb2 : W.t2Y + W.aYW.u2.cnt ≤ 6 := by omega
  have hsc_le : max req0 (W.t0Y + W.aYW.u0.cnt) + max req1 (W.t1Y + W.aYW.u1.cnt) +
      max req2 (W.t2Y + W.aYW.u2.cnt) ≤
      (W.t0Y + W.ex0 + 2 * W.q0 + W.aYW.u0.cnt) +
      (W.t1Y + W.ex1 + 2 * W.q1 + W.aYW.u1.cnt) +
      (W.t2Y + W.ex2 + 2 * W.q2 + W.aYW.u2.cnt) := by omega
  have hcond1 : ¬(W.t0Y + W.aYW.u0.cnt > 6 || W.t1Y + W.aYW.u1.cnt > 6 || W.t2Y + W.aYW.u2.cnt > 6) = true := by
    simp [show ¬(W.t0Y + W.aYW.u0.cnt > 6) by omega,
          show ¬(W.t1Y + W.aYW.u1.cnt > 6) by omega,
          show ¬(W.t2Y + W.aYW.u2.cnt > 6) by omega]
  have hcond2 : ¬(W.t0Y + W.t1Y + W.t2Y +
      (max req0 (W.t0Y + W.aYW.u0.cnt) + max req1 (W.t1Y + W.aYW.u1.cnt) + max req2 (W.t2Y + W.aYW.u2.cnt)) > hb) := by omega
  have hcond3 : ¬(2 * (max req0 (W.t0Y + W.aYW.u0.cnt) + max req1 (W.t1Y + W.aYW.u1.cnt) + max req2 (W.t2Y + W.aYW.u2.cnt)) >
      hb + (W.aYW.u0.cnt + W.aYW.u1.cnt + W.aYW.u2.cnt) + 2 * (c2Bud - (c2 W.t0Y + c2 W.t1Y + c2 W.t2Y))) := by omega
  simp only [hcond1, hcond2, hcond3, ite_false]
  cases hexU : W.ctx.exactU
  · simp
  · obtain ⟨he0, he1, he2⟩ := hex hexU
    have hq0 : (req0 - (W.t0Y + W.aYW.u0.cnt) + 1) / 2 ≤ W.q0 := by omega
    have hq1 : (req1 - (W.t1Y + W.aYW.u1.cnt) + 1) / 2 ≤ W.q1 := by omega
    have hq2 : (req2 - (W.t2Y + W.aYW.u2.cnt) + 1) / 2 ≤ W.q2 := by omega
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩

-- 2. checkCovZ soundness
lemma checkCovZ_sound (W : Td1W) (h : W.Valid) {c2Bud hb : Nat} {uHi : V5} {uMat : UMat}
    (hc2 : 3 * W.rVal + 2 * W.P - 33 ≤ c2Bud)
    (hhb : (W.t0Y + W.t1Y + W.t2Y + W.ex0 + W.ex1 + W.ex2) +
           (W.cov.1 + W.cov.2.1 + W.cov.2.2) ≤ hb)
    (huHi : ∀ w < 5, W.ac.get w + W.td.get w ≤ uHi.get w)
    (huMat_le : ∀ w < 5, ∀ c < 3, uMat.get w c = true → W.uUx.get w c = true)
    (huMat_ex : W.ctx.exactU = true → ∀ w < 5, ∀ c < 3, uMat.get w c = W.uUx.get w c) :
    ∀ k ≤ 5, ∀ req0 req1 req2,
      req0 ≤ W.cov.1 → req1 ≤ W.cov.2.1 → req2 ≤ W.cov.2.2 →
      checkCovZ W.ctx c2Bud hb W.pz (degB10 W.ew) W.rd uHi uMat W.aYW.u0.cnt W.aYW.u1.cnt W.aYW.u2.cnt k req0 req1 req2 = true := by
  intro k hk
  induction k with
  | zero =>
    intro req0 req1 req2 hr0 hr1 hr2
    have hcov0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcov1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcov2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold checkCovZ
    have hnot : ¬(req0 > 6 || req1 > 6 || req2 > 6) = true := by
      simp [show ¬(req0 > 6) by omega, show ¬(req1 > 6) by omega, show ¬(req2 > 6) by omega]
    simp only [hnot, ite_false]
    exact checkTLoop_sound W h hc2 hhb hr0 hr1 hr2
  | succ k ih =>
    intro req0 req1 req2 hr0 hr1 hr2
    unfold checkCovZ
    set w := 4 - k
    have hw : w < 5 := by omega
    by_cases hpz0 : W.pz.get w = 0
    · simp only [hpz0, beq_self_eq_true, ite_true]
      exact ih (by omega) req0 req1 req2 hr0 hr1 hr2
    · have hpz1 : W.pz.get w ≥ 1 := by omega
      simp only [show (W.pz.get w == 0) = false by simp [hpz0], Bool.false_eq_true, ite_false]
      have hcovW := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w hw hpz1
      have hvw := (h.2.2.2.2.2.2.2.2.2.1 w hw).2.2.2.2.2.2.2 hpz1
      have hneed0 : W.uUx.u0.get w = false → W.rd.get w - (degB10 W.ew).get w + W.pz.get w ≤ W.cov.1 := hcovW.1
      have hneed1 : W.uUx.u1.get w = false → W.rd.get w - (degB10 W.ew).get w + W.pz.get w ≤ W.cov.2.1 := hcovW.2.1
      have hneed2 : W.uUx.u2.get w = false → W.rd.get w - (degB10 W.ew).get w + W.pz.get w ≤ W.cov.2.2 := hcovW.2.2
      have hle0 := huMat_le w hw 0 (by omega)
      have hle1 := huMat_le w hw 1 (by omega)
      have hle2 := huMat_le w hw 2 (by omega)
      have huHiw := huHi w hw
      have hcntW := hvw.2.2.2
      -- Count how many zeros of uMat at w are true in W.uUx!
      -- Call it `gained`: gained ≤ cap!
      set z0 := !uMat.u0.get w; set z1 := !uMat.u1.get w; set z2 := !uMat.u2.get w
      set nZ := b2n z0 + b2n z1 + b2n z2
      set cap := if W.ctx.exactU then 0 else uHi.get w - W.pz.get w - uMat.cntW w
      have hgained : b2n (z0 && W.uUx.u0.get w) + b2n (z1 && W.uUx.u1.get w) + b2n (z2 && W.uUx.u2.get w) ≤ cap := by
        cases hexU : W.ctx.exactU
        · simp only [cap, hexU, Bool.false_eq_true, ite_false]
          have g0 := b2n_gain_eq hle0
          have g1 := b2n_gain_eq hle1
          have g2 := b2n_gain_eq hle2
          simp only [UMat.get] at g0 g1 g2
          have h0 : uMat.cntW w + (b2n (z0 && W.uUx.u0.get w) + b2n (z1 && W.uUx.u1.get w) + b2n (z2 && W.uUx.u2.get w)) = W.uUx.cntW w := by
            simp only [UMat.cntW, z0, z1, z2]; omega
          omega
        · simp only [cap, hexU, ite_true]
          have e0 := huMat_ex hexU w hw 0 (by omega)
          have e1 := huMat_ex hexU w hw 1 (by omega)
          have e2 := huMat_ex hexU w hw 2 (by omega)
          simp only [UMat.get] at e0 e1 e2
          simp only [z0, z1, z2, ← e0, ← e1, ← e2, Bool.not_and_self, b2n_false]
          omega
      by_cases hcap_ge : cap ≥ nZ
      · simp only [hcap_ge, ite_true]
        exact ih (by omega) req0 req1 req2 hr0 hr1 hr2
      · simp only [hcap_ge, ite_false]
        by_cases hcap0 : cap = 0
        · simp only [hcap0, beq_self_eq_true, ite_true]
          have hf0 : z0 = true → W.uUx.u0.get w = false := by
            intro hz; cases hq : W.uUx.u0.get w; rfl
            simp only [hz, hq, Bool.and_self, b2n_true, hcap0] at hgained; omega
          have hf1 : z1 = true → W.uUx.u1.get w = false := by
            intro hz; cases hq : W.uUx.u1.get w; rfl
            simp only [hz, hq, Bool.and_self, b2n_true, hcap0] at hgained; omega
          have hf2 : z2 = true → W.uUx.u2.get w = false := by
            intro hz; cases hq : W.uUx.u2.get w; rfl
            simp only [hz, hq, Bool.and_self, b2n_true, hcap0] at hgained; omega
          exact ih (by omega) _ _ _
            (by cases hz : z0 <;> simp [hr0]; exact hneed0 (hf0 hz))
            (by cases hz : z1 <;> simp [hr1]; exact hneed1 (hf1 hz))
            (by cases hz : z2 <;> simp [hr2]; exact hneed2 (hf2 hz))
        · simp only [show (cap == 0) = false by simp [hcap0], Bool.false_eq_true, ite_false]
          by_cases hcap1 : cap = 1
          · simp only [hcap1, beq_self_eq_true, ite_true]
            by_cases h0t : z0 = true ∧ W.uUx.u0.get w = true
            · have hf1 : z1 = true → W.uUx.u1.get w = false := by
                intro hz; cases hq : W.uUx.u1.get w; rfl
                simp only [h0t.1, h0t.2, hz, hq, Bool.and_self, b2n_true, hcap1] at hgained; omega
              have hf2 : z2 = true → W.uUx.u2.get w = false := by
                intro hz; cases hq : W.uUx.u2.get w; rfl
                simp only [h0t.1, h0t.2, hz, hq, Bool.and_self, b2n_true, hcap1] at hgained; omega
              have hrec := ih (by omega) req0
                (if z1 then max req1 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w) else req1)
                (if z2 then max req2 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w) else req2)
                hr0
                (by cases hz : z1 <;> simp [hr1]; exact hneed1 (hf1 hz))
                (by cases hz : z2 <;> simp [hr2]; exact hneed2 (hf2 hz))
              simp [h0t.1, hrec]
            · by_cases h1t : z1 = true ∧ W.uUx.u1.get w = true
              · have hf0 : z0 = true → W.uUx.u0.get w = false := by
                  intro hz; cases hq : W.uUx.u0.get w; rfl; exact absurd ⟨hz, hq⟩ h0t
                have hf2 : z2 = true → W.uUx.u2.get w = false := by
                  intro hz; cases hq : W.uUx.u2.get w; rfl
                  simp only [h1t.1, h1t.2, hz, hq, Bool.and_self, b2n_true, hcap1] at hgained; omega
                have hrec := ih (by omega)
                  (if z0 then max req0 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w) else req0)
                  req1
                  (if z2 then max req2 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w) else req2)
                  (by cases hz : z0 <;> simp [hr0]; exact hneed0 (hf0 hz))
                  hr1
                  (by cases hz : z2 <;> simp [hr2]; exact hneed2 (hf2 hz))
                simp [h1t.1, hrec]
              · have hf0 : z0 = true → W.uUx.u0.get w = false := by
                  intro hz; cases hq : W.uUx.u0.get w; rfl; exact absurd ⟨hz, hq⟩ h0t
                have hf1 : z1 = true → W.uUx.u1.get w = false := by
                  intro hz; cases hq : W.uUx.u1.get w; rfl; exact absurd ⟨hz, hq⟩ h1t
                by_cases hz2 : z2 = true
                · have hrec := ih (by omega)
                    (if z0 then max req0 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w) else req0)
                    (if z1 then max req1 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w) else req1)
                    req2
                    (by cases hz : z0 <;> simp [hr0]; exact hneed0 (hf0 hz))
                    (by cases hz : z1 <;> simp [hr1]; exact hneed1 (hf1 hz))
                    hr2
                  simp [hz2, hrec]
                · have hz2f : z2 = false := Bool.eq_false_iff.mpr hz2
                  have hz0t : z0 = true := by
                    cases hz : z0
                    · have hb1 : b2n z1 ≤ 1 := by cases z1 <;> decide
                      simp only [hz, hz2f, nZ, b2n_false, hcap1] at hcap_ge; omega
                    · rfl
                  have hrec := ih (by omega) req0
                    (if z1 then max req1 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w) else req1)
                    (if z2 then max req2 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w) else req2)
                    hr0
                    (by cases hz : z1 <;> simp [hr1]; exact hneed1 (hf1 hz))
                    (by simp [hz2f, hr2])
                  simp [hz0t, hrec]
          · simp only [show (cap == 1) = false by simp [hcap1], Bool.false_eq_true, ite_false]
            have hnz3 : nZ = 3 := by
              have : nZ ≤ 3 := by simp only [nZ]; cases z0 <;> cases z1 <;> cases z2 <;> decide
              omega
            have hcap2 : cap = 2 := by omega
            have hz012 : z0 = true ∧ z1 = true ∧ z2 = true := by
              cases h0 : z0 <;> cases h1 : z1 <;> cases h2 : z2 <;> simp [nZ, b2n, h0, h1, h2] at hnz3; exact ⟨rfl, rfl, rfl⟩
            by_cases hf0 : W.uUx.u0.get w = false
            · have hrec := ih (by omega) (max req0 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w)) req1 req2
                (Nat.max_le.mpr ⟨hr0, hneed0 hf0⟩) hr1 hr2
              simp [hrec]
            · by_cases hf1 : W.uUx.u1.get w = false
              · have hrec := ih (by omega) req0 (max req1 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w)) req2
                  hr0 (Nat.max_le.mpr ⟨hr1, hneed1 hf1⟩) hr2
                simp [hrec]
              · have hf2 : W.uUx.u2.get w = false := by
                  cases hq : W.uUx.u2.get w; rfl
                  have hq0 : W.uUx.u0.get w = true := Bool.eq_true_of_not_eq_false hf0
                  have hq1 : W.uUx.u1.get w = true := Bool.eq_true_of_not_eq_false hf1
                  simp only [hz012.1, hz012.2.1, hz012.2.2, hq0, hq1, hq, Bool.and_self, b2n_true, hcap2] at hgained
                  omega
                have hrec := ih (by omega) req0 req1 (max req2 (W.rd.get w - (degB10 W.ew).get w + W.pz.get w))
                  hr0 hr1 (Nat.max_le.mpr ⟨hr2, hneed2 hf2⟩)
                simp [hrec]

-- 3. okCovFast soundness
lemma okCovFast_sound (W : Td1W) (h : W.Valid) {c2Bud hbMax remAYWMax : Nat} {eWub rdLo uCap acSlack : V5}
    (hc2 : 3 * W.rVal + 2 * W.P - 33 ≤ c2Bud)
    (hhb : (W.t0Y + W.t1Y + W.t2Y + W.ex0 + W.ex1 + W.ex2) +
           (W.cov.1 + W.cov.2.1 + W.cov.2.2) ≤ hbMax)
    (hremA : W.aYW.u0.cnt + W.aYW.u1.cnt + W.aYW.u2.cnt ≤ remAYWMax)
    (hneed : ∀ w < 5, W.pz.get w ≥ 1 → rdLo.get w - eWub.get w ≤ W.rd.get w - (degB10 W.ew).get w)
    (huCap : ∀ w < 5, W.pz.get w ≥ 1 → W.ac.get w + W.td.get w ≤ uCap.get w)
    (hacSl : ∀ w < 5, W.aYW.cntW w + (degB10 W.aW).get w ≤ acSlack.get w) :
    ∀ k ≤ 5, ∀ r0 r1 r2,
      r0 ≤ W.cov.1 → r1 ≤ W.cov.2.1 → r2 ≤ W.cov.2.2 →
      okCovFast W.ctx c2Bud hbMax remAYWMax W.pz eWub rdLo uCap acSlack k r0 r1 r2 = true := by
  intro k hk
  induction k with
  | zero =>
    intro r0 r1 r2 hr0 hr1 hr2
    have huUx_prop := h.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
      ht0lo, _, ht1lo, _, ht2lo, _, _, hcov0, hcov1, hcov2, _, hmass, _, _⟩ := h
    unfold okCovFast
    have hnot1 : ¬(r0 > 6 || r1 > 6 || r2 > 6) = true := by
      simp [show ¬(r0 > 6) by omega, show ¬(r1 > 6) by omega, show ¬(r2 > 6) by omega]
    dsimp only [Td1W.cov] at hr0 hr1 hr2 hcov0 hcov1 hcov2 hhb
    have hsc : max r0 W.ctx.t0Min + max r1 W.ctx.t1Min + max r2 W.ctx.t2Min ≤
        (W.t0Y + W.ex0 + 2 * W.q0 + W.aYW.u0.cnt) +
        (W.t1Y + W.ex1 + 2 * W.q1 + W.aYW.u1.cnt) +
        (W.t2Y + W.ex2 + 2 * W.q2 + W.aYW.u2.cnt) := by omega
    have hnot2 : ¬(W.ctx.t0Min + W.ctx.t1Min + W.ctx.t2Min +
        (max r0 W.ctx.t0Min + max r1 W.ctx.t1Min + max r2 W.ctx.t2Min) > hbMax) := by omega
    have hc2m : c2 W.ctx.t0Min + c2 W.ctx.t1Min + c2 W.ctx.t2Min ≤ c2 W.t0Y + c2 W.t1Y + c2 W.t2Y :=
      Nat.add_le_add (Nat.add_le_add (c2_mono ht0lo) (c2_mono ht1lo)) (c2_mono ht2lo)
    have hq_ub : W.q0 + W.q1 + W.q2 ≤ c2Bud - (c2 W.ctx.t0Min + c2 W.ctx.t1Min + c2 W.ctx.t2Min) := by omega
    have haYW_sum : W.aYW.u0.cnt + W.aYW.u1.cnt + W.aYW.u2.cnt =
        W.aYW.cntW 0 + W.aYW.cntW 1 + W.aYW.cntW 2 + W.aYW.cntW 3 + W.aYW.cntW 4 := by
      simp only [B5.cnt, UMat.cntW, B5.get]; omega
    have haYW_w (w : Nat) (hw : w < 5) : W.aYW.cntW w ≤ min (acSlack.get w) (3 - W.ctx.baseU.cntW w) := by
      have h1 := hacSl w hw
      have h2 := umat_disj_cntW hw (fun c hc ha => ((huUx_prop w hw c hc).2.1 ha).2)
      omega
    have h0 := haYW_w 0 (by omega); have h1 := haYW_w 1 (by omega); have h2 := haYW_w 2 (by omega)
    have h3 := haYW_w 3 (by omega); have h4 := haYW_w 4 (by omega)
    simp only [V5.get] at h0 h1 h2 h3 h4
    set sAUb0 := min acSlack.x0 (3 - W.ctx.baseU.cntW 0) + min acSlack.x1 (3 - W.ctx.baseU.cntW 1) +
      min acSlack.x2 (3 - W.ctx.baseU.cntW 2) + min acSlack.x3 (3 - W.ctx.baseU.cntW 3) +
      min acSlack.x4 (3 - W.ctx.baseU.cntW 4)
    have haYW_le_sA : W.aYW.u0.cnt + W.aYW.u1.cnt + W.aYW.u2.cnt ≤ sAUb0 := by
      rw [haYW_sum]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3) h4
    have haYW_ub : W.aYW.u0.cnt + W.aYW.u1.cnt + W.aYW.u2.cnt ≤ min remAYWMax sAUb0 :=
      Nat.le_min.mpr ⟨hremA, haYW_le_sA⟩
    rw [if_neg hnot1]
    dsimp only
    rw [if_neg hnot2]
    simp only [decide_eq_true_eq]
    clear h0 h1 h2 h3 h4 haYW_w haYW_sum haYW_le_sA
    generalize min remAYWMax sAUb0 = mAYW at haYW_ub ⊢
    generalize max r0 W.ctx.t0Min + max r1 W.ctx.t1Min + max r2 W.ctx.t2Min = sc at hsc ⊢
    omega
  | succ k ih =>
    intro r0 r1 r2 hr0 hr1 hr2
    unfold okCovFast
    set w := 4 - k
    have hw : w < 5 := by omega
    by_cases hpz0 : W.pz.get w = 0
    · simp only [hpz0, beq_self_eq_true, ite_true]
      exact ih (by omega) r0 r1 r2 hr0 hr1 hr2
    · have hpz1 : W.pz.get w ≥ 1 := by omega
      simp only [show (W.pz.get w == 0) = false by simp [hpz0], Bool.false_eq_true, ite_false]
      have hcovW := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w hw hpz1
      have hvw := (h.2.2.2.2.2.2.2.2.2.1 w hw).2.2.2.2.2.2.2 hpz1
      have hnd := hneed w hw hpz1
      have hneed0 : W.uUx.u0.get w = false → rdLo.get w - eWub.get w + W.pz.get w ≤ W.cov.1 := fun hf => by have := hcovW.1 hf; omega
      have hneed1 : W.uUx.u1.get w = false → rdLo.get w - eWub.get w + W.pz.get w ≤ W.cov.2.1 := fun hf => by have := hcovW.2.1 hf; omega
      have hneed2 : W.uUx.u2.get w = false → rdLo.get w - eWub.get w + W.pz.get w ≤ W.cov.2.2 := fun hf => by have := hcovW.2.2 hf; omega
      have hbase_le : ∀ c < 3, W.ctx.baseU.get w c = true → W.uUx.get w c = true :=
        fun c hc => (h.2.2.2.2.2.2.2.2.2.2.1 w hw c hc).1
      have huCw := huCap w hw hpz1
      have hbase_cnt : W.ctx.baseU.cntW w ≤ W.uUx.cntW w := umat_le_cntW hw hbase_le
      have hnot_gt : ¬(W.pz.get w + W.ctx.baseU.cntW w > uCap.get w) := by omega
      simp only [hnot_gt, ite_false]
      set z0 := !W.ctx.baseU.u0.get w; set z1 := !W.ctx.baseU.u1.get w; set z2 := !W.ctx.baseU.u2.get w
      set nZ := b2n z0 + b2n z1 + b2n z2
      set cap0 := uCap.get w - W.pz.get w - W.ctx.baseU.cntW w
      set cap := if W.ctx.exactU then min cap0 (acSlack.get w) else cap0
      have hgain_le_cap0 : b2n (z0 && W.uUx.u0.get w) + b2n (z1 && W.uUx.u1.get w) + b2n (z2 && W.uUx.u2.get w) ≤ cap0 := by
        have g0 := b2n_gain_eq (hbase_le 0 (by omega))
        have g1 := b2n_gain_eq (hbase_le 1 (by omega))
        have g2 := b2n_gain_eq (hbase_le 2 (by omega))
        simp only [UMat.get] at g0 g1 g2
        have heq : W.ctx.baseU.cntW w + (b2n (z0 && W.uUx.u0.get w) + b2n (z1 && W.uUx.u1.get w) + b2n (z2 && W.uUx.u2.get w)) = W.uUx.cntW w := by
          simp only [UMat.cntW, z0, z1, z2]; omega
        omega
      have hgained : b2n (z0 && W.uUx.u0.get w) + b2n (z1 && W.uUx.u1.get w) + b2n (z2 && W.uUx.u2.get w) ≤ cap := by
        cases hexU : W.ctx.exactU
        · simp only [cap, hexU, Bool.false_eq_true, ite_false]; exact hgain_le_cap0
        · simp only [cap, hexU, ite_true]
          refine Nat.le_min.mpr ⟨hgain_le_cap0, ?_⟩
          have hsl := hacSl w hw
          have haWc_le : b2n (aWcAt W.aWc0 w) + b2n (aWcAt W.aWc1 w) + b2n (aWcAt W.aWc2 w) ≤ (degB10 W.aW).get w := by
            have hdisj := h.2.2.2.2.2.2.2.2.1
            have hsub (idx : Nat) (hidx : idx < 10) :
                b2n (W.aWc0.get idx) + b2n (W.aWc1.get idx) + b2n (W.aWc2.get idx) ≤ b2n (W.aW.get idx) := by
              have hd := hdisj idx hidx
              exact b2n_disj3 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
            have s0 := hsub 0 (by omega); have s1 := hsub 1 (by omega); have s2 := hsub 2 (by omega)
            have s3 := hsub 3 (by omega); have s4 := hsub 4 (by omega); have s5 := hsub 5 (by omega)
            have s6 := hsub 6 (by omega); have s7 := hsub 7 (by omega); have s8 := hsub 8 (by omega)
            have s9 := hsub 9 (by omega)
            simp only [B10.get] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
            have hor4 : ∀ a b c d : Bool, b2n (a || b || c || d) ≤ b2n a + b2n b + b2n c + b2n d := by
              intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
            have hw5 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
            rcases hw5 with hwe | hwe | hwe | hwe | hwe
            · rw [hwe]
              have := hor4 W.aWc0.e0 W.aWc0.e1 W.aWc0.e2 W.aWc0.e3
              have := hor4 W.aWc1.e0 W.aWc1.e1 W.aWc1.e2 W.aWc1.e3
              have := hor4 W.aWc2.e0 W.aWc2.e1 W.aWc2.e2 W.aWc2.e3
              simp only [aWcAt, degB10, V5.get]; omega
            · rw [hwe]
              have := hor4 W.aWc0.e0 W.aWc0.e4 W.aWc0.e5 W.aWc0.e6
              have := hor4 W.aWc1.e0 W.aWc1.e4 W.aWc1.e5 W.aWc1.e6
              have := hor4 W.aWc2.e0 W.aWc2.e4 W.aWc2.e5 W.aWc2.e6
              simp only [aWcAt, degB10, V5.get]; omega
            · rw [hwe]
              have := hor4 W.aWc0.e1 W.aWc0.e4 W.aWc0.e7 W.aWc0.e8
              have := hor4 W.aWc1.e1 W.aWc1.e4 W.aWc1.e7 W.aWc1.e8
              have := hor4 W.aWc2.e1 W.aWc2.e4 W.aWc2.e7 W.aWc2.e8
              simp only [aWcAt, degB10, V5.get]; omega
            · rw [hwe]
              have := hor4 W.aWc0.e2 W.aWc0.e5 W.aWc0.e7 W.aWc0.e9
              have := hor4 W.aWc1.e2 W.aWc1.e5 W.aWc1.e7 W.aWc1.e9
              have := hor4 W.aWc2.e2 W.aWc2.e5 W.aWc2.e7 W.aWc2.e9
              simp only [aWcAt, degB10, V5.get]; omega
            · rw [hwe]
              have := hor4 W.aWc0.e3 W.aWc0.e6 W.aWc0.e8 W.aWc0.e9
              have := hor4 W.aWc1.e3 W.aWc1.e6 W.aWc1.e8 W.aWc1.e9
              have := hor4 W.aWc2.e3 W.aWc2.e6 W.aWc2.e8 W.aWc2.e9
              simp only [aWcAt, degB10, V5.get]; omega
          have ex0 := (h.2.2.2.2.2.2.2.2.2.2.1 w hw 0 (by omega)).2.2.2.2 hexU
          have ex1 := (h.2.2.2.2.2.2.2.2.2.2.1 w hw 1 (by omega)).2.2.2.2 hexU
          have ex2 := (h.2.2.2.2.2.2.2.2.2.2.1 w hw 2 (by omega)).2.2.2.2 hexU
          simp only [UMat.get] at ex0 ex1 ex2
          have hor3 : ∀ a b c : Bool, b2n (!a && (a || b || c)) ≤ b2n b + b2n c := by
            intro a b c; cases a <;> cases b <;> cases c <;> decide
          have h1 : b2n (z0 && W.uUx.u0.get w) ≤ b2n (W.aYW.u0.get w) + b2n (aWcAt W.aWc0 w) := by
            rw [ex0]; exact hor3 _ _ _
          have h2 : b2n (z1 && W.uUx.u1.get w) ≤ b2n (W.aYW.u1.get w) + b2n (aWcAt W.aWc1 w) := by
            rw [ex1]; exact hor3 _ _ _
          have h3 : b2n (z2 && W.uUx.u2.get w) ≤ b2n (W.aYW.u2.get w) + b2n (aWcAt W.aWc2 w) := by
            rw [ex2]; exact hor3 _ _ _
          simp only [UMat.cntW] at hsl
          omega
      by_cases hcap_ge : cap ≥ nZ
      · simp only [hcap_ge, ite_true]
        exact ih (by omega) r0 r1 r2 hr0 hr1 hr2
      · simp only [hcap_ge, ite_false]
        by_cases hcap0 : cap = 0
        · simp only [hcap0, beq_self_eq_true, ite_true]
          have hf0 : z0 = true → W.uUx.u0.get w = false := by
            intro hz; cases hq : W.uUx.u0.get w; rfl
            simp only [hz, hq, Bool.and_self, b2n_true, hcap0] at hgained; omega
          have hf1 : z1 = true → W.uUx.u1.get w = false := by
            intro hz; cases hq : W.uUx.u1.get w; rfl
            simp only [hz, hq, Bool.and_self, b2n_true, hcap0] at hgained; omega
          have hf2 : z2 = true → W.uUx.u2.get w = false := by
            intro hz; cases hq : W.uUx.u2.get w; rfl
            simp only [hz, hq, Bool.and_self, b2n_true, hcap0] at hgained; omega
          exact ih (by omega) _ _ _
            (by cases hz : z0 <;> simp [hr0]; exact hneed0 (hf0 hz))
            (by cases hz : z1 <;> simp [hr1]; exact hneed1 (hf1 hz))
            (by cases hz : z2 <;> simp [hr2]; exact hneed2 (hf2 hz))
        · simp only [show (cap == 0) = false by simp [hcap0], Bool.false_eq_true, ite_false]
          by_cases hcap1 : cap = 1
          · simp only [hcap1, beq_self_eq_true, ite_true]
            by_cases h0t : z0 = true ∧ W.uUx.u0.get w = true
            · have hf1 : z1 = true → W.uUx.u1.get w = false := by
                intro hz; cases hq : W.uUx.u1.get w; rfl
                simp only [h0t.1, h0t.2, hz, hq, Bool.and_self, b2n_true, hcap1] at hgained; omega
              have hf2 : z2 = true → W.uUx.u2.get w = false := by
                intro hz; cases hq : W.uUx.u2.get w; rfl
                simp only [h0t.1, h0t.2, hz, hq, Bool.and_self, b2n_true, hcap1] at hgained; omega
              have hrec := ih (by omega) r0
                (if z1 then max r1 (rdLo.get w - eWub.get w + W.pz.get w) else r1)
                (if z2 then max r2 (rdLo.get w - eWub.get w + W.pz.get w) else r2)
                hr0
                (by cases hz : z1 <;> simp [hr1]; exact hneed1 (hf1 hz))
                (by cases hz : z2 <;> simp [hr2]; exact hneed2 (hf2 hz))
              simp only [h0t.1, hrec, Bool.true_and, Bool.true_or]
            · by_cases h1t : z1 = true ∧ W.uUx.u1.get w = true
              · have hf0 : z0 = true → W.uUx.u0.get w = false := by
                  intro hz; cases hq : W.uUx.u0.get w; rfl; exact absurd ⟨hz, hq⟩ h0t
                have hf2 : z2 = true → W.uUx.u2.get w = false := by
                  intro hz; cases hq : W.uUx.u2.get w; rfl
                  simp only [h1t.1, h1t.2, hz, hq, Bool.and_self, b2n_true, hcap1] at hgained; omega
                have hrec := ih (by omega)
                  (if z0 then max r0 (rdLo.get w - eWub.get w + W.pz.get w) else r0)
                  r1
                  (if z2 then max r2 (rdLo.get w - eWub.get w + W.pz.get w) else r2)
                  (by cases hz : z0 <;> simp [hr0]; exact hneed0 (hf0 hz))
                  hr1
                  (by cases hz : z2 <;> simp [hr2]; exact hneed2 (hf2 hz))
                simp only [h1t.1, hrec, Bool.true_and, Bool.or_true, Bool.true_or]
              · have hf0 : z0 = true → W.uUx.u0.get w = false := by
                  intro hz; cases hq : W.uUx.u0.get w; rfl; exact absurd ⟨hz, hq⟩ h0t
                have hf1 : z1 = true → W.uUx.u1.get w = false := by
                  intro hz; cases hq : W.uUx.u1.get w; rfl; exact absurd ⟨hz, hq⟩ h1t
                by_cases hz2 : z2 = true
                · have hrec := ih (by omega)
                    (if z0 then max r0 (rdLo.get w - eWub.get w + W.pz.get w) else r0)
                    (if z1 then max r1 (rdLo.get w - eWub.get w + W.pz.get w) else r1)
                    r2
                    (by cases hz : z0 <;> simp [hr0]; exact hneed0 (hf0 hz))
                    (by cases hz : z1 <;> simp [hr1]; exact hneed1 (hf1 hz))
                    hr2
                  simp only [hz2, hrec, Bool.true_and, Bool.or_true]
                · have hz2f : z2 = false := Bool.eq_false_iff.mpr hz2
                  have hz0t : z0 = true := by
                    cases hz : z0
                    · have hb1 : b2n z1 ≤ 1 := by cases z1 <;> decide
                      simp only [hz, hz2f, nZ, b2n_false, hcap1] at hcap_ge; omega
                    · rfl
                  have hrec := ih (by omega) r0
                    (if z1 then max r1 (rdLo.get w - eWub.get w + W.pz.get w) else r1)
                    (if z2 then max r2 (rdLo.get w - eWub.get w + W.pz.get w) else r2)
                    hr0
                    (by cases hz : z1 <;> simp [hr1]; exact hneed1 (hf1 hz))
                    (by simp only [hz2f, Bool.false_eq_true, ite_false]; exact hr2)
                  simp only [hz0t, hrec, Bool.true_and, Bool.true_or]
          · simp only [show (cap == 1) = false by simp [hcap1], Bool.false_eq_true, ite_false]
            have hnz3 : nZ = 3 := by
              have : nZ ≤ 3 := by simp only [nZ]; cases z0 <;> cases z1 <;> cases z2 <;> decide
              omega
            have hcap2 : cap = 2 := by omega
            have hz012 : z0 = true ∧ z1 = true ∧ z2 = true := by
              cases h0 : z0 <;> cases h1 : z1 <;> cases h2 : z2 <;> simp [nZ, b2n, h0, h1, h2] at hnz3; exact ⟨rfl, rfl, rfl⟩
            by_cases hf0 : W.uUx.u0.get w = false
            · have hrec := ih (by omega) (max r0 (rdLo.get w - eWub.get w + W.pz.get w)) r1 r2
                (Nat.max_le.mpr ⟨hr0, hneed0 hf0⟩) hr1 hr2
              simp only [hrec, Bool.true_or]
            · by_cases hf1 : W.uUx.u1.get w = false
              · have hrec := ih (by omega) r0 (max r1 (rdLo.get w - eWub.get w + W.pz.get w)) r2
                  hr0 (Nat.max_le.mpr ⟨hr1, hneed1 hf1⟩) hr2
                simp only [hrec, Bool.or_true, Bool.true_or]
              · have hf2 : W.uUx.u2.get w = false := by
                  cases hq : W.uUx.u2.get w; rfl
                  have hq0 : W.uUx.u0.get w = true := Bool.eq_true_of_not_eq_false hf0
                  have hq1 : W.uUx.u1.get w = true := Bool.eq_true_of_not_eq_false hf1
                  simp only [hz012.1, hz012.2.1, hz012.2.2, hq0, hq1, hq, Bool.and_self, b2n_true, hcap2] at hgained
                  omega
                have hrec := ih (by omega) r0 r1 (max r2 (rdLo.get w - eWub.get w + W.pz.get w))
                  hr0 hr1 (Nat.max_le.mpr ⟨hr2, hneed2 hf2⟩)
                simp only [hrec, Bool.or_true]

-- 4. checkEdgesU soundness
lemma checkEdgeOne_sound (W : Td1W) (h : W.Valid) {rdHi uHi : V5} {uMat : UMat}
    {idx i j : Nat} (hmem : (idx, i, j) ∈ pairs5)
    (hrdHi : ∀ w < 5, W.pz.get w ≥ 1 → W.rd.get w ≤ rdHi.get w)
    (huHi : ∀ w < 5, W.ac.get w + W.td.get w ≤ uHi.get w)
    (huMat : ∀ w < 5, ∀ c < 3, uMat.get w c = true → W.uUx.get w c = true) :
    checkEdgeOne W.ew W.pz rdHi uHi uMat idx i j = true := by
  unfold checkEdgeOne
  cases hew : W.ew.get idx
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    have hij : i < 5 ∧ j < 5 := by
      simp only [pairs5, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
        cases h' <;> omega
    have hedge := h.2.2.2.2.2.2.2.2.2.2.2.2.1 idx i j hmem hew
    have hsh : uMat.shCnt i j ≤ W.uUx.shCnt i j := umat_le_shCnt hij.1 hij.2 huMat
    have hui := huHi i hij.1; have huj := huHi j hij.2
    have hvi := (h.2.2.2.2.2.2.2.2.2.1 i hij.1).2.2.2.2.2.2.2
    have hvj := (h.2.2.2.2.2.2.2.2.2.1 j hij.2).2.2.2.2.2.2.2
    have h1 : (if W.pz.get i ≥ 1 && rdHi.get i == 5 then 7 + W.pz.get i + uMat.shCnt i j else 7 + uMat.shCnt i j) ≤ uHi.get i + uHi.get j := by
      split_ifs with hc
      · have hpi : W.pz.get i ≥ 1 := by simp at hc; exact hc.1
        have hr5 : rdHi.get i = 5 := by simp at hc; exact hc.2
        have hrle := hrdHi i hij.1 hpi
        have hrge := (hvi hpi).1
        have := hedge.2.1 hpi (by omega)
        omega
      · have := hedge.1; omega
    have h2 : (if W.pz.get j ≥ 1 && rdHi.get j == 5 then 7 + W.pz.get j + uMat.shCnt i j else 7 + uMat.shCnt i j) ≤ uHi.get i + uHi.get j := by
      split_ifs with hc
      · have hpj : W.pz.get j ≥ 1 := by simp at hc; exact hc.1
        have hr5 : rdHi.get j = 5 := by simp at hc; exact hc.2
        have hrle := hrdHi j hij.2 hpj
        have hrge := (hvj hpj).1
        have := hedge.2.2.1 hpj (by omega)
        omega
      · have := hedge.1; omega
    exact Nat.max_le.mpr ⟨h1, h2⟩

lemma checkEdgesU_sound (W : Td1W) (h : W.Valid) {rdHi uHi : V5} {uMat : UMat}
    (hrdHi : ∀ w < 5, W.pz.get w ≥ 1 → W.rd.get w ≤ rdHi.get w)
    (huHi : ∀ w < 5, W.ac.get w + W.td.get w ≤ uHi.get w)
    (huMat : ∀ w < 5, ∀ c < 3, uMat.get w c = true → W.uUx.get w c = true) :
    checkEdgesU W.ew W.pz rdHi uHi uMat = true := by
  unfold checkEdgesU
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact checkEdgeOne_sound W h (by decide) hrdHi huHi huMat

-- Helper: hasZ predicate matching W.ew
def hasZOf (ew : B10) (pz : V5) (w : Nat) : Bool :=
  pairs5.any fun (idx, i, j) => ew.get idx && (i == w || j == w) && decide (pz.get i ≥ 1) && decide (pz.get j ≥ 1)

lemma hasZ_props (W : Td1W) (h : W.Valid) {w : Nat} (hw : w < 5) (hhz : hasZOf W.ew W.pz w = true) :
    W.pz.get w = 1 ∧ W.rd.get w = 5 ∧ W.ac.get w + W.td.get w = 4 := by
  unfold hasZOf at hhz
  rw [List.any_eq_true] at hhz
  obtain ⟨⟨idx, i, j⟩, hmem, hcond⟩ := hhz
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨hew, hij⟩, hpi⟩, hpj⟩ := hcond
  have hedge := (h.2.2.2.2.2.2.2.2.2.2.2.2.1 idx i j hmem hew).2.2.2 hpi hpj
  rcases hij with rfl | rfl
  · exact ⟨hedge.1, hedge.2.2.1, hedge.2.2.2.2.1⟩
  · exact ⟨hedge.2.1, hedge.2.2.2.1, hedge.2.2.2.2.2⟩

-- 5. checkAYW soundness
lemma checkAYW_sound (W : Td1W) (h : W.Valid) {c2Bud hb : Nat} {hasZ : B5} {rdLo rdZ slack : V5}
    (hc2 : 3 * W.rVal + 2 * W.P - 33 ≤ c2Bud)
    (hhb : (W.t0Y + W.t1Y + W.t2Y + W.ex0 + W.ex1 + W.ex2) +
           (W.cov.1 + W.cov.2.1 + W.cov.2.2) ≤ hb)
    (hhasZ : ∀ w < 5, hasZ.get w = true → W.pz.get w = 1 ∧ W.rd.get w = 5 ∧ W.ac.get w + W.td.get w = 4)
    (hrdLo : ∀ w < 5, rdLo.get w ≤ W.rd.get w)
    (hrdZ : ∀ w < 5, W.pz.get w ≥ 1 → rdZ.get w = W.rd.get w)
    (hslack : ∀ w < 5, W.aYW.cntW w ≤ slack.get w) :
    ∀ slots aYWw a0 a1c a2c uMat,
      slots.Nodup →
      (∀ p ∈ slots, p.1 < 5 ∧ p.2 < 3) →
      (∀ w < 5, ∀ c < 3, W.aYW.get w c = true → (w, c) ∉ slots → uMat.get w c = true) →
      (∀ w < 5, ∀ c < 3, (w, c) ∈ slots → uMat.get w c = false) →
      (∀ w < 5, ∀ c < 3, uMat.get w c = true → W.uUx.get w c = true) →
      (W.ctx.exactU = true → ∀ w < 5, ∀ c < 3, (w, c) ∉ slots → uMat.get w c = W.uUx.get w c) →
      (W.ctx.exactU = true → ∀ w < 5, ∀ c < 3, (w, c) ∈ slots →
        W.ctx.baseU.get w c = false ∧
        (match c with | 0 => aWcAt W.aWc0 w | 1 => aWcAt W.aWc1 w | _ => aWcAt W.aWc2 w) = false) →
      (∀ w < 5, aYWw.get w + (slots.filter fun p => p.1 == w && W.aYW.get p.1 p.2).length = W.aYW.cntW w) →
      a0 + (slots.filter fun p => p.2 == 0 && W.aYW.get p.1 p.2).length = W.aYW.u0.cnt →
      a1c + (slots.filter fun p => p.2 == 1 && W.aYW.get p.1 p.2).length = W.aYW.u1.cnt →
      a2c + (slots.filter fun p => p.2 == 2 && W.aYW.get p.1 p.2).length = W.aYW.u2.cnt →
      checkAYW W.ctx c2Bud hb W.ew hasZ W.pz (degB10 W.ew) rdLo rdZ (degB10 W.aW) slack
        slots aYWw a0 a1c a2c uMat = true := by
  intro slots
  induction slots with
  | nil =>
    intro aYWw a0 a1c a2c uMat _ _ _ _ huLe huEx _ haW ha0 ha1 ha2
    simp only [List.filter_nil, List.length_nil, add_zero] at haW ha0 ha1 ha2
    have ht0lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht1lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht2lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [Td1W.cov] at hhb
    have hnot_hb : ¬(a0 + a1c + a2c + 2 * (W.ctx.t0Min + W.ctx.t1Min + W.ctx.t2Min) > hb) := by omega
    unfold checkAYW
    simp only [hnot_hb, ite_false]
    -- Show calcUHi returns some uHi with W.ac.get w + W.td.get w ≤ uHi.get w
    have hcalc : ∀ w < 5,
        let ba := if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0
        let pzw := W.pz.get w
        let acW := ba + pzw + (degB10 W.aW).get w + aYWw.get w
        let r := if pzw ≥ 1 then rdZ.get w else rdLo.get w
        let tdHi := (11 - r - W.ctx.qd.get w - acW) / 2
        ¬(tdHi < W.ctx.tdMin.get w) ∧
        (let uCap := min (if pzw ≥ 1 then 4 else 7) (acW + tdHi)
         W.ac.get w + W.td.get w ≤ uCap ∧
         (hasZ.get w = true → ¬(uCap < 4)) ∧
         (if hasZ.get w then (if uCap < 4 then 99 else 4) else uCap) ≠ 99 ∧
         W.ac.get w + W.td.get w ≤ (if hasZ.get w then (if uCap < 4 then 99 else 4) else uCap)) := by
      intro w hw
      have hvw := h.2.2.2.2.2.2.2.2.2.1 w hw
      have hac_eq : W.ac.get w = (if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0) + W.pz.get w + (degB10 W.aW).get w + aYWw.get w := by
        rw [haW w hw]; exact hvw.2.2.2.2.2.2.1
      have hr_le : (if W.pz.get w ≥ 1 then rdZ.get w else rdLo.get w) ≤ W.rd.get w := by
        split_ifs with hp
        · rw [hrdZ w hw hp]
        · exact hrdLo w hw
      have htd_le : W.td.get w ≤ (11 - (if W.pz.get w ≥ 1 then rdZ.get w else rdLo.get w) - W.ctx.qd.get w -
          ((if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0) + W.pz.get w + (degB10 W.aW).get w + aYWw.get w)) / 2 := by
        have := hvw.2.2.2.2.1; omega
      have htd_ge : W.ctx.tdMin.get w ≤ W.td.get w := hvw.1
      have hu_le : W.ac.get w + W.td.get w ≤ (if W.pz.get w ≥ 1 then 4 else 7) := by
        split_ifs with hp
        · exact (hvw.2.2.2.2.2.2.2 hp).2.1
        · exact hvw.2.2.2.2.2.1
      dsimp only
      set uCap := min (if W.pz.get w ≥ 1 then 4 else 7)
        ((if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0) + W.pz.get w + (degB10 W.aW).get w + aYWw.get w +
         (11 - (if W.pz.get w ≥ 1 then rdZ.get w else rdLo.get w) - W.ctx.qd.get w -
          ((if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0) + W.pz.get w + (degB10 W.aW).get w + aYWw.get w)) / 2)
      have hu_cap : W.ac.get w + W.td.get w ≤ uCap := by dsimp only [uCap]; omega
      have hu_cap7 : uCap ≤ 7 := by
        have : (if W.pz.get w ≥ 1 then 4 else 7) ≤ 7 := by split_ifs <;> omega
        exact (Nat.min_le_left _ _).trans this
      refine ⟨by omega, hu_cap, ?_, ?_, ?_⟩
      · intro hhz; have := (hhasZ w hw hhz).2.2; omega
      · by_cases hhz : hasZ.get w = true
        · have := (hhasZ w hw hhz).2.2
          rw [if_pos hhz, if_neg (by omega : ¬(uCap < 4))]; omega
        · rw [if_neg hhz]; omega
      · by_cases hhz : hasZ.get w = true
        · have := (hhasZ w hw hhz).2.2
          rw [if_pos hhz, if_neg (by omega : ¬(uCap < 4))]; omega
        · rw [if_neg hhz]; exact hu_cap
    have hc0 := hcalc 0 (by omega); have hc1 := hcalc 1 (by omega); have hc2' := hcalc 2 (by omega)
    have hc3 := hcalc 3 (by omega); have hc4 := hcalc 4 (by omega)
    unfold calcUHi
    dsimp only
    let mkU (w : Nat) : Nat :=
      let ba := if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0
      let pzw := W.pz.get w
      let acW := ba + pzw + (degB10 W.aW).get w + aYWw.get w
      let r := if pzw ≥ 1 then rdZ.get w else rdLo.get w
      let tdHi := (11 - r - W.ctx.qd.get w - acW) / 2
      let uCap := min (if pzw ≥ 1 then 4 else 7) (acW + tdHi)
      if hasZ.get w then (if uCap < 4 then 99 else 4) else uCap
    have hnot99 : ¬(mkU 0 == 99 || mkU 1 == 99 || mkU 2 == 99 || mkU 3 == 99 || mkU 4 == 99) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or]
      exact ⟨⟨⟨⟨hc0.2.2.2.1, hc1.2.2.2.1⟩, hc2'.2.2.2.1⟩, hc3.2.2.2.1⟩, hc4.2.2.2.1⟩
    simp only [hc0.1, hc1.1, hc2'.1, hc3.1, hc4.1, ite_false]
    set uHi : V5 := ⟨mkU 0, mkU 1, mkU 2, mkU 3, mkU 4⟩
    change (match (if mkU 0 == 99 || mkU 1 == 99 || mkU 2 == 99 || mkU 3 == 99 || mkU 4 == 99 then none else some uHi) with
      | none => false
      | some uHi =>
        ((W.pz.x0 == 0 || decide (uMat.cntW 0 + W.pz.x0 ≤ uHi.x0)) &&
         (W.pz.x1 == 0 || decide (uMat.cntW 1 + W.pz.x1 ≤ uHi.x1)) &&
         (W.pz.x2 == 0 || decide (uMat.cntW 2 + W.pz.x2 ≤ uHi.x2)) &&
         (W.pz.x3 == 0 || decide (uMat.cntW 3 + W.pz.x3 ≤ uHi.x3)) &&
         (W.pz.x4 == 0 || decide (uMat.cntW 4 + W.pz.x4 ≤ uHi.x4))) &&
        checkEdgesU W.ew W.pz rdZ uHi uMat &&
        checkCovZ W.ctx c2Bud hb W.pz (degB10 W.ew) rdZ uHi uMat a0 a1c a2c 5 0 0 0) = true
    rw [if_neg hnot99]
    dsimp only
    have huHi : ∀ w < 5, W.ac.get w + W.td.get w ≤ uHi.get w := by
      intro w hw; match w, hw with
      | 0, _ => exact hc0.2.2.2.2 | 1, _ => exact hc1.2.2.2.2 | 2, _ => exact hc2'.2.2.2.2
      | 3, _ => exact hc3.2.2.2.2 | 4, _ => exact hc4.2.2.2.2
    have hokZ : ∀ w < 5, W.pz.get w = 0 ∨ uMat.cntW w + W.pz.get w ≤ uHi.get w := by
      intro w hw
      by_cases hp : W.pz.get w = 0
      · exact Or.inl hp
      · right
        have hp1 : W.pz.get w ≥ 1 := by omega
        have h1 := umat_le_cntW hw (huLe w hw)
        have h2 := ((h.2.2.2.2.2.2.2.2.2.1 w hw).2.2.2.2.2.2.2 hp1).2.2.2
        have h3 := huHi w hw
        omega
    have hokZb : ((W.pz.x0 == 0 || decide (uMat.cntW 0 + W.pz.x0 ≤ uHi.x0)) &&
        (W.pz.x1 == 0 || decide (uMat.cntW 1 + W.pz.x1 ≤ uHi.x1)) &&
        (W.pz.x2 == 0 || decide (uMat.cntW 2 + W.pz.x2 ≤ uHi.x2)) &&
        (W.pz.x3 == 0 || decide (uMat.cntW 3 + W.pz.x3 ≤ uHi.x3)) &&
        (W.pz.x4 == 0 || decide (uMat.cntW 4 + W.pz.x4 ≤ uHi.x4))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hokZ 0 (by omega), hokZ 1 (by omega)⟩, hokZ 2 (by omega)⟩, hokZ 3 (by omega)⟩, hokZ 4 (by omega)⟩
    have hedg : checkEdgesU W.ew W.pz rdZ uHi uMat = true :=
      checkEdgesU_sound W h (fun w hw hp => by rw [hrdZ w hw hp]) huHi huLe
    have hcov : checkCovZ W.ctx c2Bud hb W.pz (degB10 W.ew) rdZ uHi uMat a0 a1c a2c 5 0 0 0 = true := by
      rw [ha0, ha1, ha2]
      have hcov_rd : checkCovZ W.ctx c2Bud hb W.pz (degB10 W.ew) W.rd uHi uMat W.aYW.u0.cnt W.aYW.u1.cnt W.aYW.u2.cnt 5 0 0 0 = true :=
        checkCovZ_sound W h hc2 hhb huHi huLe (fun hex w hw c hc => huEx hex w hw c hc (by simp))
          5 (by omega) 0 0 0 (by omega) (by omega) (by omega)
      -- checkCovZ only reads rdZ at w where W.pz.get w ≥ 1, where rdZ.get w = W.rd.get w!
      have hcongr : ∀ k ≤ 5, ∀ r0 r1 r2,
          checkCovZ W.ctx c2Bud hb W.pz (degB10 W.ew) rdZ uHi uMat W.aYW.u0.cnt W.aYW.u1.cnt W.aYW.u2.cnt k r0 r1 r2 =
          checkCovZ W.ctx c2Bud hb W.pz (degB10 W.ew) W.rd uHi uMat W.aYW.u0.cnt W.aYW.u1.cnt W.aYW.u2.cnt k r0 r1 r2 := by
        intro k hk; induction k with
        | zero => intro r0 r1 r2; rfl
        | succ k ih =>
          intro r0 r1 r2
          unfold checkCovZ
          by_cases hp : W.pz.get (4 - k) = 0
          · simp only [hp, beq_self_eq_true, ite_true]; exact ih (by omega) r0 r1 r2
          · have hp1 : W.pz.get (4 - k) ≥ 1 := by omega
            simp only [show (W.pz.get (4 - k) == 0) = false by simp [hp], Bool.false_eq_true, ite_false]
            rw [hrdZ (4 - k) (by omega) hp1]
            simp only [ih (by omega)]
      rw [hcongr 5 (by omega)]; exact hcov_rd
    simp only [hokZb, hedg, hcov, Bool.and_self]
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    intro aYWw a0 a1c a2c uMat hnd hbounds hmem_not hmem_f huLe huEx hclean haW ha0 ha1 ha2
    have hwc : w < 5 ∧ c < 3 := hbounds (w, c) (by simp)
    have hnot_in : (w, c) ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hbounds' : ∀ q ∈ rest, q.1 < 5 ∧ q.2 < 3 := fun q hq => hbounds q (List.mem_cons_of_mem _ hq)
    have ht0lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht1lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht2lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [Td1W.cov] at hhb
    have hnot_hb : ¬(a0 + a1c + a2c + 2 * (W.ctx.t0Min + W.ctx.t1Min + W.ctx.t2Min) > hb) := by omega
    unfold checkAYW
    simp only [hnot_hb, ite_false]
    by_cases htake : W.aYW.get w c = false
    · -- Take branch 0 (skip (w, c))
      have h0 : checkAYW W.ctx c2Bud hb W.ew hasZ W.pz (degB10 W.ew) rdLo rdZ (degB10 W.aW) slack
          rest aYWw a0 a1c a2c uMat = true := by
        apply ih aYWw a0 a1c a2c uMat hnd' hbounds'
        · intro w' hw' c' hc' ha' hnr'
          by_cases heq : (w', c') = (w, c)
          · cases heq; rw [htake] at ha'; exact absurd ha' (by decide)
          · exact hmem_not w' hw' c' hc' ha' (by simp [heq, hnr'])
        · intro w' hw' c' hc' hr'; exact hmem_f w' hw' c' hc' (List.mem_cons_of_mem _ hr')
        · exact huLe
        · intro hex w' hw' c' hc' hnr'
          by_cases heq : (w', c') = (w, c)
          · cases heq
            have huf : uMat.get w c = false := hmem_f w hw' c hc' (by simp)
            obtain ⟨hb_f, hawc_f⟩ := hclean hex w hw' c hc' (by simp)
            have hex_eq := (h.2.2.2.2.2.2.2.2.2.2.1 w hw' c hc').2.2.2.2 hex
            rw [huf, hex_eq, hb_f, htake, hawc_f]; rfl
          · exact huEx hex w' hw' c' hc' (by simp [heq, hnr'])
        · intro hex w' hw' c' hc' hr'
          exact hclean hex w' hw' c' hc' (List.mem_cons_of_mem _ hr')
        · intro w' hw'
          have := haW w' hw'
          simp only [List.filter_cons, htake, Bool.and_false, Bool.false_eq_true, ite_false] at this
          exact this
        · simp only [List.filter_cons, htake, Bool.and_false, Bool.false_eq_true, ite_false] at ha0; exact ha0
        · simp only [List.filter_cons, htake, Bool.and_false, Bool.false_eq_true, ite_false] at ha1; exact ha1
        · simp only [List.filter_cons, htake, Bool.and_false, Bool.false_eq_true, ite_false] at ha2; exact ha2
      simp [h0]
    · -- Take branch 1 (include (w, c))
      have htakeT : W.aYW.get w c = true := Bool.eq_true_of_not_eq_false htake
      have hlt_sl : aYWw.get w < slack.get w := by
        have h1 := haW w hwc.1
        simp only [List.filter_cons, beq_self_eq_true, htakeT, Bool.and_self, ite_true, List.length_cons] at h1
        have h2 := hslack w hwc.1
        omega
      have h1 : checkAYW W.ctx c2Bud hb W.ew hasZ W.pz (degB10 W.ew) rdLo rdZ (degB10 W.aW) slack
          rest (aYWw.inc w) (if c == 0 then a0 + 1 else a0) (if c == 1 then a1c + 1 else a1c)
          (if c == 2 then a2c + 1 else a2c) (uMat.setT w c) = true := by
        apply ih (aYWw.inc w) (if c == 0 then a0 + 1 else a0) (if c == 1 then a1c + 1 else a1c)
          (if c == 2 then a2c + 1 else a2c) (uMat.setT w c) hnd' hbounds'
        · intro w' hw' c' hc' ha' hnr'
          by_cases heq : w' = w ∧ c' = c
          · rw [heq.1, heq.2]; exact umat_get_setT_eq uMat hwc.1 hwc.2
          · have hne : w ≠ w' ∨ c ≠ c' := (not_and_or.mp heq).imp Ne.symm Ne.symm
            rw [umat_get_setT_ne uMat hwc.1 hwc.2 hw' hc' hne]
            exact hmem_not w' hw' c' hc' ha' (by intro hm; rcases List.mem_cons.mp hm with h' | h'; exact heq (Prod.mk.inj h'); exact hnr' h')
        · intro w' hw' c' hc' hr'
          have hne : w ≠ w' ∨ c ≠ c' := by
            by_contra hcon; push_neg at hcon; rw [← hcon.1, ← hcon.2] at hr'; exact hnot_in hr'
          rw [umat_get_setT_ne uMat hwc.1 hwc.2 hw' hc' hne]
          exact hmem_f w' hw' c' hc' (List.mem_cons_of_mem _ hr')
        · intro w' hw' c' hc' hu'
          by_cases heq : w' = w ∧ c' = c
          · rw [heq.1, heq.2]; exact (h.2.2.2.2.2.2.2.2.2.2.1 w hwc.1 c hwc.2).2.1 htakeT |>.1
          · have hne : w ≠ w' ∨ c ≠ c' := (not_and_or.mp heq).imp Ne.symm Ne.symm
            rw [umat_get_setT_ne uMat hwc.1 hwc.2 hw' hc' hne] at hu'
            exact huLe w' hw' c' hc' hu'
        · intro hex w' hw' c' hc' hnr'
          by_cases heq : w' = w ∧ c' = c
          · rw [heq.1, heq.2, umat_get_setT_eq uMat hwc.1 hwc.2]
            exact ((h.2.2.2.2.2.2.2.2.2.2.1 w hwc.1 c hwc.2).2.1 htakeT).1.symm
          · have hne : w ≠ w' ∨ c ≠ c' := (not_and_or.mp heq).imp Ne.symm Ne.symm
            rw [umat_get_setT_ne uMat hwc.1 hwc.2 hw' hc' hne]
            exact huEx hex w' hw' c' hc' (by intro hm; rcases List.mem_cons.mp hm with h' | h'; exact heq (Prod.mk.inj h'); exact hnr' h')
        · intro hex w' hw' c' hc' hr'
          exact hclean hex w' hw' c' hc' (List.mem_cons_of_mem _ hr')
        · intro w' hw'
          have hcur := haW w' hw'
          by_cases heq : w' = w
          · subst heq
            rw [v5_get_inc_eq aYWw hw']
            simp only [List.filter_cons, beq_self_eq_true, htakeT, Bool.and_self, ite_true, List.length_cons] at hcur
            omega
          · rw [v5_get_inc_ne aYWw hwc.1 hw' (Ne.symm heq)]
            simp only [List.filter_cons, show (w == w') = false by simp [Ne.symm heq], Bool.false_and, Bool.false_eq_true, ite_false] at hcur
            exact hcur
        · simp only [List.filter_cons, htakeT, Bool.and_true] at ha0
          match c with | 0 => simp [List.length_cons] at ha0 ⊢; omega | 1 | 2 => simpa using ha0
        · simp only [List.filter_cons, htakeT, Bool.and_true] at ha1
          match c with | 1 => simp [List.length_cons] at ha1 ⊢; omega | 0 | 2 => simpa using ha1
        · simp only [List.filter_cons, htakeT, Bool.and_true] at ha2
          match c with | 2 => simp [List.length_cons] at ha2 ⊢; omega | 0 | 1 => simpa using ha2
      by_cases hb0 : checkAYW W.ctx c2Bud hb W.ew hasZ W.pz (degB10 W.ew) rdLo rdZ (degB10 W.aW) slack rest aYWw a0 a1c a2c uMat = true
      · simp only [hb0, ite_true]
      · simp only [hb0, ite_false, hlt_sl, ite_true]; exact h1

-- Helper properties of buildSlots
lemma mem_addW {uMat : UMat} {slack : V5} {w : Nat} {acc : List (Nat × Nat)} {p : Nat × Nat} :
    p ∈ (if slack.get w == 0 then acc else
      let a := if !uMat.u2.get w then (w, 2) :: acc else acc
      let a := if !uMat.u1.get w then (w, 1) :: a else a
      if !uMat.u0.get w then (w, 0) :: a else a) ↔
    (slack.get w ≠ 0 ∧ p.1 = w ∧ p.2 < 3 ∧ uMat.get w p.2 = false) ∨ p ∈ acc := by
  by_cases hs : slack.get w = 0
  · simp [hs]
  · simp only [show (slack.get w == 0) = false by simp [hs], Bool.false_eq_true, ite_false, hs, ne_eq, not_false_eq_true, true_and]
    have hcons (b : Bool) (c : Nat) (L : List (Nat × Nat)) :
        p ∈ (if !b then (w, c) :: L else L) ↔ (b = false ∧ p = (w, c)) ∨ p ∈ L := by
      cases b <;> simp
    rw [hcons, hcons, hcons]
    rcases p with ⟨pw, pc⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨h0, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩ | hm)
      · exact Or.inl ⟨rfl, by omega, h0⟩
      · exact Or.inl ⟨rfl, by omega, h1⟩
      · exact Or.inl ⟨rfl, by omega, h2⟩
      · exact Or.inr hm
    · rintro (⟨rfl, hlt, hu⟩ | hm)
      · match pc, hlt with
        | 0, _ => exact Or.inl ⟨hu, rfl, rfl⟩
        | 1, _ => exact Or.inr (Or.inl ⟨hu, rfl, rfl⟩)
        | 2, _ => exact Or.inr (Or.inr (Or.inl ⟨hu, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr hm))

lemma mem_buildSlots {uMat : UMat} {slack : V5} {w c : Nat} (hw : w < 5) (hc : c < 3) :
    (w, c) ∈ buildSlots uMat slack ↔ slack.get w ≠ 0 ∧ uMat.get w c = false := by
  unfold buildSlots
  simp only [mem_addW, List.not_mem_nil, or_false]
  match w with
  | 0 => simp [hc]
  | 1 => simp [hc]
  | 2 => simp [hc]
  | 3 => simp [hc]
  | 4 => simp [hc]

lemma nodup_addW {uMat : UMat} {slack : V5} {w : Nat} {acc : List (Nat × Nat)}
    (hnd : acc.Nodup) (hfresh : ∀ p ∈ acc, p.1 ≠ w) :
    (if slack.get w == 0 then acc else
      let a := if !uMat.u2.get w then (w, 2) :: acc else acc
      let a := if !uMat.u1.get w then (w, 1) :: a else a
      if !uMat.u0.get w then (w, 0) :: a else a).Nodup := by
  by_cases hs : slack.get w = 0
  · simp [hs, hnd]
  · simp only [show (slack.get w == 0) = false by simp [hs], Bool.false_eq_true, ite_false]
    have hf0 : (w, 0) ∉ acc := fun hm => hfresh _ hm rfl
    have hf1 : (w, 1) ∉ acc := fun hm => hfresh _ hm rfl
    have hf2 : (w, 2) ∉ acc := fun hm => hfresh _ hm rfl
    cases h0 : uMat.u0.get w <;> cases h1 : uMat.u1.get w <;> cases h2 : uMat.u2.get w <;>
    simp [hnd, hf0, hf1, hf2]

lemma buildSlots_nodup (uMat : UMat) (slack : V5) : (buildSlots uMat slack).Nodup := by
  unfold buildSlots
  refine nodup_addW (nodup_addW (nodup_addW (nodup_addW (nodup_addW List.nodup_nil (by simp)) ?_) ?_) ?_) ?_
  · intro p hp; rw [mem_addW] at hp; rcases hp with ⟨_, h1, _, _⟩ | hp <;> simp_all
  · intro p hp; rw [mem_addW, mem_addW] at hp; rcases hp with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | hp <;> simp_all
  · intro p hp; rw [mem_addW, mem_addW, mem_addW] at hp
    rcases hp with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | hp <;> simp_all
  · intro p hp; rw [mem_addW, mem_addW, mem_addW, mem_addW] at hp
    rcases hp with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | hp <;> simp_all

lemma buildSlots_bounds (uMat : UMat) (slack : V5) :
    ∀ p ∈ buildSlots uMat slack, p.1 < 5 ∧ p.2 < 3 := by
  intro p hp
  unfold buildSlots at hp
  simp only [mem_addW, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ <;> omega

lemma nodup_length_le [BEq α] [LawfulBEq α] : ∀ {l₁ l₂ : List α},
    l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have ha : a ∈ l₂ := hsub a (by simp)
    have hnd_t := (List.nodup_cons.mp hnd).2
    have hna : a ∉ t := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun he => by subst he; exact hna hx)).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hih := nodup_length_le hnd_t hsub'
    have her := List.length_erase_of_mem ha
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

lemma nodup_length_eq [BEq α] [LawfulBEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) (hsup : ∀ x ∈ l₂, x ∈ l₁) :
    l₁.length = l₂.length :=
  Nat.le_antisymm (nodup_length_le h1 hsub) (nodup_length_le h2 hsup)

lemma buildSlots_filter_w (uMat : UMat) (slack : V5) (aYW : UMat)
    (hdisj : ∀ w < 5, ∀ c < 3, aYW.get w c = true → uMat.get w c = false)
    (hsl : ∀ w < 5, aYW.cntW w ≤ slack.get w) (w : Nat) (hw : w < 5) :
    ((buildSlots uMat slack).filter fun p => p.1 == w && aYW.get p.1 p.2).length = aYW.cntW w := by
  have hall : ∀ c < 3, aYW.get w c = true → (w, c) ∈ buildSlots uMat slack := by
    intro c hc ha
    have hcnt_pos : aYW.cntW w ≥ 1 := by
      match c, hc with
      | 0, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
      | 1, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
      | 2, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
    exact (mem_buildSlots hw hc).mpr ⟨by have := hsl w hw; omega, hdisj w hw c hc ha⟩
  have hsub : ∀ p ∈ (buildSlots uMat slack).filter (fun p => p.1 == w && aYW.get p.1 p.2),
      p ∈ ([0, 1, 2].filter fun c => aYW.get w c).map (fun c => (w, c)) := by
    intro p hp
    rw [List.mem_filter] at hp
    have hb := buildSlots_bounds uMat slack p hp.1
    rcases p with ⟨pw, pc⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨_, rfl, ha⟩
    exact List.mem_map.mpr ⟨pc, List.mem_filter.mpr ⟨by match pc with | 0 | 1 | 2 => decide, ha⟩, rfl⟩
  have hsup : ∀ p ∈ ([0, 1, 2].filter fun c => aYW.get w c).map (fun c => (w, c)),
      p ∈ (buildSlots uMat slack).filter (fun p => p.1 == w && aYW.get p.1 p.2) := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_filter] at hc
    have hc3 : c < 3 := by simp at hc; omega
    exact List.mem_filter.mpr ⟨hall c hc3 hc.2, by simp [hc.2]⟩
  have hnd1 : ((buildSlots uMat slack).filter fun p => p.1 == w && aYW.get p.1 p.2).Nodup :=
    (buildSlots_nodup uMat slack).filter _
  have hnd2 : (([0, 1, 2].filter fun c => aYW.get w c).map (fun c => (w, c))).Nodup :=
    (List.Nodup.filter _ (by decide)).map (fun _ _ h => (Prod.mk.inj h).2)
  rw [nodup_length_eq hnd1 hnd2 hsub hsup, List.length_map]
  simp only [List.filter_cons, List.filter_nil, UMat.cntW, UMat.get, b2n]
  cases aYW.u0.get w <;> cases aYW.u1.get w <;> cases aYW.u2.get w <;> rfl

lemma buildSlots_filter_c (uMat : UMat) (slack : V5) (aYW : UMat)
    (hdisj : ∀ w < 5, ∀ c < 3, aYW.get w c = true → uMat.get w c = false)
    (hsl : ∀ w < 5, aYW.cntW w ≤ slack.get w) (c : Nat) (hc : c < 3) :
    ((buildSlots uMat slack).filter fun p => p.2 == c && aYW.get p.1 p.2).length =
      (match c with | 0 => aYW.u0.cnt | 1 => aYW.u1.cnt | _ => aYW.u2.cnt) := by
  have hall : ∀ w < 5, aYW.get w c = true → (w, c) ∈ buildSlots uMat slack := by
    intro w hw ha
    have hcnt_pos : aYW.cntW w ≥ 1 := by
      match c, hc with
      | 0, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
      | 1, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
      | 2, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
    exact (mem_buildSlots hw hc).mpr ⟨by have := hsl w hw; omega, hdisj w hw c hc ha⟩
  have hsub : ∀ p ∈ (buildSlots uMat slack).filter (fun p => p.2 == c && aYW.get p.1 p.2),
      p ∈ ([0, 1, 2, 3, 4].filter fun w => aYW.get w c).map (fun w => (w, c)) := by
    intro p hp
    rw [List.mem_filter] at hp
    have hb := buildSlots_bounds uMat slack p hp.1
    rcases p with ⟨pw, pc⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨_, rfl, ha⟩
    exact List.mem_map.mpr ⟨pw, List.mem_filter.mpr ⟨by match pw with | 0 | 1 | 2 | 3 | 4 => decide, ha⟩, rfl⟩
  have hsup : ∀ p ∈ ([0, 1, 2, 3, 4].filter fun w => aYW.get w c).map (fun w => (w, c)),
      p ∈ (buildSlots uMat slack).filter (fun p => p.2 == c && aYW.get p.1 p.2) := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_filter] at hw
    have hw5 : w < 5 := by simp at hw; omega
    exact List.mem_filter.mpr ⟨hall w hw5 hw.2, by simp [hw.2]⟩
  have hnd1 : ((buildSlots uMat slack).filter fun p => p.2 == c && aYW.get p.1 p.2).Nodup :=
    (buildSlots_nodup uMat slack).filter _
  have hnd2 : (([0, 1, 2, 3, 4].filter fun w => aYW.get w c).map (fun w => (w, c))).Nodup :=
    (List.Nodup.filter _ (by decide)).map (fun _ _ h => (Prod.mk.inj h).1)
  rw [nodup_length_eq hnd1 hnd2 hsub hsup, List.length_map]
  match c, hc with
  | 0, _ =>
    simp only [List.filter_cons, List.filter_nil, UMat.get, B5.cnt, B5.get, b2n]
    cases aYW.u0.b0 <;> cases aYW.u0.b1 <;> cases aYW.u0.b2 <;> cases aYW.u0.b3 <;> cases aYW.u0.b4 <;> rfl
  | 1, _ =>
    simp only [List.filter_cons, List.filter_nil, UMat.get, B5.cnt, B5.get, b2n]
    cases aYW.u1.b0 <;> cases aYW.u1.b1 <;> cases aYW.u1.b2 <;> cases aYW.u1.b3 <;> cases aYW.u1.b4 <;> rfl
  | 2, _ =>
    simp only [List.filter_cons, List.filter_nil, UMat.get, B5.cnt, B5.get, b2n]
    cases aYW.u2.b0 <;> cases aYW.u2.b1 <;> cases aYW.u2.b2 <;> cases aYW.u2.b3 <;> cases aYW.u2.b4 <;> rfl

-- Helper: remaining aW degree from a list of edges
def degEdgeList (e : B10) (L : List (Nat × Nat × Nat)) (w : Nat) : Nat :=
  (L.filter fun (idx, i, j) => e.get idx && (i == w || j == w)).length

def hasColInList (e : B10) (L : List (Nat × Nat × Nat)) (w : Nat) : Bool :=
  L.any fun (idx, i, j) => e.get idx && (i == w || j == w)

lemma degEdgeList_pairs5 (e : B10) (w : Nat) (hw : w < 5) :
    degEdgeList e pairs5 w = (degB10 e).get w := by
  match w, hw with
  | 0, _ =>
    simp only [degEdgeList, pairs5, degB10, V5.get, B10.get, b2n, List.filter]
    cases e.e0 <;> cases e.e1 <;> cases e.e2 <;> cases e.e3 <;> simp
  | 1, _ =>
    simp only [degEdgeList, pairs5, degB10, V5.get, B10.get, b2n, List.filter]
    cases e.e0 <;> cases e.e4 <;> cases e.e5 <;> cases e.e6 <;> simp
  | 2, _ =>
    simp only [degEdgeList, pairs5, degB10, V5.get, B10.get, b2n, List.filter]
    cases e.e1 <;> cases e.e4 <;> cases e.e7 <;> cases e.e8 <;> simp
  | 3, _ =>
    simp only [degEdgeList, pairs5, degB10, V5.get, B10.get, b2n, List.filter]
    cases e.e2 <;> cases e.e5 <;> cases e.e7 <;> cases e.e9 <;> simp
  | 4, _ =>
    simp only [degEdgeList, pairs5, degB10, V5.get, B10.get, b2n, List.filter]
    cases e.e3 <;> cases e.e6 <;> cases e.e8 <;> cases e.e9 <;> simp

lemma hasColInList_pairs5 (e : B10) (w : Nat) (hw : w < 5) :
    hasColInList e pairs5 w = aWcAt e w := by
  match w, hw with
  | 0, _ =>
    simp only [hasColInList, pairs5, aWcAt, B10.get, List.any]
    cases e.e0 <;> cases e.e1 <;> cases e.e2 <;> cases e.e3 <;> simp
  | 1, _ =>
    simp only [hasColInList, pairs5, aWcAt, B10.get, List.any]
    cases e.e0 <;> cases e.e4 <;> cases e.e5 <;> cases e.e6 <;> simp
  | 2, _ =>
    simp only [hasColInList, pairs5, aWcAt, B10.get, List.any]
    cases e.e1 <;> cases e.e4 <;> cases e.e7 <;> cases e.e8 <;> simp
  | 3, _ =>
    simp only [hasColInList, pairs5, aWcAt, B10.get, List.any]
    cases e.e2 <;> cases e.e5 <;> cases e.e7 <;> cases e.e9 <;> simp
  | 4, _ =>
    simp only [hasColInList, pairs5, aWcAt, B10.get, List.any]
    cases e.e3 <;> cases e.e6 <;> cases e.e8 <;> cases e.e9 <;> simp

lemma pairs5_mem_props {idx i j : Nat} (hm : (idx, i, j) ∈ pairs5) :
    idx < 10 ∧ i < 5 ∧ j < 5 ∧ i ≠ j := by
  simp only [pairs5, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h <;> cases h <;> decide

lemma pairs5_eq_of_fst {a b : Nat × Nat × Nat} (ha : a ∈ pairs5) (hb : b ∈ pairs5) (h : a.1 = b.1) : a = b := by
  have hall : ∀ x ∈ pairs5, ∀ y ∈ pairs5, x.1 = y.1 → x = y := by decide
  exact hall a ha b hb h

lemma degB10_setT_get (ew : B10) {idx i j w : Nat} (hm : (idx, i, j) ∈ pairs5)
    (hf : ew.get idx = false) (hw : w < 5) :
    (degB10 (ew.setT idx)).get w = (degB10 ew).get w + (if i == w || j == w then 1 else 0) := by
  simp only [pairs5, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h <;> cases h <;>
    (simp only [B10.get] at hf; match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [degB10, B10.setT, V5.get, b2n, hf]; try omega)

lemma sum5_ite_le {p0 p1 p2 p3 p4 : Prop} [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4]
    {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : Nat}
    (h0 : p0 → a0 ≤ b0) (h1 : p1 → a1 ≤ b1) (h2 : p2 → a2 ≤ b2) (h3 : p3 → a3 ≤ b3) (h4 : p4 → a4 ≤ b4) :
    (if p0 then a0 else 0) + (if p1 then a1 else 0) + (if p2 then a2 else 0) + (if p3 then a3 else 0) + (if p4 then a4 else 0) ≤
    (if p0 then b0 else 0) + (if p1 then b1 else 0) + (if p2 then b2 else 0) + (if p3 then b3 else 0) + (if p4 then b4 else 0) := by
  have f {p : Prop} [Decidable p] {a b : Nat} (h : p → a ≤ b) : (if p then a else 0) ≤ (if p then b else 0) := by
    by_cases hp : p <;> simp [hp]; exact h hp
  have := f h0; have := f h1; have := f h2; have := f h3; have := f h4; omega

-- 6. checkAW soundness
lemma checkAW_sound (W : Td1W) (h : W.Valid) {c2Bud hb : Nat} {hasZ : B5} {rdLo rdZ maxAc : V5}
    (hc2 : 3 * W.rVal + 2 * W.P - 33 ≤ c2Bud)
    (hhb : (W.t0Y + W.t1Y + W.t2Y + W.ex0 + W.ex1 + W.ex2) +
           (W.cov.1 + W.cov.2.1 + W.cov.2.2) ≤ hb)
    (hhasZ : ∀ w < 5, hasZ.get w = true → W.pz.get w = 1 ∧ W.rd.get w = 5 ∧ W.ac.get w + W.td.get w = 4)
    (hrdLo : ∀ w < 5, rdLo.get w ≤ W.rd.get w)
    (hrdZ : ∀ w < 5, W.pz.get w ≥ 1 → rdZ.get w = W.rd.get w)
    (hmaxAc : ∀ w < 5, W.ac.get w ≤ maxAc.get w) :
    ∀ (awEdges : List (Nat × Nat × Nat)) (degAW : V5) (uMat : UMat),
      awEdges.Nodup →
      (∀ t ∈ awEdges, t ∈ pairs5) →
      (∀ w < 5, degAW.get w + degEdgeList W.aW awEdges w = (degB10 W.aW).get w) →
      (∀ w < 5, ∀ c < 3, uMat.get w c = true → W.uUx.get w c = true) →
      (∀ w < 5, ∀ c < 3, W.aYW.get w c = true → uMat.get w c = false) →
      (W.ctx.exactU = true → ∀ w < 5, ∀ c < 3,
        uMat.get w c = (W.ctx.baseU.get w c ||
          (match c with
           | 0 => aWcAt W.aWc0 w && !hasColInList W.aWc0 awEdges w
           | 1 => aWcAt W.aWc1 w && !hasColInList W.aWc1 awEdges w
           | _ => aWcAt W.aWc2 w && !hasColInList W.aWc2 awEdges w))) →
      checkAW W.ctx c2Bud hb W.ew hasZ W.pz (degB10 W.ew) rdLo rdZ maxAc awEdges degAW uMat = true := by
  intro awEdges
  induction awEdges with
  | nil =>
    intro degAW uMat _ _ hdeg huLe huDisj huEx
    have hdegEq : degAW = degB10 W.aW := v5_ext fun w hw => by
      have := hdeg w hw; simp [degEdgeList] at this; exact this
    subst hdegEq
    unfold checkAW
    dsimp only
    set slack : V5 := ⟨maxAc.x0 - ((if 0 == W.ctx.a1 || 0 == W.ctx.a2 then 1 else 0) + W.pz.x0 + (degB10 W.aW).x0),
      maxAc.x1 - ((if 1 == W.ctx.a1 || 1 == W.ctx.a2 then 1 else 0) + W.pz.x1 + (degB10 W.aW).x1),
      maxAc.x2 - ((if 2 == W.ctx.a1 || 2 == W.ctx.a2 then 1 else 0) + W.pz.x2 + (degB10 W.aW).x2),
      maxAc.x3 - ((if 3 == W.ctx.a1 || 3 == W.ctx.a2 then 1 else 0) + W.pz.x3 + (degB10 W.aW).x3),
      maxAc.x4 - ((if 4 == W.ctx.a1 || 4 == W.ctx.a2 then 1 else 0) + W.pz.x4 + (degB10 W.aW).x4)⟩
    have hsl : ∀ w < 5, W.aYW.cntW w ≤ slack.get w := by
      intro w hw
      have hvw := (h.2.2.2.2.2.2.2.2.2.1 w hw).2.2.2.2.2.2.1
      have hma := hmaxAc w hw
      match w with | 0 | 1 | 2 | 3 | 4 => simp only [slack, V5.get] at hvw hma ⊢; omega
    have huEx0 : W.ctx.exactU = true → ∀ w < 5, ∀ c < 3,
        uMat.get w c = (W.ctx.baseU.get w c ||
          (match c with | 0 => aWcAt W.aWc0 w | 1 => aWcAt W.aWc1 w | _ => aWcAt W.aWc2 w)) := by
      intro hex w hw c hc
      have := huEx hex w hw c hc
      match c with | 0 | 1 | 2 => simpa [hasColInList] using this
    apply checkAYW_sound W h hc2 hhb hhasZ hrdLo hrdZ hsl
      (buildSlots uMat slack) V5.zero 0 0 0 uMat
      (buildSlots_nodup uMat slack) (buildSlots_bounds uMat slack)
    · intro w hw c hc ha hnot
      have hcnt : W.aYW.cntW w ≥ 1 := by
        match c, hc with
        | 0, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
        | 1, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
        | 2, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
      have hsl_ne : slack.get w ≠ 0 := by have := hsl w hw; omega
      exact absurd ((mem_buildSlots hw hc).mpr ⟨hsl_ne, huDisj w hw c hc ha⟩) hnot
    · intro w hw c hc hm; exact ((mem_buildSlots hw hc).mp hm).2
    · exact huLe
    · intro hex w hw c hc hnot
      have h1 := huEx0 hex w hw c hc
      have h2 := (h.2.2.2.2.2.2.2.2.2.2.1 w hw c hc).2.2.2.2 hex
      cases ha : W.aYW.get w c
      · rw [h2, ha, Bool.or_false]; exact h1
      · have hcnt : W.aYW.cntW w ≥ 1 := by
          match c, hc with
          | 0, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
          | 1, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
          | 2, _ => simp only [UMat.get] at ha; simp [UMat.cntW, ha, b2n]; try omega
        exact absurd ((mem_buildSlots hw hc).mpr ⟨by have := hsl w hw; omega, huDisj w hw c hc ha⟩) hnot
    · intro hex w hw c hc hm
      have hf : uMat.get w c = false := ((mem_buildSlots hw hc).mp hm).2
      rw [huEx0 hex w hw c hc] at hf
      simpa [Bool.or_eq_false_iff] using hf
    · intro w hw
      have h0 : V5.zero.get w = 0 := by match w with | 0 | 1 | 2 | 3 | 4 => rfl
      rw [h0, Nat.zero_add]
      exact buildSlots_filter_w uMat slack W.aYW huDisj hsl w hw
    · rw [Nat.zero_add]; exact buildSlots_filter_c uMat slack W.aYW huDisj hsl 0 (by omega)
    · rw [Nat.zero_add]; exact buildSlots_filter_c uMat slack W.aYW huDisj hsl 1 (by omega)
    · rw [Nat.zero_add]; exact buildSlots_filter_c uMat slack W.aYW huDisj hsl 2 (by omega)
  | cons t rest ih =>
    rcases t with ⟨idx, i, j⟩
    intro degAW uMat hnd hsub hdeg huLe huDisj huEx
    have hm_t : (idx, i, j) ∈ pairs5 := hsub _ (by simp)
    obtain ⟨hidx10, hi5, hj5, hij⟩ := pairs5_mem_props hm_t
    have hnd' := (List.nodup_cons.mp hnd).2
    have hsub' : ∀ q ∈ rest, q ∈ pairs5 := fun q hq => hsub q (List.mem_cons_of_mem _ hq)
    have hnot_rest : (idx, i, j) ∉ rest := (List.nodup_cons.mp hnd).1
    unfold checkAW
    by_cases ha : W.aW.get idx = false
    · -- Branch 0: edge not in W.aW
      have h0 : checkAW W.ctx c2Bud hb W.ew hasZ W.pz (degB10 W.ew) rdLo rdZ maxAc rest degAW uMat = true := by
        apply ih degAW uMat hnd' hsub'
        · intro w hw; have := hdeg w hw; simp [degEdgeList, ha] at this ⊢; exact this
        · exact huLe
        · exact huDisj
        · intro hex w hw c hc
          have hd := h.2.2.2.2.2.2.2.2.1 idx hidx10
          have hc0 : W.aWc0.get idx = false := by cases hq : W.aWc0.get idx; rfl; rw [hd.1 hq] at ha; exact absurd ha (by decide)
          have hc1 : W.aWc1.get idx = false := by cases hq : W.aWc1.get idx; rfl; rw [hd.2.1 hq] at ha; exact absurd ha (by decide)
          have hc2 : W.aWc2.get idx = false := by cases hq : W.aWc2.get idx; rfl; rw [hd.2.2.1 hq] at ha; exact absurd ha (by decide)
          have := huEx hex w hw c hc
          match c with
          | 0 => simpa [hasColInList, hc0] using this
          | 1 => simpa [hasColInList, hc1] using this
          | 2 => simpa [hasColInList, hc2] using this
      simp [h0]
    · -- Branch 1: edge in W.aW
      have haT : W.aW.get idx = true := Bool.eq_true_of_not_eq_false ha
      have hfit_i : (if i == W.ctx.a1 || i == W.ctx.a2 then 1 else 0) + W.pz.get i + degAW.get i + 1 ≤ maxAc.get i := by
        have h1 := hdeg i hi5
        simp only [degEdgeList, List.filter_cons, haT, beq_self_eq_true, Bool.true_or, Bool.and_self, ite_true, List.length_cons] at h1
        have h2 := (h.2.2.2.2.2.2.2.2.2.1 i hi5).2.2.2.2.2.2.1
        have h3 := hmaxAc i hi5
        omega
      have hfit_j : (if j == W.ctx.a1 || j == W.ctx.a2 then 1 else 0) + W.pz.get j + degAW.get j + 1 ≤ maxAc.get j := by
        have h1 := hdeg j hj5
        simp only [degEdgeList, List.filter_cons, haT, beq_self_eq_true, Bool.or_true, Bool.and_self, ite_true, List.length_cons] at h1
        have h2 := (h.2.2.2.2.2.2.2.2.2.1 j hj5).2.2.2.2.2.2.1
        have h3 := hmaxAc j hj5
        omega
      have hdeg2 : ∀ w < 5, ((degAW.inc i).inc j).get w + degEdgeList W.aW rest w = (degB10 W.aW).get w := by
        intro w hw
        have h1 := hdeg w hw
        by_cases hwi : w = i
        · subst hwi
          rw [v5_get_inc_ne _ hj5 hw hij.symm, v5_get_inc_eq _ hw]
          simp only [degEdgeList, List.filter_cons, haT, beq_self_eq_true, Bool.true_or, Bool.and_self, Bool.true_and, ite_true, List.length_cons] at h1 ⊢
          omega
        · by_cases hwj : w = j
          · subst hwj
            rw [v5_get_inc_eq _ hw, v5_get_inc_ne _ hi5 hw hij]
            simp only [degEdgeList, List.filter_cons, haT, beq_self_eq_true, Bool.or_true, Bool.and_self, Bool.true_and, ite_true, List.length_cons] at h1 ⊢
            omega
          · rw [v5_get_inc_ne _ hj5 hw (Ne.symm hwj), v5_get_inc_ne _ hi5 hw (Ne.symm hwi)]
            have hf : (i == w || j == w) = false := by simp [Ne.symm hwi, Ne.symm hwj]
            simp only [degEdgeList, List.filter_cons, hf, Bool.and_false, Bool.false_eq_true, ite_false] at h1 ⊢
            exact h1
      have hfitb : (decide ((if i == W.ctx.a1 || i == W.ctx.a2 then 1 else 0) + W.pz.get i + degAW.get i + 1 ≤ maxAc.get i) &&
          decide ((if j == W.ctx.a1 || j == W.ctx.a2 then 1 else 0) + W.pz.get j + degAW.get j + 1 ≤ maxAc.get j)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hfit_i, hfit_j⟩
      by_cases hb0 : checkAW W.ctx c2Bud hb W.ew hasZ W.pz (degB10 W.ew) rdLo rdZ maxAc rest degAW uMat = true
      · simp only [hb0, ite_true]
      · rw [if_neg hb0]
        dsimp only
        rw [if_pos hfitb]
        have hprop := h.2.2.2.2.2.2.2.2.2.2.2.1
        have hdisj_c := h.2.2.2.2.2.2.2.2.1 idx hidx10
        by_cases hcolF : W.ctx.exactU = false ∨ (W.aWc0.get idx = false ∧ W.aWc1.get idx = false ∧ W.aWc2.get idx = false)
        · have hrec : checkAW W.ctx c2Bud hb W.ew hasZ W.pz (degB10 W.ew) rdLo rdZ maxAc rest ((degAW.inc i).inc j) uMat = true := by
            apply ih ((degAW.inc i).inc j) uMat hnd' hsub' hdeg2 huLe huDisj
            intro hex w hw c hc
            rcases hcolF with hxf | ⟨hc0, hc1, hc2⟩
            · rw [hex] at hxf; exact absurd hxf (by decide)
            · have := huEx hex w hw c hc
              match c with
              | 0 => simpa [hasColInList, hc0] using this
              | 1 => simpa [hasColInList, hc1] using this
              | 2 => simpa [hasColInList, hc2] using this
          simp only [hrec, ite_true]
        · push_neg at hcolF
          have hex : W.ctx.exactU = true := Bool.eq_true_of_not_eq_false hcolF.1
          have hbranch (c : Nat) (hc3 : c < 3) (e : B10)
              (hct : e.get idx = true)
              (hcol_a : ∀ w < 5, W.ctx.baseU.get w c = true → aWcAt e w = false)
              (hcol_y : ∀ w < 5, W.aYW.get w c = true → aWcAt e w = false)
              (hcol_ex : ∀ w < 5, W.uUx.get w c = (W.ctx.baseU.get w c || W.aYW.get w c || aWcAt e w))
              (hcol_u : ∀ w < 5, uMat.get w c = (W.ctx.baseU.get w c || (aWcAt e w && !hasColInList e ((idx, i, j) :: rest) w)))
              (hcol_prop : ∀ idx2 i2 j2, (idx2, i2, j2) ∈ pairs5 → idx ≠ idx2 →
                (i = i2 ∨ i = j2 ∨ j = i2 ∨ j = j2) → (!(e.get idx && e.get idx2)) = true)
              (hoth : ∀ c' < 3, c' ≠ c →
                (match c' with | 0 => W.aWc0.get idx | 1 => W.aWc1.get idx | _ => W.aWc2.get idx) = false)
              (hcol_eq : ∀ w, (match c with
                | 0 => aWcAt W.aWc0 w && !hasColInList W.aWc0 rest w
                | 1 => aWcAt W.aWc1 w && !hasColInList W.aWc1 rest w
                | _ => aWcAt W.aWc2 w && !hasColInList W.aWc2 rest w) = (aWcAt e w && !hasColInList e rest w)) :
              (!uMat.get i c && !uMat.get j c) = true ∧
              checkAW W.ctx c2Bud hb W.ew hasZ W.pz (degB10 W.ew) rdLo rdZ maxAc rest
                ((degAW.inc i).inc j) ((uMat.setT i c).setT j c) = true := by
            have hat (w : Nat) (hw : w < 5) (hwi : w = i ∨ w = j) : aWcAt e w = true := by
              rw [← hasColInList_pairs5 e w hw]; unfold hasColInList; rw [List.any_eq_true]
              exact ⟨(idx, i, j), hm_t, by rcases hwi with rfl | rfl <;> simp [hct]⟩
            have hbase_f (w : Nat) (hw : w < 5) (hwi : w = i ∨ w = j) : W.ctx.baseU.get w c = false := by
              cases hb' : W.ctx.baseU.get w c; rfl
              have h1 := hcol_a w hw hb'
              rw [hat w hw hwi] at h1; exact absurd h1 (by decide)
            have haYW_f (w : Nat) (hw : w < 5) (hwi : w = i ∨ w = j) : W.aYW.get w c = false := by
              cases hb' : W.aYW.get w c; rfl
              have h1 := hcol_y w hw hb'
              rw [hat w hw hwi] at h1; exact absurd h1 (by decide)
            have hrest_f (w : Nat) (hwi : w = i ∨ w = j) : hasColInList e rest w = false := by
              cases hq : hasColInList e rest w; rfl
              unfold hasColInList at hq; rw [List.any_eq_true] at hq
              obtain ⟨⟨idx2, i2, j2⟩, hm2, hcond⟩ := hq
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
              have hne : idx ≠ idx2 := by
                intro he
                have heq : (idx, i, j) = (idx2, i2, j2) := pairs5_eq_of_fst hm_t (hsub' _ hm2) he
                exact hnot_rest (heq ▸ hm2)
              have hmeet : i = i2 ∨ i = j2 ∨ j = i2 ∨ j = j2 := by
                rcases hwi with rfl | rfl <;> rcases hcond.2 with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              have hp := hcol_prop idx2 i2 j2 (hsub' _ hm2) hne hmeet
              rw [hct, hcond.1] at hp; exact absurd hp (by decide)
            have hu_f (w : Nat) (hw : w < 5) (hwi : w = i ∨ w = j) : uMat.get w c = false := by
              rw [hcol_u w hw, hbase_f w hw hwi]
              have hcur : hasColInList e ((idx, i, j) :: rest) w = true := by
                rcases hwi with rfl | rfl <;> simp [hasColInList, hct]
              simp [hcur]
            refine ⟨by simp [hu_f i hi5 (Or.inl rfl), hu_f j hj5 (Or.inr rfl)], ?_⟩
            apply ih ((degAW.inc i).inc j) ((uMat.setT i c).setT j c) hnd' hsub' hdeg2
            · intro w hw c' hc' hu'
              by_cases hwc : (w = i ∨ w = j) ∧ c' = c
              · rw [hwc.2, hcol_ex w hw, hat w hw hwc.1]; simp
              · have hne_j : j ≠ w ∨ c ≠ c' := by
                  rcases not_and_or.mp hwc with h1 | h2
                  · exact Or.inl fun he => h1 (Or.inr he.symm)
                  · exact Or.inr (Ne.symm h2)
                have hne_i : i ≠ w ∨ c ≠ c' := by
                  rcases not_and_or.mp hwc with h1 | h2
                  · exact Or.inl fun he => h1 (Or.inl he.symm)
                  · exact Or.inr (Ne.symm h2)
                rw [umat_get_setT_ne _ hj5 hc3 hw hc' hne_j, umat_get_setT_ne _ hi5 hc3 hw hc' hne_i] at hu'
                exact huLe w hw c' hc' hu'
            · intro w hw c' hc' ha'
              by_cases hwc : (w = i ∨ w = j) ∧ c' = c
              · rw [hwc.2] at ha'; rw [haYW_f w hw hwc.1] at ha'; exact absurd ha' (by decide)
              · have hne_j : j ≠ w ∨ c ≠ c' := by
                  rcases not_and_or.mp hwc with h1 | h2
                  · exact Or.inl fun he => h1 (Or.inr he.symm)
                  · exact Or.inr (Ne.symm h2)
                have hne_i : i ≠ w ∨ c ≠ c' := by
                  rcases not_and_or.mp hwc with h1 | h2
                  · exact Or.inl fun he => h1 (Or.inl he.symm)
                  · exact Or.inr (Ne.symm h2)
                rw [umat_get_setT_ne _ hj5 hc3 hw hc' hne_j, umat_get_setT_ne _ hi5 hc3 hw hc' hne_i]
                exact huDisj w hw c' hc' ha'
            · intro hex' w hw c' hc'
              by_cases hwc : (w = i ∨ w = j) ∧ c' = c
              · rcases hwc with ⟨hwi, hcc⟩
                subst hcc
                have hlhs : ((uMat.setT i c').setT j c').get w c' = true := by
                  rcases hwi with rfl | rfl
                  · rw [umat_get_setT_ne _ hj5 hc3 hi5 hc3 (Or.inl hij.symm), umat_get_setT_eq _ hi5 hc3]
                  · exact umat_get_setT_eq _ hj5 hc3
                rw [hlhs, hcol_eq w, hrest_f w hwi, hat w hw hwi]; simp
              · have hne_j : j ≠ w ∨ c ≠ c' := by
                  rcases not_and_or.mp hwc with h1 | h2
                  · exact Or.inl fun he => h1 (Or.inr he.symm)
                  · exact Or.inr (Ne.symm h2)
                have hne_i : i ≠ w ∨ c ≠ c' := by
                  rcases not_and_or.mp hwc with h1 | h2
                  · exact Or.inl fun he => h1 (Or.inl he.symm)
                  · exact Or.inr (Ne.symm h2)
                rw [umat_get_setT_ne _ hj5 hc3 hw hc' hne_j, umat_get_setT_ne _ hi5 hc3 hw hc' hne_i]
                have hprev := huEx hex' w hw c' hc'
                by_cases hcc : c' = c
                · subst hcc
                  have hwi : w ≠ i ∧ w ≠ j := ⟨fun he => hwc ⟨Or.inl he, rfl⟩, fun he => hwc ⟨Or.inr he, rfl⟩⟩
                  have hf : (i == w || j == w) = false := by simp [hwi.1.symm, hwi.2.symm]
                  match c', hc' with | 0, _ | 1, _ | 2, _ => simpa [hasColInList, hf] using hprev
                · match c', hc' with
                  | 0, _ =>
                    have hof : W.aWc0.get idx = false := hoth 0 (by omega) hcc
                    simpa [hasColInList, hof] using hprev
                  | 1, _ =>
                    have hof : W.aWc1.get idx = false := hoth 1 (by omega) hcc
                    simpa [hasColInList, hof] using hprev
                  | 2, _ =>
                    have hof : W.aWc2.get idx = false := hoth 2 (by omega) hcc
                    simpa [hasColInList, hof] using hprev
          by_cases hskip : checkAW W.ctx c2Bud hb W.ew hasZ W.pz (degB10 W.ew) rdLo rdZ maxAc rest ((degAW.inc i).inc j) uMat = true
          · simp only [hskip, ite_true]
          · simp only [hskip, ite_false, hex, Bool.not_true, Bool.false_eq_true, ite_false]
            by_cases hc0 : W.aWc0.get idx = true
            · obtain ⟨h1, h2⟩ := hbranch 0 (by omega) W.aWc0 hc0
                (fun w hw hb => (h.2.2.2.2.2.2.2.2.2.2.1 w hw 0 (by omega)).2.2.1 hb)
                (fun w hw ha => (h.2.2.2.2.2.2.2.2.2.2.1 w hw 0 (by omega)).2.2.2.1 ha)
                (fun w hw => (h.2.2.2.2.2.2.2.2.2.2.1 w hw 0 (by omega)).2.2.2.2 hex)
                (fun w hw => huEx hex w hw 0 (by omega))
                (fun idx2 i2 j2 hm2 hne hmeet => (hprop idx i j idx2 i2 j2 hm_t hm2 hne hmeet).1)
                (fun c' hc' hne => by
                  match c', hc' with
                  | 0, _ => exact absurd rfl hne
                  | 1, _ => have := hdisj_c.2.2.2.1; cases hq : W.aWc1.get idx; rfl; rw [hc0, hq] at this; exact absurd this (by decide)
                  | 2, _ => have := hdisj_c.2.2.2.2.1; cases hq : W.aWc2.get idx; rfl; rw [hc0, hq] at this; exact absurd this (by decide))
                (fun _ => rfl)
              simp only [UMat.get] at h1
              simp only [h1, h2, Bool.and_self, Bool.true_or]
            · by_cases hc1 : W.aWc1.get idx = true
              · obtain ⟨h1, h2⟩ := hbranch 1 (by omega) W.aWc1 hc1
                  (fun w hw hb => (h.2.2.2.2.2.2.2.2.2.2.1 w hw 1 (by omega)).2.2.1 hb)
                  (fun w hw ha => (h.2.2.2.2.2.2.2.2.2.2.1 w hw 1 (by omega)).2.2.2.1 ha)
                  (fun w hw => (h.2.2.2.2.2.2.2.2.2.2.1 w hw 1 (by omega)).2.2.2.2 hex)
                  (fun w hw => huEx hex w hw 1 (by omega))
                  (fun idx2 i2 j2 hm2 hne hmeet => (hprop idx i j idx2 i2 j2 hm_t hm2 hne hmeet).2.1)
                  (fun c' hc' hne => by
                    match c', hc' with
                    | 0, _ => have := hdisj_c.2.2.2.1; cases hq : W.aWc0.get idx; rfl; rw [hc1, hq] at this; exact absurd this (by decide)
                    | 1, _ => exact absurd rfl hne
                    | 2, _ => have := hdisj_c.2.2.2.2.2; cases hq : W.aWc2.get idx; rfl; rw [hc1, hq] at this; exact absurd this (by decide))
                  (fun _ => rfl)
                simp only [UMat.get] at h1
                simp only [h1, h2, Bool.and_self, Bool.or_true, Bool.true_or]
              · have hc2 : W.aWc2.get idx = true := by
                  cases hq : W.aWc2.get idx
                  · exact absurd hq (hcolF.2 (Bool.eq_false_iff.mpr hc0) (Bool.eq_false_iff.mpr hc1))
                  · rfl
                obtain ⟨h1, h2⟩ := hbranch 2 (by omega) W.aWc2 hc2
                  (fun w hw hb => (h.2.2.2.2.2.2.2.2.2.2.1 w hw 2 (by omega)).2.2.1 hb)
                  (fun w hw ha => (h.2.2.2.2.2.2.2.2.2.2.1 w hw 2 (by omega)).2.2.2.1 ha)
                  (fun w hw => (h.2.2.2.2.2.2.2.2.2.2.1 w hw 2 (by omega)).2.2.2.2 hex)
                  (fun w hw => huEx hex w hw 2 (by omega))
                  (fun idx2 i2 j2 hm2 hne hmeet => (hprop idx i j idx2 i2 j2 hm_t hm2 hne hmeet).2.2)
                  (fun c' hc' hne => by
                    match c', hc' with
                    | 0, _ => have := hdisj_c.2.2.2.2.1; cases hq : W.aWc0.get idx; rfl; rw [hc2, hq] at this; exact absurd this (by decide)
                    | 1, _ => have := hdisj_c.2.2.2.2.2; cases hq : W.aWc1.get idx; rfl; rw [hc2, hq] at this; exact absurd this (by decide)
                    | 2, _ => exact absurd rfl hne)
                  (fun _ => rfl)
                simp only [UMat.get] at h1
                simp only [h1, h2, Bool.and_self, Bool.or_true]

-- 7. checkRd soundness
lemma checkRd_sound (W : Td1W) (h : W.Valid) {c2Bud : Nat} {hasZ : B5} {rdLo rdHi : V5}
    (hc2 : 3 * W.rVal + 2 * W.P - 33 ≤ c2Bud)
    (hhasZ : ∀ w < 5, hasZ.get w = true → W.pz.get w = 1 ∧ W.rd.get w = 5 ∧ W.ac.get w + W.td.get w = 4)
    (hrdLo : ∀ w < 5, rdLo.get w ≤ W.rd.get w)
    (hrdHi : ∀ w < 5, W.rd.get w ≤ rdHi.get w) :
    ∀ k ≤ 5, ∀ rdZ : V5,
      (∀ w < 5 - k, W.pz.get w ≥ 1 → rdZ.get w = W.rd.get w) →
      checkRd W.ctx c2Bud W.P W.ew hasZ W.pz (degB10 W.ew) rdLo rdHi k rdZ = true := by
  intro k hk
  induction k with
  | zero =>
    intro rdZ hrdZ
    have hrdZ' : ∀ w < 5, W.pz.get w ≥ 1 → rdZ.get w = W.rd.get w := fun w hw => hrdZ w (by omega)
    unfold checkRd
    dsimp only
    have hsumEY : ((if W.pz.x0 ≥ 1 then rdZ.x0 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then rdZ.x1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then rdZ.x2 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then rdZ.x3 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then rdZ.x4 - (degB10 W.ew).x4 else 0)) =
        ((if W.pz.x0 ≥ 1 then W.rd.x0 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then W.rd.x1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then W.rd.x2 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then W.rd.x3 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then W.rd.x4 - (degB10 W.ew).x4 else 0)) := by
      have h0 := hrdZ' 0 (by omega); have h1 := hrdZ' 1 (by omega); have h2 := hrdZ' 2 (by omega)
      have h3 := hrdZ' 3 (by omega); have h4 := hrdZ' 4 (by omega)
      simp only [V5.get] at h0 h1 h2 h3 h4
      split_ifs <;> simp_all
    have hhcross := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht0lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht1lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht2lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [Td1W.cov] at hhcross
    rw [hsumEY]
    have hnot_s : ¬(((if W.pz.x0 ≥ 1 then W.rd.x0 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then W.rd.x1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then W.rd.x2 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then W.rd.x3 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then W.rd.x4 - (degB10 W.ew).x4 else 0)) +
        2 * (W.ctx.t0Min + W.ctx.t1Min + W.ctx.t2Min) > 12 + W.P) := by omega
    simp only [hnot_s, ite_false]
    set hb := 12 + W.P - ((if W.pz.x0 ≥ 1 then W.rd.x0 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then W.rd.x1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then W.rd.x2 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then W.rd.x3 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then W.rd.x4 - (degB10 W.ew).x4 else 0))
    have hhb : (W.t0Y + W.t1Y + W.t2Y + W.ex0 + W.ex1 + W.ex2) +
        (W.cov.1 + W.cov.2.1 + W.cov.2.2) ≤ hb := by dsimp only [Td1W.cov]; omega
    have hmac_one (v : Nat) (hv : v < 5) :
        W.ac.get v ≤ (let r := if W.pz.get v ≥ 1 then rdZ.get v else rdLo.get v
          min (8 - r) (11 - r - 2 * W.ctx.tdMin.get v - W.ctx.qd.get v)) := by
      have hvw := h.2.2.2.2.2.2.2.2.2.1 v hv
      have hr : (if W.pz.get v ≥ 1 then rdZ.get v else rdLo.get v) ≤ W.rd.get v := by
        by_cases hp : W.pz.get v ≥ 1
        · simp only [hp, ite_true, hrdZ' v hv hp, le_refl]
        · simp only [hp, ite_false]; exact hrdLo v hv
      dsimp only; omega
    have hu0_one (v : Nat) (hv : v < 5) :
        W.ac.get v + W.td.get v ≤ (if W.pz.get v ≥ 1 then
          if hasZ.get v then 4 else min 4 (11 - rdZ.get v - W.ctx.qd.get v - W.ctx.tdMin.get v)
        else min 7 (11 - rdLo.get v - W.ctx.qd.get v - W.ctx.tdMin.get v)) := by
      have hvw := h.2.2.2.2.2.2.2.2.2.1 v hv
      split_ifs with hp hhz
      · exact (hhasZ v hv hhz).2.2.le
      · rw [hrdZ' v hv hp]; have := (hvw.2.2.2.2.2.2.2 hp).2.1; omega
      · have := hrdLo v hv; omega
    let mkMac (v : Nat) : Nat :=
      let r := if W.pz.get v ≥ 1 then rdZ.get v else rdLo.get v
      min (8 - r) (11 - r - 2 * W.ctx.tdMin.get v - W.ctx.qd.get v)
    let mkU (v : Nat) : Nat :=
      if W.pz.get v ≥ 1 then
        if hasZ.get v then 4 else min 4 (11 - rdZ.get v - W.ctx.qd.get v - W.ctx.tdMin.get v)
      else min 7 (11 - rdLo.get v - W.ctx.qd.get v - W.ctx.tdMin.get v)
    set uHi0 : V5 := ⟨mkU 0, mkU 1, mkU 2, mkU 3, mkU 4⟩
    have hedg : checkEdgesU W.ew W.pz rdZ uHi0 W.ctx.baseU = true := by
      apply checkEdgesU_sound W h (fun w hw hp => by rw [hrdZ' w hw hp])
      · intro w hw; match w, hw with
        | 0, _ => exact hu0_one 0 (by omega) | 1, _ => exact hu0_one 1 (by omega)
        | 2, _ => exact hu0_one 2 (by omega) | 3, _ => exact hu0_one 3 (by omega)
        | 4, _ => exact hu0_one 4 (by omega)
      · intro w hw c hc; exact (h.2.2.2.2.2.2.2.2.2.2.1 w hw c hc).1
    simp only [hedg, Bool.not_true, Bool.false_eq_true, ite_false]
    set maxAc : V5 := ⟨mkMac 0, mkMac 1, mkMac 2, mkMac 3, mkMac 4⟩
    have hmaxAc : ∀ w < 5, W.ac.get w ≤ maxAc.get w := fun w hw => by
      match w, hw with
      | 0, _ => exact hmac_one 0 (by omega) | 1, _ => exact hmac_one 1 (by omega)
      | 2, _ => exact hmac_one 2 (by omega) | 3, _ => exact hmac_one 3 (by omega)
      | 4, _ => exact hmac_one 4 (by omega)
    set awEdges := pairs5.filter fun (idx, i, j) =>
      !W.ctx.forbE.get idx && !W.ew.get idx &&
      ((if i == W.ctx.a1 || i == W.ctx.a2 then 1 else 0) + W.pz.get i < maxAc.get i) &&
      ((if j == W.ctx.a1 || j == W.ctx.a2 then 1 else 0) + W.pz.get j < maxAc.get j)
    -- Every edge of W.aW is in awEdges!
    have haW_in : ∀ t ∈ pairs5, W.aW.get t.1 = true → t ∈ awEdges := by
      rintro ⟨idx, i, j⟩ hm ha
      have hdis := h.2.2.2.2.2.2.2.1 idx i j hm ha
      obtain ⟨_, hi5, hj5, _⟩ := pairs5_mem_props hm
      have hdi : (degB10 W.aW).get i ≥ 1 := by
        rw [← degEdgeList_pairs5 W.aW i hi5]
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp [ha]⟩)
      have hdj : (degB10 W.aW).get j ≥ 1 := by
        rw [← degEdgeList_pairs5 W.aW j hj5]
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp [ha]⟩)
      have hvi := (h.2.2.2.2.2.2.2.2.2.1 i hi5).2.2.2.2.2.2.1
      have hvj := (h.2.2.2.2.2.2.2.2.2.1 j hj5).2.2.2.2.2.2.1
      have hmi := hmaxAc i hi5; have hmj := hmaxAc j hj5
      exact List.mem_filter.mpr ⟨hm, by
        simp only [hdis.1, hdis.2, Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, by omega⟩⟩
    have hfilter_eq (e : B10) (he : ∀ idx < 10, e.get idx = true → W.aW.get idx = true) (w : Nat) (hw : w < 5) :
        (awEdges.filter fun (idx, i, j) => e.get idx && (i == w || j == w)).length =
        (pairs5.filter fun (idx, i, j) => e.get idx && (i == w || j == w)).length := by
      refine nodup_length_eq ((List.Nodup.filter _ (by decide)).filter _) ((by decide : pairs5.Nodup).filter _) ?_ ?_
      · intro t ht; rw [List.mem_filter] at ht ⊢; exact ⟨(List.mem_filter.mp ht.1).1, ht.2⟩
      · intro t ht; rw [List.mem_filter] at ht ⊢
        have hidx := (pairs5_mem_props ht.1).1
        have het : e.get t.1 = true := (Bool.and_eq_true _ _ |>.mp ht.2).1
        exact ⟨haW_in t ht.1 (he t.1 hidx het), ht.2⟩
    have hhasCol_eq (e : B10) (he : ∀ idx < 10, e.get idx = true → W.aW.get idx = true) (w : Nat) (hw : w < 5) :
        hasColInList e awEdges w = aWcAt e w := by
      rw [← hasColInList_pairs5 e w hw]
      unfold hasColInList
      cases hq : pairs5.any fun (idx, i, j) => e.get idx && (i == w || j == w)
      · rw [Bool.eq_false_iff]; intro ht; rw [List.any_eq_true] at ht
        obtain ⟨t, hm, hc⟩ := ht
        have htrue : (pairs5.any fun (idx, i, j) => e.get idx && (i == w || j == w)) = true :=
          List.any_eq_true.mpr ⟨t, (List.mem_filter.mp hm).1, hc⟩
        rw [hq] at htrue; exact absurd htrue (by decide)
      · rw [List.any_eq_true] at hq ⊢
        obtain ⟨t, hm, hc⟩ := hq
        have het : e.get t.1 = true := (Bool.and_eq_true _ _ |>.mp hc).1
        exact ⟨t, haW_in t hm (he t.1 (pairs5_mem_props hm).1 het), hc⟩
    apply checkAW_sound W h hc2 hhb hhasZ hrdLo hrdZ' hmaxAc awEdges V5.zero W.ctx.baseU
      ((by decide : pairs5.Nodup).filter _) (fun _ hm => (List.mem_filter.mp hm).1)
    · intro w hw
      have h0 : V5.zero.get w = 0 := by match w with | 0 | 1 | 2 | 3 | 4 => rfl
      rw [h0, Nat.zero_add, ← degEdgeList_pairs5 W.aW w hw]
      exact hfilter_eq W.aW (fun _ _ h => h) w hw
    · intro w hw c hc; exact (h.2.2.2.2.2.2.2.2.2.2.1 w hw c hc).1
    · intro w hw c hc ha; exact ((h.2.2.2.2.2.2.2.2.2.2.1 w hw c hc).2.1 ha).2
    · intro hex w hw c hc
      have h0 := hhasCol_eq W.aWc0 (fun i hi => (h.2.2.2.2.2.2.2.2.1 i hi).1) w hw
      have h1 := hhasCol_eq W.aWc1 (fun i hi => (h.2.2.2.2.2.2.2.2.1 i hi).2.1) w hw
      have h2 := hhasCol_eq W.aWc2 (fun i hi => (h.2.2.2.2.2.2.2.2.1 i hi).2.2.1) w hw
      match c with
      | 0 => simp [h0]
      | 1 => simp [h1]
      | 2 => simp [h2]
  | succ k ih =>
    intro rdZ hrdZ
    unfold checkRd
    set w := 4 - k
    have hw : w < 5 := by omega
    by_cases hpz0 : W.pz.get w = 0
    · simp only [hpz0, beq_self_eq_true, ite_true]
      refine ih (by omega) rdZ fun w' hw' hp' => ?_
      by_cases heq : w' = w
      · subst heq; omega
      · exact hrdZ w' (by omega) hp'
    · have hpz1 : W.pz.get w ≥ 1 := by omega
      simp only [show (W.pz.get w == 0) = false by simp [hpz0], Bool.false_eq_true, ite_false]
      refine anyRange_true (hrdLo w hw) (hrdHi w hw) ?_
      refine ih (by omega) (rdZ.set w (W.rd.get w)) fun w' hw' hp' => ?_
      by_cases heq : w' = w
      · subst heq; exact v5_get_set_eq rdZ hw _
      · rw [v5_get_set_ne rdZ hw (by omega) (Ne.symm heq)]; exact hrdZ w' (by omega) hp'

-- 8. checkEwLeaf soundness
lemma checkEwLeaf_sound (W : Td1W) (h : W.Valid) {c2Bud : Nat} {hasZ : B5}
    (hc2 : 3 * W.rVal + 2 * W.P - 33 ≤ c2Bud)
    (hhasZ : ∀ w < 5, hasZ.get w = true → W.pz.get w = 1 ∧ W.rd.get w = 5 ∧ W.ac.get w + W.td.get w = 4) :
    checkEwLeaf W.ctx c2Bud W.P W.pz W.ew hasZ (degB10 W.ew) = true := by
  unfold checkEwLeaf
  dsimp only
  -- Show mkB bounds hold for W.rd
  let mkB (w : Nat) : Nat × Nat :=
    let ba := if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0
    let pzw := W.pz.get w; let eww := (degB10 W.ew).get w
    if pzw ≥ 1 then
      (max 5 eww,
       if hasZ.get w then 5
       else min 6 (min (8 - pzw - ba) (min (11 - pzw - ba - 2 * W.ctx.tdMin.get w - W.ctx.qd.get w) (eww + 6 - pzw))))
    else (eww, min 6 (11 - ba - 2 * W.ctx.tdMin.get w - W.ctx.qd.get w))
  have hmkB (w : Nat) (hw : w < 5) : (mkB w).1 ≤ W.rd.get w ∧ W.rd.get w ≤ (mkB w).2 := by
    have hvw := h.2.2.2.2.2.2.2.2.2.1 w hw
    dsimp only [mkB]
    by_cases hp : W.pz.get w ≥ 1
    · simp only [hp, ite_true]
      constructor
      · exact Nat.max_le.mpr ⟨(hvw.2.2.2.2.2.2.2 hp).1, hvw.2.2.1⟩
      · by_cases hhz : hasZ.get w = true
        · rw [if_pos hhz]; exact (hhasZ w hw hhz).2.1.le
        · rw [if_neg hhz]; have := (hvw.2.2.2.2.2.2.2 hp).2.2.1; omega
    · simp only [hp, ite_false]
      exact ⟨hvw.2.2.1, by omega⟩
  have hb0 := hmkB 0 (by omega); have hb1 := hmkB 1 (by omega); have hb2 := hmkB 2 (by omega)
  have hb3 := hmkB 3 (by omega); have hb4 := hmkB 4 (by omega)
  have hnot_b : ¬((mkB 0).1 > (mkB 0).2 || (mkB 1).1 > (mkB 1).2 || (mkB 2).1 > (mkB 2).2 ||
      (mkB 3).1 > (mkB 3).2 || (mkB 4).1 > (mkB 4).2) = true := by
    have h0' : ¬((mkB 0).1 > (mkB 0).2) := Nat.not_lt.mpr (hb0.1.trans hb0.2)
    have h1' : ¬((mkB 1).1 > (mkB 1).2) := Nat.not_lt.mpr (hb1.1.trans hb1.2)
    have h2' : ¬((mkB 2).1 > (mkB 2).2) := Nat.not_lt.mpr (hb2.1.trans hb2.2)
    have h3' : ¬((mkB 3).1 > (mkB 3).2) := Nat.not_lt.mpr (hb3.1.trans hb3.2)
    have h4' : ¬((mkB 4).1 > (mkB 4).2) := Nat.not_lt.mpr (hb4.1.trans hb4.2)
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨⟨⟨⟨h0', h1'⟩, h2'⟩, h3'⟩, h4'⟩
  rw [if_neg hnot_b]
  · set rdLo : V5 := ⟨(mkB 0).1, (mkB 1).1, (mkB 2).1, (mkB 3).1, (mkB 4).1⟩
    set rdHi : V5 := ⟨(mkB 0).2, (mkB 1).2, (mkB 2).2, (mkB 3).2, (mkB 4).2⟩
    have hrdLo : ∀ w < 5, rdLo.get w ≤ W.rd.get w := fun w hw => by
      match w, hw with | 0, _ => exact hb0.1 | 1, _ => exact hb1.1 | 2, _ => exact hb2.1 | 3, _ => exact hb3.1 | 4, _ => exact hb4.1
    have hrdHi : ∀ w < 5, W.rd.get w ≤ rdHi.get w := fun w hw => by
      match w, hw with | 0, _ => exact hb0.2 | 1, _ => exact hb1.2 | 2, _ => exact hb2.2 | 3, _ => exact hb3.2 | 4, _ => exact hb4.2
    have hhcross := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht0lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht1lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht2lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [Td1W.cov] at hhcross
    have hsum_le : ((if W.pz.x0 ≥ 1 then (mkB 0).1 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then (mkB 1).1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then (mkB 2).1 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then (mkB 3).1 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then (mkB 4).1 - (degB10 W.ew).x4 else 0)) ≤
        ((if W.pz.x0 ≥ 1 then W.rd.x0 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then W.rd.x1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then W.rd.x2 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then W.rd.x3 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then W.rd.x4 - (degB10 W.ew).x4 else 0)) := by
      have l0 := hb0.1; have l1 := hb1.1; have l2 := hb2.1; have l3 := hb3.1; have l4 := hb4.1
      simp only [V5.get] at l0 l1 l2 l3 l4
      exact sum5_ite_le (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
    have hnot_sum : ¬(((if W.pz.x0 ≥ 1 then (mkB 0).1 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then (mkB 1).1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then (mkB 2).1 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then (mkB 3).1 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then (mkB 4).1 - (degB10 W.ew).x4 else 0)) +
        2 * (W.ctx.t0Min + W.ctx.t1Min + W.ctx.t2Min) > 12 + W.P) := by
      generalize ((if W.pz.x0 ≥ 1 then (mkB 0).1 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then (mkB 1).1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then (mkB 2).1 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then (mkB 3).1 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then (mkB 4).1 - (degB10 W.ew).x4 else 0)) = s1 at hsum_le ⊢
      generalize ((if W.pz.x0 ≥ 1 then W.rd.x0 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then W.rd.x1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then W.rd.x2 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then W.rd.x3 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then W.rd.x4 - (degB10 W.ew).x4 else 0)) = s2 at hsum_le hhcross
      omega
    rw [if_neg hnot_sum]
    set hbMax := 12 + W.P - ((if W.pz.x0 ≥ 1 then (mkB 0).1 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then (mkB 1).1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then (mkB 2).1 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then (mkB 3).1 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then (mkB 4).1 - (degB10 W.ew).x4 else 0))
    set remAYWMax := hbMax - 2 * (W.ctx.t0Min + W.ctx.t1Min + W.ctx.t2Min)
    have hhbMax : (W.t0Y + W.t1Y + W.t2Y + W.ex0 + W.ex1 + W.ex2) +
        (W.cov.1 + W.cov.2.1 + W.cov.2.2) ≤ hbMax := by
      dsimp only [Td1W.cov, hbMax]
      generalize ((if W.pz.x0 ≥ 1 then (mkB 0).1 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then (mkB 1).1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then (mkB 2).1 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then (mkB 3).1 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then (mkB 4).1 - (degB10 W.ew).x4 else 0)) = s1 at hsum_le ⊢
      generalize ((if W.pz.x0 ≥ 1 then W.rd.x0 - (degB10 W.ew).x0 else 0) +
        (if W.pz.x1 ≥ 1 then W.rd.x1 - (degB10 W.ew).x1 else 0) +
        (if W.pz.x2 ≥ 1 then W.rd.x2 - (degB10 W.ew).x2 else 0) +
        (if W.pz.x3 ≥ 1 then W.rd.x3 - (degB10 W.ew).x3 else 0) +
        (if W.pz.x4 ≥ 1 then W.rd.x4 - (degB10 W.ew).x4 else 0)) = s2 at hsum_le hhcross
      omega
    have hremAYW : W.aYW.u0.cnt + W.aYW.u1.cnt + W.aYW.u2.cnt ≤ remAYWMax := by
      dsimp only [Td1W.cov] at hhbMax; omega
    have hdegAW_le : ∀ w < 5, (degB10 W.aW).get w ≤ (degNonV5 W.ctx.forbE W.ew).get w :=
      degB10_le_degNonV5 fun idx hidx ha => by
        have hp5 : ∃ i j, (idx, i, j) ∈ pairs5 := by
          match idx, hidx with
          | 0, _ => exact ⟨0, 1, by decide⟩ | 1, _ => exact ⟨0, 2, by decide⟩ | 2, _ => exact ⟨0, 3, by decide⟩
          | 3, _ => exact ⟨0, 4, by decide⟩ | 4, _ => exact ⟨1, 2, by decide⟩ | 5, _ => exact ⟨1, 3, by decide⟩
          | 6, _ => exact ⟨1, 4, by decide⟩ | 7, _ => exact ⟨2, 3, by decide⟩ | 8, _ => exact ⟨2, 4, by decide⟩
          | 9, _ => exact ⟨3, 4, by decide⟩
        obtain ⟨i, j, hm⟩ := hp5
        exact h.2.2.2.2.2.2.2.1 idx i j hm ha
    let mkU (w : Nat) : Nat × Nat :=
      let ba := if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0
      let maxAcW := min (8 - rdLo.get w) (11 - rdLo.get w - 2 * W.ctx.tdMin.get w - W.ctx.qd.get w)
      let acCap := min maxAcW (ba + W.pz.get w + (degNonV5 W.ctx.forbE W.ew).get w + min (3 - W.ctx.baseU.cntW w) remAYWMax)
      let slW := acCap - (ba + W.pz.get w)
      let uC := min (if W.pz.get w ≥ 1 then 4 else 7) ((11 - rdLo.get w - W.ctx.qd.get w + acCap) / 2)
      if hasZ.get w then (if uC < 4 then 99 else 4, slW) else (uC, slW)
    have hmkU (w : Nat) (hw : w < 5) :
        (mkU w).1 ≠ 99 ∧ W.ac.get w + W.td.get w ≤ (mkU w).1 ∧ W.aYW.cntW w + (degB10 W.aW).get w ≤ (mkU w).2 := by
      have hvw := h.2.2.2.2.2.2.2.2.2.1 w hw
      have hrl := hrdLo w hw
      have hdaw := hdegAW_le w hw
      have haYW_cnt : W.aYW.cntW w ≤ 3 - W.ctx.baseU.cntW w := by
        have := umat_disj_cntW hw (fun c hc ha => ((h.2.2.2.2.2.2.2.2.2.2.1 w hw c hc).2.1 ha).2)
        omega
      have haYW_rem : W.aYW.cntW w ≤ remAYWMax := by
        have : W.aYW.cntW w ≤ W.aYW.u0.cnt + W.aYW.u1.cnt + W.aYW.u2.cnt := by
          match w, hw with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [UMat.cntW, B5.cnt, B5.get]; omega
        omega
      dsimp only [mkU]
      set acCap := min (min (8 - rdLo.get w) (11 - rdLo.get w - 2 * W.ctx.tdMin.get w - W.ctx.qd.get w))
        ((if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0) + W.pz.get w + (degNonV5 W.ctx.forbE W.ew).get w +
          min (3 - W.ctx.baseU.cntW w) remAYWMax)
      have hac_le : W.ac.get w ≤ acCap := by dsimp only [acCap]; omega
      set uC := min (if W.pz.get w ≥ 1 then 4 else 7) ((11 - rdLo.get w - W.ctx.qd.get w + acCap) / 2)
      have hu_le : W.ac.get w + W.td.get w ≤ uC := by
        dsimp only [uC]
        by_cases hp : W.pz.get w ≥ 1
        · simp only [hp, ite_true]; have := (hvw.2.2.2.2.2.2.2 hp).2.1; omega
        · simp only [hp, ite_false]; omega
      have hu_le7 : uC ≤ 7 := by
        have : (if W.pz.get w ≥ 1 then 4 else 7) ≤ 7 := by split_ifs <;> omega
        exact (Nat.min_le_left _ _).trans this
      by_cases hhz : hasZ.get w = true
      · have := (hhasZ w hw hhz).2.2
        rw [if_pos hhz]; dsimp only; rw [if_neg (by omega : ¬(uC < 4))]
        exact ⟨by omega, by omega, by omega⟩
      · rw [if_neg hhz]; dsimp only
        exact ⟨by omega, hu_le, by omega⟩
    have hu0 := hmkU 0 (by omega); have hu1 := hmkU 1 (by omega); have hu2 := hmkU 2 (by omega)
    have hu3 := hmkU 3 (by omega); have hu4 := hmkU 4 (by omega)
    have hnot99 : ¬((mkU 0).1 == 99 || (mkU 1).1 == 99 || (mkU 2).1 == 99 || (mkU 3).1 == 99 || (mkU 4).1 == 99) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or]
      exact ⟨⟨⟨⟨hu0.1, hu1.1⟩, hu2.1⟩, hu3.1⟩, hu4.1⟩
    change (if (mkU 0).1 == 99 || (mkU 1).1 == 99 || (mkU 2).1 == 99 || (mkU 3).1 == 99 || (mkU 4).1 == 99 then false else
      checkEdgesU W.ew W.pz rdHi ⟨(mkU 0).1, (mkU 1).1, (mkU 2).1, (mkU 3).1, (mkU 4).1⟩ W.ctx.baseU &&
      okCovFast W.ctx c2Bud hbMax remAYWMax W.pz (degB10 W.ew) rdLo
        ⟨(mkU 0).1, (mkU 1).1, (mkU 2).1, (mkU 3).1, (mkU 4).1⟩
        ⟨(mkU 0).2, (mkU 1).2, (mkU 2).2, (mkU 3).2, (mkU 4).2⟩ 5 0 0 0 &&
      checkRd W.ctx c2Bud W.P W.ew hasZ W.pz (degB10 W.ew) rdLo rdHi 5 V5.zero) = true
    rw [if_neg hnot99]
    set uCap : V5 := ⟨(mkU 0).1, (mkU 1).1, (mkU 2).1, (mkU 3).1, (mkU 4).1⟩
    set acSlack : V5 := ⟨(mkU 0).2, (mkU 1).2, (mkU 2).2, (mkU 3).2, (mkU 4).2⟩
    have huCap : ∀ w < 5, W.ac.get w + W.td.get w ≤ uCap.get w := fun w hw => by
      match w, hw with | 0, _ => exact hu0.2.1 | 1, _ => exact hu1.2.1 | 2, _ => exact hu2.2.1
                       | 3, _ => exact hu3.2.1 | 4, _ => exact hu4.2.1
    have hacSl : ∀ w < 5, W.aYW.cntW w + (degB10 W.aW).get w ≤ acSlack.get w := fun w hw => by
      match w, hw with | 0, _ => exact hu0.2.2 | 1, _ => exact hu1.2.2 | 2, _ => exact hu2.2.2
                       | 3, _ => exact hu3.2.2 | 4, _ => exact hu4.2.2
    have hedg := checkEdgesU_sound W h (fun w hw _ => hrdHi w hw) huCap (fun w hw c hc => (h.2.2.2.2.2.2.2.2.2.2.1 w hw c hc).1)
    have hcov := okCovFast_sound W h hc2 hhbMax hremAYW (fun w hw _ => Nat.sub_le_sub_right (hrdLo w hw) _) (fun w hw _ => huCap w hw) hacSl
      5 (by omega) 0 0 0 (by omega) (by omega) (by omega)
    have hrd := checkRd_sound W h hc2 hhasZ hrdLo hrdHi 5 (by omega) V5.zero (fun w hw => by omega)
    simp only [hedg, hcov, hrd, Bool.and_self]

lemma ewGuard_false (W : Td1W) (h : W.Valid) (eW remD : V5)
    (hdeg_ub : ∀ w < 5, (degB10 W.ew).get w ≤ eW.get w + remD.get w) :
    ewGuard W.ctx W.P W.pz eW remD = false := by
  have hhcross := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht0lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht1lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht2lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [Td1W.cov] at hhcross
  have hey_le (w : Nat) (hw : w < 5) (hp : W.pz.get w ≥ 1) :
      5 - (eW.get w + remD.get w) ≤ W.rd.get w - (degB10 W.ew).get w ∧
      5 - (eW.get w + remD.get w) + W.pz.get w ≤ 6 := by
    have hvw := (h.2.2.2.2.2.2.2.2.2.1 w hw).2.2.2.2.2.2.2 hp
    have hub := hdeg_ub w hw
    omega
  have e0 := hey_le 0 (by omega); have e1 := hey_le 1 (by omega); have e2 := hey_le 2 (by omega)
  have e3 := hey_le 3 (by omega); have e4 := hey_le 4 (by omega)
  simp only [V5.get] at e0 e1 e2 e3 e4
  have hsum := sum5_ite_le (fun hp => (e0 hp).1) (fun hp => (e1 hp).1) (fun hp => (e2 hp).1)
    (fun hp => (e3 hp).1) (fun hp => (e4 hp).1)
  have hnot : ¬(ewGuard W.ctx W.P W.pz eW remD = true) := by
    unfold ewGuard
    dsimp only
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]
    refine ⟨⟨⟨⟨⟨fun hp => by rw [if_pos hp]; exact Nat.not_lt.mpr (e0 hp).2,
      fun hp => by rw [if_pos hp]; exact Nat.not_lt.mpr (e1 hp).2⟩,
      fun hp => by rw [if_pos hp]; exact Nat.not_lt.mpr (e2 hp).2⟩,
      fun hp => by rw [if_pos hp]; exact Nat.not_lt.mpr (e3 hp).2⟩,
      fun hp => by rw [if_pos hp]; exact Nat.not_lt.mpr (e4 hp).2⟩, ?_⟩
    clear e0 e1 e2 e3 e4 hey_le hdeg_ub h
    generalize ((if W.pz.x0 ≥ 1 then 5 - (eW.x0 + remD.x0) else 0) +
      (if W.pz.x1 ≥ 1 then 5 - (eW.x1 + remD.x1) else 0) +
      (if W.pz.x2 ≥ 1 then 5 - (eW.x2 + remD.x2) else 0) +
      (if W.pz.x3 ≥ 1 then 5 - (eW.x3 + remD.x3) else 0) +
      (if W.pz.x4 ≥ 1 then 5 - (eW.x4 + remD.x4) else 0)) = s1 at hsum ⊢
    generalize ((if W.pz.x0 ≥ 1 then W.rd.x0 - (degB10 W.ew).x0 else 0) +
      (if W.pz.x1 ≥ 1 then W.rd.x1 - (degB10 W.ew).x1 else 0) +
      (if W.pz.x2 ≥ 1 then W.rd.x2 - (degB10 W.ew).x2 else 0) +
      (if W.pz.x3 ≥ 1 then W.rd.x3 - (degB10 W.ew).x3 else 0) +
      (if W.pz.x4 ≥ 1 then W.rd.x4 - (degB10 W.ew).x4 else 0)) = s2 at hsum hhcross
    omega
  exact Bool.eq_false_iff.mpr hnot

-- 9. checkEwList soundness
lemma checkEwList_sound (W : Td1W) (h : W.Valid) {c2Bud : Nat}
    (hc2 : 3 * W.rVal + 2 * W.P - 33 ≤ c2Bud) :
    ∀ (rest : List (Nat × Nat × Nat)) (ew : B10) (hasZ : B5) (eW remD : V5),
      rest.Nodup →
      (∀ t ∈ rest, t ∈ pairs5) →
      (∀ t ∈ pairs5, W.ew.get t.1 = true → ew.get t.1 = true ∨ t ∈ rest) →
      (∀ i < 10, ew.get i = true → W.ew.get i = true) →
      (∀ t ∈ rest, ew.get t.1 = false) →
      (∀ w < 5, hasZ.get w = true → W.pz.get w = 1 ∧ W.rd.get w = 5 ∧ W.ac.get w + W.td.get w = 4) →
      (∀ w < 5, eW.get w = (degB10 ew).get w) →
      (∀ w < 5, remD.get w = (rest.filter fun (_, i, j) => i == w || j == w).length) →
      checkEwList W.ctx c2Bud W.P W.pz rest ew hasZ eW remD = true := by
  intro rest
  induction rest with
  | nil =>
    intro ew hasZ eW remD _ _ hall hle _ hhz heW hrem
    have hew_eq : ew = W.ew := b10_ext fun idx hidx => by
      cases hq : W.ew.get idx
      · cases hp : ew.get idx; rfl; rw [hle idx hidx hp] at hq; exact absurd hq (by decide)
      · have hp5 : ∃ i j, (idx, i, j) ∈ pairs5 := by
          match idx with
          | 0 => exact ⟨0, 1, by decide⟩ | 1 => exact ⟨0, 2, by decide⟩ | 2 => exact ⟨0, 3, by decide⟩
          | 3 => exact ⟨0, 4, by decide⟩ | 4 => exact ⟨1, 2, by decide⟩ | 5 => exact ⟨1, 3, by decide⟩
          | 6 => exact ⟨1, 4, by decide⟩ | 7 => exact ⟨2, 3, by decide⟩ | 8 => exact ⟨2, 4, by decide⟩
          | 9 => exact ⟨3, 4, by decide⟩
        obtain ⟨i, j, hm⟩ := hp5
        exact (hall (idx, i, j) hm hq).resolve_right (by simp)
    subst hew_eq
    have heW_eq : eW = degB10 W.ew := v5_ext heW
    subst heW_eq
    have hg : ewGuard W.ctx W.P W.pz (degB10 W.ew) remD = false :=
      ewGuard_false W h (degB10 W.ew) remD (fun w hw => by omega)
    dsimp only [checkEwList]
    rw [hg]
    exact checkEwLeaf_sound W h hc2 hhz
  | cons t tl ih =>
    rcases t with ⟨idx, i, j⟩
    intro ew hasZ eW remD hnd hsub hall hle hf hhz heW hrem
    have hm_t : (idx, i, j) ∈ pairs5 := hsub _ (by simp)
    obtain ⟨hidx10, hi5, hj5, hij⟩ := pairs5_mem_props hm_t
    have hnd' := (List.nodup_cons.mp hnd).2
    have hsub' : ∀ q ∈ tl, q ∈ pairs5 := fun q hq => hsub q (List.mem_cons_of_mem _ hq)
    have hdeg_ub (w : Nat) (hw : w < 5) : (degB10 W.ew).get w ≤ eW.get w + remD.get w := by
      rw [heW w hw, hrem w hw, ← degEdgeList_pairs5 W.ew w hw, ← degEdgeList_pairs5 ew w hw]
      unfold degEdgeList
      have hsubL : ∀ q ∈ (pairs5.filter fun (idx, a, b) => W.ew.get idx && (a == w || b == w)),
          q ∈ (pairs5.filter fun (idx, a, b) => ew.get idx && (a == w || b == w)) ++
              (((idx, i, j) :: tl).filter fun (_, a, b) => a == w || b == w) := by
        intro q hq
        rw [List.mem_filter] at hq
        simp only [Bool.and_eq_true] at hq
        rw [List.mem_append]
        rcases hall q hq.1 hq.2.1 with h1 | h2
        · exact Or.inl (List.mem_filter.mpr ⟨hq.1, by simp [h1, hq.2.2]⟩)
        · exact Or.inr (List.mem_filter.mpr ⟨h2, hq.2.2⟩)
      have hle' := nodup_length_le ((by decide : pairs5.Nodup).filter _) hsubL
      rw [List.length_append] at hle'
      exact hle'
    have hg : ewGuard W.ctx W.P W.pz eW remD = false := ewGuard_false W h eW remD hdeg_ub
    dsimp only [checkEwList]
    rw [hg]
    simp only [Bool.false_eq_true, ite_false]
    have hrem2 : ∀ w < 5, ((remD.set i (remD.get i - 1)).set j (remD.get j - 1)).get w =
        (tl.filter fun (_, a, b) => a == w || b == w).length := by
      intro w hw
      have h1 := hrem w hw
      by_cases hwi : w = i
      · subst hwi
        rw [v5_get_set_ne _ hj5 hw hij.symm, v5_get_set_eq _ hw]
        simp only [List.filter_cons, beq_self_eq_true, Bool.true_or, ite_true, List.length_cons] at h1
        rw [h1]; exact Nat.add_sub_cancel _ 1
      · by_cases hwj : w = j
        · subst hwj
          rw [v5_get_set_eq _ hw]
          simp only [List.filter_cons, beq_self_eq_true, Bool.or_true, ite_true, List.length_cons] at h1
          rw [h1]; exact Nat.add_sub_cancel _ 1
        · rw [v5_get_set_ne _ hj5 hw (Ne.symm hwj), v5_get_set_ne _ hi5 hw (Ne.symm hwi)]
          have hne : (i == w || j == w) = false := by simp [Ne.symm hwi, Ne.symm hwj]
          simp only [List.filter_cons, hne, Bool.false_eq_true, ite_false] at h1
          exact h1
    by_cases hewt : W.ew.get idx = false
    · have h0 : checkEwList W.ctx c2Bud W.P W.pz tl ew hasZ eW
          ((remD.set i (remD.get i - 1)).set j (remD.get j - 1)) = true := by
        apply ih ew hasZ eW ((remD.set i (remD.get i - 1)).set j (remD.get j - 1)) hnd' hsub'
        · intro q hq hqe
          rcases hall q hq hqe with h1 | h2
          · exact Or.inl h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · rw [hewt] at hqe; exact absurd hqe (by decide)
            · exact Or.inr h2'
        · exact hle
        · intro q hq; exact hf q (List.mem_cons_of_mem _ hq)
        · exact hhz
        · exact heW
        · exact hrem2
      simp only [h0, ite_true]
    · have hewT : W.ew.get idx = true := Bool.eq_true_of_not_eq_false hewt
      have hf_idx : ew.get idx = false := hf (idx, i, j) (by simp)
      have h1 : checkEwList W.ctx c2Bud W.P W.pz tl (ew.setT idx)
          (if W.pz.get i ≥ 1 && W.pz.get j ≥ 1 then (hasZ.setT i).setT j else hasZ)
          ((eW.inc i).inc j) ((remD.set i (remD.get i - 1)).set j (remD.get j - 1)) = true := by
        apply ih (ew.setT idx) (if W.pz.get i ≥ 1 && W.pz.get j ≥ 1 then (hasZ.setT i).setT j else hasZ)
          ((eW.inc i).inc j) ((remD.set i (remD.get i - 1)).set j (remD.get j - 1)) hnd' hsub'
        · intro q hq hqe
          rcases hall q hq hqe with h1 | h2
          · by_cases heq : q.1 = idx
            · rw [heq]; exact Or.inl (b10_get_setT_eq ew hidx10)
            · exact Or.inl (by rw [b10_get_setT_ne ew hidx10 (pairs5_mem_props hq).1 (Ne.symm heq)]; exact h1)
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact Or.inl (b10_get_setT_eq ew hidx10)
            · exact Or.inr h2'
        · intro k hk hsk
          by_cases heq : k = idx
          · subst heq; exact hewT
          · rw [b10_get_setT_ne ew hidx10 hk (Ne.symm heq)] at hsk; exact hle k hk hsk
        · intro q hq
          have hne : q.1 ≠ idx := by
            intro he
            have heq : q = (idx, i, j) := pairs5_eq_of_fst (hsub' q hq) hm_t he
            exact (List.nodup_cons.mp hnd).1 (heq ▸ hq)
          rw [b10_get_setT_ne ew hidx10 (pairs5_mem_props (hsub' q hq)).1 (Ne.symm hne)]
          exact hf q (List.mem_cons_of_mem _ hq)
        · intro w hw hhz'
          split_ifs at hhz' with hpij
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hpij
            have hedge := (h.2.2.2.2.2.2.2.2.2.2.2.2.1 idx i j hm_t hewT).2.2.2 hpij.1 hpij.2
            by_cases hwi : w = i
            · subst hwi; exact ⟨hedge.1, hedge.2.2.1, hedge.2.2.2.2.1⟩
            · by_cases hwj : w = j
              · subst hwj; exact ⟨hedge.2.1, hedge.2.2.2.1, hedge.2.2.2.2.2⟩
              · rw [b5_get_setT_ne _ hj5 hw (Ne.symm hwj), b5_get_setT_ne _ hi5 hw (Ne.symm hwi)] at hhz'
                exact hhz w hw hhz'
          · exact hhz w hw hhz'
        · intro w hw
          have he0 := heW w hw
          have hdeg_set : (degB10 (ew.setT idx)).get w = (degB10 ew).get w + (if i == w || j == w then 1 else 0) :=
            degB10_setT_get ew hm_t hf_idx hw
          rw [hdeg_set, ← he0]
          by_cases hwi : w = i
          · subst hwi; rw [v5_get_inc_ne _ hj5 hw hij.symm, v5_get_inc_eq _ hw]; simp
          · by_cases hwj : w = j
            · subst hwj; rw [v5_get_inc_eq _ hw, v5_get_inc_ne _ hi5 hw hij]; simp
            · rw [v5_get_inc_ne _ hj5 hw (Ne.symm hwj), v5_get_inc_ne _ hi5 hw (Ne.symm hwi)]
              simp [Ne.symm hwi, Ne.symm hwj]
        · exact hrem2
      by_cases hb0 : checkEwList W.ctx c2Bud W.P W.pz tl ew hasZ eW
          ((remD.set i (remD.get i - 1)).set j (remD.get j - 1)) = true
      · simp only [hb0, ite_true]
      · simp only [hb0, ite_false]; exact h1

-- 10. checkPzLeaf, checkPzLoop, checkTripleMasks, checkCase soundness
set_option maxHeartbeats 800000 in
lemma checkPzLeaf_sound (W : Td1W) (h : W.Valid) :
    checkPzLeaf W.ctx W.rVal (max 1 ((33 - 3 * W.rVal + 1) / 2)) (degNonV5 W.ctx.forbE B10.false10) W.pz W.P = true := by
  have hP1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmass := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht0lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht1lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht2lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPmin : max 1 ((33 - 3 * W.rVal + 1) / 2) ≤ W.P := by omega
  have hc2m : c2 W.ctx.t0Min + c2 W.ctx.t1Min + c2 W.ctx.t2Min ≤ 3 * W.rVal + 2 * W.P - 33 := by
    have := Nat.add_le_add (Nat.add_le_add (c2_mono ht0lo) (c2_mono ht1lo)) (c2_mono ht2lo); omega
  unfold checkPzLeaf
  simp only [show ¬(W.P < max 1 ((33 - 3 * W.rVal + 1) / 2)) by omega,
             show ¬(c2 W.ctx.t0Min + c2 W.ctx.t1Min + c2 W.ctx.t2Min > 3 * W.rVal + 2 * W.P - 33) by omega,
             ite_false]
  -- Bounds for uGlob, rdHi0, acSl0
  have hdegNF : ∀ w < 5, (degB10 W.aW).get w + (degB10 W.ew).get w ≤ (degNonV5 W.ctx.forbE B10.false10).get w :=
    degB10_add_le_degNonV5
      (fun idx hidx ha => by
        have hp5 : ∃ i j, (idx, i, j) ∈ pairs5 := by
          match idx, hidx with
          | 0, _ => exact ⟨0, 1, by decide⟩ | 1, _ => exact ⟨0, 2, by decide⟩ | 2, _ => exact ⟨0, 3, by decide⟩
          | 3, _ => exact ⟨0, 4, by decide⟩ | 4, _ => exact ⟨1, 2, by decide⟩ | 5, _ => exact ⟨1, 3, by decide⟩
          | 6, _ => exact ⟨1, 4, by decide⟩ | 7, _ => exact ⟨2, 3, by decide⟩ | 8, _ => exact ⟨2, 4, by decide⟩
          | 9, _ => exact ⟨3, 4, by decide⟩
        obtain ⟨i, j, hm⟩ := hp5
        exact h.2.2.2.2.2.2.2.1 idx i j hm ha)
      (fun idx hidx he => by
        have hp5 : ∃ i j, (idx, i, j) ∈ pairs5 := by
          match idx, hidx with
          | 0, _ => exact ⟨0, 1, by decide⟩ | 1, _ => exact ⟨0, 2, by decide⟩ | 2, _ => exact ⟨0, 3, by decide⟩
          | 3, _ => exact ⟨0, 4, by decide⟩ | 4, _ => exact ⟨1, 2, by decide⟩ | 5, _ => exact ⟨1, 3, by decide⟩
          | 6, _ => exact ⟨1, 4, by decide⟩ | 7, _ => exact ⟨2, 3, by decide⟩ | 8, _ => exact ⟨2, 4, by decide⟩
          | 9, _ => exact ⟨3, 4, by decide⟩
        obtain ⟨i, j, hm⟩ := hp5
        exact (h.2.2.2.2.2.2.1 idx i j hm he).1)
  let mkG (w : Nat) : Nat × Nat × Nat :=
    let ba := if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0
    let avC := 3 - W.ctx.baseU.cntW w
    let pzw := W.pz.get w
    if pzw ≥ 1 then
      let maxAc := min 3 (6 - 2 * W.ctx.tdMin.get w - W.ctx.qd.get w)
      let acCap := min maxAc (ba + pzw + (degNonV5 W.ctx.forbE B10.false10).get w + avC)
      (min 4 ((6 - W.ctx.qd.get w + acCap) / 2),
       min 6 (min (8 - pzw - ba) (11 - pzw - ba - 2 * W.ctx.tdMin.get w - W.ctx.qd.get w)),
       acCap - (ba + pzw))
    else
      let maxAc := min 7 (10 - 2 * W.ctx.tdMin.get w - W.ctx.qd.get w)
      let acCap := min maxAc (ba + ((degNonV5 W.ctx.forbE B10.false10).get w - 1) + avC)
      let maxAc0 := min 8 (11 - 2 * W.ctx.tdMin.get w - W.ctx.qd.get w)
      let acCap0 := min maxAc0 (ba + (degNonV5 W.ctx.forbE B10.false10).get w + avC)
      (min 7 ((10 - W.ctx.qd.get w + acCap) / 2), 6, acCap0 - ba)
  have hmkG (w : Nat) (hw : w < 5) :
      ((W.pz.get w ≥ 1 ∨ (degB10 W.ew).get w ≥ 1) → W.ac.get w + W.td.get w ≤ (mkG w).1) ∧
      (W.pz.get w ≥ 1 → W.rd.get w ≤ (mkG w).2.1) ∧
      (W.aYW.cntW w + (degB10 W.aW).get w ≤ (mkG w).2.2) := by
    have hvw := h.2.2.2.2.2.2.2.2.2.1 w hw
    have hnf := hdegNF w hw
    have haYW_cnt : W.aYW.cntW w ≤ 3 - W.ctx.baseU.cntW w := by
      have := umat_disj_cntW hw (fun c hc ha => ((h.2.2.2.2.2.2.2.2.2.2.1 w hw c hc).2.1 ha).2)
      omega
    dsimp only [mkG]
    by_cases hp : W.pz.get w ≥ 1
    · rw [if_pos hp]; dsimp only
      have hp' := hvw.2.2.2.2.2.2.2 hp
      refine ⟨fun _ => by omega, fun _ => by omega, by omega⟩
    · rw [if_neg hp]; dsimp only
      refine ⟨fun hge => ?_, fun _ => hvw.2.1, by omega⟩
      rcases hge with h1 | hde
      · exact absurd h1 hp
      · omega
  have hg0 := hmkG 0 (by omega); have hg1 := hmkG 1 (by omega); have hg2 := hmkG 2 (by omega)
  have hg3 := hmkG 3 (by omega); have hg4 := hmkG 4 (by omega)
  set uGlob : V5 := ⟨(mkG 0).1, (mkG 1).1, (mkG 2).1, (mkG 3).1, (mkG 4).1⟩
  set rdHi0 : V5 := ⟨(mkG 0).2.1, (mkG 1).2.1, (mkG 2).2.1, (mkG 3).2.1, (mkG 4).2.1⟩
  set acSl0 : V5 := ⟨(mkG 0).2.2, (mkG 1).2.2, (mkG 2).2.2, (mkG 3).2.2, (mkG 4).2.2⟩
  have huGlob : ∀ w < 5, (W.pz.get w ≥ 1 ∨ (degB10 W.ew).get w ≥ 1) → W.ac.get w + W.td.get w ≤ uGlob.get w := fun w hw => by
    match w, hw with | 0, _ => exact hg0.1 | 1, _ => exact hg1.1 | 2, _ => exact hg2.1 | 3, _ => exact hg3.1 | 4, _ => exact hg4.1
  have hrdHi0 : ∀ w < 5, W.pz.get w ≥ 1 → W.rd.get w ≤ rdHi0.get w := fun w hw => by
    match w, hw with | 0, _ => exact hg0.2.1 | 1, _ => exact hg1.2.1 | 2, _ => exact hg2.2.1 | 3, _ => exact hg3.2.1 | 4, _ => exact hg4.2.1
  have hacSl0 : ∀ w < 5, W.aYW.cntW w + (degB10 W.aW).get w ≤ acSl0.get w := fun w hw => by
    match w, hw with | 0, _ => exact hg0.2.2 | 1, _ => exact hg1.2.2 | 2, _ => exact hg2.2.2 | 3, _ => exact hg3.2.2 | 4, _ => exact hg4.2.2
  let av (idx i j : Nat) : Bool :=
    !W.ctx.forbE.get idx &&
    ((W.pz.get i ≥ 1 && W.pz.get j == 0) ||
     (W.pz.get j ≥ 1 && W.pz.get i == 0) ||
     (W.pz.get i == 1 && W.pz.get j == 1 &&
      W.ctx.tdMin.get i + W.ctx.qd.get i ≤ 2 && W.ctx.tdMin.get j + W.ctx.qd.get j ≤ 2)) &&
    (let sh0 := W.ctx.baseU.shCnt i j
     let n1 := if W.pz.get i ≥ 1 && rdHi0.get i == 5 then 7 + W.pz.get i + sh0 else 7 + sh0
     let n2 := if W.pz.get j ≥ 1 && rdHi0.get j == 5 then 7 + W.pz.get j + sh0 else 7 + sh0
     uGlob.get i + uGlob.get j ≥ max n1 n2)
  have hav_true (idx i j : Nat) (hm : (idx, i, j) ∈ pairs5) (hew : W.ew.get idx = true) : av idx i j = true := by
    dsimp only [av]
    obtain ⟨_, hi5, hj5, _⟩ := pairs5_mem_props hm
    have hedis := h.2.2.2.2.2.2.1 idx i j hm hew
    have hedge := h.2.2.2.2.2.2.2.2.2.2.2.2.1 idx i j hm hew
    have hdegi : (degB10 W.ew).get i ≥ 1 := by
      rw [← degEdgeList_pairs5 W.ew i hi5]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp [hew]⟩)
    have hdegj : (degB10 W.ew).get j ≥ 1 := by
      rw [← degEdgeList_pairs5 W.ew j hj5]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp [hew]⟩)
    have hui := huGlob i hi5 (Or.inr hdegi)
    have huj := huGlob j hj5 (Or.inr hdegj)
    have hsh : W.ctx.baseU.shCnt i j ≤ W.uUx.shCnt i j :=
      umat_le_shCnt hi5 hj5 (fun w hw c hc => (h.2.2.2.2.2.2.2.2.2.2.1 w hw c hc).1)
    have hpart2 : ((W.pz.get i ≥ 1 && W.pz.get j == 0) ||
        (W.pz.get j ≥ 1 && W.pz.get i == 0) ||
        (W.pz.get i == 1 && W.pz.get j == 1 &&
         W.ctx.tdMin.get i + W.ctx.qd.get i ≤ 2 && W.ctx.tdMin.get j + W.ctx.qd.get j ≤ 2)) = true := by
      by_cases hpi : W.pz.get i ≥ 1
      · by_cases hpj : W.pz.get j ≥ 1
        · have hzz := hedge.2.2.2 hpi hpj
          have hvi := h.2.2.2.2.2.2.2.2.2.1 i hi5
          have hvj := h.2.2.2.2.2.2.2.2.2.1 j hj5
          have hti : W.ctx.tdMin.get i + W.ctx.qd.get i ≤ 2 := by omega
          have htj : W.ctx.tdMin.get j + W.ctx.qd.get j ≤ 2 := by omega
          simp [hzz.1, hzz.2.1, hti, htj]
        · have hpj0 : W.pz.get j = 0 := by omega
          simp [hpi, hpj0]
      · have hpi0 : W.pz.get i = 0 := by omega
        have hpj : W.pz.get j ≥ 1 := hedis.2.resolve_left hpi
        simp [hpj, hpi0]
    have hpart3 : (let sh0 := W.ctx.baseU.shCnt i j
        let n1 := if W.pz.get i ≥ 1 && rdHi0.get i == 5 then 7 + W.pz.get i + sh0 else 7 + sh0
        let n2 := if W.pz.get j ≥ 1 && rdHi0.get j == 5 then 7 + W.pz.get j + sh0 else 7 + sh0
        uGlob.get i + uGlob.get j ≥ max n1 n2) := by
      dsimp only
      have hn1 : (if W.pz.get i ≥ 1 && rdHi0.get i == 5 then 7 + W.pz.get i + W.ctx.baseU.shCnt i j
                  else 7 + W.ctx.baseU.shCnt i j) ≤ uGlob.get i + uGlob.get j := by
        split_ifs with h1
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
          have hri_lo := ((h.2.2.2.2.2.2.2.2.2.1 i hi5).2.2.2.2.2.2.2 h1.1).1
          have hri_hi := hrdHi0 i hi5 h1.1
          have hri5 : W.rd.get i = 5 := by omega
          have := hedge.2.1 h1.1 hri5; omega
        · have := hedge.1; omega
      have hn2 : (if W.pz.get j ≥ 1 && rdHi0.get j == 5 then 7 + W.pz.get j + W.ctx.baseU.shCnt i j
                  else 7 + W.ctx.baseU.shCnt i j) ≤ uGlob.get i + uGlob.get j := by
        split_ifs with h2
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
          have hrj_lo := ((h.2.2.2.2.2.2.2.2.2.1 j hj5).2.2.2.2.2.2.2 h2.1).1
          have hrj_hi := hrdHi0 j hj5 h2.1
          have hrj5 : W.rd.get j = 5 := by omega
          have := hedge.2.2.1 h2.1 hrj5; omega
        · have := hedge.1; omega
      omega
    simp only [hedis.1, Bool.not_false, hpart2, Bool.true_and, decide_eq_true_eq]
    exact hpart3
  set avB : B10 := ⟨av 0 0 1, av 1 0 2, av 2 0 3, av 3 0 4, av 4 1 2, av 5 1 3, av 6 1 4, av 7 2 3, av 8 2 4, av 9 3 4⟩
  have hav_le : ∀ idx < 10, W.ew.get idx = true → avB.get idx = true := by
    intro idx hidx hew
    match idx, hidx with
    | 0, _ => exact hav_true 0 0 1 (by decide) hew
    | 1, _ => exact hav_true 1 0 2 (by decide) hew
    | 2, _ => exact hav_true 2 0 3 (by decide) hew
    | 3, _ => exact hav_true 3 0 4 (by decide) hew
    | 4, _ => exact hav_true 4 1 2 (by decide) hew
    | 5, _ => exact hav_true 5 1 3 (by decide) hew
    | 6, _ => exact hav_true 6 1 4 (by decide) hew
    | 7, _ => exact hav_true 7 2 3 (by decide) hew
    | 8, _ => exact hav_true 8 2 4 (by decide) hew
    | 9, _ => exact hav_true 9 3 4 (by decide) hew
  set degAv : V5 := degB10 avB
  have hdegAv_ge : ∀ w < 5, (degB10 W.ew).get w ≤ degAv.get w := degB10_mono hav_le
  have hhcross := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [Td1W.cov] at hhcross
  have hey_le (w : Nat) (hw : w < 5) (hp : W.pz.get w ≥ 1) :
      5 - degAv.get w ≤ W.rd.get w - (degB10 W.ew).get w ∧
      5 - degAv.get w + W.pz.get w ≤ 6 := by
    have hvw := (h.2.2.2.2.2.2.2.2.2.1 w hw).2.2.2.2.2.2.2 hp
    have hd := hdegAv_ge w hw
    omega
  have hgw : ewGuard W.ctx W.P W.pz degAv V5.zero = false :=
    ewGuard_false W h degAv V5.zero (fun w hw => by
      have h0 : V5.zero.get w = 0 := by match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      rw [h0, Nat.add_zero]; exact hdegAv_ge w hw)
  have hmax5_sub : ∀ d : Nat, max 5 d - d = 5 - d := fun d => by omega
  change (if ewGuard W.ctx W.P W.pz degAv V5.zero then false else
    let sumEY := (if W.pz.x0 ≥ 1 then 5 - degAv.x0 else 0) +
      (if W.pz.x1 ≥ 1 then 5 - degAv.x1 else 0) +
      (if W.pz.x2 ≥ 1 then 5 - degAv.x2 else 0) +
      (if W.pz.x3 ≥ 1 then 5 - degAv.x3 else 0) +
      (if W.pz.x4 ≥ 1 then 5 - degAv.x4 else 0)
    let hbUb := 12 + W.P - sumEY
    let remAYWUb := hbUb - 2 * (W.ctx.t0Min + W.ctx.t1Min + W.ctx.t2Min)
    let rdLoPre : V5 := ⟨max 5 degAv.x0, max 5 degAv.x1, max 5 degAv.x2, max 5 degAv.x3, max 5 degAv.x4⟩
    if !okCovFast W.ctx (3 * W.rVal + 2 * W.P - 33) hbUb remAYWUb W.pz degAv rdLoPre uGlob acSl0 5 0 0 0 then false
    else checkEwList W.ctx (3 * W.rVal + 2 * W.P - 33) W.P W.pz
      (pairs5.filter fun (idx, _, _) => avB.get idx) B10.false10 B5.false5 V5.zero degAv) = true
  rw [hgw]
  simp only [Bool.false_eq_true, ite_false]
  set sumEY := (if W.pz.x0 ≥ 1 then 5 - degAv.x0 else 0) + (if W.pz.x1 ≥ 1 then 5 - degAv.x1 else 0) +
    (if W.pz.x2 ≥ 1 then 5 - degAv.x2 else 0) + (if W.pz.x3 ≥ 1 then 5 - degAv.x3 else 0) +
    (if W.pz.x4 ≥ 1 then 5 - degAv.x4 else 0)
  have hsumEY_le : sumEY ≤ ((if W.pz.x0 ≥ 1 then W.rd.x0 - (degB10 W.ew).x0 else 0) +
      (if W.pz.x1 ≥ 1 then W.rd.x1 - (degB10 W.ew).x1 else 0) +
      (if W.pz.x2 ≥ 1 then W.rd.x2 - (degB10 W.ew).x2 else 0) +
      (if W.pz.x3 ≥ 1 then W.rd.x3 - (degB10 W.ew).x3 else 0) +
      (if W.pz.x4 ≥ 1 then W.rd.x4 - (degB10 W.ew).x4 else 0)) := by
    have e0 := hey_le 0 (by decide); have e1 := hey_le 1 (by decide); have e2 := hey_le 2 (by decide)
    have e3 := hey_le 3 (by decide); have e4 := hey_le 4 (by decide)
    simp only [V5.get] at e0 e1 e2 e3 e4
    exact sum5_ite_le (fun hp => (e0 hp).1) (fun hp => (e1 hp).1) (fun hp => (e2 hp).1)
      (fun hp => (e3 hp).1) (fun hp => (e4 hp).1)
  have hhbUb : (W.t0Y + W.t1Y + W.t2Y + W.ex0 + W.ex1 + W.ex2) +
      (W.cov.1 + W.cov.2.1 + W.cov.2.2) ≤ 12 + W.P - sumEY := by
    dsimp only [Td1W.cov]
    rw [Nat.add_assoc] at hhcross
    exact Nat.le_sub_of_add_le' ((Nat.add_le_add_right hsumEY_le _).trans hhcross)
  have hremUb : W.aYW.u0.cnt + W.aYW.u1.cnt + W.aYW.u2.cnt ≤
      12 + W.P - sumEY - 2 * (W.ctx.t0Min + W.ctx.t1Min + W.ctx.t2Min) := by
    have ht0lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht1lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ht2lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [Td1W.cov] at hhbUb
    have harith : ∀ a b c a' b' c' e0 e1 e2 q0 q1 q2 u0 u1 u2 : Nat,
        a ≤ a' → b ≤ b' → c ≤ c' →
        2 * (a + b + c) + (u0 + u1 + u2) ≤
        (a' + b' + c' + e0 + e1 + e2) +
        (a' + e0 + 2 * q0 + u0 + (b' + e1 + 2 * q1 + u1) + (c' + e2 + 2 * q2 + u2)) := by
      intro a b c a' b' c' e0 e1 e2 q0 q1 q2 u0 u1 u2 ha hb hc; omega
    have h2m := harith W.ctx.t0Min W.ctx.t1Min W.ctx.t2Min W.t0Y W.t1Y W.t2Y
      W.ex0 W.ex1 W.ex2 W.q0 W.q1 W.q2 W.aYW.u0.cnt W.aYW.u1.cnt W.aYW.u2.cnt ht0lo ht1lo ht2lo
    exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ h2m.trans hhbUb)
  have hrdLoPre : ∀ w < 5, W.pz.get w ≥ 1 →
      (⟨max 5 degAv.x0, max 5 degAv.x1, max 5 degAv.x2, max 5 degAv.x3, max 5 degAv.x4⟩ : V5).get w - degAv.get w ≤
      W.rd.get w - (degB10 W.ew).get w := by
    intro w hw hp
    match w, hw with
    | 0, _ => have h1 := (hey_le 0 (by decide) hp).1; simp only [V5.get] at h1 ⊢; rw [hmax5_sub]; exact h1
    | 1, _ => have h1 := (hey_le 1 (by decide) hp).1; simp only [V5.get] at h1 ⊢; rw [hmax5_sub]; exact h1
    | 2, _ => have h1 := (hey_le 2 (by decide) hp).1; simp only [V5.get] at h1 ⊢; rw [hmax5_sub]; exact h1
    | 3, _ => have h1 := (hey_le 3 (by decide) hp).1; simp only [V5.get] at h1 ⊢; rw [hmax5_sub]; exact h1
    | 4, _ => have h1 := (hey_le 4 (by decide) hp).1; simp only [V5.get] at h1 ⊢; rw [hmax5_sub]; exact h1
  have hok : okCovFast W.ctx (3 * W.rVal + 2 * W.P - 33) (12 + W.P - sumEY)
      (12 + W.P - sumEY - 2 * (W.ctx.t0Min + W.ctx.t1Min + W.ctx.t2Min)) W.pz degAv
      ⟨max 5 degAv.x0, max 5 degAv.x1, max 5 degAv.x2, max 5 degAv.x3, max 5 degAv.x4⟩
      uGlob acSl0 5 0 0 0 = true :=
    okCovFast_sound W h (le_refl _) hhbUb hremUb hrdLoPre (fun w hw hp => huGlob w hw (Or.inl hp)) hacSl0
      5 (le_refl 5) 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  rw [if_neg (by simp [hok])]
  apply checkEwList_sound W h (le_refl _) (pairs5.filter fun (idx, _, _) => avB.get idx)
    B10.false10 B5.false5 V5.zero degAv
    ((by decide : pairs5.Nodup).filter _)
    (fun _ hm => (List.mem_filter.mp hm).1)
  · intro t hm hew; right
    exact List.mem_filter.mpr ⟨hm, hav_le t.1 (pairs5_mem_props hm).1 hew⟩
  · intro i hi hf; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact absurd hf (by decide)
  · intro t hm
    have hlt := (pairs5_mem_props (List.mem_filter.mp hm).1).1
    match h1 : t.1 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    | n + 10 => omega
  · intro w hw hf; match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact absurd hf (by decide)
  · intro w hw; match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  · intro w hw
    rw [show degAv.get w = degEdgeList avB pairs5 w from (degEdgeList_pairs5 avB w hw).symm]
    unfold degEdgeList
    rw [List.filter_filter]
    congr 1; congr 1; funext ⟨idx, i, j⟩; exact Bool.and_comm _ _

lemma checkPzLoop_sound (W : Td1W) (h : W.Valid) {pzHi : V5}
    (hpzHi : ∀ w < 5, W.pz.get w ≤ pzHi.get w) :
    ∀ k ≤ 5, ∀ (pz : V5) (pSum remHi : Nat),
      (∀ w < 5 - k, pz.get w = W.pz.get w) →
      pSum = (([0, 1, 2, 3, 4].take (5 - k)).map fun w => W.pz.get w).sum →
      remHi = (([0, 1, 2, 3, 4].drop (5 - k)).map fun w => pzHi.get w).sum →
      checkPzLoop W.ctx W.rVal (max 1 ((33 - 3 * W.rVal + 1) / 2))
        (degNonV5 W.ctx.forbE B10.false10) pzHi k pz pSum remHi = true := by
  intro k hk
  induction k with
  | zero =>
    intro pz pSum remHi hpre hpSum _
    have hpzEq : pz = W.pz := v5_ext fun w hw => hpre w (by omega)
    have hPEq : pSum = W.P := by
      rw [hpSum]; simp [Td1W.P, V5.get]; omega
    subst hpzEq; subst hPEq
    exact checkPzLeaf_sound W h
  | succ k ih =>
    intro pz pSum remHi hpre hpSum hrem
    have hP1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmass := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hPmin : max 1 ((33 - 3 * W.rVal + 1) / 2) ≤ W.P := by omega
    have hrem_ge : W.P ≤ pSum + remHi := by
      rw [hpSum, hrem]
      have h0 := hpzHi 0 (by omega); have h1 := hpzHi 1 (by omega); have h2 := hpzHi 2 (by omega)
      have h3 := hpzHi 3 (by omega); have h4 := hpzHi 4 (by omega)
      simp only [Td1W.P, V5.get] at h0 h1 h2 h3 h4 ⊢
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp; omega
    unfold checkPzLoop
    simp only [show ¬(pSum + remHi < max 1 ((33 - 3 * W.rVal + 1) / 2)) by omega, ite_false]
    set w := 4 - k
    have hw : w < 5 := by omega
    refine anyRange_true (Nat.zero_le _) (hpzHi w hw) ?_
    refine ih (by omega) (pz.set w (W.pz.get w)) (pSum + W.pz.get w) (remHi - pzHi.get w) ?_ ?_ ?_
    · intro w' hw'
      by_cases heq : w' = w
      · subst heq; exact v5_get_set_eq pz hw _
      · rw [v5_get_set_ne pz hw (by omega) (Ne.symm heq)]; exact hpre w' (by omega)
    · rw [hpSum]
      have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> simp [w, V5.get] <;> omega
    · rw [hrem]
      have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> simp [w, V5.get] <;> omega

lemma checkTripleMasks_sound (W : Td1W) (h : W.Valid) :
    checkTripleMasks W.tx4 W.i0Ge2 W.qT1 W.rVal W.m0 W.m1 W.m2 = true := by
  have hpzHi (w : Nat) (hw : w < 5) :
      let ba := if w == W.ctx.a1 || w == W.ctx.a2 then 1 else 0
      let remAc := min 3 (6 - 2 * W.ctx.tdMin.get w - W.ctx.qd.get w) - ba
      let uLim := 4 - W.ctx.baseU.cntW w
      W.pz.get w ≤ min (min (3 - ba) remAc) uLim := by
    by_cases hp : W.pz.get w = 0
    · omega
    · have hp1 : W.pz.get w ≥ 1 := by omega
      have hvw := h.2.2.2.2.2.2.2.2.2.1 w hw
      have hvp := hvw.2.2.2.2.2.2.2 hp1
      have hbase_le : W.ctx.baseU.cntW w ≤ W.uUx.cntW w :=
        umat_le_cntW hw (fun c hc => (h.2.2.2.2.2.2.2.2.2.2.1 w hw c hc).1)
      omega
  have hP1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmass := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPmin : max 1 ((33 - 3 * W.rVal + 1) / 2) ≤ W.P := by omega
  unfold checkTripleMasks
  dsimp only
  have h0 := hpzHi 0 (by omega); have h1 := hpzHi 1 (by omega); have h2 := hpzHi 2 (by omega)
  have h3 := hpzHi 3 (by omega); have h4 := hpzHi 4 (by omega)
  let pzHi : V5 :=
    ⟨min (min (3 - (if 0 == W.ctx.a1 || 0 == W.ctx.a2 then 1 else 0)) (min 3 (6 - 2 * W.ctx.tdMin.x0 - W.ctx.qd.x0) - (if 0 == W.ctx.a1 || 0 == W.ctx.a2 then 1 else 0))) (4 - W.ctx.baseU.cntW 0),
     min (min (3 - (if 1 == W.ctx.a1 || 1 == W.ctx.a2 then 1 else 0)) (min 3 (6 - 2 * W.ctx.tdMin.x1 - W.ctx.qd.x1) - (if 1 == W.ctx.a1 || 1 == W.ctx.a2 then 1 else 0))) (4 - W.ctx.baseU.cntW 1),
     min (min (3 - (if 2 == W.ctx.a1 || 2 == W.ctx.a2 then 1 else 0)) (min 3 (6 - 2 * W.ctx.tdMin.x2 - W.ctx.qd.x2) - (if 2 == W.ctx.a1 || 2 == W.ctx.a2 then 1 else 0))) (4 - W.ctx.baseU.cntW 2),
     min (min (3 - (if 3 == W.ctx.a1 || 3 == W.ctx.a2 then 1 else 0)) (min 3 (6 - 2 * W.ctx.tdMin.x3 - W.ctx.qd.x3) - (if 3 == W.ctx.a1 || 3 == W.ctx.a2 then 1 else 0))) (4 - W.ctx.baseU.cntW 3),
     min (min (3 - (if 4 == W.ctx.a1 || 4 == W.ctx.a2 then 1 else 0)) (min 3 (6 - 2 * W.ctx.tdMin.x4 - W.ctx.qd.x4) - (if 4 == W.ctx.a1 || 4 == W.ctx.a2 then 1 else 0))) (4 - W.ctx.baseU.cntW 4)⟩
  have hpzHi' : ∀ w < 5, W.pz.get w ≤ pzHi.get w := by
    intro w hw; match w, hw with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
  have htot_ge : W.P ≤ pzHi.x0 + pzHi.x1 + pzHi.x2 + pzHi.x3 + pzHi.x4 := by
    have p0 := hpzHi' 0 (by omega); have p1 := hpzHi' 1 (by omega); have p2 := hpzHi' 2 (by omega)
    have p3 := hpzHi' 3 (by omega); have p4 := hpzHi' 4 (by omega)
    simp only [V5.get] at p0 p1 p2 p3 p4
    unfold Td1W.P; omega
  change (if pzHi.x0 + pzHi.x1 + pzHi.x2 + pzHi.x3 + pzHi.x4 < max 1 ((33 - 3 * W.rVal + 1) / 2) then false else
    checkPzLoop W.ctx W.rVal (max 1 ((33 - 3 * W.rVal + 1) / 2)) (degNonV5 W.ctx.forbE B10.false10) pzHi 5 V5.zero 0
      (pzHi.x0 + pzHi.x1 + pzHi.x2 + pzHi.x3 + pzHi.x4)) = true
  rw [if_neg (Nat.not_lt.mpr (hPmin.trans htot_ge))]
  exact checkPzLoop_sound W h hpzHi' 5 (by omega) V5.zero 0 (pzHi.x0 + pzHi.x1 + pzHi.x2 + pzHi.x3 + pzHi.x4)
    (fun w hw => by omega) (by simp) (by simp [V5.get]; omega)

lemma checkM0_sound (W : Td1W) (h : W.Valid) :
    checkM0 W.tx4 W.i0Ge2 W.qT1 W.rVal W.m0 = true := by
  unfold checkM0
  rw [List.any_eq_true]
  refine ⟨W.m1, h.2.1, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h.2.2.2.1, ?_⟩
  rw [List.any_eq_true]
  refine ⟨W.m2, h.2.2.1, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩, checkTripleMasks_sound W h⟩

theorem checkCase_sound (W : Td1W) (h : W.Valid) :
    checkCase W.tx4 W.i0Ge2 W.qT1 W.rVal = true := by
  unfold checkCase
  rw [List.any_eq_true]
  exact ⟨W.m0, h.1, checkM0_sound W h⟩

end Td1Decide


namespace Td1Decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem chk_4_10 : checkCase true false false 10 = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem chk_4_9_f : checkCase true false false 9 = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem chk_4_8 : checkCase true false false 8 = false := by decide +kernel

-- Split (true, true, false, 9) over the 4 elements of t0Cands true true
private lemma t0Cands_tt : t0Cands true true =
    [B5.ofNat 0, B5.ofNat 8, B5.ofNat 16, B5.ofNat 24] := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_4_9_t_0 : checkM0 true true false 9 (B5.ofNat 0) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_4_9_t_8 : checkM0 true true false 9 (B5.ofNat 8) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_4_9_t_16 : checkM0 true true false 9 (B5.ofNat 16) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_4_9_t_24 : checkM0 true true false 9 (B5.ofNat 24) = false := by decide +kernel

theorem chk_4_9_t : checkCase true true false 9 = false := by
  unfold checkCase
  rw [t0Cands_tt]
  simp only [List.any_cons, List.any_nil, chk_4_9_t_0, chk_4_9_t_8, chk_4_9_t_16, chk_4_9_t_24,
    Bool.or_self]

-- Split (false, true, false, 9) and (false, true, true, 9) over the 8 elements of t0Cands false true
private lemma t0Cands_ft : t0Cands false true =
    [B5.ofNat 0, B5.ofNat 4, B5.ofNat 8, B5.ofNat 12, B5.ofNat 16, B5.ofNat 20, B5.ofNat 24, B5.ofNat 28] := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_f_0 : checkM0 false true false 9 (B5.ofNat 0) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_f_4 : checkM0 false true false 9 (B5.ofNat 4) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_f_8 : checkM0 false true false 9 (B5.ofNat 8) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_f_12 : checkM0 false true false 9 (B5.ofNat 12) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_f_16 : checkM0 false true false 9 (B5.ofNat 16) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_f_20 : checkM0 false true false 9 (B5.ofNat 20) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_f_24 : checkM0 false true false 9 (B5.ofNat 24) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_f_28 : checkM0 false true false 9 (B5.ofNat 28) = false := by decide +kernel

theorem chk_3_9_f : checkCase false true false 9 = false := by
  unfold checkCase
  rw [t0Cands_ft]
  simp only [List.any_cons, List.any_nil, chk_3_9_f_0, chk_3_9_f_4, chk_3_9_f_8, chk_3_9_f_12,
    chk_3_9_f_16, chk_3_9_f_20, chk_3_9_f_24, chk_3_9_f_28, Bool.or_self]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_t_0 : checkM0 false true true 9 (B5.ofNat 0) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_t_4 : checkM0 false true true 9 (B5.ofNat 4) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_t_8 : checkM0 false true true 9 (B5.ofNat 8) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_t_12 : checkM0 false true true 9 (B5.ofNat 12) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_t_16 : checkM0 false true true 9 (B5.ofNat 16) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_t_20 : checkM0 false true true 9 (B5.ofNat 20) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_t_24 : checkM0 false true true 9 (B5.ofNat 24) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_9_t_28 : checkM0 false true true 9 (B5.ofNat 28) = false := by decide +kernel

theorem chk_3_9_t : checkCase false true true 9 = false := by
  unfold checkCase
  rw [t0Cands_ft]
  simp only [List.any_cons, List.any_nil, chk_3_9_t_0, chk_3_9_t_4, chk_3_9_t_8, chk_3_9_t_12,
    chk_3_9_t_16, chk_3_9_t_20, chk_3_9_t_24, chk_3_9_t_28, Bool.or_self]

-- Split (false, false, false, 8) over the 8 elements of t1Cands false false
private lemma t1Cands_ff : t1Cands false false =
    [B5.ofNat 0, B5.ofNat 1, B5.ofNat 8, B5.ofNat 9, B5.ofNat 16, B5.ofNat 17, B5.ofNat 24, B5.ofNat 25] := by
  decide

private def checkM1_3_8 (m1 : B5) : Bool :=
  B5.false5.ovCnt m1 <= 1 &&
  (t2Cands false).any fun m2 =>
    B5.false5.ovCnt m2 <= 1 && m1.ovCnt m2 <= 1 &&
    checkTripleMasks false false false 8 B5.false5 m1 m2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_8_0 : checkM1_3_8 (B5.ofNat 0) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_8_1 : checkM1_3_8 (B5.ofNat 1) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_8_8 : checkM1_3_8 (B5.ofNat 8) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_8_9 : checkM1_3_8 (B5.ofNat 9) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_8_16 : checkM1_3_8 (B5.ofNat 16) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_8_17 : checkM1_3_8 (B5.ofNat 17) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_8_24 : checkM1_3_8 (B5.ofNat 24) = false := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma chk_3_8_25 : checkM1_3_8 (B5.ofNat 25) = false := by decide +kernel

theorem chk_3_8 : checkCase false false false 8 = false := by
  have h0 : checkM0 false false false 8 B5.false5 = false := by
    unfold checkM0
    rw [t1Cands_ff]
    change [B5.ofNat 0, B5.ofNat 1, B5.ofNat 8, B5.ofNat 9, B5.ofNat 16, B5.ofNat 17,
      B5.ofNat 24, B5.ofNat 25].any checkM1_3_8 = false
    simp only [List.any_cons, List.any_nil, chk_3_8_0, chk_3_8_1, chk_3_8_8, chk_3_8_9,
      chk_3_8_16, chk_3_8_17, chk_3_8_24, chk_3_8_25, Bool.or_self]
  have ht0 : t0Cands false false = [B5.false5] := by decide
  unfold checkCase
  rw [ht0]
  simp only [List.any_cons, List.any_nil, h0, Bool.or_self]

end Td1Decide

namespace E19H4Step1No62
open Finset E19QuadTight E19H4Absorb7Pd8
open scoped Classical

-- ============================================================
-- Section 1: General ac=2 lemmas (no hno62 assumption)
-- ============================================================

lemma p_endpoint_in_W_ac2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hux : (used c A x).card ≤ 3)
    {p : Entry} (hpA : p ∈ A) (hip : p.2 ∉ used c A x)
    (hne : (p.1 ∩ nb (remaining M A) x).Nonempty) :
    ∃ y ∈ nb (remaining M A) x, ∃ z ∈ (univ : B) \ insert x (nb (remaining M A) x),
      p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ rdeg M A z ≤ 6 ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 3 := by
  set Y := nb (remaining M A) x
  obtain ⟨y, hyp⟩ := hne
  obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
  obtain ⟨z, hyz, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
  have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
  obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hip
  have hrz5 : 5 ≤ rdeg M A z := by omega
  have hrz6 : rdeg M A z ≤ 6 := rdeg_le_six hL hM hd hno6 hc hA hmin z
  have haz_pos : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by simp [he]⟩⟩
  have hspz := residual_split hA z
  have hdz := hd z
  have hzY : z ∉ Y := by
    intro hz
    have hp'' : (({z, y} : B), p.2) ∈ A := by rw [Finset.pair_comm]; exact hp'
    obtain ⟨_, hry⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hz) hp'' hip
    have huy := used_card_le_four_of_rdeg_ge_five hM hd hc hA (v := y) (by omega)
    have huz := used_card_le_four_of_rdeg_ge_five hM hd hc hA (v := z) hrz5
    have hrec := recolor_used_univ hA hmin (mem_nb.mp hyY) hp' hip
    have hfx_y : (univ : Finset I) \ used c A x ⊆ used c A y := by
      intro i hi
      have hun := no_add hA hmin (mem_nb.mp hyY)
      have hmem : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
      exact (mem_union.mp hmem).resolve_left (mem_sdiff.mp hi).2
    have hfx_z : (univ : Finset I) \ used c A x ⊆ used c A z := by
      intro i hi
      have hun := no_add hA hmin (mem_nb.mp hz)
      have hmem : i ∈ used c A x ∪ used c A z := by rw [hun]; exact mem_univ i
      exact (mem_union.mp hmem).resolve_left (mem_sdiff.mp hi).2
    have hinter : (univ : Finset I) \ used c A x ⊆ used c A y ∩ used c A z :=
      subset_inter hfx_y hfx_z
    have hci := card_le_card hinter
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hci
    have hcu := card_union_add_card_inter (used c A y) (used c A z)
    rw [hrec, card_univ, Fintype.card_fin] at hcu
    omega
  exact ⟨y, hyY, z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩,
    he, hrz5, hrz6, by omega, haz_pos, by omega⟩

lemma swap_edge_col_mem {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z w : V} {col : I}
    (hrx : rdeg M A x = 6) (hrz : rdeg M A z = 5)
    (hy : ({x, y} : B) ∈ remaining M A) (hp : (({y, z} : B), col) ∈ A)
    (hcol : col ∉ used c A x) (hzw : ({z, w} : B) ∈ remaining M A) (hxw : x ≠ w) :
    col ∈ used c A w ∧ (used c A z).erase col ∪ used c A w = univ := by
  have hxz : x ≠ z := fun h => hcol (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  have hzw_ne := mem_pair_ne (mem_sdiff.mp hzw).1
  let D := insert (({x, y} : B), col) (A.erase (({y, z} : B), col))
  obtain ⟨hD, hphi, _, _, _, husedz, husedw, hkeep⟩ := swap_tie_of_rdeg6_5 hA hrx hrz hy hp hcol
  change Valid c D at hD
  change phi M D = phi M A at hphi
  change used c D z = (used c A z).erase col at husedz
  change ∀ v, v ≠ x → v ≠ z → used c D v = used c A v at husedw
  change ∀ e ∈ remaining M A, x ∉ e → e ∈ remaining M D at hkeep
  have hminD : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
  have hnx : x ∉ ({z, w} : B) := by simp [hxz, hxw]
  have hunD := no_add hD hminD (hkeep _ hzw hnx)
  rw [husedz, husedw w hxw.symm hzw_ne.symm] at hunD
  have hmem : col ∈ (used c A z).erase col ∪ used c A w := by rw [hunD]; exact mem_univ col
  exact ⟨(mem_union.mp hmem).resolve_left (notMem_erase col _), hunD⟩

lemma edge_used_inter_lb {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x z w : V} (hrx : rdeg M A x = 6) (hxw : x ≠ w)
    (hzw : ({z, w} : B) ∈ remaining M A) :
    let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ nb (remaining M A) x).Nonempty)
    let pz := P.filter (fun p => z ∈ p.1)
    7 + (used c A z ∩ used c A w ∩ used c A x).card ≤ (used c A z).card + (used c A w).card ∧
    (rdeg M A z = 5 →
      (∀ p ∈ pz, ∃ y ∈ nb (remaining M A) x, p.1 = {y, z}) →
      7 + pz.card + (used c A z ∩ used c A w ∩ used c A x).card ≤
        (used c A z).card + (used c A w).card) := by
  intro P pz
  have hun := no_add hA hmin hzw
  have hcu := card_union_add_card_inter (used c A z) (used c A w)
  rw [hun, card_univ, Fintype.card_fin] at hcu
  have hbase : 7 + (used c A z ∩ used c A w ∩ used c A x).card ≤ (used c A z).card + (used c A w).card := by
    have hsub : used c A z ∩ used c A w ∩ used c A x ⊆ used c A z ∩ used c A w := inter_subset_left
    have hle := card_le_card hsub
    omega
  refine ⟨hbase, fun hrz5 hpz_form => ?_⟩
  have hcols_sub : pz.image Prod.snd ⊆ (used c A z ∩ used c A w) \ used c A x := by
    intro col hcol
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol
    obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
    obtain ⟨hpA, hcolx, _⟩ := mem_filter.mp hpP
    obtain ⟨y, hyY, hpeq⟩ := hpz_form p hp
    have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← hpeq] using hpA
    have hmemw := (swap_edge_col_mem hA hmin hrx hrz5 (mem_nb.mp hyY) hp' hcolx hzw hxw).1
    have hmemz : p.2 ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨p, hpA, hzp, rfl⟩)
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hmemz, hmemw⟩, hcolx⟩
  have hinj : (pz : Set Entry).InjOn Prod.snd := by
    intro p hp q hq heq
    by_contra hne
    have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
    have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
    exact disjoint_left.mp ((hA.2 p hpA q hqA hne).2 heq) (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have hcard_img : (pz.image Prod.snd).card = pz.card := card_image_of_injOn hinj
  have hdisj : Disjoint (pz.image Prod.snd) (used c A z ∩ used c A w ∩ used c A x) :=
    disjoint_left.mpr fun col h1 h2 => (mem_sdiff.mp (hcols_sub h1)).2 (mem_inter.mp h2).2
  have hun_sub : pz.image Prod.snd ∪ (used c A z ∩ used c A w ∩ used c A x) ⊆ used c A z ∩ used c A w :=
    union_subset (hcols_sub.trans sdiff_subset) inter_subset_left
  have hle := card_le_card hun_sub
  rw [card_union_of_disjoint hdisj, hcard_img] at hle
  omega

lemma z_edge_pz_eq_one_ac2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x z₁ z₂ : V} (hrx : rdeg M A x = 6) (hux : (used c A x).card ≤ 3)
    (hz₁W : z₁ ∈ (univ : B) \ insert x (nb (remaining M A) x))
    (hz₂W : z₂ ∈ (univ : B) \ insert x (nb (remaining M A) x))
    (hzz : ({z₁, z₂} : B) ∈ remaining M A) :
    let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ nb (remaining M A) x).Nonempty)
    let pz (z : V) := P.filter (fun p => z ∈ p.1)
    1 ≤ (pz z₁).card → 1 ≤ (pz z₂).card →
    (pz z₁).card = 1 ∧ (pz z₂).card = 1 ∧
    rdeg M A z₁ = 5 ∧ rdeg M A z₂ = 5 ∧
    (used c A z₁).card = 4 ∧ (used c A z₂).card = 4 := by
  intro P pz hp1 hp2
  have hform (z : V) (hzW : z ∈ (univ : B) \ insert x (nb (remaining M A) x))
      (p : Entry) (hp : p ∈ pz z) :
      ∃ y ∈ nb (remaining M A) x, p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ rdeg M A z ≤ 6 ∧ 1 ≤ ac A z := by
    obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hpP
    obtain ⟨y, hyY, z', hz'W, hpeq, hrz5, hrz6, _, haz1, _⟩ :=
      p_endpoint_in_W_ac2 hL hM hd hno6 hc hA hmin hrx hux hpA hip hne
    have hzY : z ∉ nb (remaining M A) x := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
    have hzz' : z = z' := by
      rw [hpeq] at hzp
      exact (show z = y ∨ z = z' by simpa using hzp).resolve_left (fun e => hzY (e ▸ hyY))
    subst hzz'
    exact ⟨y, hyY, hpeq, hrz5, hrz6, haz1⟩
  obtain ⟨p₁, hp₁⟩ := card_pos.mp (by omega : 0 < (pz z₁).card)
  obtain ⟨p₂, hp₂⟩ := card_pos.mp (by omega : 0 < (pz z₂).card)
  obtain ⟨y₁, hy₁, hpeq₁, hr₁5, hr₁6, ha₁1⟩ := hform z₁ hz₁W p₁ hp₁
  obtain ⟨y₂, hy₂, hpeq₂, hr₂5, hr₂6, ha₂1⟩ := hform z₂ hz₂W p₂ hp₂
  have hx₁ : x ≠ z₁ := fun e => (mem_sdiff.mp hz₁W).2 (by simp [e])
  have hx₂ : x ≠ z₂ := fun e => (mem_sdiff.mp hz₂W).2 (by simp [e])
  have hu3_of_r6 (z : V) (hr6 : rdeg M A z = 6) (ha1 : 1 ≤ ac A z) : (used c A z).card ≤ 3 := by
    have hsp := residual_split hA z
    have hdz := hd z
    have hbv := d_bound hM z
    rw [used_card hc hA]; omega
  have hu₁4 := used_card_le_four_of_rdeg_ge_five hM hd hc hA hr₁5
  have hu₂4 := used_card_le_four_of_rdeg_ge_five hM hd hc hA hr₂5
  have hr₁_eq5 : rdeg M A z₁ = 5 := by
    by_contra hne
    have hr₁_6 : rdeg M A z₁ = 6 := by omega
    have hu₁3 := hu3_of_r6 z₁ hr₁_6 ha₁1
    by_cases hr₂_6 : rdeg M A z₂ = 6
    · have hu₂3 := hu3_of_r6 z₂ hr₂_6 ha₂1
      have h7 := no_add_gt hc hA hmin hzz
      rw [← used_card hc hA z₁, ← used_card hc hA z₂] at h7; omega
    · have hr₂_5 : rdeg M A z₂ = 5 := by omega
      have hp₂A := (mem_filter.mp (mem_filter.mp hp₂).1).1
      have hc₂ := (mem_filter.mp (mem_filter.mp hp₂).1).2.1
      have hp₂' : (({y₂, z₂} : B), p₂.2) ∈ A := by simpa [← hpeq₂] using hp₂A
      have hunD := (swap_edge_col_mem hA hmin hrx hr₂_5 (mem_nb.mp hy₂) hp₂' hc₂
        (by rw [Finset.pair_comm]; exact hzz) hx₁).2
      have hmem2 : p₂.2 ∈ used c A z₂ := mem_union_right _ (mem_pc.mpr ⟨p₂, hp₂A, (mem_filter.mp hp₂).2, rfl⟩)
      have her := card_erase_add_one hmem2
      have hle := card_union_le ((used c A z₂).erase p₂.2) (used c A z₁)
      rw [hunD, card_univ, Fintype.card_fin] at hle; omega
  have hr₂_eq5 : rdeg M A z₂ = 5 := by
    by_contra hne
    have hr₂_6 : rdeg M A z₂ = 6 := by omega
    have hu₂3 := hu3_of_r6 z₂ hr₂_6 ha₂1
    have hp₁A := (mem_filter.mp (mem_filter.mp hp₁).1).1
    have hc₁ := (mem_filter.mp (mem_filter.mp hp₁).1).2.1
    have hp₁' : (({y₁, z₁} : B), p₁.2) ∈ A := by simpa [← hpeq₁] using hp₁A
    have hunD := (swap_edge_col_mem hA hmin hrx hr₁_eq5 (mem_nb.mp hy₁) hp₁' hc₁ hzz hx₂).2
    have hmem1 : p₁.2 ∈ used c A z₁ := mem_union_right _ (mem_pc.mpr ⟨p₁, hp₁A, (mem_filter.mp hp₁).2, rfl⟩)
    have her := card_erase_add_one hmem1
    have hle := card_union_le ((used c A z₁).erase p₁.2) (used c A z₂)
    rw [hunD, card_univ, Fintype.card_fin] at hle; omega
  have hlb1 := (edge_used_inter_lb hA hmin hrx hx₂ hzz).2 hr₁_eq5
    (fun p hp => let ⟨y, hy, he, _⟩ := hform z₁ hz₁W p hp; ⟨y, hy, he⟩)
  have hlb2 := (edge_used_inter_lb hA hmin hrx hx₁ (by rw [Finset.pair_comm]; exact hzz)).2 hr₂_eq5
    (fun p hp => let ⟨y, hy, he, _⟩ := hform z₂ hz₂W p hp; ⟨y, hy, he⟩)
  change 7 + (pz z₁).card + _ ≤ _ at hlb1
  change 7 + (pz z₂).card + _ ≤ _ at hlb2
  exact ⟨by omega, by omega, hr₁_eq5, hr₂_eq5, by omega, by omega⟩

lemma pigeonhole_cover_of_csz3 {M : S} {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {T : ↑(Triples M)} {S0 : B} (hS0_sub : S0 ⊆ T.1) (hS0_card : S0.card = 3)
    (hcsz1 : csz c (c T) = 1) {j : I} (hj3 : 3 ≤ csz c j)
    (hmeet_sub : ∀ U ∈ cblk c j, U.1 ∩ T.1 ⊆ S0) :
    csz c j = 3 ∧ ∀ v ∈ S0, j ∈ tc c v := by
  have hmeet : ∀ U ∈ cblk c j, (U.1 ∩ S0).Nonempty := by
    intro U hU
    have hUj : c U = j := (mem_filter.mp hU).2
    have hgap : csz c (c T) + 2 ≤ csz c (c U) := by rw [hUj, hcsz1]; omega
    obtain ⟨W, hW, hUW⟩ := rebalance_one hc hbal hgap
    have hWT : W = T := by
      have h2 : T ∈ cblk c (c T) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
      exact Finset.card_le_one.mp (show (cblk c (c T)).card ≤ 1 by rw [← csz]; omega) W hW T h2
    subst hWT
    obtain ⟨v, hv⟩ := hUW
    exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, hmeet_sub U hU hv⟩⟩
  choose f hf using hmeet
  obtain ⟨v0, _⟩ := card_pos.mp (by omega : 0 < S0.card)
  let g : ↑(Triples M) → V := fun U => if h : U ∈ cblk c j then f U h else v0
  have hmaps : ∀ U ∈ cblk c j, g U ∈ S0 := by
    intro U hU; simp only [g, hU, dite_true]; exact (mem_inter.mp (hf U hU)).2
  have hinj : (cblk c j : Set ↑(Triples M)).InjOn g := by
    intro U hU W hW heq
    have hU' : U ∈ cblk c j := mem_coe.mp hU
    have hW' : W ∈ cblk c j := mem_coe.mp hW
    simp only [g, hU', hW', dite_true] at heq
    by_contra hne
    have h1 := (mem_inter.mp (hf U hU')).1
    have h2 := heq ▸ (mem_inter.mp (hf W hW')).1
    exact hc U W hne ⟨f U hU', mem_inter.mpr ⟨h1, h2⟩⟩
      ((mem_filter.mp hU').2.trans (mem_filter.mp hW').2.symm)
  have hle : (cblk c j).card ≤ S0.card := card_le_card_of_injOn g (fun U hU => hmaps U (mem_coe.mp hU)) hinj
  have hcsz_eq : csz c j = 3 := by unfold csz at hj3 ⊢; omega
  have himg_eq : (cblk c j).image g = S0 := by
    apply eq_of_subset_of_card_le
    · intro v hv; obtain ⟨U, hU, rfl⟩ := mem_image.mp hv; exact hmaps U hU
    · rw [card_image_of_injOn hinj]; change csz c j ≥ S0.card; omega
  refine ⟨hcsz_eq, fun v hv => ?_⟩
  rw [← himg_eq] at hv
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hv
  simp only [g, hU, dite_true]
  exact mem_tc.mpr ⟨U, (mem_inter.mp (hf U hU)).1, (mem_filter.mp hU).2⟩

lemma used_cover_mass_R_sharp {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign}
    (x : V) (Y : B) (hY : Y.card = 6)
    (hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ)
    (K : Finset B) (hKM : K ⊆ M)
    (hKdisj : ∀ b ∈ K, ∀ T ∈ (Triples M).attach.filter (fun b => c b ∉ used c A x), b ≠ T.1) :
    let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
    (7 - (used c A x).card) * 12 + ∑ b ∈ K, (b ∩ Y).card.choose 2 ≤
      15 + 3 * R.card + 2 * ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card := by
  intro R
  let Rimg : Finset B := R.image Subtype.val
  have hdisj_KR : Disjoint K Rimg := disjoint_left.mpr fun b hbK hbR => by
    obtain ⟨T, hTR, rfl⟩ := mem_image.mp hbR
    exact hKdisj T.1 hbK T hTR rfl
  have hsubM : K ∪ Rimg ⊆ M := union_subset hKM (fun b hb => by
    obtain ⟨T, _, rfl⟩ := mem_image.mp hb; exact (mem_filter.mp T.2).1)
  have hlin : Linear (K ∪ Rimg) := fun a ha b hb hab =>
    QuadFrame.linear hL a (QuadCore.subset hM (hsubM ha)) b (QuadCore.subset hM (hsubM hb)) hab
  have hsum_ch := sum_choose_two_inter_le hlin Y
  rw [sum_union hdisj_KR, hY, show Nat.choose 6 2 = 15 by decide] at hsum_ch
  have hR_ch : ∑ b ∈ Rimg, (b ∩ Y).card.choose 2 = ∑ T ∈ R, (T.1 ∩ Y).card.choose 2 := by
    rw [sum_image (fun a _ b _ he => Subtype.ext he)]
  rw [hR_ch] at hsum_ch
  obtain ⟨_, _, hl⟩ := used_cover_stats hL hM x Y hfull
  have hlinR (b : ↑(Triples M)) : 2 * (b.1 ∩ Y).card ≤ (b.1 ∩ Y).card.choose 2 + 3 := by
    have hb : (b.1 ∩ Y).card ≤ 6 := (card_le_card inter_subset_right).trans hY.le
    interval_cases (b.1 ∩ Y).card <;> decide
  have htot := sum_le_sum (fun b (_ : b ∈ R) => hlinR b)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at htot
  rw [hY] at hl
  have hmul := Nat.mul_le_mul_left 2 hl
  rw [Nat.mul_add] at hmul
  change (7 - (used c A x).card) * 6 ≤
    (∑ b ∈ R, (b.1 ∩ Y).card) + ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card at hl
  change 2 * ((7 - (used c A x).card) * 6) ≤
    2 * (∑ b ∈ R, (b.1 ∩ Y).card) + 2 * ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card at hmul
  omega

-- ============================================================
-- Section 2: td M x = 0 case (elementary, no decider)
-- ============================================================

set_option maxHeartbeats 800000 in
lemma step1_td0 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax : ac A x = 2) (htx : td M x = 0) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hux2 : (used c A x).card = 2 := by rw [used_card hc hA, htx, hax]
  obtain ⟨p₁, p₂, hp12, haiEq⟩ := card_eq_two.mp (show (ai A x).card = 2 from hax)
  have hp₁m : p₁ ∈ ai A x := haiEq ▸ mem_insert_self _ _
  have hp₂m : p₂ ∈ ai A x := haiEq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hp₁A : p₁ ∈ A := (mem_filter.mp hp₁m).1
  have hp₂A : p₂ ∈ A := (mem_filter.mp hp₂m).1
  have hxp₁ : x ∈ p₁.1 := (mem_filter.mp hp₁m).2
  have hxp₂ : x ∈ p₂.1 := (mem_filter.mp hp₂m).2
  obtain ⟨a₁, ha₁x, hp₁1⟩ := ends (pair2 (hA.1 p₁ hp₁A).1) hxp₁
  obtain ⟨a₂, ha₂x, hp₂1⟩ := ends (pair2 (hA.1 p₂ hp₂A).1) hxp₂
  set j₁ := p₁.2; set j₂ := p₂.2
  have hj12 : j₁ ≠ j₂ := fun h => disjoint_left.mp ((hA.2 p₁ hp₁A p₂ hp₂A hp12).2 h) hxp₁ hxp₂
  have ha12 : a₁ ≠ a₂ := fun h => (hA.2 p₁ hp₁A p₂ hp₂A hp12).1 (by rw [hp₁1, hp₂1, h])
  have htc0 : tc c x = ∅ := card_eq_zero.mp (by rw [tc_card hc, htx])
  have husedx_eq : used c A x = {j₁, j₂} := by
    ext j; simp only [used, htc0, empty_union, mem_pc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨q, hqA, hxq, rfl⟩
      have hqm : q ∈ ({p₁, p₂} : Assign) := haiEq ▸ mem_filter.mpr ⟨hqA, hxq⟩
      rcases (show q = p₁ ∨ q = p₂ by simpa using hqm) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨p₁, hp₁A, hxp₁, rfl⟩
      · exact ⟨p₂, hp₂A, hxp₂, rfl⟩
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  let pz (z : V) : Assign := P.filter (fun p => z ∈ p.1)
  let Z := W.filter (fun z => 1 ≤ (pz z).card)
  have hY : Y.card = 6 := by change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hF : F.card = 5 := by
    change ((univ : Finset I) \ used c A x).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux2]
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ := no_add hA hmin (mem_nb.mp hy)
  have ha₁W : a₁ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, not_or]
    exact ⟨ha₁x, fun h => (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨p₁, hp₁A, hp₁1⟩)⟩⟩
  have ha₂W : a₂ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, not_or]
    exact ⟨ha₂x, fun h => (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨p₂, hp₂A, hp₂1⟩)⟩⟩
  -- Pick T₁ ∈ cblk c j₁, T₂ ∈ cblk c j₂
  obtain ⟨T₁, hT₁⟩ := card_pos.mp (csz_pos_of_no6 hc hno6 j₁)
  obtain ⟨T₂, hT₂⟩ := card_pos.mp (csz_pos_of_no6 hc hno6 j₂)
  have hT₁c : c T₁ = j₁ := (mem_filter.mp hT₁).2
  have hT₂c : c T₂ = j₂ := (mem_filter.mp hT₂).2
  have hT12 : T₁ ≠ T₂ := fun e => hj12 (by rw [← hT₁c, ← hT₂c, e])
  have hxT₁ : x ∉ T₁.1 := fun hx => disjoint_left.mp ((hA.1 p₁ hp₁A).2 T₁ hT₁c) hx hxp₁
  have hxT₂ : x ∉ T₂.1 := fun hx => disjoint_left.mp ((hA.1 p₂ hp₂A).2 T₂ hT₂c) hx hxp₂
  have ha₁T₁ : a₁ ∉ T₁.1 := fun ha => disjoint_left.mp ((hA.1 p₁ hp₁A).2 T₁ hT₁c) ha (by simp [hp₁1])
  have ha₂T₂ : a₂ ∉ T₂.1 := fun ha => disjoint_left.mp ((hA.1 p₂ hp₂A).2 T₂ hT₂c) ha (by simp [hp₂1])
  -- R.card ≤ 11
  have hR_le11 : R.card ≤ 11 := by
    have hdisj : Disjoint R {T₁, T₂} := disjoint_left.mpr fun T hTR hT12m => by
      have hnot := (mem_filter.mp hTR).2
      rcases (show T = T₁ ∨ T = T₂ by simpa using hT12m) with rfl | rfl
      · exact hnot (by simp [husedx_eq, hT₁c])
      · exact hnot (by simp [husedx_eq, hT₂c])
    have hsub : R ∪ {T₁, T₂} ⊆ (Triples M).attach := union_subset (filter_subset _ _) (fun _ _ => mem_attach _ _)
    have hle := (card_le_card hsub).trans (by simpa only [card_attach] using large_count hL hM)
    rw [card_union_of_disjoint hdisj, card_pair hT12] at hle; omega
  -- P structure and P.card ≥ 6
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ rdeg M A z ≤ 6 ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 3 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    exact p_endpoint_in_W_ac2 hL hM hd hno6 hc hA hmin hrx (by omega) hpA hip hne
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
  rw [hsumP, hux2, hY, show Nat.choose 6 2 = 15 by decide] at hmass
  change 60 ≤ 15 + 3 * R.card + 2 * P.card at hmass
  have hP_ge6 : 6 ≤ P.card := by omega
  -- Partition P over Z
  have hpz_uniq (p : Entry) (hp : p ∈ P) : ∃! z ∈ Z, z ∈ p.1 := by
    obtain ⟨y, hy, z, hzW, he, _⟩ := hblock p hp
    have hzY : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
    have hzp : z ∈ p.1 := by simp [he]
    have hzZ : z ∈ Z := mem_filter.mpr ⟨hzW, card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hzp⟩⟩⟩
    refine ⟨z, ⟨hzZ, hzp⟩, fun w ⟨hwZ, hwp⟩ => ?_⟩
    have hwY : w ∉ Y := fun h => (mem_sdiff.mp (mem_filter.mp hwZ).1).2 (mem_insert_of_mem h)
    rw [he] at hwp
    exact (show w = y ∨ w = z by simpa using hwp).resolve_left (fun e => hwY (e ▸ hy))
  have hP_sum : P.card = ∑ z ∈ Z, (pz z).card := by
    have hun : P = Z.biUnion pz := by
      ext p; simp only [mem_biUnion, pz, mem_filter]
      constructor
      · intro hp; obtain ⟨z, ⟨hzZ, hzp⟩, _⟩ := hpz_uniq p hp; exact ⟨z, hzZ, hp, hzp⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [hun, card_biUnion (fun a ha b hb hab => disjoint_left.mpr fun p hpa hpb => by
      obtain ⟨z, _, huniq⟩ := hpz_uniq p (mem_filter.mp hpa).1
      exact hab ((huniq a ⟨ha, (mem_filter.mp hpa).2⟩).trans (huniq b ⟨hb, (mem_filter.mp hpb).2⟩).symm))]
  have hz_props (z : V) (hz : z ∈ Z) :
      z ∈ W ∧ 1 ≤ (pz z).card ∧ (pz z).card ≤ ac A z ∧ ac A z ≤ 3 ∧ 5 ≤ rdeg M A z ∧ rdeg M A z ≤ 6 := by
    have hzW := (mem_filter.mp hz).1
    have hpz1 := (mem_filter.mp hz).2
    obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (pz z).card)
    obtain ⟨y, hy, z', hz'W, he, hr5, hr6, _, _, ha3⟩ := hblock p (mem_filter.mp hp).1
    have hzY : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
    have hzz' : z = z' := by
      have hzp := (mem_filter.mp hp).2; rw [he] at hzp
      exact (show z = y ∨ z = z' by simpa using hzp).resolve_left (fun e => hzY (e ▸ hy))
    subst hzz'
    have hsub : pz z ⊆ ai A z := fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    exact ⟨hzW, hpz1, card_le_card hsub, ha3, hr5, hr6⟩
  have hpa_le2 (a : V) (pa : Entry) (hpaA : pa ∈ A) (hxa : x ∈ pa.1) (haa : a ∈ pa.1) (hpaU : pa.2 ∈ used c A x) :
      a ∈ Z → (pz a).card ≤ 2 := by
    intro haZ
    have hnot : pa ∉ pz a := fun h => (mem_filter.mp (mem_filter.mp h).1).2.1 hpaU
    have hsub : insert pa (pz a) ⊆ ai A a := insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨hpaA, haa⟩, fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩⟩
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hle
    have ha3 := (hz_props a haZ).2.2.2.1
    change (pz a).card + 1 ≤ ac A a at hle; omega
  -- Key hcross_td0 inequality: ∑ z ∈ Z, (nb E z ∩ Y).card + 2 * (|T₁ ∩ Y| + |T₂ ∩ Y|) ≤ P.card
  have hcross_y (y : V) (hy : y ∈ Y) :
      (nb E y ∩ Z).card + 2 * ((if y ∈ T₁.1 then 1 else 0) + (if y ∈ T₂.1 then 1 else 0)) ≤
        (P.filter fun p => y ∈ p.1).card := by
    have hFsub : F ⊆ used c A y := fun i hi => by
      have hm : i ∈ used c A x ∪ used c A y := hfull y hy ▸ mem_univ i
      exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hi).2
    have htc_pc_disj : Disjoint (tc c y) (pc A y) := disjoint_left.mpr fun i hi1 hi2 => by
      obtain ⟨T, hyT, hTc⟩ := mem_tc.mp hi1
      obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hi2
      exact disjoint_left.mp ((hA.1 q hqA).2 T (hTc.trans hqc.symm)) hyT hyq
    have hF_split : F = (tc c y ∩ F) ∪ (pc A y ∩ F) := by
      ext i; simp only [mem_union, mem_inter]
      constructor
      · intro hi; rcases mem_union.mp (hFsub hi) with h | h
        · exact Or.inl ⟨h, hi⟩
        · exact Or.inr ⟨h, hi⟩
      · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
    have hF5 : (tc c y ∩ F).card + (pc A y ∩ F).card = 5 := by
      rw [← card_union_of_disjoint (htc_pc_disj.mono inter_subset_left inter_subset_left), ← hF_split, hF]
    have hpcF_eq : (pc A y ∩ F).card = (P.filter fun p => y ∈ p.1).card := by
      refine (card_bij (fun p _ => p.2) ?_ ?_ ?_).symm
      · intro p hp
        obtain ⟨hpP, hyp⟩ := mem_filter.mp hp
        obtain ⟨hpA, hpF, _⟩ := mem_filter.mp hpP
        exact mem_inter.mpr ⟨mem_pc.mpr ⟨p, hpA, hyp, rfl⟩, mem_sdiff.mpr ⟨mem_univ _, hpF⟩⟩
      · intro p hp q hq heq
        by_contra hne
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
        have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
        exact disjoint_left.mp ((hA.2 p hpA q hqA hne).2 heq) (mem_filter.mp hp).2 (mem_filter.mp hq).2
      · intro i hi
        obtain ⟨hip, hiF⟩ := mem_inter.mp hi
        obtain ⟨p, hpA, hyp, rfl⟩ := mem_pc.mp hip
        exact ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, (mem_sdiff.mp hiF).2, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, rfl⟩
    have hac_ge : (pc A y ∩ F).card ≤ ac A y := by
      calc (pc A y ∩ F).card ≤ (pc A y).card := card_le_card inter_subset_left
        _ ≤ ac A y := card_image_le
    have htcU_ge : (if y ∈ T₁.1 then 1 else 0) + (if y ∈ T₂.1 then 1 else 0) ≤ (tc c y ∩ used c A x).card := by
      have h1 : ({j₁, j₂} : Finset I).filter (fun j => j ∈ tc c y) ⊆ tc c y ∩ used c A x := fun j hj => by
        obtain ⟨hj12, hjtc⟩ := mem_filter.mp hj
        exact mem_inter.mpr ⟨hjtc, husedx_eq ▸ hj12⟩
      have hle := card_le_card h1
      have h2 : (if y ∈ T₁.1 then 1 else 0) + (if y ∈ T₂.1 then 1 else 0) ≤
          (({j₁, j₂} : Finset I).filter fun j => j ∈ tc c y).card := by
        rw [filter_insert, filter_singleton]
        by_cases hy1 : y ∈ T₁.1 <;> by_cases hy2 : y ∈ T₂.1
        · have hm1 : j₁ ∈ tc c y := mem_tc.mpr ⟨T₁, hy1, hT₁c⟩
          have hm2 : j₂ ∈ tc c y := mem_tc.mpr ⟨T₂, hy2, hT₂c⟩
          simp [hy1, hy2, hm1, hm2, hj12]
        · have hm1 : j₁ ∈ tc c y := mem_tc.mpr ⟨T₁, hy1, hT₁c⟩
          simp only [hy1, hy2, ite_true, ite_false, hm1]; split_ifs <;> simp [hj12]
        · have hm2 : j₂ ∈ tc c y := mem_tc.mpr ⟨T₂, hy2, hT₂c⟩
          simp only [hy1, hy2, ite_true, ite_false, hm2]; split_ifs <;> simp [hj12]
        · simp [hy1, hy2]
      exact h2.trans hle
    have htd_ge : (tc c y ∩ F).card + ((if y ∈ T₁.1 then 1 else 0) + (if y ∈ T₂.1 then 1 else 0)) ≤ td M y := by
      have hdisj : Disjoint (tc c y ∩ F) (tc c y ∩ used c A x) :=
        disjoint_left.mpr fun i h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hle := card_le_card (union_subset inter_subset_left inter_subset_left :
        (tc c y ∩ F) ∪ (tc c y ∩ used c A x) ⊆ tc c y)
      rw [card_union_of_disjoint hdisj, tc_card hc] at hle; omega
    have hrdeg_ge : 1 + (nb E y ∩ Z).card ≤ rdeg M A y := by
      have hxEy : x ∈ nb E y := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hy)
      have hxZ : x ∉ Z := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_self _ _)
      have hsub : insert x (nb E y ∩ Z) ⊆ nb E y := insert_subset_iff.mpr ⟨hxEy, inter_subset_left⟩
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (fun h => hxZ (mem_inter.mp h).2), nb_card hrem2] at hle
      change (nb E y ∩ Z).card + 1 ≤ rdeg M A y at hle; omega
    have hbv := d_bound hM y
    have hsp := residual_split hA y
    omega
  have hcross_td0 : (∑ z ∈ Z, (nb E z ∩ Y).card) + 2 * ((T₁.1 ∩ Y).card + (T₂.1 ∩ Y).card) ≤ P.card := by
    have hsum := sum_le_sum hcross_y
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib] at hsum
    have h1 : ∑ y ∈ Y, (nb E y ∩ Z).card = ∑ z ∈ Z, (nb E z ∩ Y).card := by
      have hs1 := sum_inter_incidence Y (nb E) Z
      have heq (z : V) : Y.filter (fun y => z ∈ nb E y) = nb E z ∩ Y := by
        ext y; simp only [mem_filter, mem_inter, mem_nb, Finset.pair_comm y z]; tauto
      rw [hs1]; exact sum_congr rfl fun z _ => by rw [heq]
    have h2 : ∑ y ∈ Y, (if y ∈ T₁.1 then 1 else 0) = (T₁.1 ∩ Y).card := by
      rw [sum_boole, filter_mem_eq_inter, inter_comm]; simp
    have h3 : ∑ y ∈ Y, (if y ∈ T₂.1 then 1 else 0) = (T₂.1 ∩ Y).card := by
      rw [sum_boole, filter_mem_eq_inter, inter_comm]; simp
    have h4 : ∑ y ∈ Y, (P.filter fun p => y ∈ p.1).card = P.card := by
      rw [← sum_inter_incidence P Prod.fst Y]
      calc ∑ p ∈ P, (p.1 ∩ Y).card = ∑ _p ∈ P, 1 := by
            refine sum_congr rfl fun p hp => ?_
            obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
            have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
            have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
            rw [eq, card_singleton]
        _ = P.card := by simp
    rw [h1, h2, h3, h4] at hsum; exact hsum
  -- Lower bounds on (nb E z ∩ Y).card for z ∈ Z
  have hnb_split (z : V) (hzW : z ∈ W) : (nb E z ∩ Y).card + (nb E z ∩ W).card = rdeg M A z := by
    have hdisj : Disjoint (nb E z ∩ Y) (nb E z ∩ W) :=
      disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
    have hun : (nb E z ∩ Y) ∪ (nb E z ∩ W) = nb E z := by
      ext w; simp only [mem_union, mem_inter, W, mem_sdiff, mem_univ, true_and, mem_insert, not_or]
      constructor
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      · intro hw
        by_cases hwy : w ∈ Y
        · exact Or.inl ⟨hw, hwy⟩
        · have hwx : w ≠ x := fun e => by
            subst e
            have hzx : ({w, z} : B) ∈ E := by rw [Finset.pair_comm]; exact mem_nb.mp hw
            exact (mem_sdiff.mp hzW).2 (mem_insert_of_mem (mem_nb.mpr hzx))
          exact Or.inr ⟨hw, hwx, hwy⟩
    rw [← card_union_of_disjoint hdisj, hun, nb_card hrem2]; rfl
  have hZ_le5 : Z.card ≤ 5 := (card_le_card (filter_subset _ W)).trans hW.le
  have hdegY_ge2 (z : V) (hz : z ∈ Z) (hp2 : 2 ≤ (pz z).card) : Z.card ≤ (nb E z ∩ Y).card := by
    have hzW := (mem_filter.mp hz).1
    have hsub : nb E z ∩ W ⊆ W \ Z := by
      intro w hw
      obtain ⟨hwE, hwW⟩ := mem_inter.mp hw
      refine mem_sdiff.mpr ⟨hwW, fun hwZ => ?_⟩
      have hzz := z_edge_pz_eq_one_ac2 hL hM hd hno6 hc hA hmin hrx (by omega) hzW hwW (mem_nb.mp hwE)
        (by change 1 ≤ (pz z).card; omega) (by change 1 ≤ (pz w).card; exact (mem_filter.mp hwZ).2)
      change (pz z).card = 1 ∧ _ at hzz
      omega
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (filter_subset _ W), hW] at hle
    change (nb E z ∩ W).card ≤ 5 - Z.card at hle
    have hsp := hnb_split z hzW
    have hr5 := (hz_props z hz).2.2.2.2.1
    omega
  have hdegY_ge1 (z : V) (hz : z ∈ Z) : 1 ≤ (nb E z ∩ Y).card := by
    have hzW := (mem_filter.mp hz).1
    have hsub : nb E z ∩ W ⊆ W.erase z := fun w hw =>
      mem_erase.mpr ⟨fun e => by
        subst e; have hc2 := hrem2 _ (mem_nb.mp (mem_inter.mp hw).1); simp at hc2,
        (mem_inter.mp hw).2⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem hzW, hW] at hle
    have hsp := hnb_split z hzW
    have hr5 := (hz_props z hz).2.2.2.2.1
    omega
  -- Case split on Z.card
  by_cases hZ_le1 : Z.card ≤ 1
  · have hP_le3 : P.card ≤ 3 := by
      rw [hP_sum]
      calc ∑ z ∈ Z, (pz z).card ≤ ∑ _z ∈ Z, 3 := sum_le_sum fun z hz => by have := hz_props z hz; omega
        _ = Z.card * 3 := by simp
        _ ≤ 3 := by omega
    omega
  by_cases hZ_ge4 : 4 ≤ Z.card
  · have hex2 : ∃ z₀ ∈ Z, 2 ≤ (pz z₀).card := by
      by_contra! hall1
      have hP_le5 : P.card ≤ 5 := by
        rw [hP_sum]
        calc ∑ z ∈ Z, (pz z).card ≤ ∑ _z ∈ Z, 1 := sum_le_sum fun z hz => by have := hall1 z hz; omega
          _ = Z.card := by simp
          _ ≤ 5 := hZ_le5
      omega
    obtain ⟨z₀, hz₀, hpz₀⟩ := hex2
    have hpt (z : V) (hz : z ∈ Z) : (pz z).card ≤ (nb E z ∩ Y).card := by
      by_cases h2 : 2 ≤ (pz z).card
      · have := hdegY_ge2 z hz h2; have := hz_props z hz; omega
      · have := hdegY_ge1 z hz; have := hz_props z hz; omega
    have hlt : (pz z₀).card < (nb E z₀ ∩ Y).card := by
      have := hdegY_ge2 z₀ hz₀ hpz₀; have := hz_props z₀ hz₀; omega
    have hsum_gt : P.card < ∑ z ∈ Z, (nb E z ∩ Y).card := by
      rw [hP_sum]; exact sum_lt_sum hpt ⟨z₀, hz₀, hlt⟩
    omega
  by_cases hZ3 : Z.card = 3
  · by_cases hex1 : ∃ z₁ ∈ Z, (pz z₁).card = 1
    · obtain ⟨z₁, hz₁, hpz₁⟩ := hex1
      have hex2 : ∃ z₂ ∈ Z, 2 ≤ (pz z₂).card := by
        by_contra! hall1
        have : P.card ≤ 3 := by
          rw [hP_sum]
          calc ∑ z ∈ Z, (pz z).card ≤ ∑ _z ∈ Z, 1 := sum_le_sum fun z hz => by have := hall1 z hz; omega
            _ = Z.card := by simp
            _ = 3 := hZ3
        omega
      obtain ⟨z₂, hz₂, hpz₂⟩ := hex2
      have hdeg1_ge2 : 2 ≤ (nb E z₁ ∩ Y).card := by
        have hz₁W := (mem_filter.mp hz₁).1
        have hz₂W := (mem_filter.mp hz₂).1
        have h12 : z₁ ≠ z₂ := fun e => by rw [e] at hpz₁; omega
        have hnot2 : z₂ ∉ nb E z₁ ∩ W := fun h => by
          have hzz := z_edge_pz_eq_one_ac2 hL hM hd hno6 hc hA hmin hrx (by omega) hz₁W hz₂W
            (mem_nb.mp (mem_inter.mp h).1) (by change 1 ≤ (pz z₁).card; omega) (by change 1 ≤ (pz z₂).card; omega)
          have h2 := hzz.2.1; change (pz z₂).card = 1 at h2
          omega
        have hsub : nb E z₁ ∩ W ⊆ (W.erase z₁).erase z₂ := fun w hw =>
          mem_erase.mpr ⟨fun e => hnot2 (e ▸ hw),
            mem_erase.mpr ⟨fun e => by subst e; have hc2 := hrem2 _ (mem_nb.mp (mem_inter.mp hw).1); simp at hc2,
              (mem_inter.mp hw).2⟩⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hz₂W⟩), card_erase_of_mem hz₁W, hW] at hle
        have hsp := hnb_split z₁ hz₁W
        have hr5 := (hz_props z₁ hz₁).2.2.2.2.1
        omega
      have hpt (z : V) (hz : z ∈ Z) : (pz z).card ≤ (nb E z ∩ Y).card := by
        by_cases h2 : 2 ≤ (pz z).card
        · have := hdegY_ge2 z hz h2; have := hz_props z hz; omega
        · have := hdegY_ge1 z hz; have := hz_props z hz; omega
      have hsum_gt : P.card < ∑ z ∈ Z, (nb E z ∩ Y).card := by
        rw [hP_sum]; exact sum_lt_sum hpt ⟨z₁, hz₁, by omega⟩
      omega
    · -- Every z ∈ Z has (pz z).card ≥ 2, so (nb E z ∩ Y).card ≥ 3 ≥ (pz z).card
      have hall2 : ∀ z ∈ Z, 2 ≤ (pz z).card := fun z hz => by
        have h1 := (hz_props z hz).2.1
        by_contra hlt; exact hex1 ⟨z, hz, by omega⟩
      have hpt (z : V) (hz : z ∈ Z) : (pz z).card ≤ (nb E z ∩ Y).card := by
        have := hdegY_ge2 z hz (hall2 z hz); have := hz_props z hz; omega
      have hsum_ge : P.card ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
        rw [hP_sum]; exact sum_le_sum hpt
      have hT1Y0 : (T₁.1 ∩ Y).card = 0 := by omega
      have hT2Y0 : (T₂.1 ∩ Y).card = 0 := by omega
      have hall_eq : ∀ z ∈ Z, (pz z).card = 3 ∧ (nb E z ∩ Y).card = 3 ∧ (nb E z ∩ W).card = 2 := by
        intro z hz
        have hle3 : (pz z).card ≤ 3 := by have := hz_props z hz; omega
        have hge3 : 3 ≤ (nb E z ∩ Y).card := hZ3 ▸ hdegY_ge2 z hz (hall2 z hz)
        have heq_pt : (pz z).card = (nb E z ∩ Y).card := by
          by_contra hne
          have hlt : (pz z).card < (nb E z ∩ Y).card := by omega
          have hgt : P.card < ∑ w ∈ Z, (nb E w ∩ Y).card := by rw [hP_sum]; exact sum_lt_sum hpt ⟨z, hz, hlt⟩
          omega
        have hzW := (mem_filter.mp hz).1
        have hsp := hnb_split z hzW
        have hsub : nb E z ∩ W ⊆ W \ Z := fun w hw => by
          obtain ⟨hwE, hwW⟩ := mem_inter.mp hw
          refine mem_sdiff.mpr ⟨hwW, fun hwZ => ?_⟩
          have hzz := z_edge_pz_eq_one_ac2 hL hM hd hno6 hc hA hmin hrx (by omega) hzW hwW (mem_nb.mp hwE)
            (by change 1 ≤ (pz z).card; have := hall2 z hz; omega) (mem_filter.mp hwZ).2
          have h1 := hzz.1; change (pz z).card = 1 at h1; have := hall2 z hz; omega
        have hle2 := card_le_card hsub
        rw [card_sdiff_of_subset (filter_subset _ W), hW, hZ3] at hle2
        have hr5 := (hz_props z hz).2.2.2.2.1
        omega
      have ha₁nZ : a₁ ∉ Z := fun h => by
        have hle2 := hpa_le2 a₁ p₁ hp₁A hxp₁ (by simp [hp₁1]) (by simp [husedx_eq, j₁]) h
        have := (hall_eq a₁ h).1; omega
      have ha₂nZ : a₂ ∉ Z := fun h => by
        have hle2 := hpa_le2 a₂ p₂ hp₂A hxp₂ (by simp [hp₂1]) (by simp [husedx_eq, j₂]) h
        have := (hall_eq a₂ h).1; omega
      have hWZeq : W \ Z = {a₁, a₂} := by
        apply (eq_of_subset_of_card_le _ _).symm
        · intro w hw; rcases (show w = a₁ ∨ w = a₂ by simpa using hw) with rfl | rfl
          · exact mem_sdiff.mpr ⟨ha₁W, ha₁nZ⟩
          · exact mem_sdiff.mpr ⟨ha₂W, ha₂nZ⟩
        · rw [card_sdiff_of_subset (filter_subset _ W), hW, hZ3, card_pair ha12]
      have hedge_a (z : V) (hz : z ∈ Z) : ({z, a₁} : B) ∈ E ∧ ({z, a₂} : B) ∈ E := by
        have hzW := (mem_filter.mp hz).1
        have hsub : nb E z ∩ W ⊆ W \ Z := fun w hw => by
          obtain ⟨hwE, hwW⟩ := mem_inter.mp hw
          refine mem_sdiff.mpr ⟨hwW, fun hwZ => ?_⟩
          have hzz := z_edge_pz_eq_one_ac2 hL hM hd hno6 hc hA hmin hrx (by omega) hzW hwW (mem_nb.mp hwE)
            (by change 1 ≤ (pz z).card; have := hall2 z hz; omega) (mem_filter.mp hwZ).2
          have h1 := hzz.1; change (pz z).card = 1 at h1; have := hall2 z hz; omega
        have heq : nb E z ∩ W = W \ Z := eq_of_subset_of_card_le hsub (by
          rw [card_sdiff_of_subset (filter_subset _ W), hW, hZ3, (hall_eq z hz).2.2])
        rw [hWZeq] at heq
        have h1 : a₁ ∈ nb E z ∩ W := heq ▸ mem_insert_self _ _
        have h2 : a₂ ∈ nb E z ∩ W := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        exact ⟨mem_nb.mp (mem_inter.mp h1).1, mem_nb.mp (mem_inter.mp h2).1⟩
      have hT_eq_Z (T : ↑(Triples M)) (hxT : x ∉ T.1) (hTY0 : (T.1 ∩ Y).card = 0)
          (a b : V) (haT : a ∉ T.1) (hWZ : W \ Z = {a, b}) (hbE : ∀ z ∈ Z, ({z, b} : B) ∈ E) :
          T.1 = Z := by
        have hTW : T.1 ⊆ W := fun v hv => mem_sdiff.mpr ⟨mem_univ _, by
          simp only [mem_insert, not_or]
          exact ⟨fun e => hxT (e ▸ hv), fun hvY => by
            have hpos : 0 < (T.1 ∩ Y).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hvY⟩⟩
            omega⟩⟩
        have hbT : b ∉ T.1 := by
          intro hb
          have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
          have hne : (T.1 \ {b}).Nonempty := card_pos.mp (by
            have h1 := card_sdiff_add_card_inter T.1 {b}
            have h2 : (T.1 ∩ {b}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
            omega)
          obtain ⟨z, hz⟩ := hne
          obtain ⟨hzT, hzb⟩ := mem_sdiff.mp hz
          have hzZ : z ∈ Z := by
            by_contra hnZ
            have hm : z ∈ W \ Z := mem_sdiff.mpr ⟨hTW hzT, hnZ⟩
            rw [hWZ] at hm
            rcases (show z = a ∨ z = b by simpa using hm) with rfl | rfl
            · exact haT hzT
            · exact hzb (mem_singleton_self _)
          have hzb_ne : z ≠ b := fun e => hzb (e ▸ mem_singleton_self _)
          exact lin_disj_pair_triple hL hM hzb_ne hzT hb (mem_sdiff.mp (hbE z hzZ)).1
        have hTZ : T.1 ⊆ Z := fun v hv => by
          by_contra hnZ
          have hm : v ∈ W \ Z := mem_sdiff.mpr ⟨hTW hv, hnZ⟩
          rw [hWZ] at hm
          rcases (show v = a ∨ v = b by simpa using hm) with rfl | rfl
          · exact haT hv
          · exact hbT hv
        exact eq_of_subset_of_card_le hTZ (by rw [hZ3]; exact (mem_filter.mp T.2).2)
      have hT1Z := hT_eq_Z T₁ hxT₁ hT1Y0 a₁ a₂ ha₁T₁ hWZeq (fun z hz => (hedge_a z hz).2)
      have hT2Z := hT_eq_Z T₂ hxT₂ hT2Y0 a₂ a₁ ha₂T₂ (by rw [hWZeq, Finset.pair_comm]) (fun z hz => (hedge_a z hz).1)
      exact hT12 (Subtype.ext (hT1Z.trans hT2Z.symm))
  · -- Z.card = 2
    have hZ2 : Z.card = 2 := by omega
    have hP_le6 : P.card ≤ 6 := by
      rw [hP_sum]
      calc ∑ z ∈ Z, (pz z).card ≤ ∑ _z ∈ Z, 3 := sum_le_sum fun z hz => by have := hz_props z hz; omega
        _ = Z.card * 3 := by simp
        _ = 6 := by rw [hZ2]
    have hP6 : P.card = 6 := by omega
    have hR11 : R.card = 11 := by omega
    have hall3 : ∀ z ∈ Z, (pz z).card = 3 ∧ rdeg M A z = 5 ∧ ac A z = 3 ∧ td M z ≤ 1 := by
      intro z hz
      have h3 : (pz z).card = 3 := by
        by_contra hne
        have hle2 : (pz z).card ≤ 2 := by have := hz_props z hz; omega
        have hlt : ∑ w ∈ Z, (pz w).card < ∑ _w ∈ Z, 3 :=
          sum_lt_sum (fun w hw => by have := hz_props w hw; omega) ⟨z, hz, by omega⟩
        simp only [sum_const, smul_eq_mul, hZ2] at hlt
        omega
      have hzp := hz_props z hz
      have hsp := residual_split hA z
      have hdz := hd z
      have hbv := d_bound hM z
      exact ⟨h3, by omega, by omega, by omega⟩
    -- ∑_{T ∈ R} |T ∩ W| ≥ 9
    have hRW_ge9 : 9 ≤ ∑ T ∈ R, (T.1 ∩ W).card := by
      obtain ⟨_, hch, _⟩ := used_cover_stats hL hM x Y hfull
      rw [hY, show Nat.choose 6 2 = 15 by decide] at hch
      have hlinR (b : ↑(Triples M)) : 2 * (b.1 ∩ Y).card ≤ (b.1 ∩ Y).card.choose 2 + 3 := by
        have hb : (b.1 ∩ Y).card ≤ 6 := (card_le_card inter_subset_right).trans hY.le
        interval_cases (b.1 ∩ Y).card <;> decide
      have hRY_ub : ∑ T ∈ R, (T.1 ∩ Y).card ≤ 24 := by
        have htot := sum_le_sum (fun b (_ : b ∈ R) => hlinR b)
        rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hR11] at htot
        change ∑ T ∈ R, (T.1 ∩ Y).card.choose 2 ≤ 15 at hch
        omega
      have hT_split (T : ↑(Triples M)) : (T.1 ∩ Y).card + (T.1 ∩ W).card = T.1.card := by
        have hxT : x ∉ T.1 := fun hx => by
          have : 0 < td M x := by
            rw [← ti_card]; exact card_pos.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hx⟩⟩
          omega
        have hdisj : Disjoint (T.1 ∩ Y) (T.1 ∩ W) :=
          disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
        have hun : (T.1 ∩ Y) ∪ (T.1 ∩ W) = T.1 := by
          ext w; simp only [mem_union, mem_inter, W, mem_sdiff, mem_univ, true_and, mem_insert, not_or]
          constructor
          · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
          · intro hw
            by_cases hwy : w ∈ Y
            · exact Or.inl ⟨hw, hwy⟩
            · exact Or.inr ⟨hw, fun e => hxT (e ▸ hw), hwy⟩
        rw [← card_union_of_disjoint hdisj, hun]
      have hsum_all : 33 ≤ ∑ T ∈ R, (T.1 ∩ Y).card + ∑ T ∈ R, (T.1 ∩ W).card := by
        rw [← sum_add_distrib]
        calc 33 = ∑ _T ∈ R, 3 := by rw [sum_const, smul_eq_mul, hR11]
          _ ≤ ∑ T ∈ R, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
          _ = ∑ T ∈ R, ((T.1 ∩ Y).card + (T.1 ∩ W).card) := sum_congr rfl fun T _ => (hT_split T).symm
      omega
    -- ∑_{w ∈ W \ Z} td M w ≥ 13 - (|T₁ ∩ Y| + |T₂ ∩ Y|)
    have hT_split_U (T : ↑(Triples M)) (hxT : x ∉ T.1) : 3 ≤ (T.1 ∩ Y).card + (T.1 ∩ W).card := by
      have hdisj : Disjoint (T.1 ∩ Y) (T.1 ∩ W) :=
        disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
      have hun : (T.1 ∩ Y) ∪ (T.1 ∩ W) = T.1 := by
        ext w; simp only [mem_union, mem_inter, W, mem_sdiff, mem_univ, true_and, mem_insert, not_or]
        constructor
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
        · intro hw
          by_cases hwy : w ∈ Y
          · exact Or.inl ⟨hw, hwy⟩
          · exact Or.inr ⟨hw, fun e => hxT (e ▸ hw), hwy⟩
      rw [← card_union_of_disjoint hdisj, hun]; exact (mem_filter.mp T.2).2
    have htdW_ge : 15 ≤ (∑ w ∈ W, td M w) + ((T₁.1 ∩ Y).card + (T₂.1 ∩ Y).card) := by
      have hdisj : Disjoint R {T₁, T₂} := disjoint_left.mpr fun T hTR hT12m => by
        have hnot := (mem_filter.mp hTR).2
        rcases (show T = T₁ ∨ T = T₂ by simpa using hT12m) with rfl | rfl
        · exact hnot (by simp [husedx_eq, hT₁c])
        · exact hnot (by simp [husedx_eq, hT₂c])
      have hsub : R ∪ {T₁, T₂} ⊆ (Triples M).attach := union_subset (filter_subset _ _) (fun _ _ => mem_attach _ _)
      have hsum_td : ∑ w ∈ W, td M w = ∑ T ∈ (Triples M).attach, (T.1 ∩ W).card := by
        rw [sum_inter_incidence (Triples M).attach Subtype.val W]
        exact sum_congr rfl fun w _ => (ti_card w).symm
      have hle : ∑ T ∈ R ∪ {T₁, T₂}, (T.1 ∩ W).card ≤ ∑ T ∈ (Triples M).attach, (T.1 ∩ W).card :=
        sum_le_sum_of_subset hsub
      rw [← hsum_td, sum_union hdisj, sum_pair hT12] at hle
      have h1 := hT_split_U T₁ hxT₁; have h2 := hT_split_U T₂ hxT₂
      omega
    have htdZ_le2 : ∑ z ∈ Z, td M z ≤ 2 := by
      calc ∑ z ∈ Z, td M z ≤ ∑ _z ∈ Z, 1 := sum_le_sum fun z hz => (hall3 z hz).2.2.2
        _ = Z.card := by simp
        _ = 2 := hZ2
    have htdWZ_ge : 13 ≤ (∑ w ∈ W \ Z, td M w) + ((T₁.1 ∩ Y).card + (T₂.1 ∩ Y).card) := by
      have hsp := sum_sdiff (filter_subset (fun z => 1 ≤ (pz z).card) W) (f := td M)
      change ∑ w ∈ W \ Z, td M w + ∑ z ∈ Z, td M z = ∑ w ∈ W, td M w at hsp
      omega
    -- For every w ∈ W \ Z: td M w + (nb E w ∩ Z).card ≤ 5
    have htd_deg_le5 (w : V) (hw : w ∈ W \ Z) : td M w + (nb E w ∩ Z).card ≤ 5 := by
      by_cases h0 : (nb E w ∩ Z).card = 0
      · have hbv := d_bound hM w; omega
      · obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (nb E w ∩ Z).card)
        obtain ⟨hzE, hzZ⟩ := mem_inter.mp hz
        have hxw : x ≠ w := fun e => (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (by simp [e])
        have hzw : ({z, w} : B) ∈ E := by rw [Finset.pair_comm]; exact mem_nb.mp hzE
        have hz3 := hall3 z hzZ
        have hlb := (edge_used_inter_lb hA hmin hrx hxw hzw).2 hz3.2.1 (fun p hp => by
          obtain ⟨y, hy, z', hz'W, he, _⟩ := hblock p (mem_filter.mp hp).1
          have hzY : z ∉ Y := fun h => (mem_sdiff.mp (mem_filter.mp hzZ).1).2 (mem_insert_of_mem h)
          have hzz' : z = z' := by
            have hzp := (mem_filter.mp hp).2; rw [he] at hzp
            exact (show z = y ∨ z = z' by simpa using hzp).resolve_left (fun e => hzY (e ▸ hy))
          exact ⟨y, hy, hzz' ▸ he⟩)
        have huz4 := used_card_le_four_of_rdeg_ge_five hM hd hc hA (by omega : 5 ≤ rdeg M A z)
        change 7 + (pz z).card + (used c A z ∩ used c A w ∩ used c A x).card ≤ (used c A z).card + (used c A w).card at hlb
        have huw6 : 6 ≤ (used c A w).card := by omega
        rw [used_card hc hA] at huw6
        have hbv := d_bound hM w
        have hsp := residual_split hA w
        have hrdeg_ge : (nb E w ∩ Z).card ≤ rdeg M A w := by
          change (nb E w ∩ Z).card ≤ PairDegree E w
          rw [← nb_card hrem2]; exact card_le_card inter_subset_left
        omega
    have hsum_le15 : (∑ w ∈ W \ Z, td M w) + (∑ w ∈ W \ Z, (nb E w ∩ Z).card) ≤ 15 := by
      rw [← sum_add_distrib]
      calc ∑ w ∈ W \ Z, (td M w + (nb E w ∩ Z).card) ≤ ∑ _w ∈ W \ Z, 5 := sum_le_sum htd_deg_le5
        _ = (W \ Z).card * 5 := by simp
        _ = 15 := by rw [card_sdiff_of_subset (filter_subset _ W), hW, hZ2]
    -- ∑_{w ∈ W \ Z} (nb E w ∩ Z).card = ∑_{z ∈ Z} (nb E z ∩ W).card ≥ 10 - ∑_{z ∈ Z} (nb E z ∩ Y).card
    have hdeg_WZ_eq : ∑ w ∈ W \ Z, (nb E w ∩ Z).card = ∑ z ∈ Z, (nb E z ∩ W).card := by
      have h1 : ∑ w ∈ W \ Z, (nb E w ∩ Z).card = ∑ z ∈ Z, (nb E z ∩ (W \ Z)).card := by
        rw [sum_inter_incidence (W \ Z) (nb E) Z]
        refine sum_congr rfl fun z _ => ?_
        congr 1; ext w; simp only [mem_filter, mem_inter, mem_nb, Finset.pair_comm]; tauto
      rw [h1]
      refine sum_congr rfl fun z hz => ?_
      congr 1; ext w
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hwE, hwW, _⟩; exact ⟨hwE, hwW⟩
      · rintro ⟨hwE, hwW⟩
        refine ⟨hwE, hwW, fun hwZ => ?_⟩
        have hzz := z_edge_pz_eq_one_ac2 hL hM hd hno6 hc hA hmin hrx (by omega)
          (mem_filter.mp hz).1 hwW (mem_nb.mp hwE) (by change 1 ≤ (pz z).card; have := (hall3 z hz).1; omega) (mem_filter.mp hwZ).2
        have h1z := hzz.1; change (pz z).card = 1 at h1z
        have := (hall3 z hz).1; omega
    have hdegW_ge : 10 ≤ (∑ z ∈ Z, (nb E z ∩ Y).card) + (∑ z ∈ Z, (nb E z ∩ W).card) := by
      rw [← sum_add_distrib]
      exact le_of_eq (calc 10 = ∑ _z ∈ Z, 5 := by rw [sum_const, smul_eq_mul, hZ2]
        _ = ∑ z ∈ Z, rdeg M A z := sum_congr rfl fun z hz => (hall3 z hz).2.1.symm
        _ = ∑ z ∈ Z, ((nb E z ∩ Y).card + (nb E z ∩ W).card) :=
          sum_congr rfl fun z hz => (hnb_split z (mem_filter.mp hz).1).symm)
    omega

-- ============================================================
-- Section 3: Bridge helpers & td M x = 1 case (via Td1Decide)
-- ============================================================

lemma quad_budget_M {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    2 * (Triples M).card + 3 * (M.filter fun b => b.card = 4).card ≤ 30 := by
  have hb := QuadFrame.budget hL
  have hb' : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by
    convert hb using 2
  have h1 : (Triples M).card ≤ (large L).card := card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  have h2 : (M.filter fun b => b.card = 4).card ≤ (L.filter fun b => b.card = 4).card :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  omega

lemma sum_csz_exists_ge3 {M : S} {c : Paint M 7} {F : Finset I}
    (hF : F.card = 4) (hsum : 9 ≤ ∑ i ∈ F, csz c i) :
    ∃ i ∈ F, 3 ≤ csz c i := by
  by_contra! hlt
  have hle : ∑ i ∈ F, csz c i ≤ 8 := by
    calc ∑ i ∈ F, csz c i ≤ ∑ _i ∈ F, 2 := sum_le_sum fun i hi => by have := hlt i hi; omega
      _ = F.card * 2 := by simp
      _ = 8 := by rw [hF]
  omega

lemma sum_csz_exists_two_eq3 {M : S} {c : Paint M 7} {F : Finset I}
    (hF : F.card = 4) (hsum : 10 ≤ ∑ i ∈ F, csz c i) (hub : ∀ i ∈ F, csz c i ≤ 3) :
    ∃ i₁ ∈ F, ∃ i₂ ∈ F, i₁ ≠ i₂ ∧ csz c i₁ = 3 ∧ csz c i₂ = 3 := by
  obtain ⟨i₁, hi₁, hge1⟩ := sum_csz_exists_ge3 (c := c) hF (by omega)
  have heq1 : csz c i₁ = 3 := by have := hub i₁ hi₁; omega
  have hrem : 7 ≤ ∑ i ∈ F.erase i₁, csz c i := by
    have hsp := add_sum_erase F (csz c) hi₁
    omega
  have hex2 : ∃ i₂ ∈ F.erase i₁, 3 ≤ csz c i₂ := by
    by_contra! hlt
    have hle : ∑ i ∈ F.erase i₁, csz c i ≤ 6 := by
      calc ∑ i ∈ F.erase i₁, csz c i ≤ ∑ _i ∈ F.erase i₁, 2 := sum_le_sum fun i hi => by have := hlt i hi; omega
        _ = (F.erase i₁).card * 2 := by simp
        _ = 6 := by rw [card_erase_of_mem hi₁, hF]
    omega
  obtain ⟨i₂, hi₂, hge2⟩ := hex2
  obtain ⟨hne, hi₂F⟩ := mem_erase.mp hi₂
  exact ⟨i₁, hi₁, i₂, hi₂F, hne.symm, heq1, by have := hub i₂ hi₂F; omega⟩

lemma mem_allB5 (m : Td1Decide.B5) : m ∈ Td1Decide.allB5 := by
  cases m with | mk b0 b1 b2 b3 b4 => cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

noncomputable def b5OfPred (v : Nat → V) (p : V → Prop) : Td1Decide.B5 :=
  ⟨decide (p (v 0)), decide (p (v 1)), decide (p (v 2)), decide (p (v 3)), decide (p (v 4))⟩

lemma decide_and_eq (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P && decide Q) = decide (P ∧ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma b5OfPred_get (v : Nat → V) (p : V → Prop) {w : Nat} (hw : w < 5) [Decidable (p (v w))] :
    (b5OfPred v p).get w = decide (p (v w)) := by
  by_cases h : p (v w)
  · rw [decide_eq_true h]
    match w, hw, h with
    | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h => simp [b5OfPred, Td1Decide.B5.get, h]
  · rw [decide_eq_false h]
    match w, hw, h with
    | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h => simp [b5OfPred, Td1Decide.B5.get, h]

lemma b5OfPred_cnt (v : Nat → V) (hv_inj : ∀ i < 5, ∀ j < 5, v i = v j → i = j)
    (W : B) (hW : W = {v 0, v 1, v 2, v 3, v 4}) (p : V → Prop) [DecidablePred p] :
    (b5OfPred v p).cnt = (W.filter p).card := by
  have heq : W.filter p = ((Finset.range 5).filter fun i => p (v i)).image v := by
    ext x; simp only [mem_filter, hW, mem_insert, mem_singleton, mem_image, mem_range]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hp⟩
      · exact ⟨0, ⟨by omega, hp⟩, rfl⟩
      · exact ⟨1, ⟨by omega, hp⟩, rfl⟩
      · exact ⟨2, ⟨by omega, hp⟩, rfl⟩
      · exact ⟨3, ⟨by omega, hp⟩, rfl⟩
      · exact ⟨4, ⟨by omega, hp⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
      refine ⟨?_, hp⟩
      match i, hi with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
      | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rw [heq, card_image_of_injOn (fun a ha b hb h => hv_inj a (mem_range.mp (mem_filter.mp ha).1) b (mem_range.mp (mem_filter.mp hb).1) h)]
  rw [Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [b5OfPred, Td1Decide.B5.cnt, Td1Decide.b2n]
  by_cases h0 : p (v 0) <;> by_cases h1 : p (v 1) <;> by_cases h2 : p (v 2) <;>
  by_cases h3 : p (v 3) <;> by_cases h4 : p (v 4) <;> simp [h0, h1, h2, h3, h4]

lemma b2n_dec {P : Prop} {d1 d2 : Decidable P} :
    Td1Decide.b2n (@decide P d1) = Td1Decide.b2n (@decide P d2) := by
  rw [Subsingleton.elim d1 d2]

lemma b5OfPred_ovCnt (v : Nat → V) (hv_inj : ∀ i < 5, ∀ j < 5, v i = v j → i = j)
    (W : B) (hW : W = {v 0, v 1, v 2, v 3, v 4}) (p q : V → Prop) [DecidablePred p] [DecidablePred q] :
    (b5OfPred v p).ovCnt (b5OfPred v q) = (W.filter fun x => p x ∧ q x).card := by
  have h1 : (b5OfPred v p).ovCnt (b5OfPred v q) = (b5OfPred v (fun x => p x ∧ q x)).cnt := by
    simp only [b5OfPred, Td1Decide.B5.ovCnt, Td1Decide.B5.cnt, decide_and_eq]
    repeat (first | exact b2n_dec | apply congrArg₂ (· + ·))
  rw [h1, b5OfPred_cnt v hv_inj W hW (fun x => p x ∧ q x)]

noncomputable def b10OfEdges (v : Nat → V) (E0 : S) : Td1Decide.B10 :=
  ⟨decide (({v 0, v 1} : B) ∈ E0), decide (({v 0, v 2} : B) ∈ E0), decide (({v 0, v 3} : B) ∈ E0),
   decide (({v 0, v 4} : B) ∈ E0), decide (({v 1, v 2} : B) ∈ E0), decide (({v 1, v 3} : B) ∈ E0),
   decide (({v 1, v 4} : B) ∈ E0), decide (({v 2, v 3} : B) ∈ E0), decide (({v 2, v 4} : B) ∈ E0),
   decide (({v 3, v 4} : B) ∈ E0)⟩

lemma b10OfEdges_get (v : Nat → V) (E0 : S) {idx i j : Nat}
    (hm : (idx, i, j) ∈ Td1Decide.pairs5) [Decidable (({v i, v j} : B) ∈ E0)] :
    (b10OfEdges v E0).get idx = decide (({v i, v j} : B) ∈ E0) := by
  simp only [Td1Decide.pairs5, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h <;>
    (rcases h with ⟨rfl, rfl, rfl⟩; simp only [b10OfEdges, Td1Decide.B10.get, decide_eq_decide])

lemma degB10_ofEdges (v : Nat → V) (hv_inj : ∀ i < 5, ∀ j < 5, v i = v j → i = j)
    (W : B) (hW : W = {v 0, v 1, v 2, v 3, v 4}) (E0 : S) (h2 : ∀ e ∈ E0, e.card = 2)
    {w : Nat} (hw : w < 5) :
    (Td1Decide.degB10 (b10OfEdges v E0)).get w = (nb E0 (v w) ∩ W).card := by
  have hnot_self (u : V) : ({u, u} : B) ∉ E0 := fun h => by
    have hc := h2 _ h; simp at hc
  have hfilter : nb E0 (v w) ∩ W = W.filter (fun u => ({v w, u} : B) ∈ E0) := by
    ext u; simp only [mem_inter, mem_nb, mem_filter]; tauto
  rw [hfilter, ← b5OfPred_cnt v hv_inj W hW (fun u => ({v w, u} : B) ∈ E0)]
  match w, hw with
  | 0, _ =>
    simp only [Td1Decide.degB10, b10OfEdges, b5OfPred, Td1Decide.V5.get, Td1Decide.B5.cnt,
      hnot_self, decide_false, show Td1Decide.b2n false = 0 from rfl, zero_add]
    repeat (first | exact b2n_dec | apply congrArg₂ (· + ·))
  | 1, _ =>
    simp only [Td1Decide.degB10, b10OfEdges, b5OfPred, Td1Decide.V5.get, Td1Decide.B5.cnt,
      hnot_self, decide_false, show Td1Decide.b2n false = 0 from rfl, add_zero,
      Finset.pair_comm (v 1) (v 0)]
    repeat (first | exact b2n_dec | apply congrArg₂ (· + ·))
  | 2, _ =>
    simp only [Td1Decide.degB10, b10OfEdges, b5OfPred, Td1Decide.V5.get, Td1Decide.B5.cnt,
      hnot_self, decide_false, show Td1Decide.b2n false = 0 from rfl, add_zero,
      Finset.pair_comm (v 2) (v 0), Finset.pair_comm (v 2) (v 1)]
    repeat (first | exact b2n_dec | apply congrArg₂ (· + ·))
  | 3, _ =>
    simp only [Td1Decide.degB10, b10OfEdges, b5OfPred, Td1Decide.V5.get, Td1Decide.B5.cnt,
      hnot_self, decide_false, show Td1Decide.b2n false = 0 from rfl, add_zero,
      Finset.pair_comm (v 3) (v 0), Finset.pair_comm (v 3) (v 1), Finset.pair_comm (v 3) (v 2)]
    repeat (first | exact b2n_dec | apply congrArg₂ (· + ·))
  | 4, _ =>
    simp only [Td1Decide.degB10, b10OfEdges, b5OfPred, Td1Decide.V5.get, Td1Decide.B5.cnt,
      hnot_self, decide_false, show Td1Decide.b2n false = 0 from rfl, add_zero,
      Finset.pair_comm (v 4) (v 0), Finset.pair_comm (v 4) (v 1), Finset.pair_comm (v 4) (v 2),
      Finset.pair_comm (v 4) (v 3)]
    repeat (first | exact b2n_dec | apply congrArg₂ (· + ·))

lemma aWcAt_ofEdges (v : Nat → V) (E0 : S) {w : Nat} (hw : w < 5) :
    Td1Decide.aWcAt (b10OfEdges v E0) w = true ↔
      ∃ j < 5, j ≠ w ∧ ({v w, v j} : B) ∈ E0 := by
  match w, hw with
  | 0, _ =>
    simp only [Td1Decide.aWcAt, b10OfEdges, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨1, by omega, by omega, h⟩
      · exact ⟨2, by omega, by omega, h⟩
      · exact ⟨3, by omega, by omega, h⟩
      · exact ⟨4, by omega, by omega, h⟩
    · rintro ⟨j, hj, hne, h⟩
      match j, hj with
      | 0, _ => exact absurd rfl hne
      | 1, _ => exact Or.inl (Or.inl (Or.inl h))
      | 2, _ => exact Or.inl (Or.inl (Or.inr h))
      | 3, _ => exact Or.inl (Or.inr h)
      | 4, _ => exact Or.inr h
  | 1, _ =>
    simp only [Td1Decide.aWcAt, b10OfEdges, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨0, by omega, by omega, by rw [Finset.pair_comm]; exact h⟩
      · exact ⟨2, by omega, by omega, h⟩
      · exact ⟨3, by omega, by omega, h⟩
      · exact ⟨4, by omega, by omega, h⟩
    · rintro ⟨j, hj, hne, h⟩
      match j, hj with
      | 0, _ => exact Or.inl (Or.inl (Or.inl (by rw [Finset.pair_comm]; exact h)))
      | 1, _ => exact absurd rfl hne
      | 2, _ => exact Or.inl (Or.inl (Or.inr h))
      | 3, _ => exact Or.inl (Or.inr h)
      | 4, _ => exact Or.inr h
  | 2, _ =>
    simp only [Td1Decide.aWcAt, b10OfEdges, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨0, by omega, by omega, by rw [Finset.pair_comm]; exact h⟩
      · exact ⟨1, by omega, by omega, by rw [Finset.pair_comm]; exact h⟩
      · exact ⟨3, by omega, by omega, h⟩
      · exact ⟨4, by omega, by omega, h⟩
    · rintro ⟨j, hj, hne, h⟩
      match j, hj with
      | 0, _ => exact Or.inl (Or.inl (Or.inl (by rw [Finset.pair_comm]; exact h)))
      | 1, _ => exact Or.inl (Or.inl (Or.inr (by rw [Finset.pair_comm]; exact h)))
      | 2, _ => exact absurd rfl hne
      | 3, _ => exact Or.inl (Or.inr h)
      | 4, _ => exact Or.inr h
  | 3, _ =>
    simp only [Td1Decide.aWcAt, b10OfEdges, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨0, by omega, by omega, by rw [Finset.pair_comm]; exact h⟩
      · exact ⟨1, by omega, by omega, by rw [Finset.pair_comm]; exact h⟩
      · exact ⟨2, by omega, by omega, by rw [Finset.pair_comm]; exact h⟩
      · exact ⟨4, by omega, by omega, h⟩
    · rintro ⟨j, hj, hne, h⟩
      match j, hj with
      | 0, _ => exact Or.inl (Or.inl (Or.inl (by rw [Finset.pair_comm]; exact h)))
      | 1, _ => exact Or.inl (Or.inl (Or.inr (by rw [Finset.pair_comm]; exact h)))
      | 2, _ => exact Or.inl (Or.inr (by rw [Finset.pair_comm]; exact h))
      | 3, _ => exact absurd rfl hne
      | 4, _ => exact Or.inr h
  | 4, _ =>
    simp only [Td1Decide.aWcAt, b10OfEdges, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨0, by omega, by omega, by rw [Finset.pair_comm]; exact h⟩
      · exact ⟨1, by omega, by omega, by rw [Finset.pair_comm]; exact h⟩
      · exact ⟨2, by omega, by omega, by rw [Finset.pair_comm]; exact h⟩
      · exact ⟨3, by omega, by omega, by rw [Finset.pair_comm]; exact h⟩
    · rintro ⟨j, hj, hne, h⟩
      match j, hj with
      | 0, _ => exact Or.inl (Or.inl (Or.inl (by rw [Finset.pair_comm]; exact h)))
      | 1, _ => exact Or.inl (Or.inl (Or.inr (by rw [Finset.pair_comm]; exact h)))
      | 2, _ => exact Or.inl (Or.inr (by rw [Finset.pair_comm]; exact h))
      | 3, _ => exact Or.inr (by rw [Finset.pair_comm]; exact h)
      | 4, _ => exact absurd rfl hne

lemma card_filter_triple {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (S0 : Finset α) :
    (S0 ∩ {a, b, c}).card =
      Td1Decide.b2n (decide (a ∈ S0)) + Td1Decide.b2n (decide (b ∈ S0)) + Td1Decide.b2n (decide (c ∈ S0)) := by
  have h1 : S0 ∩ {a, b, c} = ({a, b, c} : Finset α).filter (· ∈ S0) := by
    ext x; simp [and_comm]
  rw [h1, filter_insert, filter_insert, filter_singleton]
  by_cases ha : a ∈ S0 <;> by_cases hb : b ∈ S0 <;> by_cases hc : c ∈ S0 <;>
    simp [ha, hb, hc, hab, hac, hbc, Td1Decide.b2n]

lemma col_cov_eq {M : S} {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} (col : I) (Y W : B)
    (hpart : ∀ u : V, u = x ∨ u ∈ Y ∨ u ∈ W)
    (hdisj_YW : Disjoint Y W)
    (hcol_x_no_Y : ∀ y ∈ Y, (({x, y} : B), col) ∉ A)
    (oT : Option ↑(Triples M))
    (hoT : ∀ T, oT = some T → T ∈ (cblk c col).filter (fun T => x ∉ T.1))
    (hx_triples : ∀ T ∈ cblk c col, x ∈ T.1 → Disjoint T.1 Y) :
    let Ts := (cblk c col).filter (fun T => x ∉ T.1)
    let tY := oT.elim 0 (fun T => (T.1 ∩ Y).card)
    let ex := ∑ T ∈ oT.elim Ts (fun T => Ts.erase T), (T.1 ∩ Y).card
    let qY := (A.filter fun p => p.2 = col ∧ p.1 ⊆ Y).card
    let aYW := (W.filter fun w => ∃ y ∈ Y, (({y, w} : B), col) ∈ A).card
    (Y.filter fun y => col ∈ tc c y).card = tY + ex ∧
    (Y.filter fun y => col ∈ used c A y).card = tY + ex + 2 * qY + aYW := by
  intro Ts tY ex qY aYW
  have hTs_sum : ∑ T ∈ Ts, (T.1 ∩ Y).card = tY + ex := by
    cases oT with
    | none => simp [tY, ex]
    | some T =>
      have hTm : T ∈ Ts := hoT T rfl
      simp only [tY, ex]
      exact (add_sum_erase Ts (fun U : ↑(Triples M) => (U.1 ∩ Y).card) hTm).symm
  have htc_eq : Y.filter (fun y => col ∈ tc c y) = Ts.biUnion (fun T => T.1 ∩ Y) := by
    ext y; simp only [mem_filter, mem_biUnion, mem_inter, mem_tc, Ts, cblk, mem_attach, true_and]
    constructor
    · rintro ⟨hyY, T, hyT, hTc⟩
      have hxT : x ∉ T.1 := fun hx =>
        disjoint_left.mp (hx_triples T (mem_filter.mpr ⟨mem_attach _ _, hTc⟩) hx) hyT hyY
      exact ⟨T, ⟨hTc, hxT⟩, hyT, hyY⟩
    · rintro ⟨T, ⟨hTc, _⟩, hyT, hyY⟩
      exact ⟨hyY, T, hyT, hTc⟩
  have hTs_disj : (Ts : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1 ∩ Y) := by
    intro a ha b hb hab
    exact disjoint_left.mpr fun y hya hyb =>
      hc a b hab ⟨y, mem_inter.mpr ⟨(mem_inter.mp hya).1, (mem_inter.mp hyb).1⟩⟩
        ((mem_filter.mp (mem_filter.mp ha).1).2.trans (mem_filter.mp (mem_filter.mp hb).1).2.symm)
  have htc_card : (Y.filter fun y => col ∈ tc c y).card = tY + ex := by
    rw [htc_eq, card_biUnion hTs_disj, hTs_sum]
  refine ⟨htc_card, ?_⟩
  let Q := A.filter fun p => p.2 = col ∧ p.1 ⊆ Y
  let AYW := A.filter fun p => p.2 = col ∧ (p.1 ∩ Y).Nonempty ∧ (p.1 ∩ W).Nonempty
  have hpc_eq : Y.filter (fun y => col ∈ pc A y) =
      (Q.biUnion fun p => p.1) ∪ (AYW.biUnion fun p => p.1 ∩ Y) := by
    ext y; simp only [mem_filter, mem_union, mem_biUnion, mem_inter, mem_pc, Q, AYW]
    constructor
    · rintro ⟨hyY, p, hpA, hyp, hpc⟩
      obtain ⟨u, huy, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
      rcases hpart u with rfl | huY | huW
      · exfalso
        have hp' : (({u, y} : B), col) ∈ A := by
          rw [Finset.pair_comm, ← hpeq, ← hpc]; exact hpA
        exact hcol_x_no_Y y hyY hp'
      · left
        refine ⟨p, ⟨hpA, hpc, ?_⟩, hyp⟩
        intro z hz; rw [hpeq] at hz
        rcases (show z = y ∨ z = u by simpa using hz) with rfl | rfl <;> assumption
      · right
        exact ⟨p, ⟨hpA, hpc, ⟨y, mem_inter.mpr ⟨hyp, hyY⟩⟩, ⟨u, mem_inter.mpr ⟨by simp [hpeq], huW⟩⟩⟩, hyp, hyY⟩
    · rintro (⟨p, ⟨hpA, hpc, hpY⟩, hyp⟩ | ⟨p, ⟨hpA, hpc, _, _⟩, hyp, hyY⟩)
      · exact ⟨hpY hyp, p, hpA, hyp, hpc⟩
      · exact ⟨hyY, p, hpA, hyp, hpc⟩
  have hQ_disj : (Q : Set Entry).PairwiseDisjoint Prod.fst := fun a ha b hb hab =>
    (hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab).2
      ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)
  have hQ_card : (Q.biUnion Prod.fst).card = 2 * qY := by
    rw [card_biUnion hQ_disj]
    calc ∑ p ∈ Q, p.1.card = ∑ _p ∈ Q, 2 := sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1
      _ = 2 * qY := by simp [qY, Q, mul_comm]
  have hAYW_disj : (AYW : Set Entry).PairwiseDisjoint (fun p => p.1 ∩ Y) := fun a ha b hb hab =>
    ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab).2
      ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)).mono inter_subset_left inter_subset_left
  have hAYW_pt (p : Entry) (hp : p ∈ AYW) :
      ∃ y ∈ Y, ∃ w ∈ W, p.1 = {y, w} ∧ p.1 ∩ Y = {y} := by
    obtain ⟨hpA, _, ⟨y, hy⟩, ⟨w, hw⟩⟩ := mem_filter.mp hp
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
    obtain ⟨hwp, hwW⟩ := mem_inter.mp hw
    have hyw : y ≠ w := fun e => disjoint_left.mp hdisj_YW hyY (e ▸ hwW)
    obtain ⟨u, huy, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have huw : u = w := by
      rw [hpeq] at hwp
      exact (show w = y ∨ w = u by simpa using hwp).resolve_left hyw.symm |>.symm
    subst huw
    have huY : u ∉ Y := fun h => disjoint_left.mp hdisj_YW h hwW
    refine ⟨y, hyY, u, hwW, hpeq, by ext z; simp [hpeq, hyY, huY]⟩
  have hAYW_card : (AYW.biUnion fun p => p.1 ∩ Y).card = aYW := by
    rw [card_biUnion hAYW_disj]
    have h1 : ∑ p ∈ AYW, (p.1 ∩ Y).card = AYW.card := by
      calc ∑ p ∈ AYW, (p.1 ∩ Y).card = ∑ _p ∈ AYW, 1 := sum_congr rfl fun p hp => by
            obtain ⟨y, _, _, _, _, heq⟩ := hAYW_pt p hp; rw [heq, card_singleton]
        _ = AYW.card := by simp
    rw [h1]
    choose fy hfy fw hfw hfe _ using hAYW_pt
    refine card_bij (fun p hp => fw p hp) ?_ ?_ ?_
    · intro p hp
      have hpA := (mem_filter.mp hp).1
      have hpc := (mem_filter.mp hp).2.1
      refine mem_filter.mpr ⟨hfw p hp, fy p hp, hfy p hp, ?_⟩
      simpa [← hfe p hp, ← hpc] using hpA
    · intro p hp q hq heq
      by_contra hne
      have hdp := (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).2
        ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm)
      exact disjoint_left.mp hdp (show fw p hp ∈ p.1 by rw [hfe p hp]; simp)
        (show fw p hp ∈ q.1 by rw [heq, hfe q hq]; simp)
    · intro w hw
      obtain ⟨hwW, y, hyY, hpA⟩ := mem_filter.mp hw
      have hmem : (({y, w} : B), col) ∈ AYW :=
        mem_filter.mpr ⟨hpA, rfl, ⟨y, mem_inter.mpr ⟨by simp, hyY⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwW⟩⟩⟩
      refine ⟨({y, w}, col), hmem, ?_⟩
      have hfe' : ({y, w} : B) = {fy ({y, w}, col) hmem, fw ({y, w}, col) hmem} := hfe _ hmem
      let w' := fw ({y, w}, col) hmem
      have hfwW : w' ∈ W := hfw _ hmem
      have hfwY : w' ∉ Y := fun h => disjoint_left.mp hdisj_YW h hfwW
      have hm : w' ∈ ({y, w} : B) := by rw [hfe']; simp [w']
      have hor : w' = y ∨ w' = w := by simpa using hm
      exact hor.resolve_left (fun e => hfwY (e.symm ▸ hyY))
  have hQA_disj : Disjoint (Q.biUnion Prod.fst) (AYW.biUnion fun p => p.1 ∩ Y) := by
    refine disjoint_left.mpr fun y h1 h2 => ?_
    obtain ⟨p, hpQ, hyp⟩ := mem_biUnion.mp h1
    obtain ⟨q, hqA, hyq⟩ := mem_biUnion.mp h2
    have hpq : p ≠ q := by
      rintro rfl
      obtain ⟨_, _, w, hwW, hpeq, _⟩ := hAYW_pt p hqA
      exact disjoint_left.mp hdisj_YW ((mem_filter.mp hpQ).2.2 (by simp [hpeq])) hwW
    exact disjoint_left.mp ((hA.2 p (mem_filter.mp hpQ).1 q (mem_filter.mp hqA).1 hpq).2
      ((mem_filter.mp hpQ).2.1.trans (mem_filter.mp hqA).2.1.symm)) hyp (mem_inter.mp hyq).1
  have hpc_card : (Y.filter fun y => col ∈ pc A y).card = 2 * qY + aYW := by
    rw [hpc_eq, card_union_of_disjoint hQA_disj, hQ_card, hAYW_card]
  have hused_split : Y.filter (fun y => col ∈ used c A y) =
      Y.filter (fun y => col ∈ tc c y) ∪ Y.filter (fun y => col ∈ pc A y) := by
    ext y; simp [used, and_or_left]
  have htc_pc_disj : Disjoint (Y.filter fun y => col ∈ tc c y) (Y.filter fun y => col ∈ pc A y) := by
    refine disjoint_left.mpr fun y h1 h2 => ?_
    obtain ⟨T, hyT, hTc⟩ := mem_tc.mp (mem_filter.mp h1).2
    obtain ⟨p, hpA, hyp, hpc⟩ := mem_pc.mp (mem_filter.mp h2).2
    exact disjoint_left.mp ((hA.1 p hpA).2 T (hTc.trans hpc.symm)) hyT hyp
  rw [hused_split, card_union_of_disjoint htc_pc_disj, htc_card, hpc_card]
  omega

lemma pairs5_lt {idx i j : Nat} (h : (idx, i, j) ∈ Td1Decide.pairs5) : i < j := by
  simp only [Td1Decide.pairs5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with a | a | a | a | a | a | a | a | a | a <;> (rcases a with ⟨rfl, rfl, rfl⟩; omega)

lemma pairs5_inj {idx₁ idx₂ i j : Nat}
    (h1 : (idx₁, i, j) ∈ Td1Decide.pairs5) (h2 : (idx₂, i, j) ∈ Td1Decide.pairs5) : idx₁ = idx₂ := by
  simp only [Td1Decide.pairs5, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with a | a | a | a | a | a | a | a | a | a <;>
  rcases h2 with b | b | b | b | b | b | b | b | b | b <;>
    (rcases a with ⟨rfl, rfl, rfl⟩; simp only [Prod.mk.injEq] at b; omega)

set_option maxHeartbeats 3200000 in
lemma td1_contradiction {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax : ac A x = 2) (htx : td M x = 1)
    (tx4 i0Ge2 qT1 : Bool) (rVal : Nat)
    (hchk : Td1Decide.checkCase tx4 i0Ge2 qT1 rVal = false)
    (v : Nat → V)
    (hv_inj : ∀ i < 5, ∀ j < 5, v i = v j → i = j)
    (hW_eq : (univ : B) \ insert x (nb (remaining M A) x) = {v 0, v 1, v 2, v 3, v 4})
    (Tx T₁ T₂ : ↑(Triples M)) (oT0p : Option ↑(Triples M))
    (i₀ j₁ j₂ : I) (hi01 : i₀ ≠ j₁) (hi02 : i₀ ≠ j₂) (hj12 : j₁ ≠ j₂)
    (husedx_eq : used c A x = {i₀, j₁, j₂})
    (hTx_x : x ∈ Tx.1) (hTx_c : c Tx = i₀)
    (hTx_card : Tx.1.card = if tx4 then 4 else 3)
    (hTx_W : ∀ w < 5, v w ∈ Tx.1 ↔ (if tx4 then w < 3 else w < 2))
    (hp₁A : (({x, v (if tx4 then 3 else 2)} : B), j₁) ∈ A)
    (hp₂A : (({x, v (if tx4 then 4 else 3)} : B), j₂) ∈ A)
    (hT0p_some : i0Ge2 = true → ∃ T0p, oT0p = some T0p ∧ c T0p = i₀ ∧ T0p ≠ Tx)
    (hT0p_none : i0Ge2 = false → oT0p = none)
    (hT1_c : c T₁ = j₁) (hT2_c : c T₂ = j₂)
    (hT1_q : qT1 = true → T₁.1.card = 4)
    (hT1_sym : ∀ w < 5, (if tx4 then w = 1 ∨ w = 2 else w = 1) → v w ∉ T₁.1)
    (hT2_sym : tx4 = true → v 2 ∉ T₂.1)
    (hR_ub : ((Triples M).attach.filter fun b => c b ∉ used c A x).card ≤ rVal)
    (hrVal_le : rVal ≤ 10)
    (hexact_csz : ((rVal == 10) || (!tx4 && rVal == 9 && i0Ge2)) = true →
      csz c i₀ = (if i0Ge2 then 2 else 1) ∧ csz c j₁ = 1 ∧ csz c j₂ = 1 ∧
      (qT1 = false → T₁.1.card = 3) ∧ T₂.1.card = 3)
    (htdR_tx : ∀ w < 5, v w ∈ Tx.1 →
      (if tx4 && rVal == 10 then 2 else if tx4 && rVal == 9 && !i0Ge2 then 1 else 0) ≤
        ((Triples M).attach.filter fun b => c b ∉ used c A x ∧ v w ∈ b.1).card)
    (htdR_t1 : ∀ w < 5, v w ∈ T₁.1 →
      ((rVal == 10) || (!tx4 && rVal == 9 && i0Ge2)) = true → qT1 = false →
      (if tx4 && rVal == 10 then 2 else if !tx4 && rVal == 9 && i0Ge2 then 1 else 0) ≤
        ((Triples M).attach.filter fun b => c b ∉ used c A x ∧ v w ∈ b.1).card)
    (htdR_t2 : ∀ w < 5, v w ∈ T₂.1 →
      ((rVal == 10) || (!tx4 && rVal == 9 && i0Ge2)) = true →
      (if tx4 && rVal == 10 then 2 else if !tx4 && rVal == 9 && i0Ge2 then 1 else 0) ≤
        ((Triples M).attach.filter fun b => c b ∉ used c A x ∧ v w ∈ b.1).card) :
    False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hux3 : (used c A x).card = 3 := by rw [used_card hc hA, htx, hax]
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  let pz (z : V) : Assign := P.filter (fun p => z ∈ p.1)
  let Z := W.filter (fun z => 1 ≤ (pz z).card)
  let Ew := E.filter (fun e => ∃ z ∈ Z, z ∈ e)
  let AW := A.image Prod.fst
  let AWc (col : I) : S := (A.filter fun p => p.2 = col).image Prod.fst
  have hY : Y.card = 6 := by change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hdisj_YW : Disjoint Y W := disjoint_left.mpr fun u huY huW =>
    (mem_sdiff.mp huW).2 (mem_insert_of_mem huY)
  have hpart : ∀ u : V, u = x ∨ u ∈ Y ∨ u ∈ W := fun u => by
    by_cases hux : u = x
    · exact Or.inl hux
    · by_cases huY : u ∈ Y
      · exact Or.inr (Or.inl huY)
      · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_univ _, by simp [hux, huY]⟩))
  have hvW (w : Nat) (hw : w < 5) : v w ∈ W := by
    change v w ∈ (univ : B) \ insert x (nb (remaining M A) x)
    rw [hW_eq]
    match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
  have hvx (w : Nat) (hw : w < 5) : v w ≠ x := fun e => hxW (e ▸ hvW w hw)
  have hvY (w : Nat) (hw : w < 5) : v w ∉ Y := fun h => disjoint_left.mp hdisj_YW h (hvW w hw)
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ := no_add hA hmin (mem_nb.mp hy)
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ rdeg M A z ≤ 6 ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 3 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    exact p_endpoint_in_W_ac2 hL hM hd hno6 hc hA hmin hrx (by omega) hpA hip hne
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := sum_congr rfl fun p hp => by
              obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
              have hzY : z ∉ Y := fun h => disjoint_left.mp hdisj_YW h hz
              have eq : p.1 ∩ Y = {y} := by ext u; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hpz_uniq (p : Entry) (hp : p ∈ P) : ∃! w < 5, v w ∈ p.1 := by
    obtain ⟨y, hy, z, hzW, he, _⟩ := hblock p hp
    have hzW' : z ∈ ({v 0, v 1, v 2, v 3, v 4} : B) := hW_eq ▸ hzW
    have hex : ∃ w < 5, z = v w := by
      rcases (show z = v 0 ∨ z = v 1 ∨ z = v 2 ∨ z = v 3 ∨ z = v 4 by simpa using hzW') with
        rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hex
    refine ⟨w, ⟨hw, by simp [he]⟩, fun w' ⟨hw', hmem⟩ => ?_⟩
    rw [he] at hmem
    have hveq : v w' = v w := (show v w' = y ∨ v w' = v w by simpa using hmem).resolve_left (fun e => hvY w' hw' (e ▸ hy))
    exact hv_inj w' hw' w hw hveq
  have hP_sum5 : P.card = (pz (v 0)).card + (pz (v 1)).card + (pz (v 2)).card + (pz (v 3)).card + (pz (v 4)).card := by
    have hun : P = (Finset.range 5).biUnion (fun w => pz (v w)) := by
      ext p; simp only [mem_biUnion, mem_range, pz, mem_filter]
      constructor
      · intro hp; obtain ⟨w, ⟨hw, hvp⟩, _⟩ := hpz_uniq p hp; exact ⟨w, hw, hp, hvp⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [hun, card_biUnion (fun a ha b hb hab => disjoint_left.mpr fun p hpa hpb => by
      obtain ⟨w, _, huniq⟩ := hpz_uniq p (mem_filter.mp hpa).1
      exact hab ((huniq a ⟨mem_range.mp ha, (mem_filter.mp hpa).2⟩).trans
        (huniq b ⟨mem_range.mp hb, (mem_filter.mp hpb).2⟩).symm))]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  -- Construct Td1W fields
  let a1 : Nat := if tx4 then 3 else 2
  let a2 : Nat := if tx4 then 4 else 3
  have ha1_lt : a1 < 5 := by dsimp only [a1]; split_ifs <;> omega
  have ha2_lt : a2 < 5 := by dsimp only [a2]; split_ifs <;> omega
  have ha12_ne : a1 ≠ a2 := by dsimp only [a1, a2]; split_ifs <;> omega
  let m0 : Td1Decide.B5 := oT0p.elim Td1Decide.B5.false5 (fun T0p => b5OfPred v (· ∈ T0p.1))
  let m1 : Td1Decide.B5 := b5OfPred v (· ∈ T₁.1)
  let m2 : Td1Decide.B5 := b5OfPred v (· ∈ T₂.1)
  let aYW_mat : Td1Decide.UMat :=
    ⟨b5OfPred v (fun u => ∃ y ∈ Y, (({y, u} : B), i₀) ∈ A),
     b5OfPred v (fun u => ∃ y ∈ Y, (({y, u} : B), j₁) ∈ A),
     b5OfPred v (fun u => ∃ y ∈ Y, (({y, u} : B), j₂) ∈ A)⟩
  let uUx_mat : Td1Decide.UMat :=
    ⟨b5OfPred v (fun u => i₀ ∈ used c A u),
     b5OfPred v (fun u => j₁ ∈ used c A u),
     b5OfPred v (fun u => j₂ ∈ used c A u)⟩
  let Ts0 := (cblk c i₀).filter (fun T => x ∉ T.1)
  let Ts1 := (cblk c j₁).filter (fun T => x ∉ T.1)
  let Ts2 := (cblk c j₂).filter (fun T => x ∉ T.1)
  let t0Y : Nat := oT0p.elim 0 (fun T0p => (T0p.1 ∩ Y).card)
  let t1Y : Nat := (T₁.1 ∩ Y).card
  let t2Y : Nat := (T₂.1 ∩ Y).card
  let ex0 : Nat := ∑ T ∈ oT0p.elim Ts0 (fun T0p => Ts0.erase T0p), (T.1 ∩ Y).card
  let ex1 : Nat := ∑ T ∈ Ts1.erase T₁, (T.1 ∩ Y).card
  let ex2 : Nat := ∑ T ∈ Ts2.erase T₂, (T.1 ∩ Y).card
  let q0 : Nat := (A.filter fun p => p.2 = i₀ ∧ p.1 ⊆ Y).card
  let q1 : Nat := (A.filter fun p => p.2 = j₁ ∧ p.1 ⊆ Y).card
  let q2 : Nat := (A.filter fun p => p.2 = j₂ ∧ p.1 ⊆ Y).card
  let wRec : Td1Decide.Td1W := {
    tx4 := tx4, i0Ge2 := i0Ge2, qT1 := qT1, rVal := rVal,
    m0 := m0, m1 := m1, m2 := m2,
    pz := ⟨(pz (v 0)).card, (pz (v 1)).card, (pz (v 2)).card, (pz (v 3)).card, (pz (v 4)).card⟩,
    ew := b10OfEdges v Ew,
    rd := ⟨rdeg M A (v 0), rdeg M A (v 1), rdeg M A (v 2), rdeg M A (v 3), rdeg M A (v 4)⟩,
    ac := ⟨ac A (v 0), ac A (v 1), ac A (v 2), ac A (v 3), ac A (v 4)⟩,
    td := ⟨td M (v 0), td M (v 1), td M (v 2), td M (v 3), td M (v 4)⟩,
    aW := b10OfEdges v AW,
    aWc0 := b10OfEdges v (AWc i₀),
    aWc1 := b10OfEdges v (AWc j₁),
    aWc2 := b10OfEdges v (AWc j₂),
    aYW := aYW_mat,
    uUx := uUx_mat,
    t0Y := t0Y, t1Y := t1Y, t2Y := t2Y,
    ex0 := ex0, ex1 := ex1, ex2 := ex2,
    q0 := q0, q1 := q1, q2 := q2
  }
  have hv_pz (w : Nat) (hw : w < 5) : wRec.pz.get w = (pz (v w)).card := by
    match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  have hv_rd (w : Nat) (hw : w < 5) : wRec.rd.get w = rdeg M A (v w) := by
    match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  have hv_ac (w : Nat) (hw : w < 5) : wRec.ac.get w = ac A (v w) := by
    match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  have hv_td (w : Nat) (hw : w < 5) : wRec.td.get w = td M (v w) := by
    match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  have htxB_get (w : Nat) (hw : w < 5) :
      (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w =
        decide (v w ∈ Tx.1) := by
    have h := hTx_W w hw
    cases htx4 : tx4 <;> simp only [htx4, ite_true, ite_false] at h ⊢ <;>
      match w, hw with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
        simp only [Td1Decide.B5.get]
        by_cases hmem : v w ∈ Tx.1 <;> simp [hmem] at h ⊢ <;> omega
  have hm0_get (w : Nat) (hw : w < 5) :
      m0.get w = oT0p.elim false (fun T0p => decide (v w ∈ T0p.1)) := by
    cases ho : oT0p with
    | none => simp only [m0, ho, Option.elim_none]; match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    | some T0p => simp only [m0, ho, Option.elim_some]; exact b5OfPred_get v (· ∈ T0p.1) hw
  have hT_nonx (T : ↑(Triples M)) (hxT : x ∉ T.1) : (T.1 ∩ W).card + (T.1 ∩ Y).card = T.1.card := by
    have hdisj : Disjoint (T.1 ∩ W) (T.1 ∩ Y) := hdisj_YW.symm.mono inter_subset_right inter_subset_right
    have hun : (T.1 ∩ W) ∪ (T.1 ∩ Y) = T.1 := by
      ext u; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu; rcases hpart u with rfl | huY | huW
        · exact (hxT hu).elim
        · exact Or.inr ⟨hu, huY⟩
        · exact Or.inl ⟨hu, huW⟩
    rw [← card_union_of_disjoint hdisj, hun]
  have hx_not_T1 : x ∉ T₁.1 := fun hx => disjoint_left.mp ((hA.1 _ hp₁A).2 T₁ hT1_c) hx (by simp)
  have hx_not_T2 : x ∉ T₂.1 := fun hx => disjoint_left.mp ((hA.1 _ hp₂A).2 T₂ hT2_c) hx (by simp)
  have ha1_not_T1 : v a1 ∉ T₁.1 := fun ha => disjoint_left.mp ((hA.1 _ hp₁A).2 T₁ hT1_c) ha (by simp [a1])
  have ha2_not_T2 : v a2 ∉ T₂.1 := fun ha => disjoint_left.mp ((hA.1 _ hp₂A).2 T₂ hT2_c) ha (by simp [a2])
  have hx_T_disjY (col : I) (T : ↑(Triples M)) (_ : T ∈ cblk c col) (hxT : x ∈ T.1) : Disjoint T.1 Y := by
    refine disjoint_left.mpr fun y hyT hyY => ?_
    have hxy : x ≠ y := fun e => hxY (e ▸ hyY)
    exact lin_disj_pair_triple hL hM hxy hxT hyT (mem_sdiff.mp (mem_nb.mp hyY)).1
  have hcol_x_no_Y (col : I) (y : V) (hyY : y ∈ Y) : (({x, y} : B), col) ∉ A := fun h =>
    (mem_sdiff.mp (mem_nb.mp hyY)).2 (mem_image.mpr ⟨_, h, rfl⟩)
  have hlin_ov (A1 A2 : ↑(Triples M)) (hne : A1 ≠ A2) :
      (b5OfPred v (· ∈ A1.1)).ovCnt (b5OfPred v (· ∈ A2.1)) ≤ 1 := by
    rw [b5OfPred_ovCnt v hv_inj W hW_eq]
    have hsub : W.filter (fun u => u ∈ A1.1 ∧ u ∈ A2.1) ⊆ A1.1 ∩ A2.1 := fun u hu =>
      mem_inter.mpr (mem_filter.mp hu).2
    exact (card_le_card hsub).trans (QuadFrame.linear hL A1.1 (QuadCore.subset hM (mem_filter.mp A1.2).1)
      A2.1 (QuadCore.subset hM (mem_filter.mp A2.2).1) (fun e => hne (Subtype.ext e)))
  have hTx_eq_b5 : (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩) =
      b5OfPred v (· ∈ Tx.1) := by
    apply Td1Decide.b5_ext; intro w hw; rw [htxB_get w hw, b5OfPred_get v _ hw]
  -- 1. Candidate list memberships and overlaps
  have hm0_cand : m0 ∈ Td1Decide.t0Cands tx4 i0Ge2 := by
    unfold Td1Decide.t0Cands
    cases hi0 : i0Ge2
    · have ho := hT0p_none hi0; simp [m0, ho]
    · obtain ⟨T0p, hT0eq, hT0c, hT0ne⟩ := hT0p_some hi0
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.mem_filter, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq]
      refine ⟨mem_allB5 _, ?_, ?_⟩
      · rw [hTx_eq_b5]; simp only [m0, hT0eq, Option.elim_some]
        rw [b5OfPred_ovCnt v hv_inj W hW_eq]
        apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
        intro u hu; obtain ⟨_, hu0, hux⟩ := mem_filter.mp hu
        exact hc T0p Tx hT0ne ⟨u, mem_inter.mpr ⟨hu0, hux⟩⟩ (hT0c.trans hTx_c.symm)
      · simp only [m0, hT0eq, Option.elim_some]; rw [b5OfPred_cnt v hv_inj W hW_eq]
        have hsub : W.filter (· ∈ T0p.1) ⊆ T0p.1 := fun u hu => (mem_filter.mp hu).2
        exact (card_le_card hsub).trans (QuadFrame.maxSize hL T0p.1 (QuadCore.subset hM (mem_filter.mp T0p.2).1))
  have hm1_cand : m1 ∈ Td1Decide.t1Cands tx4 qT1 := by
    unfold Td1Decide.t1Cands
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    have hna1 : m1.get a1 = false := by
      simp only [m1]; rw [b5OfPred_get v _ ha1_lt]; simp [ha1_not_T1]
    have hsym1 : (if tx4 then m1.b1 || m1.b2 else m1.b1) = false := by
      cases htx4 : tx4
      · have := hT1_sym 1 (by omega) (by simp [htx4])
        simp [m1, b5OfPred, this]
      · simp only [ite_true]
        have h1 := hT1_sym 1 (by omega) (by simp [htx4])
        have h2 := hT1_sym 2 (by omega) (by simp [htx4])
        simp [m1, b5OfPred, h1, h2]
    have hcnt1 : m1.cnt ≤ (if qT1 then 4 else 3) := by
      simp only [m1]; rw [b5OfPred_cnt v hv_inj W hW_eq]
      have hsub : W.filter (· ∈ T₁.1) ⊆ T₁.1 := fun u hu => (mem_filter.mp hu).2
      have hle4 := (card_le_card hsub).trans (QuadFrame.maxSize hL T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1))
      cases hq : qT1
      · have hsub3 : W.filter (· ∈ T₁.1) ⊆ {v 0, v (if tx4 then 4 else 3), v 4} := by
          intro u hu
          obtain ⟨huW, huT1⟩ := mem_filter.mp hu
          have huW' : u ∈ ({v 0, v 1, v 2, v 3, v 4} : B) := hW_eq ▸ huW
          rcases (show u = v 0 ∨ u = v 1 ∨ u = v 2 ∨ u = v 3 ∨ u = v 4 by simpa using huW') with
            rfl | rfl | rfl | rfl | rfl
          · simp
          · exfalso; exact hT1_sym 1 (by omega) (by cases tx4 <;> simp) huT1
          · cases htx4 : tx4
            · exfalso; dsimp only [a1] at ha1_not_T1; rw [htx4] at ha1_not_T1; exact ha1_not_T1 huT1
            · exfalso; exact hT1_sym 2 (by omega) (by simp [htx4]) huT1
          · cases htx4 : tx4
            · simp [htx4]
            · exfalso; dsimp only [a1] at ha1_not_T1; rw [htx4] at ha1_not_T1; exact ha1_not_T1 huT1
          · simp
        exact (card_le_card hsub3).trans (by
          calc ({v 0, v (if tx4 then 4 else 3), v 4} : B).card ≤ ({v (if tx4 then 4 else 3), v 4} : B).card + 1 := card_insert_le _ _
            _ ≤ (({v 4} : B).card + 1) + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
            _ = 3 := by simp)
      · simp only [ite_true]; exact hle4
    exact ⟨mem_allB5 _, ⟨⟨hna1, hsym1⟩, hcnt1⟩⟩
  have hm2_cand : m2 ∈ Td1Decide.t2Cands tx4 := by
    unfold Td1Decide.t2Cands
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    have hna2 : m2.get a2 = false := by
      simp only [m2]; rw [b5OfPred_get v _ ha2_lt]; simp [ha2_not_T2]
    have hsym2 : (if tx4 then m2.b2 else false) = false := by
      cases htx4 : tx4
      · simp
      · simp [m2, b5OfPred, hT2_sym htx4]
    have hov2 : m2.ovCnt (if tx4 then ⟨true, true, true, false, false⟩ else ⟨true, true, false, false, false⟩) ≤ 1 := by
      rw [hTx_eq_b5]; exact hlin_ov T₂ Tx (fun e => hi02 (hTx_c.symm.trans (e ▸ hT2_c)))
    have hcnt2 : m2.cnt ≤ 3 := by
      simp only [m2]; rw [b5OfPred_cnt v hv_inj W hW_eq]
      have hTx2 : (W.filter fun u => u ∈ T₂.1 ∧ u ∈ Tx.1).card ≤ 1 := by
        rw [← b5OfPred_ovCnt v hv_inj W hW_eq, ← hTx_eq_b5]; exact hov2
      have hnon : (W.filter fun u => u ∈ T₂.1 ∧ u ∉ Tx.1).card ≤ 2 := by
        have hsub2 : W.filter (fun u => u ∈ T₂.1 ∧ u ∉ Tx.1) ⊆
            (if tx4 then {v 3} else {v 2, v 4}) := by
          intro u hu
          obtain ⟨huW, huT2, huTx⟩ := mem_filter.mp hu
          have huW' : u ∈ ({v 0, v 1, v 2, v 3, v 4} : B) := hW_eq ▸ huW
          rcases (show u = v 0 ∨ u = v 1 ∨ u = v 2 ∨ u = v 3 ∨ u = v 4 by simpa using huW') with
            rfl | rfl | rfl | rfl | rfl
          · exfalso; exact huTx ((hTx_W 0 (by omega)).mpr (by cases tx4 <;> simp))
          · exfalso; exact huTx ((hTx_W 1 (by omega)).mpr (by cases tx4 <;> simp))
          · cases htx4 : tx4
            · simp [htx4]
            · exfalso; exact huTx ((hTx_W 2 (by omega)).mpr (by simp [htx4]))
          · cases htx4 : tx4
            · exfalso; dsimp only [a2] at ha2_not_T2; rw [htx4] at ha2_not_T2; exact ha2_not_T2 huT2
            · simp [htx4]
          · cases htx4 : tx4
            · simp [htx4]
            · exfalso; dsimp only [a2] at ha2_not_T2; rw [htx4] at ha2_not_T2; exact ha2_not_T2 huT2
        exact (card_le_card hsub2).trans (by
          split_ifs
          · simp
          · exact (card_insert_le _ _).trans (by simp))
      have hsp : (W.filter (· ∈ T₂.1)).card =
          (W.filter fun u => u ∈ T₂.1 ∧ u ∈ Tx.1).card + (W.filter fun u => u ∈ T₂.1 ∧ u ∉ Tx.1).card := by
        have hun : W.filter (· ∈ T₂.1) =
            (W.filter fun u => u ∈ T₂.1 ∧ u ∈ Tx.1) ∪ (W.filter fun u => u ∈ T₂.1 ∧ u ∉ Tx.1) := by
          ext u; simp only [mem_union, mem_filter]
          by_cases h : u ∈ Tx.1 <;> simp [h]
        rw [hun, card_union_of_disjoint (disjoint_left.mpr fun u h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2)]
      omega
    exact ⟨mem_allB5 _, ⟨⟨⟨hna2, hsym2⟩, hov2⟩, hcnt2⟩⟩
  have hov01 : m0.ovCnt m1 ≤ 1 := by
    cases ho : oT0p with
    | none => simp [m0, ho, Td1Decide.B5.ovCnt, Td1Decide.B5.false5, Td1Decide.b2n]
    | some T0p =>
      have hi0T : i0Ge2 = true := by
        cases h : i0Ge2; · rw [hT0p_none h] at ho; exact absurd ho (by simp)
        · rfl
      obtain ⟨T0p', heq, hT0c, _⟩ := hT0p_some hi0T
      rw [ho] at heq; injection heq with hEq; subst hEq
      simp only [m0, ho, Option.elim_some, m1]; exact hlin_ov T0p T₁ (fun e => hi01 (hT0c.symm.trans (e ▸ hT1_c)))
  have hov02 : m0.ovCnt m2 ≤ 1 := by
    cases ho : oT0p with
    | none => simp [m0, ho, Td1Decide.B5.ovCnt, Td1Decide.B5.false5, Td1Decide.b2n]
    | some T0p =>
      have hi0T : i0Ge2 = true := by
        cases h : i0Ge2; · rw [hT0p_none h] at ho; exact absurd ho (by simp)
        · rfl
      obtain ⟨T0p', heq, hT0c, _⟩ := hT0p_some hi0T
      rw [ho] at heq; injection heq with hEq; subst hEq
      simp only [m0, ho, Option.elim_some, m2]; exact hlin_ov T0p T₂ (fun e => hi02 (hT0c.symm.trans (e ▸ hT2_c)))
  have hov12 : m1.ovCnt m2 ≤ 1 := hlin_ov T₁ T₂ (fun e => hj12 (hT1_c.symm.trans (e ▸ hT2_c)))
  -- Forbidden edges
  have hforb_not_pair (idx i j : Nat) (hm : (idx, i, j) ∈ Td1Decide.pairs5)
      (hp : ({v i, v j} : B) ∈ Pairs M) : wRec.ctx.forbE.get idx = false := by
    obtain ⟨_, hi5, hj5, hij⟩ := Td1Decide.pairs5_mem_props hm
    have hvij : v i ≠ v j := fun e => hij (hv_inj i hi5 j hj5 e)
    have hfb_eq : wRec.ctx.forbE.get idx =
        (((if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get i &&
          (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get j) ||
         (m0.get i && m0.get j) || (m1.get i && m1.get j) || (m2.get i && m2.get j)) := by
      simp only [Td1Decide.pairs5, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;> (rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    rw [hfb_eq, htxB_get i hi5, htxB_get j hj5, hm0_get i hi5, hm0_get j hj5]
    simp only [m1, m2, b5OfPred_get v _ hi5, b5OfPred_get v _ hj5]
    have hntx : (decide (v i ∈ Tx.1) && decide (v j ∈ Tx.1)) = false := by
      by_cases a : v i ∈ Tx.1 <;> by_cases b : v j ∈ Tx.1 <;> simp [a, b]
      exact lin_disj_pair_triple hL hM hvij a b hp
    have hnt1 : (decide (v i ∈ T₁.1) && decide (v j ∈ T₁.1)) = false := by
      by_cases a : v i ∈ T₁.1 <;> by_cases b : v j ∈ T₁.1 <;> simp [a, b]
      exact lin_disj_pair_triple hL hM hvij a b hp
    have hnt2 : (decide (v i ∈ T₂.1) && decide (v j ∈ T₂.1)) = false := by
      by_cases a : v i ∈ T₂.1 <;> by_cases b : v j ∈ T₂.1 <;> simp [a, b]
      exact lin_disj_pair_triple hL hM hvij a b hp
    have hnt0 : (oT0p.elim false (fun T0p => decide (v i ∈ T0p.1)) &&
        oT0p.elim false (fun T0p => decide (v j ∈ T0p.1))) = false := by
      cases ho : oT0p with
      | none => rfl
      | some T0p =>
        simp only [Option.elim_some]
        by_cases a : v i ∈ T0p.1 <;> by_cases b : v j ∈ T0p.1 <;> simp [a, b]
        exact lin_disj_pair_triple hL hM hvij a b hp
    rw [hntx, hnt0, hnt1, hnt2]; rfl
  -- 2. Edge disjointness
  have hew_valid : ∀ idx i j, (idx, i, j) ∈ Td1Decide.pairs5 → wRec.ew.get idx = true →
      wRec.ctx.forbE.get idx = false ∧ (wRec.pz.get i ≥ 1 ∨ wRec.pz.get j ≥ 1) := by
    intro idx i j hm hew
    obtain ⟨_, hi5, hj5, _⟩ := Td1Decide.pairs5_mem_props hm
    simp only [wRec, b10OfEdges_get v Ew hm, decide_eq_true_eq] at hew
    obtain ⟨heE, z, hzZ, hze⟩ := mem_filter.mp hew
    refine ⟨hforb_not_pair idx i j hm (mem_sdiff.mp heE).1, ?_⟩
    rw [hv_pz i hi5, hv_pz j hj5]
    rcases (show z = v i ∨ z = v j by simpa using hze) with rfl | rfl
    · exact Or.inl (mem_filter.mp hzZ).2
    · exact Or.inr (mem_filter.mp hzZ).2
  have haW_valid : ∀ idx i j, (idx, i, j) ∈ Td1Decide.pairs5 → wRec.aW.get idx = true →
      wRec.ctx.forbE.get idx = false ∧ wRec.ew.get idx = false := by
    intro idx i j hm haW
    simp only [wRec, b10OfEdges_get v AW hm, decide_eq_true_eq] at haW
    obtain ⟨p, hpA, hpeq⟩ := mem_image.mp haW
    refine ⟨hforb_not_pair idx i j hm (hpeq ▸ (hA.1 p hpA).1), ?_⟩
    simp only [wRec, b10OfEdges_get v Ew hm, decide_eq_false_iff_not]
    intro hew; exact (mem_sdiff.mp (mem_filter.mp hew).1).2 (mem_image.mpr ⟨p, hpA, hpeq⟩)
  have haWc_valid : ∀ idx < 10,
      (wRec.aWc0.get idx = true → wRec.aW.get idx = true) ∧
      (wRec.aWc1.get idx = true → wRec.aW.get idx = true) ∧
      (wRec.aWc2.get idx = true → wRec.aW.get idx = true) ∧
      !(wRec.aWc0.get idx && wRec.aWc1.get idx) ∧
      !(wRec.aWc0.get idx && wRec.aWc2.get idx) ∧
      !(wRec.aWc1.get idx && wRec.aWc2.get idx) := by
    intro idx hidx
    have hex : ∃ i j, (idx, i, j) ∈ Td1Decide.pairs5 := by
      match idx, hidx with
      | 0, _ => exact ⟨0, 1, by decide⟩ | 1, _ => exact ⟨0, 2, by decide⟩ | 2, _ => exact ⟨0, 3, by decide⟩
      | 3, _ => exact ⟨0, 4, by decide⟩ | 4, _ => exact ⟨1, 2, by decide⟩ | 5, _ => exact ⟨1, 3, by decide⟩
      | 6, _ => exact ⟨1, 4, by decide⟩ | 7, _ => exact ⟨2, 3, by decide⟩ | 8, _ => exact ⟨2, 4, by decide⟩
      | 9, _ => exact ⟨3, 4, by decide⟩
    obtain ⟨i, j, hm⟩ := hex
    simp only [wRec, b10OfEdges_get v _ hm, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    have hsub (col : I) : ({v i, v j} : B) ∈ AWc col → ({v i, v j} : B) ∈ AW := fun h => by
      obtain ⟨p, hp, hpe⟩ := mem_image.mp h; exact mem_image.mpr ⟨p, (mem_filter.mp hp).1, hpe⟩
    have hdisj (c1 c2 : I) (hne : c1 ≠ c2) : ({v i, v j} : B) ∉ AWc c1 ∨ ({v i, v j} : B) ∉ AWc c2 := by
      by_contra h; push Not at h
      obtain ⟨p, hp, hpe⟩ := mem_image.mp h.1
      obtain ⟨q, hq, hqe⟩ := mem_image.mp h.2
      have hpq : p ≠ q := fun e => hne ((mem_filter.mp hp).2.symm.trans (e ▸ (mem_filter.mp hq).2))
      exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).1 (hpe.trans hqe.symm)
    exact ⟨hsub i₀, hsub j₁, hsub j₂, hdisj i₀ j₁ hi01, hdisj i₀ j₂ hi02, hdisj j₁ j₂ hj12⟩
  -- 3. Per-vertex bounds at w < 5
  have hAW2 : ∀ e ∈ AW, e.card = 2 := fun e he => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact pair2 (hA.1 p hp).1
  have hEw2 : ∀ e ∈ Ew, e.card = 2 := fun e he => hrem2 e (mem_filter.mp he).1
  have hnb_split (w : Nat) (hw : w < 5) : (nb E (v w) ∩ Y).card + (nb E (v w) ∩ W).card = rdeg M A (v w) := by
    have hdisj : Disjoint (nb E (v w) ∩ Y) (nb E (v w) ∩ W) := hdisj_YW.mono inter_subset_right inter_subset_right
    have hun : (nb E (v w) ∩ Y) ∪ (nb E (v w) ∩ W) = nb E (v w) := by
      ext u; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu; rcases hpart u with rfl | huY | huW
        · exfalso; exact hvY w hw (mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hu))
        · exact Or.inl ⟨hu, huY⟩
        · exact Or.inr ⟨hu, huW⟩
    rw [← card_union_of_disjoint hdisj, hun, nb_card hrem2]; rfl
  have hew_eq_E_of_pz (w : Nat) (hw : w < 5) (hp : 1 ≤ (pz (v w)).card) :
      (Td1Decide.degB10 wRec.ew).get w = (nb E (v w) ∩ W).card := by
    rw [degB10_ofEdges v hv_inj W hW_eq Ew hEw2 hw]
    congr 1; ext u; simp only [mem_inter, mem_nb, Ew, mem_filter]
    constructor
    · rintro ⟨⟨huE, _⟩, huW⟩; exact ⟨huE, huW⟩
    · rintro ⟨huE, huW⟩
      exact ⟨⟨huE, v w, mem_filter.mpr ⟨hvW w hw, hp⟩, by simp⟩, huW⟩
  have huUx_cntW (w : Nat) (hw : w < 5) : wRec.uUx.cntW w = (used c A (v w) ∩ used c A x).card := by
    rw [husedx_eq, card_filter_triple i₀ j₁ j₂ hi01 hi02 hj12]
    simp only [wRec, uUx_mat, Td1Decide.UMat.cntW, b5OfPred_get v _ hw]
  have huUx_shCnt (i j : Nat) (hi : i < 5) (hj : j < 5) :
      wRec.uUx.shCnt i j = (used c A (v i) ∩ used c A (v j) ∩ used c A x).card := by
    rw [husedx_eq, card_filter_triple i₀ j₁ j₂ hi01 hi02 hj12]
    simp only [wRec, uUx_mat, Td1Decide.UMat.shCnt, b5OfPred_get v _ hi, b5OfPred_get v _ hj,
      mem_inter, decide_and_eq, decide_eq_decide]
  have hai_x_eq : ai A x = {({x, v a1}, j₁), ({x, v a2}, j₂)} := by
    apply (eq_of_subset_of_card_le _ _).symm
    · intro p hp; rcases (show p = ({x, v a1}, j₁) ∨ p = ({x, v a2}, j₂) by simpa using hp) with rfl | rfl
      · exact mem_filter.mpr ⟨hp₁A, by simp⟩
      · exact mem_filter.mpr ⟨hp₂A, by simp⟩
    · rw [show (ai A x).card = 2 from hax, card_pair (fun e => hj12 (congrArg Prod.snd e))]
  have hv_props : ∀ w < 5,
      let ba := if w == wRec.ctx.a1 || w == wRec.ctx.a2 then 1 else 0
      wRec.td.get w ≥ wRec.ctx.tdMin.get w ∧
      wRec.rd.get w ≤ 6 ∧
      wRec.rd.get w ≥ (Td1Decide.degB10 wRec.ew).get w ∧
      wRec.rd.get w + wRec.ac.get w ≤ 8 ∧
      wRec.rd.get w + wRec.ac.get w + 2 * wRec.td.get w + wRec.ctx.qd.get w ≤ 11 ∧
      wRec.ac.get w + wRec.td.get w ≤ 7 ∧
      wRec.ac.get w = ba + wRec.pz.get w + (Td1Decide.degB10 wRec.aW).get w + wRec.aYW.cntW w ∧
      (wRec.pz.get w ≥ 1 →
        5 ≤ wRec.rd.get w ∧
        wRec.ac.get w + wRec.td.get w ≤ 4 ∧
        wRec.rd.get w - (Td1Decide.degB10 wRec.ew).get w + wRec.pz.get w ≤ 6 ∧
        wRec.uUx.cntW w + wRec.pz.get w ≤ wRec.ac.get w + wRec.td.get w) := by
    intro w hw
    dsimp only
    rw [hv_td w hw, hv_rd w hw, hv_ac w hw, hv_pz w hw]
    have hsp := residual_split hA (v w)
    have hdv := hd (v w)
    have hbq := d_bound_quad hM (v w)
    have hrle6 := rdeg_le_six hL hM hd hno6 hc hA hmin (v w)
    have hu7 : ac A (v w) + td M (v w) ≤ 7 := by
      rw [add_comm, ← used_card hc hA]; exact (card_le_univ _).trans (by simp)
    -- td ≥ tdMin
    have htd_ge : td M (v w) ≥ wRec.ctx.tdMin.get w := by
      let tiU := (ti (M := M) (v w)).filter (fun T => c T ∈ used c A x)
      let tiR := (ti (M := M) (v w)).filter (fun T => c T ∉ used c A x)
      have hti_split : td M (v w) = tiU.card + tiR.card := by
        have hun : ti (M := M) (v w) = tiU ∪ tiR := by
          ext T; simp only [mem_union, mem_filter, tiU, tiR]
          by_cases h : c T ∈ used c A x <;> simp [h]
        rw [← ti_card, hun, card_union_of_disjoint (disjoint_left.mpr fun T h1 h2 =>
          (mem_filter.mp (show T ∈ (ti (M := M) (v w)).filter (fun T => c T ∉ used c A x) from h2)).2
            (mem_filter.mp (show T ∈ (ti (M := M) (v w)).filter (fun T => c T ∈ used c A x) from h1)).2)]
      have htiR_eq : tiR.card = ((Triples M).attach.filter fun b => c b ∉ used c A x ∧ v w ∈ b.1).card := by
        have heq : tiR = (Triples M).attach.filter fun b => c b ∉ used c A x ∧ v w ∈ b.1 := by
          ext T; simp only [tiR, ti, mem_filter, mem_attach, true_and, and_comm]
        rw [heq]
      have htiU_ge : Td1Decide.b2n ((if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w) +
          Td1Decide.b2n (m0.get w) + Td1Decide.b2n (m1.get w) + Td1Decide.b2n (m2.get w) ≤ tiU.card := by
        rw [htxB_get w hw, hm0_get w hw]
        simp only [m1, m2, b5OfPred_get v _ hw]
        let S_U : Finset ↑(Triples M) :=
          (oT0p.elim ({Tx, T₁, T₂} : Finset ↑(Triples M)) (fun T0p => {Tx, T0p, T₁, T₂})).filter (fun T => v w ∈ T.1)
        have hSsub : S_U ⊆ tiU := fun T hT => by
          obtain ⟨hTm, hvT⟩ := mem_filter.mp hT
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hvT⟩, ?_⟩
          cases ho : oT0p with
          | none =>
            simp only [ho, Option.elim_none, mem_insert, mem_singleton] at hTm
            rcases hTm with rfl | rfl | rfl <;> simp [husedx_eq, hTx_c, hT1_c, hT2_c]
          | some T0p =>
            have hi0T : i0Ge2 = true := by
              cases h : i0Ge2; · rw [hT0p_none h] at ho; exact absurd ho (by simp)
              · rfl
            obtain ⟨T0p', heq, hT0c, _⟩ := hT0p_some hi0T
            rw [ho] at heq; injection heq with hEq; subst hEq
            simp only [ho, Option.elim_some, mem_insert, mem_singleton] at hTm
            rcases hTm with rfl | rfl | rfl | rfl <;> simp [husedx_eq, hTx_c, hT0c, hT1_c, hT2_c]
        have hle := card_le_card hSsub
        have hTxT1 : Tx ≠ T₁ := fun e => hi01 (hTx_c.symm.trans (e ▸ hT1_c))
        have hTxT2 : Tx ≠ T₂ := fun e => hi02 (hTx_c.symm.trans (e ▸ hT2_c))
        have hT1T2 : T₁ ≠ T₂ := fun e => hj12 (hT1_c.symm.trans (e ▸ hT2_c))
        cases ho : oT0p with
        | none =>
          simp only [S_U, ho, Option.elim_none, filter_insert, filter_singleton, Td1Decide.b2n] at hle ⊢
          by_cases h1 : v w ∈ Tx.1 <;> by_cases h2 : v w ∈ T₁.1 <;> by_cases h3 : v w ∈ T₂.1 <;>
            simp [h1, h2, h3, hTxT1, hTxT2, hT1T2] at hle ⊢ <;> omega
        | some T0p =>
          have hi0T : i0Ge2 = true := by
            cases h : i0Ge2; · rw [hT0p_none h] at ho; exact absurd ho (by simp)
            · rfl
          obtain ⟨T0p', heq, hT0c, hT0ne⟩ := hT0p_some hi0T
          rw [ho] at heq; injection heq with hEq; subst hEq
          have hT0T1 : T0p ≠ T₁ := fun e => hi01 (hT0c.symm.trans (e ▸ hT1_c))
          have hT0T2 : T0p ≠ T₂ := fun e => hi02 (hT0c.symm.trans (e ▸ hT2_c))
          have hnot_both : ¬(v w ∈ Tx.1 ∧ v w ∈ T0p.1) := fun ⟨ha, hb⟩ =>
            hc T0p Tx hT0ne ⟨v w, mem_inter.mpr ⟨hb, ha⟩⟩ (hT0c.trans hTx_c.symm)
          simp only [S_U, ho, Option.elim_some, filter_insert, filter_singleton, Td1Decide.b2n] at hle ⊢
          by_cases h0 : v w ∈ Tx.1 <;> by_cases h0p : v w ∈ T0p.1
          · exact (hnot_both ⟨h0, h0p⟩).elim
          · by_cases h1 : v w ∈ T₁.1 <;> by_cases h2 : v w ∈ T₂.1 <;>
              simp [h0, h0p, h1, h2, hTxT1, hTxT2, hT1T2, hT0ne.symm, hT0T1, hT0T2] at hle ⊢ <;> omega
          · by_cases h1 : v w ∈ T₁.1 <;> by_cases h2 : v w ∈ T₂.1 <;>
              simp [h0, h0p, h1, h2, hTxT1, hTxT2, hT1T2, hT0ne.symm, hT0T1, hT0T2] at hle ⊢ <;> omega
          · by_cases h1 : v w ∈ T₁.1 <;> by_cases h2 : v w ∈ T₂.1 <;>
              simp [h0, h0p, h1, h2, hTxT1, hTxT2, hT1T2, hT0ne.symm, hT0T1, hT0T2] at hle ⊢ <;> omega
      have htiR_ge :
          (let exactU := (rVal == 10) || (!tx4 && rVal == 9 && i0Ge2)
           let num3 := if tx4 && rVal == 10 then 2 else if !tx4 && rVal == 9 && i0Ge2 then 1 else 0
           let tx4R9 := tx4 && rVal == 9 && !i0Ge2
           let r1 := if tx4 && rVal == 10 && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 2
                     else if tx4R9 && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 1 else 0
           let r2 := if exactU && !qT1 && m1.get w then max r1 num3 else r1
           if exactU && m2.get w then max r2 num3 else r2) ≤ tiR.card := by
        rw [htiR_eq]; dsimp only
        have hr1 : (if tx4 && rVal == 10 && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 2
            else if (tx4 && rVal == 9 && !i0Ge2) && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 1 else 0) ≤
            ((Triples M).attach.filter fun b => c b ∉ used c A x ∧ v w ∈ b.1).card := by
          rw [htxB_get w hw]
          by_cases hvtx : v w ∈ Tx.1
          · have h := htdR_tx w hw hvtx; simp only [hvtx, decide_true, Bool.and_true] at h ⊢; exact h
          · simp [hvtx]
        have hr2 : (if ((rVal == 10) || (!tx4 && rVal == 9 && i0Ge2)) && !qT1 && m1.get w then
            max (if tx4 && rVal == 10 && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 2
                 else if (tx4 && rVal == 9 && !i0Ge2) && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 1 else 0)
              (if tx4 && rVal == 10 then 2 else if !tx4 && rVal == 9 && i0Ge2 then 1 else 0)
            else if tx4 && rVal == 10 && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 2
            else if (tx4 && rVal == 9 && !i0Ge2) && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 1 else 0) ≤
            ((Triples M).attach.filter fun b => c b ∉ used c A x ∧ v w ∈ b.1).card := by
          by_cases h1 : (((rVal == 10) || (!tx4 && rVal == 9 && i0Ge2)) && !qT1 && m1.get w) = true
          · rw [if_pos h1]
            simp only [Bool.and_eq_true, Bool.not_eq_true', m1, b5OfPred_get v _ hw, decide_eq_true_eq] at h1
            exact Nat.max_le.mpr ⟨hr1, htdR_t1 w hw h1.2 h1.1.1 h1.1.2⟩
          · rw [if_neg h1]; exact hr1
        by_cases h2 : (((rVal == 10) || (!tx4 && rVal == 9 && i0Ge2)) && m2.get w) = true
        · rw [if_pos h2]
          simp only [Bool.and_eq_true, m2, b5OfPred_get v _ hw, decide_eq_true_eq] at h2
          exact Nat.max_le.mpr ⟨hr2, htdR_t2 w hw h2.2 h2.1⟩
        · rw [if_neg h2]; exact hr2
      have htdMin_eq : wRec.ctx.tdMin.get w =
          (Td1Decide.b2n ((if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w) +
           Td1Decide.b2n (m0.get w) + Td1Decide.b2n (m1.get w) + Td1Decide.b2n (m2.get w)) +
          (let exactU := (rVal == 10) || (!tx4 && rVal == 9 && i0Ge2)
           let num3 := if tx4 && rVal == 10 then 2 else if !tx4 && rVal == 9 && i0Ge2 then 1 else 0
           let tx4R9 := tx4 && rVal == 9 && !i0Ge2
           let r1 := if tx4 && rVal == 10 && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 2
                     else if tx4R9 && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 1 else 0
           let r2 := if exactU && !qT1 && m1.get w then max r1 num3 else r1
           if exactU && m2.get w then max r2 num3 else r2) := by
        match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      rw [htdMin_eq, hti_split]; omega
    -- qd bound
    have hqd_le : wRec.ctx.qd.get w ≤ (M.filter fun b => b.card = 4 ∧ v w ∈ b).card := by
      have hqd_eq : wRec.ctx.qd.get w =
          (if tx4 && (if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w then 1 else 0) +
          (if qT1 && m1.get w then 1 else 0) := by
        match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      rw [hqd_eq, htxB_get w hw]; simp only [m1, b5OfPred_get v _ hw]
      have hTxT1 : Tx.1 ≠ T₁.1 := fun e => hi01 (hTx_c.symm.trans (Subtype.ext e ▸ hT1_c))
      by_cases h1 : tx4 = true ∧ v w ∈ Tx.1 <;> by_cases h2 : qT1 = true ∧ v w ∈ T₁.1
      · have hm1 : Tx.1 ∈ M.filter (fun b => b.card = 4 ∧ v w ∈ b) :=
          mem_filter.mpr ⟨(mem_filter.mp Tx.2).1, by rw [hTx_card, h1.1]; rfl, h1.2⟩
        have hm2 : T₁.1 ∈ M.filter (fun b => b.card = 4 ∧ v w ∈ b) :=
          mem_filter.mpr ⟨(mem_filter.mp T₁.2).1, hT1_q h2.1, h2.2⟩
        have hle := card_le_card (insert_subset_iff.mpr ⟨hm1, singleton_subset_iff.mpr hm2⟩)
        rw [card_pair hTxT1] at hle; simp [h1.1, h1.2, h2.1, h2.2]; exact hle
      · have hm1 : Tx.1 ∈ M.filter (fun b => b.card = 4 ∧ v w ∈ b) :=
          mem_filter.mpr ⟨(mem_filter.mp Tx.2).1, by rw [hTx_card, h1.1]; rfl, h1.2⟩
        have hle := card_pos.mpr ⟨Tx.1, hm1⟩
        have h2f : (qT1 && decide (v w ∈ T₁.1)) = false := by
          cases hq : qT1 <;> by_cases hv1 : v w ∈ T₁.1 <;> simp [hq, hv1]
          exact h2 ⟨hq, hv1⟩
        simp only [h1.1, h1.2, h2f, decide_true, Bool.and_true, ite_true, Bool.false_eq_true, ite_false, add_zero]
        exact hle
      · have hm2 : T₁.1 ∈ M.filter (fun b => b.card = 4 ∧ v w ∈ b) :=
          mem_filter.mpr ⟨(mem_filter.mp T₁.2).1, hT1_q h2.1, h2.2⟩
        have hle := card_pos.mpr ⟨T₁.1, hm2⟩
        have h1f : (tx4 && decide (v w ∈ Tx.1)) = false := by
          cases ht : tx4 <;> by_cases hvx' : v w ∈ Tx.1 <;> simp [ht, hvx']
          exact h1 ⟨ht, hvx'⟩
        simp only [h1f, h2.1, h2.2, decide_true, Bool.and_true, ite_true, Bool.false_eq_true, ite_false, zero_add]
        exact hle
      · have h1f : (tx4 && decide (v w ∈ Tx.1)) = false := by
          cases ht : tx4 <;> by_cases hvx' : v w ∈ Tx.1 <;> simp [ht, hvx']
          exact h1 ⟨ht, hvx'⟩
        have h2f : (qT1 && decide (v w ∈ T₁.1)) = false := by
          cases hq : qT1 <;> by_cases hv1 : v w ∈ T₁.1 <;> simp [hq, hv1]
          exact h2 ⟨hq, hv1⟩
        simp [h1f, h2f]
    -- degB10 ew ≤ rd
    have hrdeg_ge_ew : (Td1Decide.degB10 wRec.ew).get w ≤ rdeg M A (v w) := by
      rw [degB10_ofEdges v hv_inj W hW_eq Ew hEw2 hw]
      change (nb Ew (v w) ∩ W).card ≤ PairDegree E (v w)
      rw [← nb_card hrem2]
      exact card_le_card (fun u hu => mem_nb.mpr (mem_filter.mp (mem_nb.mp (mem_inter.mp hu).1)).1)
    -- ac decomposition
    have hac_eq : ac A (v w) =
        (if w == wRec.ctx.a1 || w == wRec.ctx.a2 then 1 else 0) + (pz (v w)).card +
        (Td1Decide.degB10 wRec.aW).get w + wRec.aYW.cntW w := by
      let Sx := (ai A (v w)).filter fun p => x ∈ p.1
      let Spz := pz (v w)
      let SW := (ai A (v w)).filter fun p => ∃ u ∈ W, p.1 = {v w, u}
      let SYU := (ai A (v w)).filter fun p => p.2 ∈ used c A x ∧ (p.1 ∩ Y).Nonempty
      have hother (p : Entry) (hpA : p ∈ A) (hvp : v w ∈ p.1) (u : V) (hup : u ∈ p.1) (huv : u ≠ v w) :
          p.1 = {v w, u} := by
        obtain ⟨z, hzv, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hvp
        rw [hpeq] at hup
        exact (((show u = v w ∨ u = z by simpa using hup).resolve_left huv).symm) ▸ hpeq
      have hpart_ai : ai A (v w) = Sx ∪ Spz ∪ SW ∪ SYU := by
        ext p; simp only [mem_union]
        constructor
        · intro hp
          obtain ⟨hpA, hvp⟩ := mem_filter.mp hp
          obtain ⟨u, huv, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hvp
          rcases hpart u with rfl | huY | huW
          · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hp, by simp [hpeq]⟩)))
          · by_cases hcol : p.2 ∈ used c A x
            · exact Or.inr (mem_filter.mpr ⟨hp, hcol, ⟨u, mem_inter.mpr ⟨by simp [hpeq], huY⟩⟩⟩)
            · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hcol, ⟨u, mem_inter.mpr ⟨by simp [hpeq], huY⟩⟩⟩, hvp⟩)))
          · exact Or.inl (Or.inr (mem_filter.mpr ⟨hp, u, huW, hpeq⟩))
        · rintro (((h | h) | h) | h)
          · exact (mem_filter.mp h).1
          · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
          · exact (mem_filter.mp h).1
          · exact (mem_filter.mp h).1
      have hdisj_x_pz : Disjoint Sx Spz := disjoint_left.mpr fun p h1 h2 =>
        (mem_filter.mp (mem_filter.mp h2).1).2.1
          (mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp h1).1).1, (mem_filter.mp h1).2, rfl⟩))
      have hdisj_x_W : Disjoint Sx SW := disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨u, huW, hpeq⟩ := (mem_filter.mp h2).2
        have hxp := (mem_filter.mp h1).2; rw [hpeq] at hxp
        rcases (show x = v w ∨ x = u by simpa using hxp) with h | h
        · exact hvx w hw h.symm
        · exact hxW (h ▸ huW)
      have hdisj_pz_W : Disjoint Spz SW := disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨u, huW, hpeq⟩ := (mem_filter.mp h2).2
        obtain ⟨y, hy⟩ := (mem_filter.mp (mem_filter.mp h1).1).2.2
        obtain ⟨hyp, hyY⟩ := mem_inter.mp hy; rw [hpeq] at hyp
        rcases (show y = v w ∨ y = u by simpa using hyp) with rfl | rfl
        · exact hvY w hw hyY
        · exact disjoint_left.mp hdisj_YW hyY huW
      have hdisj_x_YU : Disjoint Sx SYU := disjoint_left.mpr fun p h1 h2 => by
        have hpeq := hother p (mem_filter.mp (mem_filter.mp h1).1).1 (mem_filter.mp (mem_filter.mp h1).1).2
          x (mem_filter.mp h1).2 (hvx w hw).symm
        obtain ⟨y, hy⟩ := (mem_filter.mp h2).2.2
        obtain ⟨hyp, hyY⟩ := mem_inter.mp hy; rw [hpeq] at hyp
        rcases (show y = v w ∨ y = x by simpa using hyp) with rfl | rfl
        · exact hvY w hw hyY
        · exact hxY hyY
      have hdisj_pz_YU : Disjoint Spz SYU := disjoint_left.mpr fun p h1 h2 =>
        (mem_filter.mp (mem_filter.mp h1).1).2.1 (mem_filter.mp h2).2.1
      have hdisj_W_YU : Disjoint SW SYU := disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨u, huW, hpeq⟩ := (mem_filter.mp h1).2
        obtain ⟨y, hy⟩ := (mem_filter.mp h2).2.2
        obtain ⟨hyp, hyY⟩ := mem_inter.mp hy; rw [hpeq] at hyp
        rcases (show y = v w ∨ y = u by simpa using hyp) with rfl | rfl
        · exact hvY w hw hyY
        · exact disjoint_left.mp hdisj_YW hyY huW
      have hcard_split : ac A (v w) = Sx.card + Spz.card + SW.card + SYU.card := by
        change (ai A (v w)).card = _
        rw [hpart_ai,
          card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_x_YU, hdisj_pz_YU⟩, hdisj_W_YU⟩),
          card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_x_W, hdisj_pz_W⟩),
          card_union_of_disjoint hdisj_x_pz]
      have hSx_card : Sx.card = if w == wRec.ctx.a1 || w == wRec.ctx.a2 then 1 else 0 := by
        change Sx.card = if w == a1 || w == a2 then 1 else 0
        by_cases h1 : w = a1
        · have heq : Sx = {({x, v a1}, j₁)} := by
            ext p; simp only [Sx, ai, mem_filter, mem_singleton]
            constructor
            · rintro ⟨⟨hpA, hvp⟩, hxp⟩
              have hm : p ∈ ai A x := mem_filter.mpr ⟨hpA, hxp⟩; rw [hai_x_eq] at hm
              rcases (show p = ({x, v a1}, j₁) ∨ p = ({x, v a2}, j₂) by simpa using hm) with rfl | rfl
              · rfl
              · exfalso; rcases (show v w = x ∨ v w = v a2 by simpa using hvp) with h | h
                · exact hvx w hw h
                · exact ha12_ne (h1 ▸ hv_inj w hw a2 ha2_lt h)
            · rintro rfl; exact ⟨⟨hp₁A, by rw [h1]; simp⟩, by simp⟩
          rw [heq, card_singleton, h1]; simp
        · by_cases h2 : w = a2
          · have heq : Sx = {({x, v a2}, j₂)} := by
              ext p; simp only [Sx, ai, mem_filter, mem_singleton]
              constructor
              · rintro ⟨⟨hpA, hvp⟩, hxp⟩
                have hm : p ∈ ai A x := mem_filter.mpr ⟨hpA, hxp⟩; rw [hai_x_eq] at hm
                rcases (show p = ({x, v a1}, j₁) ∨ p = ({x, v a2}, j₂) by simpa using hm) with rfl | rfl
                · exfalso; rcases (show v w = x ∨ v w = v a1 by simpa using hvp) with h | h
                  · exact hvx w hw h
                  · exact ha12_ne.symm (h2 ▸ hv_inj w hw a1 ha1_lt h)
                · rfl
              · rintro rfl; exact ⟨⟨hp₂A, by rw [h2]; simp⟩, by simp⟩
            rw [heq, card_singleton, h2]; simp
          · have hemp : Sx = ∅ := by
              apply eq_empty_iff_forall_notMem.mpr; intro p hp
              obtain ⟨hpai, hxp⟩ := mem_filter.mp hp
              obtain ⟨hpA, hvp⟩ := mem_filter.mp hpai
              have hm : p ∈ ai A x := mem_filter.mpr ⟨hpA, hxp⟩; rw [hai_x_eq] at hm
              rcases (show p = ({x, v a1}, j₁) ∨ p = ({x, v a2}, j₂) by simpa using hm) with rfl | rfl
              · rcases (show v w = x ∨ v w = v a1 by simpa using hvp) with h | h
                · exact hvx w hw h
                · exact h1 (hv_inj w hw a1 ha1_lt h)
              · rcases (show v w = x ∨ v w = v a2 by simpa using hvp) with h | h
                · exact hvx w hw h
                · exact h2 (hv_inj w hw a2 ha2_lt h)
            rw [hemp, card_empty]; simp [h1, h2]
      have hSW_card : SW.card = (Td1Decide.degB10 wRec.aW).get w := by
        rw [degB10_ofEdges v hv_inj W hW_eq AW hAW2 hw]
        refine card_bij (fun p hp => (mem_filter.mp hp).2.choose) ?_ ?_ ?_
        · intro p hp
          have hspec := (mem_filter.mp hp).2.choose_spec
          have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
          exact mem_inter.mpr ⟨mem_nb.mpr (hspec.2 ▸ mem_image.mpr ⟨p, hpA, rfl⟩), hspec.1⟩
        · intro p hp q hq heq
          by_contra hne
          have h1 := (mem_filter.mp hp).2.choose_spec.2
          have h2 := (mem_filter.mp hq).2.choose_spec.2
          exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).1
            (h1.trans (heq ▸ h2.symm))
        · intro u hu
          obtain ⟨huAW, huW⟩ := mem_inter.mp hu
          obtain ⟨p, hpA, hpeq⟩ := mem_image.mp (mem_nb.mp huAW)
          have hpm : p ∈ SW := mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, by rw [hpeq]; exact mem_insert_self _ _⟩, u, huW, hpeq⟩
          refine ⟨p, hpm, ?_⟩
          have hspec := (mem_filter.mp hpm).2.choose_spec
          have hmem : (mem_filter.mp hpm).2.choose ∈ ({v w, u} : B) :=
            (hpeq.symm.trans hspec.2) ▸ mem_insert_of_mem (mem_singleton_self _)
          have hc_ne : (mem_filter.mp hpm).2.choose ≠ v w := fun e => by
            have hc := pair2 (hA.1 p hpA).1; rw [hspec.2, e] at hc; simp at hc
          exact (show (mem_filter.mp hpm).2.choose = v w ∨ (mem_filter.mp hpm).2.choose = u by simpa using hmem).resolve_left hc_ne
      have hSYU_card : SYU.card = wRec.aYW.cntW w := by
        let Scols := ({i₀, j₁, j₂} : Finset I).filter (fun col => ∃ y ∈ Y, (({y, v w} : B), col) ∈ A)
        have h1 : SYU.card = Scols.card := by
          refine card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            obtain ⟨hpai, hpU, ⟨y, hy⟩⟩ := mem_filter.mp hp
            obtain ⟨hpA, hvp⟩ := mem_filter.mp hpai
            obtain ⟨hyp, hyY⟩ := mem_inter.mp hy
            have hyw : y ≠ v w := fun e => hvY w hw (e ▸ hyY)
            have hpeq := hother p hpA hvp y hyp hyw
            refine mem_filter.mpr ⟨husedx_eq ▸ hpU, y, hyY, ?_⟩
            rw [Finset.pair_comm, ← hpeq]; exact hpA
          · intro p hp q hq heq
            by_contra hne
            have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
            have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
            exact disjoint_left.mp ((hA.2 p hpA q hqA hne).2 heq)
              (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp (mem_filter.mp hq).1).2
          · intro col hcol
            obtain ⟨hcolU, y, hyY, hpA⟩ := mem_filter.mp hcol
            exact ⟨({y, v w}, col), mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, by simp⟩, husedx_eq.symm ▸ hcolU,
              ⟨y, mem_inter.mpr ⟨by simp, hyY⟩⟩⟩, rfl⟩
        rw [h1]
        have h2 : Scols.card = (univ.filter (fun col => ∃ y ∈ Y, (({y, v w} : B), col) ∈ A) ∩ {i₀, j₁, j₂}).card := by
          congr 1; ext col; simp [Scols, and_comm]
        rw [h2, card_filter_triple i₀ j₁ j₂ hi01 hi02 hj12]
        simp only [wRec, aYW_mat, Td1Decide.UMat.cntW, b5OfPred_get v _ hw, mem_filter, mem_univ, true_and]
      rw [hcard_split, hSx_card, hSW_card, hSYU_card]
    -- Z-vertex properties (when pz ≥ 1)
    refine ⟨htd_ge, hrle6, hrdeg_ge_ew, by omega, by omega, hu7, hac_eq, fun hp1 => ?_⟩
    obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < (pz (v w)).card)
    obtain ⟨y0, hy0, z0, hz0W, he0, hr5, _, _, _, _⟩ := hblock p0 (mem_filter.mp hp0).1
    have hzz0 : v w = z0 := by
      have hvp := (mem_filter.mp hp0).2; rw [he0] at hvp
      exact (show v w = y0 ∨ v w = z0 by simpa using hvp).resolve_left (fun e => hvY w hw (e ▸ hy0))
    rw [← hzz0] at hr5
    have hu4 := used_card_le_four_of_rdeg_ge_five hM hd hc hA hr5
    rw [used_card hc hA] at hu4
    have hremY_le6 : rdeg M A (v w) - (Td1Decide.degB10 wRec.ew).get w + (pz (v w)).card ≤ 6 := by
      rw [hew_eq_E_of_pz w hw hp1]
      have hsub_sp := hnb_split w hw
      have hdiff_eq : rdeg M A (v w) - (nb E (v w) ∩ W).card = (nb E (v w) ∩ Y).card := by omega
      rw [hdiff_eq]
      let PzY := Y.filter fun y => ∃ p ∈ pz (v w), y ∈ p.1
      have hdisj_EY : Disjoint (nb E (v w) ∩ Y) PzY := disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨p, hp, hyp⟩ := (mem_filter.mp h2).2
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
        have hvp := (mem_filter.mp hp).2
        have hyw : y ≠ v w := fun e => hvY w hw (e ▸ (mem_filter.mp h2).1)
        obtain ⟨u, huv, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hvp
        have huy : u = y := ((show y = v w ∨ y = u by simpa [hpeq] using hyp).resolve_left hyw).symm
        exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, hpA, by rw [hpeq, huy]⟩)
      have hPzY_card : PzY.card = (pz (v w)).card := by
        refine (card_bij (fun p hp => (hblock p (mem_filter.mp hp).1).choose) ?_ ?_ ?_).symm
        · intro p hp
          have hspec := (hblock p (mem_filter.mp hp).1).choose_spec
          obtain ⟨hyY, z', _, he', _⟩ := hspec
          let y' := (hblock p (mem_filter.mp hp).1).choose
          exact mem_filter.mpr ⟨hyY, p, hp, show y' ∈ p.1 by rw [he']; exact mem_insert_self _ _⟩
        · intro p hp q hq heq
          by_contra hne
          obtain ⟨hy1, z1, hz1W, he1, _⟩ := (hblock p (mem_filter.mp hp).1).choose_spec
          obtain ⟨hy2, z2, hz2W, he2, _⟩ := (hblock q (mem_filter.mp hq).1).choose_spec
          have hz1eq : v w = z1 := by
            have h := (mem_filter.mp hp).2; rw [he1] at h
            exact (show v w = _ ∨ v w = z1 by simpa using h).resolve_left (fun e => hvY w hw (e ▸ hy1))
          have hz2eq : v w = z2 := by
            have h := (mem_filter.mp hq).2; rw [he2] at h
            exact (show v w = _ ∨ v w = z2 by simpa using h).resolve_left (fun e => hvY w hw (e ▸ hy2))
          exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).1
            (by rw [he1, he2, heq, ← hz1eq, ← hz2eq])
        · intro y hy
          obtain ⟨hyY, p, hp, hyp⟩ := mem_filter.mp hy
          refine ⟨p, hp, ?_⟩
          obtain ⟨hy1, z1, hz1W, he1, _⟩ := (hblock p (mem_filter.mp hp).1).choose_spec
          have hz1Y : z1 ∉ Y := fun h => disjoint_left.mp hdisj_YW h hz1W
          rw [he1] at hyp
          exact ((show y = _ ∨ y = z1 by simpa using hyp).resolve_right (fun e => hz1Y (e ▸ hyY))).symm
      have hle := card_le_card (union_subset inter_subset_right (filter_subset _ Y) : (nb E (v w) ∩ Y) ∪ PzY ⊆ Y)
      rw [card_union_of_disjoint hdisj_EY, hPzY_card, hY] at hle; exact hle
    have huUx_pz : wRec.uUx.cntW w + (pz (v w)).card ≤ ac A (v w) + td M (v w) := by
      rw [huUx_cntW w hw, add_comm (ac A (v w)), ← used_card hc hA]
      have hsub_img : (pz (v w)).image Prod.snd ⊆ used c A (v w) \ used c A x := fun col hcol => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol
        exact mem_sdiff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2, rfl⟩),
          (mem_filter.mp (mem_filter.mp hp).1).2.1⟩
      have hinj : ((pz (v w)) : Set Entry).InjOn Prod.snd := fun p hp q hq heq => by
        by_contra hne
        exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1
          q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 heq) (mem_filter.mp hp).2 (mem_filter.mp hq).2
      have hdisj : Disjoint (used c A (v w) ∩ used c A x) ((pz (v w)).image Prod.snd) :=
        disjoint_left.mpr fun col h1 h2 => (mem_sdiff.mp (hsub_img h2)).2 (mem_inter.mp h1).2
      have hle : ((used c A (v w) ∩ used c A x) ∪ (pz (v w)).image Prod.snd).card ≤ (used c A (v w)).card :=
        card_le_card (union_subset inter_subset_left (hsub_img.trans sdiff_subset))
      rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj] at hle; exact hle
    exact ⟨hr5, by omega, hremY_le6, huUx_pz⟩
  -- 4. uUx monotonicity, disjointness, exactness
  have huUx_props : ∀ w < 5, ∀ col < 3,
      (wRec.ctx.baseU.get w col = true → wRec.uUx.get w col = true) ∧
      (wRec.aYW.get w col = true → wRec.uUx.get w col = true ∧ wRec.ctx.baseU.get w col = false) ∧
      (wRec.ctx.baseU.get w col = true →
        (match col with | 0 => Td1Decide.aWcAt wRec.aWc0 w | 1 => Td1Decide.aWcAt wRec.aWc1 w | _ => Td1Decide.aWcAt wRec.aWc2 w) = false) ∧
      (wRec.aYW.get w col = true →
        (match col with | 0 => Td1Decide.aWcAt wRec.aWc0 w | 1 => Td1Decide.aWcAt wRec.aWc1 w | _ => Td1Decide.aWcAt wRec.aWc2 w) = false) ∧
      (wRec.ctx.exactU = true →
        wRec.uUx.get w col = (wRec.ctx.baseU.get w col || wRec.aYW.get w col ||
          (match col with | 0 => Td1Decide.aWcAt wRec.aWc0 w | 1 => Td1Decide.aWcAt wRec.aWc1 w | _ => Td1Decide.aWcAt wRec.aWc2 w))) := by
    intro w hw col hcol
    -- Helper: if col_I ∈ baseU then either triple of col_I contains v w OR pair {x, v w} of col_I ∈ A
    have hbase_to_used (cI : I)
        (hb : (∃ T ∈ cblk c cI, v w ∈ T.1) ∨ (({x, v w} : B), cI) ∈ A) :
        cI ∈ used c A (v w) ∧ (¬ ∃ y ∈ Y, (({y, v w} : B), cI) ∈ A) ∧ (¬ ∃ j < 5, j ≠ w ∧ ({v w, v j} : B) ∈ AWc cI) := by
      rcases hb with ⟨T, hTc, hvT⟩ | hpA
      · refine ⟨mem_union_left _ (mem_tc.mpr ⟨T, hvT, (mem_filter.mp hTc).2⟩), ?_, ?_⟩
        · rintro ⟨y, _, hpY⟩
          exact disjoint_left.mp ((hA.1 _ hpY).2 T (mem_filter.mp hTc).2) hvT (by simp)
        · rintro ⟨j, _, _, he⟩
          obtain ⟨p, hp, hpe⟩ := mem_image.mp he
          exact disjoint_left.mp ((hA.1 p (mem_filter.mp hp).1).2 T ((mem_filter.mp hTc).2.trans (mem_filter.mp hp).2.symm))
            hvT (by rw [hpe]; exact mem_insert_self _ _)
      · refine ⟨mem_union_right _ (mem_pc.mpr ⟨_, hpA, by simp, rfl⟩), ?_, ?_⟩
        · rintro ⟨y, hyY, hpY⟩
          have hne : (({x, v w} : B), cI) ≠ (({y, v w} : B), cI) := fun e => by
            have he1 : ({x, v w} : B) = {y, v w} := congrArg Prod.fst e
            have hxm : x ∈ ({y, v w} : B) := he1 ▸ mem_insert_self _ _
            rcases (show x = y ∨ x = v w by simpa using hxm) with rfl | h
            · exact hxY hyY
            · exact hvx w hw h.symm
          exact disjoint_left.mp ((hA.2 _ hpA _ hpY hne).2 rfl) (show v w ∈ ({x, v w} : B) by simp) (show v w ∈ ({y, v w} : B) by simp)
        · rintro ⟨j, hj, _, he⟩
          obtain ⟨p, hp, hpe⟩ := mem_image.mp he
          have hne : (({x, v w} : B), cI) ≠ p := fun e => by
            have hxm : x ∈ ({v w, v j} : B) := ((congrArg Prod.fst e).trans hpe) ▸ mem_insert_self _ _
            rcases (show x = v w ∨ x = v j by simpa using hxm) with h | h
            · exact hvx w hw h.symm
            · exact hvx j hj h.symm
          exact disjoint_left.mp ((hA.2 _ hpA p (mem_filter.mp hp).1 hne).2 (mem_filter.mp hp).2.symm)
            (show v w ∈ ({x, v w} : B) by simp) (by rw [hpe]; exact mem_insert_self _ _)
    have haYW_no_aWc (cI : I) (h : ∃ y ∈ Y, (({y, v w} : B), cI) ∈ A) :
        cI ∈ used c A (v w) ∧ ¬ ∃ j < 5, j ≠ w ∧ ({v w, v j} : B) ∈ AWc cI := by
      obtain ⟨y, hyY, hpY⟩ := h
      refine ⟨mem_union_right _ (mem_pc.mpr ⟨_, hpY, by simp, rfl⟩), ?_⟩
      rintro ⟨j, hj, _, he⟩
      obtain ⟨p, hp, hpe⟩ := mem_image.mp he
      have hne : (({y, v w} : B), cI) ≠ p := fun e => by
        have hym : y ∈ ({v w, v j} : B) := ((congrArg Prod.fst e).trans hpe) ▸ mem_insert_self _ _
        rcases (show y = v w ∨ y = v j by simpa using hym) with h | h
        · exact hvY w hw (h ▸ hyY)
        · exact hvY j hj (h ▸ hyY)
      exact disjoint_left.mp ((hA.2 _ hpY p (mem_filter.mp hp).1 hne).2 (mem_filter.mp hp).2.symm)
        (show v w ∈ ({y, v w} : B) by simp) (by rw [hpe]; exact mem_insert_self _ _)
    have hpc_decomp (cI : I) (hmem : cI ∈ pc A (v w)) :
        (({x, v w} : B), cI) ∈ A ∨ (∃ y ∈ Y, (({y, v w} : B), cI) ∈ A) ∨
        (∃ j < 5, j ≠ w ∧ ({v w, v j} : B) ∈ AWc cI) := by
      obtain ⟨p, hpA, hvp, rfl⟩ := mem_pc.mp hmem
      obtain ⟨u, huv, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hvp
      rcases hpart u with rfl | huY | huW
      · left; rw [Finset.pair_comm, ← hpeq]; exact hpA
      · right; left; exact ⟨u, huY, by rw [Finset.pair_comm, ← hpeq]; exact hpA⟩
      · right; right
        have huW' : u ∈ ({v 0, v 1, v 2, v 3, v 4} : B) := hW_eq ▸ huW
        have hex : ∃ j < 5, u = v j := by
          rcases (show u = v 0 ∨ u = v 1 ∨ u = v 2 ∨ u = v 3 ∨ u = v 4 by simpa using huW') with
            rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨4, by omega, rfl⟩
        obtain ⟨j, hj, rfl⟩ := hex
        exact ⟨j, hj, fun e => huv (e ▸ rfl), mem_image.mpr ⟨p, mem_filter.mpr ⟨hpA, rfl⟩, hpeq⟩⟩
    match col, hcol with
    | 0, _ =>
      have hbu0 : wRec.ctx.baseU.get w 0 = (decide (v w ∈ Tx.1) || oT0p.elim false (fun T0p => decide (v w ∈ T0p.1))) := by
        have h1 : wRec.ctx.baseU.get w 0 =
            ((if tx4 then (⟨true, true, true, false, false⟩ : Td1Decide.B5) else ⟨true, true, false, false, false⟩).get w || m0.get w) := by
          match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
        rw [h1, htxB_get w hw, hm0_get w hw]
      have hu0 : wRec.uUx.get w 0 = decide (i₀ ∈ used c A (v w)) := b5OfPred_get v _ hw
      have ha0 : wRec.aYW.get w 0 = decide (∃ y ∈ Y, (({y, v w} : B), i₀) ∈ A) := b5OfPred_get v _ hw
      have hbase_mem : wRec.ctx.baseU.get w 0 = true → (∃ T ∈ cblk c i₀, v w ∈ T.1) := by
        rw [hbu0]; simp only [Bool.or_eq_true, decide_eq_true_eq]
        rintro (h1 | h2)
        · exact ⟨Tx, mem_filter.mpr ⟨mem_attach _ _, hTx_c⟩, h1⟩
        · cases ho : oT0p with
          | none => simp only [ho, Option.elim_none] at h2; exact absurd h2 (by decide)
          | some T0p =>
            simp only [ho, Option.elim_some, decide_eq_true_eq] at h2
            have hi0T : i0Ge2 = true := by
              cases h : i0Ge2 with
              | true => rfl
              | false => rw [hT0p_none h] at ho; exact absurd ho (by simp)
            obtain ⟨T0p', heq, hT0c, _⟩ := hT0p_some hi0T
            rw [ho] at heq; injection heq with hEq; subst hEq
            exact ⟨T0p, mem_filter.mpr ⟨mem_attach _ _, hT0c⟩, h2⟩
      refine ⟨fun hb => by rw [hu0, decide_eq_true_eq]; exact (hbase_to_used i₀ (Or.inl (hbase_mem hb))).1,
        fun ha => by
          rw [ha0, decide_eq_true_eq] at ha
          refine ⟨by rw [hu0, decide_eq_true_eq]; exact (haYW_no_aWc i₀ ha).1, ?_⟩
          cases hb : wRec.ctx.baseU.get w 0; rfl
          exact absurd ha (hbase_to_used i₀ (Or.inl (hbase_mem hb))).2.1,
        fun hb => by
          cases hc' : Td1Decide.aWcAt wRec.aWc0 w; rfl
          exact absurd ((aWcAt_ofEdges v (AWc i₀) hw).mp hc') (hbase_to_used i₀ (Or.inl (hbase_mem hb))).2.2,
        fun ha => by
          rw [ha0, decide_eq_true_eq] at ha
          cases hc' : Td1Decide.aWcAt wRec.aWc0 w; rfl
          exact absurd ((aWcAt_ofEdges v (AWc i₀) hw).mp hc') (haYW_no_aWc i₀ ha).2,
        fun hex => ?_⟩
      have hcsz := (hexact_csz hex).1
      apply Bool.eq_iff_iff.mpr
      simp only [hu0, ha0, Bool.or_eq_true, decide_eq_true_eq]
      rw [show (Td1Decide.aWcAt wRec.aWc0 w = true) ↔ (∃ j < 5, j ≠ w ∧ ({v w, v j} : B) ∈ AWc i₀) from aWcAt_ofEdges v (AWc i₀) hw]
      constructor
      · intro hmem
        rcases mem_union.mp hmem with htc | hpc
        · left; left; rw [hbu0]; simp only [Bool.or_eq_true, decide_eq_true_eq]
          obtain ⟨T, hvT, hTc⟩ := mem_tc.mp htc
          have hTm : T ∈ cblk c i₀ := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
          cases hi0 : i0Ge2
          · have h1 : (cblk c i₀).card = 1 := by rw [hi0] at hcsz; exact hcsz
            have hTxm : Tx ∈ cblk c i₀ := mem_filter.mpr ⟨mem_attach _ _, hTx_c⟩
            have hEq : T = Tx := Finset.card_le_one.mp (by omega) T hTm Tx hTxm
            exact Or.inl (hEq ▸ hvT)
          · obtain ⟨T0p, hT0eq, hT0c, hT0ne⟩ := hT0p_some hi0
            have h2 : (cblk c i₀).card = 2 := by rw [hi0] at hcsz; exact hcsz
            have heq2 : cblk c i₀ = {Tx, T0p} := (eq_of_subset_of_card_le
              (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTx_c⟩,
                singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_attach _ _, hT0c⟩)⟩)
              (by change (cblk c i₀).card ≤ _; rw [h2, card_pair hT0ne.symm])).symm
            rw [heq2] at hTm
            rcases (show T = Tx ∨ T = T0p by simpa using hTm) with rfl | rfl
            · exact Or.inl hvT
            · right; rw [hT0eq]; simp [hvT]
        · rcases hpc_decomp i₀ hpc with hxA | hyA | hwA
          · exfalso; exact disjoint_left.mp ((hA.1 _ hxA).2 Tx hTx_c) hTx_x (by simp)
          · exact Or.inl (Or.inr hyA)
          · exact Or.inr hwA
      · rintro ((hb | hyA) | ⟨j, hj, hne, he⟩)
        · exact (hbase_to_used i₀ (Or.inl (hbase_mem hb))).1
        · exact (haYW_no_aWc i₀ hyA).1
        · obtain ⟨p, hp, hpe⟩ := mem_image.mp he
          exact mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, by rw [hpe]; exact mem_insert_self _ _, (mem_filter.mp hp).2⟩)
    | 1, _ =>
      have hbu1 : wRec.ctx.baseU.get w 1 = (decide (w = a1) || decide (v w ∈ T₁.1)) := by
        have h1 : wRec.ctx.baseU.get w 1 = ((w == a1) || m1.get w) := by
          match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
        rw [h1]; simp only [m1, b5OfPred_get v _ hw, beq_iff_eq]; congr 1
      have hu1 : wRec.uUx.get w 1 = decide (j₁ ∈ used c A (v w)) := b5OfPred_get v _ hw
      have ha1 : wRec.aYW.get w 1 = decide (∃ y ∈ Y, (({y, v w} : B), j₁) ∈ A) := b5OfPred_get v _ hw
      have hbase_mem : wRec.ctx.baseU.get w 1 = true →
          (∃ T ∈ cblk c j₁, v w ∈ T.1) ∨ (({x, v w} : B), j₁) ∈ A := by
        rw [hbu1]; simp only [Bool.or_eq_true, decide_eq_true_eq]
        rintro (rfl | h2)
        · exact Or.inr hp₁A
        · exact Or.inl ⟨T₁, mem_filter.mpr ⟨mem_attach _ _, hT1_c⟩, h2⟩
      refine ⟨fun hb => by rw [hu1, decide_eq_true_eq]; exact (hbase_to_used j₁ (hbase_mem hb)).1,
        fun ha => by
          rw [ha1, decide_eq_true_eq] at ha
          refine ⟨by rw [hu1, decide_eq_true_eq]; exact (haYW_no_aWc j₁ ha).1, ?_⟩
          cases hb : wRec.ctx.baseU.get w 1; rfl
          exact absurd ha (hbase_to_used j₁ (hbase_mem hb)).2.1,
        fun hb => by
          cases hc' : Td1Decide.aWcAt wRec.aWc1 w; rfl
          exact absurd ((aWcAt_ofEdges v (AWc j₁) hw).mp hc') (hbase_to_used j₁ (hbase_mem hb)).2.2,
        fun ha => by
          rw [ha1, decide_eq_true_eq] at ha
          cases hc' : Td1Decide.aWcAt wRec.aWc1 w; rfl
          exact absurd ((aWcAt_ofEdges v (AWc j₁) hw).mp hc') (haYW_no_aWc j₁ ha).2,
        fun hex => ?_⟩
      have hcsz := (hexact_csz hex).2.1
      apply Bool.eq_iff_iff.mpr
      simp only [hu1, ha1, Bool.or_eq_true, decide_eq_true_eq]
      rw [show (Td1Decide.aWcAt wRec.aWc1 w = true) ↔ (∃ j < 5, j ≠ w ∧ ({v w, v j} : B) ∈ AWc j₁) from aWcAt_ofEdges v (AWc j₁) hw]
      constructor
      · intro hmem
        rcases mem_union.mp hmem with htc | hpc
        · left; left; rw [hbu1]; simp only [Bool.or_eq_true, decide_eq_true_eq]
          obtain ⟨T, hvT, hTc⟩ := mem_tc.mp htc
          have hEq : T = T₁ := Finset.card_le_one.mp (show (cblk c j₁).card ≤ 1 by rw [← csz]; omega)
            T (mem_filter.mpr ⟨mem_attach _ _, hTc⟩) T₁ (mem_filter.mpr ⟨mem_attach _ _, hT1_c⟩)
          exact Or.inr (hEq ▸ hvT)
        · rcases hpc_decomp j₁ hpc with hxA | hyA | hwA
          · left; left; rw [hbu1]; simp only [Bool.or_eq_true, decide_eq_true_eq]
            have hm : (({x, v w} : B), j₁) ∈ ai A x := mem_filter.mpr ⟨hxA, by simp⟩
            rw [hai_x_eq] at hm
            rcases (show (({x, v w} : B), j₁) = ({x, v a1}, j₁) ∨ (({x, v w} : B), j₁) = ({x, v a2}, j₂) by simpa using hm) with h1 | h2
            · have he1 : ({x, v w} : B) = {x, v a1} := congrArg Prod.fst h1
              have hvm : v w ∈ ({x, v a1} : B) := he1 ▸ mem_insert_of_mem (mem_singleton_self _)
              exact Or.inl (hv_inj w hw a1 ha1_lt ((show v w = x ∨ v w = v a1 by simpa using hvm).resolve_left (hvx w hw)))
            · exact absurd (congrArg Prod.snd h2) hj12
          · exact Or.inl (Or.inr hyA)
          · exact Or.inr hwA
      · rintro ((hb | hyA) | ⟨j, hj, hne, he⟩)
        · exact (hbase_to_used j₁ (hbase_mem hb)).1
        · exact (haYW_no_aWc j₁ hyA).1
        · obtain ⟨p, hp, hpe⟩ := mem_image.mp he
          exact mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, by rw [hpe]; exact mem_insert_self _ _, (mem_filter.mp hp).2⟩)
    | 2, _ =>
      have hbu2 : wRec.ctx.baseU.get w 2 = (decide (w = a2) || decide (v w ∈ T₂.1)) := by
        have h1 : wRec.ctx.baseU.get w 2 = ((w == a2) || m2.get w) := by
          match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
        rw [h1]; simp only [m2, b5OfPred_get v _ hw, beq_iff_eq]; congr 1
      have hu2 : wRec.uUx.get w 2 = decide (j₂ ∈ used c A (v w)) := b5OfPred_get v _ hw
      have ha2 : wRec.aYW.get w 2 = decide (∃ y ∈ Y, (({y, v w} : B), j₂) ∈ A) := b5OfPred_get v _ hw
      have hbase_mem : wRec.ctx.baseU.get w 2 = true →
          (∃ T ∈ cblk c j₂, v w ∈ T.1) ∨ (({x, v w} : B), j₂) ∈ A := by
        rw [hbu2]; simp only [Bool.or_eq_true, decide_eq_true_eq]
        rintro (rfl | h2)
        · exact Or.inr hp₂A
        · exact Or.inl ⟨T₂, mem_filter.mpr ⟨mem_attach _ _, hT2_c⟩, h2⟩
      refine ⟨fun hb => by rw [hu2, decide_eq_true_eq]; exact (hbase_to_used j₂ (hbase_mem hb)).1,
        fun ha => by
          rw [ha2, decide_eq_true_eq] at ha
          refine ⟨by rw [hu2, decide_eq_true_eq]; exact (haYW_no_aWc j₂ ha).1, ?_⟩
          cases hb : wRec.ctx.baseU.get w 2; rfl
          exact absurd ha (hbase_to_used j₂ (hbase_mem hb)).2.1,
        fun hb => by
          cases hc' : Td1Decide.aWcAt wRec.aWc2 w; rfl
          exact absurd ((aWcAt_ofEdges v (AWc j₂) hw).mp hc') (hbase_to_used j₂ (hbase_mem hb)).2.2,
        fun ha => by
          rw [ha2, decide_eq_true_eq] at ha
          cases hc' : Td1Decide.aWcAt wRec.aWc2 w; rfl
          exact absurd ((aWcAt_ofEdges v (AWc j₂) hw).mp hc') (haYW_no_aWc j₂ ha).2,
        fun hex => ?_⟩
      have hcsz := (hexact_csz hex).2.2.1
      apply Bool.eq_iff_iff.mpr
      simp only [hu2, ha2, Bool.or_eq_true, decide_eq_true_eq]
      rw [show (Td1Decide.aWcAt wRec.aWc2 w = true) ↔ (∃ j < 5, j ≠ w ∧ ({v w, v j} : B) ∈ AWc j₂) from aWcAt_ofEdges v (AWc j₂) hw]
      constructor
      · intro hmem
        rcases mem_union.mp hmem with htc | hpc
        · left; left; rw [hbu2]; simp only [Bool.or_eq_true, decide_eq_true_eq]
          obtain ⟨T, hvT, hTc⟩ := mem_tc.mp htc
          have hEq : T = T₂ := Finset.card_le_one.mp (show (cblk c j₂).card ≤ 1 by rw [← csz]; omega)
            T (mem_filter.mpr ⟨mem_attach _ _, hTc⟩) T₂ (mem_filter.mpr ⟨mem_attach _ _, hT2_c⟩)
          exact Or.inr (hEq ▸ hvT)
        · rcases hpc_decomp j₂ hpc with hxA | hyA | hwA
          · left; left; rw [hbu2]; simp only [Bool.or_eq_true, decide_eq_true_eq]
            have hm : (({x, v w} : B), j₂) ∈ ai A x := mem_filter.mpr ⟨hxA, by simp⟩
            rw [hai_x_eq] at hm
            rcases (show (({x, v w} : B), j₂) = ({x, v a1}, j₁) ∨ (({x, v w} : B), j₂) = ({x, v a2}, j₂) by simpa using hm) with h1 | h2
            · exact absurd (congrArg Prod.snd h1) hj12.symm
            · have he2 : ({x, v w} : B) = {x, v a2} := congrArg Prod.fst h2
              have hvm : v w ∈ ({x, v a2} : B) := he2 ▸ mem_insert_of_mem (mem_singleton_self _)
              exact Or.inl (hv_inj w hw a2 ha2_lt ((show v w = x ∨ v w = v a2 by simpa using hvm).resolve_left (hvx w hw)))
          · exact Or.inl (Or.inr hyA)
          · exact Or.inr hwA
      · rintro ((hb | hyA) | ⟨j, hj, hne, he⟩)
        · exact (hbase_to_used j₂ (hbase_mem hb)).1
        · exact (haYW_no_aWc j₂ hyA).1
        · obtain ⟨p, hp, hpe⟩ := mem_image.mp he
          exact mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, by rw [hpe]; exact mem_insert_self _ _, (mem_filter.mp hp).2⟩)
  -- Properness of aWc0, aWc1, aWc2
  have haWc_prop : ∀ idx₁ i₁ j₁' idx₂ i₂ j₂',
      (idx₁, i₁, j₁') ∈ Td1Decide.pairs5 → (idx₂, i₂, j₂') ∈ Td1Decide.pairs5 → idx₁ ≠ idx₂ →
      (i₁ = i₂ ∨ i₁ = j₂' ∨ j₁' = i₂ ∨ j₁' = j₂') →
      !(wRec.aWc0.get idx₁ && wRec.aWc0.get idx₂) ∧
      !(wRec.aWc1.get idx₁ && wRec.aWc1.get idx₂) ∧
      !(wRec.aWc2.get idx₁ && wRec.aWc2.get idx₂) := by
    intro idx₁ i₁ j₁' idx₂ i₂ j₂' hm1 hm2 hne hmeet
    obtain ⟨_, hi1, hj1, hij1⟩ := Td1Decide.pairs5_mem_props hm1
    obtain ⟨_, hi2, hj2, hij2⟩ := Td1Decide.pairs5_mem_props hm2
    have he_ne : ({v i₁, v j₁'} : B) ≠ {v i₂, v j₂'} := by
      intro heq
      have h1 : v i₁ ∈ ({v i₂, v j₂'} : B) := heq ▸ mem_insert_self _ _
      have h2 : v j₁' ∈ ({v i₂, v j₂'} : B) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hi_or : i₁ = i₂ ∨ i₁ = j₂' := by
        rcases (show v i₁ = v i₂ ∨ v i₁ = v j₂' by simpa using h1) with h | h
        · exact Or.inl (hv_inj i₁ hi1 i₂ hi2 h)
        · exact Or.inr (hv_inj i₁ hi1 j₂' hj2 h)
      have hj_or : j₁' = i₂ ∨ j₁' = j₂' := by
        rcases (show v j₁' = v i₂ ∨ v j₁' = v j₂' by simpa using h2) with h | h
        · exact Or.inl (hv_inj j₁' hj1 i₂ hi2 h)
        · exact Or.inr (hv_inj j₁' hj1 j₂' hj2 h)
      have hord1 : i₁ < j₁' := pairs5_lt hm1
      have hord2 : i₂ < j₂' := pairs5_lt hm2
      have hpair_eq : i₁ = i₂ ∧ j₁' = j₂' := by omega
      exact hne (pairs5_inj (hpair_eq.1 ▸ hpair_eq.2 ▸ hm1) hm2)
    have hdisj_col (col : I) : (!(b10OfEdges v (AWc col)).get idx₁ || !(b10OfEdges v (AWc col)).get idx₂) = true := by
      simp only [b10OfEdges_get v _ hm1, b10OfEdges_get v _ hm2, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h; push Not at h
      obtain ⟨p, hp, hpe⟩ := mem_image.mp h.1
      obtain ⟨q, hq, hqe⟩ := mem_image.mp h.2
      have hpq : p ≠ q := fun e => he_ne (hpe.symm.trans (e ▸ hqe))
      have hd_pq := (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).2
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      rw [hpe, hqe] at hd_pq
      rcases hmeet with rfl | rfl | rfl | rfl
      · exact disjoint_left.mp hd_pq (show v i₁ ∈ ({v i₁, v j₁'} : B) by simp) (show v i₁ ∈ ({v i₁, v j₂'} : B) by simp)
      · exact disjoint_left.mp hd_pq (show v i₁ ∈ ({v i₁, v j₁'} : B) by simp) (show v i₁ ∈ ({v i₂, v i₁} : B) by simp)
      · exact disjoint_left.mp hd_pq (show v j₁' ∈ ({v i₁, v j₁'} : B) by simp) (show v j₁' ∈ ({v j₁', v j₂'} : B) by simp)
      · exact disjoint_left.mp hd_pq (show v j₁' ∈ ({v i₁, v j₁'} : B) by simp) (show v j₁' ∈ ({v i₂, v j₁'} : B) by simp)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Bool.not_and, wRec]
    · exact hdisj_col i₀
    · exact hdisj_col j₁
    · exact hdisj_col j₂
  -- 5. Edge constraints for ew
  have hew_edges : ∀ idx i j, (idx, i, j) ∈ Td1Decide.pairs5 → wRec.ew.get idx = true →
      let ui := wRec.ac.get i + wRec.td.get i
      let uj := wRec.ac.get j + wRec.td.get j
      let sh := wRec.uUx.shCnt i j
      ui + uj ≥ 7 + sh ∧
      (wRec.pz.get i ≥ 1 → wRec.rd.get i = 5 → ui + uj ≥ 7 + wRec.pz.get i + sh) ∧
      (wRec.pz.get j ≥ 1 → wRec.rd.get j = 5 → ui + uj ≥ 7 + wRec.pz.get j + sh) ∧
      (wRec.pz.get i ≥ 1 → wRec.pz.get j ≥ 1 →
        wRec.pz.get i = 1 ∧ wRec.pz.get j = 1 ∧ wRec.rd.get i = 5 ∧ wRec.rd.get j = 5 ∧ ui = 4 ∧ uj = 4) := by
    intro idx i j hm hew
    obtain ⟨_, hi5, hj5, _⟩ := Td1Decide.pairs5_mem_props hm
    simp only [wRec, b10OfEdges_get v Ew hm, decide_eq_true_eq] at hew
    have heE : ({v i, v j} : B) ∈ E := (mem_filter.mp hew).1
    dsimp only
    rw [hv_ac i hi5, hv_td i hi5, hv_ac j hj5, hv_td j hj5, hv_pz i hi5, hv_pz j hj5,
        hv_rd i hi5, hv_rd j hj5, huUx_shCnt i j hi5 hj5]
    have hui_eq : ac A (v i) + td M (v i) = (used c A (v i)).card := by rw [used_card hc hA]; omega
    have huj_eq : ac A (v j) + td M (v j) = (used c A (v j)).card := by rw [used_card hc hA]; omega
    rw [hui_eq, huj_eq]
    have hlb_i := edge_used_inter_lb hA hmin hrx (hvx j hj5).symm heE
    have hlb_j := edge_used_inter_lb hA hmin hrx (hvx i hi5).symm (by rw [Finset.pair_comm]; exact heE)
    have hform (w : Nat) (hw : w < 5) (p : Entry) (hp : p ∈ pz (v w)) : ∃ y ∈ Y, p.1 = {y, v w} := by
      obtain ⟨y, hy, z, hzW, he, _⟩ := hblock p (mem_filter.mp hp).1
      have hvw : v w = z := by
        have h := (mem_filter.mp hp).2; rw [he] at h
        exact (show v w = y ∨ v w = z by simpa using h).resolve_left (fun e => hvY w hw (e ▸ hy))
      exact ⟨y, hy, hvw ▸ he⟩
    refine ⟨hlb_i.1, fun _ hri5 => hlb_i.2 hri5 (hform i hi5),
      fun _ hrj5 => by
        have h := hlb_j.2 hrj5 (hform j hj5)
        rw [inter_comm (used c A (v j)) (used c A (v i)), add_comm (used c A (v j)).card] at h
        exact h,
      fun hpi hpj => z_edge_pz_eq_one_ac2 hL hM hd hno6 hc hA hmin hrx (by omega) (hvW i hi5) (hvW j hj5) heE hpi hpj⟩
  -- 6. Y-counts, cov, mass bound, hcross bound, cov lower bounds
  have hcov0 := col_cov_eq hc hA i₀ Y W hpart hdisj_YW (hcol_x_no_Y i₀) oT0p
    (fun T hT => by
      have hi0T : i0Ge2 = true := by
        cases h : i0Ge2 with
        | true => rfl
        | false => rw [hT0p_none h] at hT; exact absurd hT (by simp)
      obtain ⟨T0p, heq, hT0c, hT0ne⟩ := hT0p_some hi0T
      rw [hT] at heq; injection heq with hEq; subst hEq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hT0c⟩,
        fun hx => hc T Tx hT0ne ⟨x, mem_inter.mpr ⟨hx, hTx_x⟩⟩ (hT0c.trans hTx_c.symm)⟩)
    (hx_T_disjY i₀)
  have hcov1 := col_cov_eq hc hA j₁ Y W hpart hdisj_YW (hcol_x_no_Y j₁) (some T₁)
    (fun T hT => by injection hT with hEq; subst hEq; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hT1_c⟩, hx_not_T1⟩)
    (hx_T_disjY j₁)
  have hcov2 := col_cov_eq hc hA j₂ Y W hpart hdisj_YW (hcol_x_no_Y j₂) (some T₂)
    (fun T hT => by injection hT with hEq; subst hEq; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hT2_c⟩, hx_not_T2⟩)
    (hx_T_disjY j₂)
  have haYW_u0 : wRec.aYW.u0.cnt = (W.filter fun w => ∃ y ∈ Y, (({y, w} : B), i₀) ∈ A).card :=
    b5OfPred_cnt v hv_inj W hW_eq _
  have haYW_u1 : wRec.aYW.u1.cnt = (W.filter fun w => ∃ y ∈ Y, (({y, w} : B), j₁) ∈ A).card :=
    b5OfPred_cnt v hv_inj W hW_eq _
  have haYW_u2 : wRec.aYW.u2.cnt = (W.filter fun w => ∃ y ∈ Y, (({y, w} : B), j₂) ∈ A).card :=
    b5OfPred_cnt v hv_inj W hW_eq _
  have hcov0_eq : wRec.cov.1 = (Y.filter fun y => i₀ ∈ used c A y).card := by
    dsimp only [Td1Decide.Td1W.cov]; rw [haYW_u0]; exact hcov0.2.symm
  have hcov1_eq : wRec.cov.2.1 = (Y.filter fun y => j₁ ∈ used c A y).card := by
    dsimp only [Td1Decide.Td1W.cov]; rw [haYW_u1]; exact hcov1.2.symm
  have hcov2_eq : wRec.cov.2.2 = (Y.filter fun y => j₂ ∈ used c A y).card := by
    dsimp only [Td1Decide.Td1W.cov]; rw [haYW_u2]; exact hcov2.2.symm
  have hcov_le6 : wRec.cov.1 ≤ 6 ∧ wRec.cov.2.1 ≤ 6 ∧ wRec.cov.2.2 ≤ 6 := by
    rw [hcov0_eq, hcov1_eq, hcov2_eq]
    exact ⟨(card_le_card (filter_subset _ Y)).trans hY.le,
           (card_le_card (filter_subset _ Y)).trans hY.le,
           (card_le_card (filter_subset _ Y)).trans hY.le⟩
  -- t0Y, t1Y, t2Y bounds
  have ht0_b : wRec.ctx.t0Min ≤ wRec.t0Y ∧ wRec.t0Y ≤ (if i0Ge2 then 4 else 0) := by
    cases hi0 : i0Ge2
    · have ho := hT0p_none hi0
      simp [wRec, Td1Decide.Td1W.ctx, hi0, t0Y, ho]
    · obtain ⟨T0p, hT0eq, hT0c, hT0ne⟩ := hT0p_some hi0
      have hxT0 : x ∉ T0p.1 := fun hx => hc T0p Tx hT0ne ⟨x, mem_inter.mpr ⟨hx, hTx_x⟩⟩ (hT0c.trans hTx_c.symm)
      have hsp := hT_nonx T0p hxT0
      have hm0c : m0.cnt = (T0p.1 ∩ W).card := by
        simp only [m0, hT0eq, Option.elim_some]; rw [b5OfPred_cnt v hv_inj W hW_eq]
        congr 1; ext u; simp [and_comm]
      have h3 : 3 ≤ T0p.1.card := (mem_filter.mp T0p.2).2
      have h4 : T0p.1.card ≤ 4 := QuadFrame.maxSize hL T0p.1 (QuadCore.subset hM (mem_filter.mp T0p.2).1)
      simp only [wRec, Td1Decide.Td1W.ctx, hi0, ite_true, t0Y, hT0eq, Option.elim_some]
      omega
  have ht1_b : wRec.ctx.t1Min ≤ wRec.t1Y ∧ wRec.t1Y ≤ (if wRec.ctx.exactU then (if qT1 then 4 else 3) else 4) := by
    have hsp := hT_nonx T₁ hx_not_T1
    have hm1c : m1.cnt = (T₁.1 ∩ W).card := by
      simp only [m1]; rw [b5OfPred_cnt v hv_inj W hW_eq]; congr 1; ext u; simp [and_comm]
    have h3 : 3 ≤ T₁.1.card := (mem_filter.mp T₁.2).2
    have h4 : T₁.1.card ≤ 4 := QuadFrame.maxSize hL T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1)
    constructor
    · change (if qT1 then 4 else 3) - m1.cnt ≤ (T₁.1 ∩ Y).card
      cases hq : qT1
      · simp only [Bool.false_eq_true, ite_false]; omega
      · have := hT1_q hq; simp only [ite_true]; omega
    · change (T₁.1 ∩ Y).card ≤ _
      by_cases hex : wRec.ctx.exactU = true
      · rw [if_pos hex]
        cases hq : qT1
        · have h3' := (hexact_csz hex).2.2.2.1 hq; simp only [Bool.false_eq_true, ite_false]; omega
        · simp only [ite_true]; omega
      · rw [if_neg hex]; omega
  have ht2_b : wRec.ctx.t2Min ≤ wRec.t2Y ∧ wRec.t2Y ≤ (if wRec.ctx.exactU then 3 else 4) := by
    have hsp := hT_nonx T₂ hx_not_T2
    have hm2c : m2.cnt = (T₂.1 ∩ W).card := by
      simp only [m2]; rw [b5OfPred_cnt v hv_inj W hW_eq]; congr 1; ext u; simp [and_comm]
    have h3 : 3 ≤ T₂.1.card := (mem_filter.mp T₂.2).2
    have h4 : T₂.1.card ≤ 4 := QuadFrame.maxSize hL T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1)
    constructor
    · change 3 - m2.cnt ≤ (T₂.1 ∩ Y).card; omega
    · change (T₂.1 ∩ Y).card ≤ _
      by_cases hex : wRec.ctx.exactU = true
      · rw [if_pos hex]; have h3' := (hexact_csz hex).2.2.2.2; omega
      · rw [if_neg hex]; omega
  have hex_zero : wRec.ctx.exactU = true → wRec.ex0 = 0 ∧ wRec.ex1 = 0 ∧ wRec.ex2 = 0 := by
    intro hex
    obtain ⟨hc0, hc1, hc2, _, _⟩ := hexact_csz hex
    refine ⟨?_, ?_, ?_⟩
    · change ex0 = 0
      cases hi0 : i0Ge2
      · have ho := hT0p_none hi0
        have hemp : Ts0 = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr; intro T hT
          have h1 : (cblk c i₀).card = 1 := by rw [hi0] at hc0; exact hc0
          have hEq := Finset.card_le_one.mp (by omega) T (mem_filter.mp hT).1 Tx (mem_filter.mpr ⟨mem_attach _ _, hTx_c⟩)
          exact (mem_filter.mp hT).2 (hEq ▸ hTx_x)
        simp [ex0, ho, hemp]
      · obtain ⟨T0p, hT0eq, hT0c, hT0ne⟩ := hT0p_some hi0
        have hemp : Ts0.erase T0p = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr; intro T hT
          obtain ⟨hTne, hTs0⟩ := mem_erase.mp hT
          have h2 : (cblk c i₀).card = 2 := by rw [hi0] at hc0; exact hc0
          have heq2 : cblk c i₀ = {Tx, T0p} := (eq_of_subset_of_card_le
            (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTx_c⟩,
              singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_attach _ _, hT0c⟩)⟩)
            (by change (cblk c i₀).card ≤ _; rw [h2, card_pair hT0ne.symm])).symm
          have hTm := (mem_filter.mp hTs0).1; rw [heq2] at hTm
          rcases (show T = Tx ∨ T = T0p by simpa using hTm) with rfl | rfl
          · exact (mem_filter.mp hTs0).2 hTx_x
          · exact hTne rfl
        simp [ex0, hT0eq, hemp]
    · have hemp : Ts1.erase T₁ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro T hT
        obtain ⟨hTne, hTs1⟩ := mem_erase.mp hT
        exact hTne (Finset.card_le_one.mp (show (cblk c j₁).card ≤ 1 by rw [← csz]; omega)
          T (mem_filter.mp hTs1).1 T₁ (mem_filter.mpr ⟨mem_attach _ _, hT1_c⟩))
      simp [wRec, ex1, hemp]
    · have hemp : Ts2.erase T₂ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro T hT
        obtain ⟨hTne, hTs2⟩ := mem_erase.mp hT
        exact hTne (Finset.card_le_one.mp (show (cblk c j₂).card ≤ 1 by rw [← csz]; omega)
          T (mem_filter.mp hTs2).1 T₂ (mem_filter.mpr ⟨mem_attach _ _, hT2_c⟩))
      simp [wRec, ex2, hemp]
  -- Mass bound and 1 ≤ P
  have hP_eq : wRec.P = P.card := by simp only [Td1Decide.Td1W.P, wRec, hP_sum5]
  have hmass_sharp : 33 + Td1Decide.c2 wRec.t0Y + Td1Decide.c2 wRec.t1Y + Td1Decide.c2 wRec.t2Y +
      wRec.q0 + wRec.q1 + wRec.q2 ≤ 3 * wRec.rVal + 2 * wRec.P := by
    let Q0 := (A.filter fun p => p.2 = i₀ ∧ p.1 ⊆ Y).image Prod.fst
    let Q1 := (A.filter fun p => p.2 = j₁ ∧ p.1 ⊆ Y).image Prod.fst
    let Q2 := (A.filter fun p => p.2 = j₂ ∧ p.1 ⊆ Y).image Prod.fst
    let K_T : Finset B := oT0p.elim ({T₁.1, T₂.1} : Finset B) (fun T0p => {T0p.1, T₁.1, T₂.1})
    let K : Finset B := K_T ∪ Q0 ∪ Q1 ∪ Q2
    have hKM : K ⊆ M := by
      intro b hb
      simp only [K, mem_union] at hb
      rcases hb with ((hT | hQ0) | hQ1) | hQ2
      · cases ho : oT0p with
        | none =>
          simp only [K_T, ho, Option.elim_none, mem_insert, mem_singleton] at hT
          rcases hT with rfl | rfl
          · exact (mem_filter.mp T₁.2).1
          · exact (mem_filter.mp T₂.2).1
        | some T0p =>
          simp only [K_T, ho, Option.elim_some, mem_insert, mem_singleton] at hT
          rcases hT with rfl | rfl | rfl
          · exact (mem_filter.mp T0p.2).1
          · exact (mem_filter.mp T₁.2).1
          · exact (mem_filter.mp T₂.2).1
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ0; exact (mem_filter.mp (hA.1 p (mem_filter.mp hp).1).1).1
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ1; exact (mem_filter.mp (hA.1 p (mem_filter.mp hp).1).1).1
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ2; exact (mem_filter.mp (hA.1 p (mem_filter.mp hp).1).1).1
    have hKdisj : ∀ b ∈ K, ∀ T ∈ R, b ≠ T.1 := by
      intro b hb T hTR heq; subst heq
      have hnot := (mem_filter.mp hTR).2
      have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
      simp only [K, mem_union] at hb
      rcases hb with ((hT | hQ0) | hQ1) | hQ2
      · cases ho : oT0p with
        | none =>
          simp only [K_T, ho, Option.elim_none, mem_insert, mem_singleton] at hT
          rcases hT with h | h
          · exact hnot (by rw [Subtype.ext h, hT1_c, husedx_eq]; simp)
          · exact hnot (by rw [Subtype.ext h, hT2_c, husedx_eq]; simp)
        | some T0p =>
          have hi0T : i0Ge2 = true := by
            cases h : i0Ge2 with
            | true => rfl
            | false => rw [hT0p_none h] at ho; exact absurd ho (by simp)
          obtain ⟨T0p', heq', hT0c, _⟩ := hT0p_some hi0T
          rw [ho] at heq'; injection heq' with hEq; subst hEq
          simp only [K_T, ho, Option.elim_some, mem_insert, mem_singleton] at hT
          rcases hT with h | h | h
          · exact hnot (by rw [Subtype.ext h, hT0c, husedx_eq]; simp)
          · exact hnot (by rw [Subtype.ext h, hT1_c, husedx_eq]; simp)
          · exact hnot (by rw [Subtype.ext h, hT2_c, husedx_eq]; simp)
      · obtain ⟨p, hp, hpe⟩ := mem_image.mp hQ0; have h2 := pair2 (hA.1 p (mem_filter.mp hp).1).1; rw [hpe] at h2; omega
      · obtain ⟨p, hp, hpe⟩ := mem_image.mp hQ1; have h2 := pair2 (hA.1 p (mem_filter.mp hp).1).1; rw [hpe] at h2; omega
      · obtain ⟨p, hp, hpe⟩ := mem_image.mp hQ2; have h2 := pair2 (hA.1 p (mem_filter.mp hp).1).1; rw [hpe] at h2; omega
    have hsharp := used_cover_mass_R_sharp hL hM x Y hY hfull K hKM hKdisj
    rw [hux3, hsumP] at hsharp
    -- Evaluate ∑ b ∈ K, (b ∩ Y).card.choose 2
    have hQ_sum (col : I) : ∑ b ∈ (A.filter fun p => p.2 = col ∧ p.1 ⊆ Y).image Prod.fst, (b ∩ Y).card.choose 2 =
        (A.filter fun p => p.2 = col ∧ p.1 ⊆ Y).card := by
      rw [sum_image (fun a ha b hb he => by
        by_contra hne; exact (hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne).1 he)]
      calc ∑ p ∈ A.filter fun p => p.2 = col ∧ p.1 ⊆ Y, (p.1 ∩ Y).card.choose 2 =
            ∑ _p ∈ A.filter fun p => p.2 = col ∧ p.1 ⊆ Y, 1 := sum_congr rfl fun p hp => by
              rw [inter_eq_left.mpr (mem_filter.mp hp).2.2, pair2 (hA.1 p (mem_filter.mp hp).1).1]; decide
        _ = (A.filter fun p => p.2 = col ∧ p.1 ⊆ Y).card := by simp
    have hdisj_T_Q (col : I) : Disjoint K_T ((A.filter fun p => p.2 = col ∧ p.1 ⊆ Y).image Prod.fst) :=
      disjoint_left.mpr fun b h1 h2 => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
        have h2c := pair2 (hA.1 p (mem_filter.mp hp).1).1
        cases ho : oT0p with
        | none =>
          simp only [K_T, ho, Option.elim_none, mem_insert, mem_singleton] at h1
          rcases h1 with h | h
          · have h3 := (mem_filter.mp T₁.2).2; rw [← h] at h3; omega
          · have h3 := (mem_filter.mp T₂.2).2; rw [← h] at h3; omega
        | some T0p =>
          simp only [K_T, ho, Option.elim_some, mem_insert, mem_singleton] at h1
          rcases h1 with h | h | h
          · have h3 := (mem_filter.mp T0p.2).2; rw [← h] at h3; omega
          · have h3 := (mem_filter.mp T₁.2).2; rw [← h] at h3; omega
          · have h3 := (mem_filter.mp T₂.2).2; rw [← h] at h3; omega
    have hdisj_QQ (c1 c2 : I) (hne : c1 ≠ c2) :
        Disjoint ((A.filter fun p => p.2 = c1 ∧ p.1 ⊆ Y).image Prod.fst)
          ((A.filter fun p => p.2 = c2 ∧ p.1 ⊆ Y).image Prod.fst) :=
      disjoint_left.mpr fun b h1 h2 => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
        obtain ⟨q, hq, hqe⟩ := mem_image.mp h2
        have hpq : p ≠ q := fun e => hne ((mem_filter.mp hp).2.1.symm.trans (e ▸ (mem_filter.mp hq).2.1))
        exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).1 hqe.symm
    have hK_sum : ∑ b ∈ K, (b ∩ Y).card.choose 2 =
        Td1Decide.c2 wRec.t0Y + Td1Decide.c2 wRec.t1Y + Td1Decide.c2 wRec.t2Y + wRec.q0 + wRec.q1 + wRec.q2 := by
      have hc2_eq (n : Nat) : n.choose 2 = Td1Decide.c2 n := by
        rw [Nat.choose_two_right]; rfl
      simp only [K]
      rw [sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_T_Q j₂, hdisj_QQ i₀ j₂ hi02⟩, hdisj_QQ j₁ j₂ hj12⟩),
          sum_union (disjoint_union_left.mpr ⟨hdisj_T_Q j₁, hdisj_QQ i₀ j₁ hi01⟩),
          sum_union (hdisj_T_Q i₀), hQ_sum i₀, hQ_sum j₁, hQ_sum j₂]
      have hT12_ne : T₁.1 ≠ T₂.1 := fun e => hj12 (hT1_c.symm.trans (Subtype.ext e ▸ hT2_c))
      cases ho : oT0p with
      | none =>
        simp only [K_T, ho, Option.elim_none, sum_pair hT12_ne, wRec, t0Y, t1Y, t2Y, q0, q1, q2, hc2_eq, Td1Decide.c2]
        omega
      | some T0p =>
        have hi0T : i0Ge2 = true := by
          cases h : i0Ge2 with
          | true => rfl
          | false => rw [hT0p_none h] at ho; exact absurd ho (by simp)
        obtain ⟨T0p', heq', hT0c, _⟩ := hT0p_some hi0T
        rw [ho] at heq'; injection heq' with hEq; subst hEq
        have h01 : T0p.1 ≠ T₁.1 := fun e => hi01 (hT0c.symm.trans (Subtype.ext e ▸ hT1_c))
        have h02 : T0p.1 ≠ T₂.1 := fun e => hi02 (hT0c.symm.trans (Subtype.ext e ▸ hT2_c))
        have hnin : T0p.1 ∉ ({T₁.1, T₂.1} : Finset B) := by simp [h01, h02]
        simp only [K_T, ho, Option.elim_some, sum_insert hnin, sum_pair hT12_ne, wRec, t0Y, t1Y, t2Y, q0, q1, q2, hc2_eq]
        omega
    rw [hK_sum] at hsharp
    rw [hP_eq]; change _ ≤ 3 * rVal + 2 * P.card; omega
  have hP_ge1 : 1 ≤ wRec.P := by
    have hr10 : wRec.rVal ≤ 10 := hrVal_le
    omega
  -- hcross bound
  have hhcross : ((if wRec.pz.x0 ≥ 1 then wRec.rd.x0 - (Td1Decide.degB10 wRec.ew).x0 else 0) +
      (if wRec.pz.x1 ≥ 1 then wRec.rd.x1 - (Td1Decide.degB10 wRec.ew).x1 else 0) +
      (if wRec.pz.x2 ≥ 1 then wRec.rd.x2 - (Td1Decide.degB10 wRec.ew).x2 else 0) +
      (if wRec.pz.x3 ≥ 1 then wRec.rd.x3 - (Td1Decide.degB10 wRec.ew).x3 else 0) +
      (if wRec.pz.x4 ≥ 1 then wRec.rd.x4 - (Td1Decide.degB10 wRec.ew).x4 else 0)) +
      (wRec.t0Y + wRec.t1Y + wRec.t2Y + wRec.ex0 + wRec.ex1 + wRec.ex2) +
      (wRec.cov.1 + wRec.cov.2.1 + wRec.cov.2.2) ≤ 12 + wRec.P := by
    -- Pointwise at each y ∈ Y: (nb E y ∩ Z).card + td_U(y) + |used y ∩ U| ≤ 2 + ac_F(y)
    have hpt (y : V) (hy : y ∈ Y) :
        (nb E y ∩ Z).card + (tc c y ∩ used c A x).card + (used c A y ∩ used c A x).card ≤
          2 + (P.filter fun p => y ∈ p.1).card := by
      have hdeg_le := deg_E_add_td_le hM hc hA (Z := Z) (fun h => hxW (mem_filter.mp h).1) hy
      have hFsub : F ⊆ used c A y := fun i hi =>
        (mem_union.mp (hfull y hy ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
      have hF4 : F.card = 4 := by
        change ((univ : Finset I) \ used c A x).card = 4
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
      have hdisj_FU : Disjoint F (used c A y ∩ used c A x) :=
        disjoint_left.mpr fun i h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
      have hu_eq : (used c A y).card = 4 + (used c A y ∩ used c A x).card := by
        have hun : used c A y = F ∪ (used c A y ∩ used c A x) := by
          ext i; simp only [mem_union, mem_inter, F, mem_sdiff, mem_univ, true_and]
          constructor
          · intro hi; by_cases hx : i ∈ used c A x
            · exact Or.inr ⟨hi, hx⟩
            · exact Or.inl hx
          · rintro (h | ⟨h, _⟩)
            · exact hFsub (mem_sdiff.mpr ⟨mem_univ _, h⟩)
            · exact h
        conv_lhs => rw [hun]
        rw [card_union_of_disjoint hdisj_FU, hF4]
      have htc_pc_disj : Disjoint (tc c y) (pc A y) := disjoint_left.mpr fun i h1 h2 => by
        obtain ⟨T, hyT, hTc⟩ := mem_tc.mp h1; obtain ⟨p, hpA, hyp, hpc⟩ := mem_pc.mp h2
        exact disjoint_left.mp ((hA.1 p hpA).2 T (hTc.trans hpc.symm)) hyT hyp
      have hF_split : (tc c y ∩ F).card + (pc A y ∩ F).card = 4 := by
        have hun : F = (tc c y ∩ F) ∪ (pc A y ∩ F) := by
          ext i; simp only [mem_union, mem_inter]
          constructor
          · intro hi; rcases mem_union.mp (hFsub hi) with h | h
            · exact Or.inl ⟨h, hi⟩
            · exact Or.inr ⟨h, hi⟩
          · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
        rw [← card_union_of_disjoint (htc_pc_disj.mono inter_subset_left inter_subset_left), ← hun, hF4]
      have htd_eq : td M y = (tc c y ∩ F).card + (tc c y ∩ used c A x).card := by
        rw [← tc_card hc]
        have hun : tc c y = (tc c y ∩ F) ∪ (tc c y ∩ used c A x) := by
          ext i; simp only [mem_union, mem_inter, F, mem_sdiff, mem_univ, true_and]
          by_cases h : i ∈ used c A x <;> simp [h]
        conv_lhs => rw [hun]
        rw [card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2)]
      have hpcF_eq : (pc A y ∩ F).card = (P.filter fun p => y ∈ p.1).card := by
        refine (card_bij (fun p _ => p.2) ?_ ?_ ?_).symm
        · intro p hp; obtain ⟨hpP, hyp⟩ := mem_filter.mp hp; obtain ⟨hpA, hpF, _⟩ := mem_filter.mp hpP
          exact mem_inter.mpr ⟨mem_pc.mpr ⟨p, hpA, hyp, rfl⟩, mem_sdiff.mpr ⟨mem_univ _, hpF⟩⟩
        · intro p hp q hq heq; by_contra hne
          exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1
            q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 heq) (mem_filter.mp hp).2 (mem_filter.mp hq).2
        · intro i hi; obtain ⟨hip, hiF⟩ := mem_inter.mp hi; obtain ⟨p, hpA, hyp, rfl⟩ := mem_pc.mp hip
          exact ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, (mem_sdiff.mp hiF).2, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, rfl⟩
      change (nb E y ∩ Z).card + td M y + (used c A y).card ≤ 10 at hdeg_le
      omega
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hY] at hsum
    -- Sum 1: ∑ y ∈ Y, (nb E y ∩ Z).card = ∑_{w < 5} (if pz w ≥ 1 then rd w - eW w else 0)
    have hs1 : ∑ y ∈ Y, (nb E y ∩ Z).card =
        (if wRec.pz.x0 ≥ 1 then wRec.rd.x0 - (Td1Decide.degB10 wRec.ew).x0 else 0) +
        (if wRec.pz.x1 ≥ 1 then wRec.rd.x1 - (Td1Decide.degB10 wRec.ew).x1 else 0) +
        (if wRec.pz.x2 ≥ 1 then wRec.rd.x2 - (Td1Decide.degB10 wRec.ew).x2 else 0) +
        (if wRec.pz.x3 ≥ 1 then wRec.rd.x3 - (Td1Decide.degB10 wRec.ew).x3 else 0) +
        (if wRec.pz.x4 ≥ 1 then wRec.rd.x4 - (Td1Decide.degB10 wRec.ew).x4 else 0) := by
      have h1 : ∑ y ∈ Y, (nb E y ∩ Z).card = ∑ z ∈ Z, (nb E z ∩ Y).card := by
        rw [sum_inter_incidence Y (nb E) Z]
        refine sum_congr rfl fun z _ => ?_
        have heq : Y.filter (fun y => z ∈ nb E y) = nb E z ∩ Y := by
          ext y; simp only [mem_filter, mem_inter, mem_nb, Finset.pair_comm, and_comm]
        rw [heq]
      have h2 : ∑ z ∈ Z, (nb E z ∩ Y).card = ∑ w ∈ Finset.range 5, if 1 ≤ (pz (v w)).card then (nb E (v w) ∩ Y).card else 0 := by
        have hZeq : Z = ((Finset.range 5).filter fun w => 1 ≤ (pz (v w)).card).image v := by
          ext u
          have hW_eq' : W = {v 0, v 1, v 2, v 3, v 4} := hW_eq
          change u ∈ W.filter (fun z => 1 ≤ (pz z).card) ↔ _
          rw [mem_filter, hW_eq']
          simp only [mem_insert, mem_singleton, mem_image, mem_filter, mem_range]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl, hp⟩
            · exact ⟨0, ⟨by omega, hp⟩, rfl⟩
            · exact ⟨1, ⟨by omega, hp⟩, rfl⟩
            · exact ⟨2, ⟨by omega, hp⟩, rfl⟩
            · exact ⟨3, ⟨by omega, hp⟩, rfl⟩
            · exact ⟨4, ⟨by omega, hp⟩, rfl⟩
          · rintro ⟨w, ⟨hw, hp⟩, rfl⟩; refine ⟨?_, hp⟩
            have := hvW w hw; rw [hW_eq'] at this; simpa using this
        rw [hZeq, sum_image (fun a ha b hb h => hv_inj a (mem_range.mp (mem_filter.mp ha).1) b (mem_range.mp (mem_filter.mp hb).1) h),
            sum_filter]
      rw [h1, h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hterm_if (w : Nat) (hw : w < 5) :
          (if 1 ≤ (pz (v w)).card then (nb E (v w) ∩ Y).card else 0) =
          (if wRec.pz.get w ≥ 1 then wRec.rd.get w - (Td1Decide.degB10 wRec.ew).get w else 0) := by
        rw [hv_pz w hw]
        by_cases hp : 1 ≤ (pz (v w)).card
        · simp only [ge_iff_le, hp, ite_true]
          rw [hv_rd w hw, hew_eq_E_of_pz w hw hp]; have := hnb_split w hw; omega
        · simp only [ge_iff_le, hp, ite_false]
      rw [hterm_if 0 (by omega), hterm_if 1 (by omega), hterm_if 2 (by omega),
          hterm_if 3 (by omega), hterm_if 4 (by omega)]
      rfl
    have hinc_I (f : V → Finset I) : ∑ y ∈ Y, (f y ∩ ({i₀, j₁, j₂} : Finset I)).card =
        ∑ col ∈ ({i₀, j₁, j₂} : Finset I), (Y.filter fun y => col ∈ f y).card := by
      simp_rw [Finset.card_filter, Finset.card_eq_sum_ones]
      calc ∑ y ∈ Y, ∑ _ ∈ f y ∩ ({i₀, j₁, j₂} : Finset I), 1
          = ∑ y ∈ Y, ∑ col ∈ ({i₀, j₁, j₂} : Finset I), if col ∈ f y then 1 else 0 :=
            sum_congr rfl fun y _ => by
              rw [← sum_filter]; congr 1; ext col; simp only [mem_inter, mem_filter, and_comm]
        _ = ∑ col ∈ ({i₀, j₁, j₂} : Finset I), ∑ y ∈ Y, if col ∈ f y then 1 else 0 := sum_comm
    -- Sum 2: ∑ y ∈ Y, (tc c y ∩ used c A x).card = t0Y + t1Y + t2Y + ex0 + ex1 + ex2
    have hs2 : ∑ y ∈ Y, (tc c y ∩ used c A x).card =
        wRec.t0Y + wRec.t1Y + wRec.t2Y + wRec.ex0 + wRec.ex1 + wRec.ex2 := by
      have h1 : ∑ y ∈ Y, (tc c y ∩ used c A x).card =
          ∑ col ∈ ({i₀, j₁, j₂} : Finset I), (Y.filter fun y => col ∈ tc c y).card := by
        simp_rw [husedx_eq]; exact hinc_I (tc c)
      rw [h1, sum_insert (by simp [hi01, hi02]), sum_pair hj12, hcov0.1, hcov1.1, hcov2.1]
      simp only [wRec, t0Y, t1Y, t2Y, ex0, ex1, ex2, Ts0, Ts1, Ts2, Option.elim_some]; omega
    -- Sum 3: ∑ y ∈ Y, (used c A y ∩ used c A x).card = cov.1 + cov.2.1 + cov.2.2
    have hs3 : ∑ y ∈ Y, (used c A y ∩ used c A x).card = wRec.cov.1 + wRec.cov.2.1 + wRec.cov.2.2 := by
      have h1 : ∑ y ∈ Y, (used c A y ∩ used c A x).card =
          ∑ col ∈ ({i₀, j₁, j₂} : Finset I), (Y.filter fun y => col ∈ used c A y).card := by
        simp_rw [husedx_eq]; exact hinc_I (used c A)
      rw [h1, sum_insert (by simp [hi01, hi02]), sum_pair hj12, ← hcov0_eq, ← hcov1_eq, ← hcov2_eq]; omega
    -- Sum 4: ∑ y ∈ Y, (P.filter fun p => y ∈ p.1).card = P.card
    have hs4 : ∑ y ∈ Y, (P.filter fun p => y ∈ p.1).card = wRec.P := by
      rw [hP_eq, ← sum_inter_incidence P Prod.fst Y]
      calc ∑ p ∈ P, (p.1 ∩ Y).card = ∑ _p ∈ P, 1 := sum_congr rfl fun p hp => by
            obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
            have hzY : z ∉ Y := fun h => disjoint_left.mp hdisj_YW h hz
            have eq : p.1 ∩ Y = {y} := by ext u; simp [he, hy, hzY]
            rw [eq, card_singleton]
        _ = P.card := by simp
    rw [hs1, hs2, hs3, hs4] at hsum; omega
  -- cov lower bounds for w < 5 with pz ≥ 1
  have hcov_lb : ∀ w < 5, wRec.pz.get w ≥ 1 →
      (wRec.uUx.u0.get w = false → wRec.rd.get w - (Td1Decide.degB10 wRec.ew).get w + wRec.pz.get w ≤ wRec.cov.1) ∧
      (wRec.uUx.u1.get w = false → wRec.rd.get w - (Td1Decide.degB10 wRec.ew).get w + wRec.pz.get w ≤ wRec.cov.2.1) ∧
      (wRec.uUx.u2.get w = false → wRec.rd.get w - (Td1Decide.degB10 wRec.ew).get w + wRec.pz.get w ≤ wRec.cov.2.2) := by
    intro w hw hp1
    rw [hv_pz w hw] at hp1 ⊢
    rw [hv_rd w hw, hew_eq_E_of_pz w hw hp1]
    have hsp := hnb_split w hw
    have hdiff : rdeg M A (v w) - (nb E (v w) ∩ W).card = (nb E (v w) ∩ Y).card := by omega
    rw [hdiff, hcov0_eq, hcov1_eq, hcov2_eq]
    have hfor_col (col : I) (hnot : col ∉ used c A (v w)) :
        (nb E (v w) ∩ Y).card + (pz (v w)).card ≤ (Y.filter fun y => col ∈ used c A y).card := by
      let PzY := Y.filter fun y => ∃ p ∈ pz (v w), y ∈ p.1
      have hsub1 : nb E (v w) ∩ Y ⊆ Y.filter (fun y => col ∈ used c A y) := fun y hy => by
        obtain ⟨hyE, hyY⟩ := mem_inter.mp hy
        have hun := no_add hA hmin (mem_nb.mp hyE)
        have hmem : col ∈ used c A (v w) ∪ used c A y := hun ▸ mem_univ col
        exact mem_filter.mpr ⟨hyY, (mem_union.mp hmem).resolve_left hnot⟩
      have hsub2 : PzY ⊆ Y.filter (fun y => col ∈ used c A y) := fun y hy => by
        obtain ⟨hyY, p, hp, hyp⟩ := mem_filter.mp hy
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
        have hcolx := (mem_filter.mp (mem_filter.mp hp).1).2.1
        have hvp := (mem_filter.mp hp).2
        have hyw : y ≠ v w := fun e => hvY w hw (e ▸ hyY)
        obtain ⟨u, _, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hvp
        have huy : u = y := ((show y = v w ∨ y = u by simpa [hpeq] using hyp).resolve_left hyw).symm
        have hp' : (({y, v w} : B), p.2) ∈ A := by rw [Finset.pair_comm, ← huy, ← hpeq]; exact hpA
        have hun := recolor_used_univ hA hmin (mem_nb.mp hyY) hp' hcolx
        have hmem : col ∈ used c A y ∪ used c A (v w) := hun ▸ mem_univ col
        exact mem_filter.mpr ⟨hyY, (mem_union.mp hmem).resolve_right hnot⟩
      have hdisj_EY : Disjoint (nb E (v w) ∩ Y) PzY := disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨p, hp, hyp⟩ := (mem_filter.mp h2).2
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
        have hvp := (mem_filter.mp hp).2
        have hyw : y ≠ v w := fun e => hvY w hw (e ▸ (mem_filter.mp h2).1)
        obtain ⟨u, _, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hvp
        have huy : u = y := ((show y = v w ∨ y = u by simpa [hpeq] using hyp).resolve_left hyw).symm
        exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, hpA, by rw [hpeq, huy]⟩)
      have hPzY_card : PzY.card = (pz (v w)).card := by
        refine (card_bij (fun p hp => (hblock p (mem_filter.mp hp).1).choose) ?_ ?_ ?_).symm
        · intro p hp; obtain ⟨hyY, _, _, he', _⟩ := (hblock p (mem_filter.mp hp).1).choose_spec
          let y' := (hblock p (mem_filter.mp hp).1).choose
          exact mem_filter.mpr ⟨hyY, p, hp, show y' ∈ p.1 by rw [he']; exact mem_insert_self _ _⟩
        · intro p hp q hq heq; by_contra hne
          obtain ⟨hy1, z1, _, he1, _⟩ := (hblock p (mem_filter.mp hp).1).choose_spec
          obtain ⟨hy2, z2, _, he2, _⟩ := (hblock q (mem_filter.mp hq).1).choose_spec
          have hz1 : v w = z1 := by
            have h := (mem_filter.mp hp).2; rw [he1] at h
            exact (show v w = _ ∨ v w = z1 by simpa using h).resolve_left (fun e => hvY w hw (e ▸ hy1))
          have hz2 : v w = z2 := by
            have h := (mem_filter.mp hq).2; rw [he2] at h
            exact (show v w = _ ∨ v w = z2 by simpa using h).resolve_left (fun e => hvY w hw (e ▸ hy2))
          exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).1
            (by rw [he1, he2, heq, ← hz1, ← hz2])
        · intro y hy; obtain ⟨hyY, p, hp, hyp⟩ := mem_filter.mp hy; refine ⟨p, hp, ?_⟩
          obtain ⟨_, z1, hz1W, he1, _⟩ := (hblock p (mem_filter.mp hp).1).choose_spec
          rw [he1] at hyp
          exact ((show y = _ ∨ y = z1 by simpa using hyp).resolve_right (fun e => disjoint_left.mp hdisj_YW hyY (e ▸ hz1W))).symm
      have hle := card_le_card (union_subset hsub1 hsub2)
      rw [card_union_of_disjoint hdisj_EY, hPzY_card] at hle; exact hle
    refine ⟨fun hf => hfor_col i₀ (by simp only [wRec, uUx_mat, b5OfPred_get v _ hw, decide_eq_false_iff_not] at hf; exact hf),
      fun hf => hfor_col j₁ (by simp only [wRec, uUx_mat, b5OfPred_get v _ hw, decide_eq_false_iff_not] at hf; exact hf),
      fun hf => hfor_col j₂ (by simp only [wRec, uUx_mat, b5OfPred_get v _ hw, decide_eq_false_iff_not] at hf; exact hf)⟩
  -- Assemble wRec.Valid and apply checkCase_sound!
  have hValid : wRec.Valid :=
    ⟨hm0_cand, hm1_cand, hm2_cand, hov01, hov02, hov12,
     hew_valid, haW_valid, haWc_valid, hv_props, huUx_props, haWc_prop, hew_edges,
     ht0_b.1, ht0_b.2, ht1_b.1, ht1_b.2, ht2_b.1, ht2_b.2, hex_zero,
     hcov_le6.1, hcov_le6.2.1, hcov_le6.2.2, hP_ge1, hmass_sharp, hhcross, hcov_lb⟩
  have htrue : Td1Decide.checkCase tx4 i0Ge2 qT1 rVal = true := Td1Decide.checkCase_sound wRec hValid
  rw [hchk] at htrue
  exact absurd htrue (by decide)

set_option maxHeartbeats 1200000 in
lemma step1_td1 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax : ac A x = 2) (htx : td M x = 1) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hux3 : (used c A x).card = 3 := by rw [used_card hc hA, htx, hax]
  obtain ⟨Tx, htiEq⟩ := card_eq_one.mp (show (ti (M := M) x).card = 1 by rw [ti_card, htx])
  have hTx_m : Tx ∈ ti (M := M) x := htiEq ▸ mem_singleton_self Tx
  have hTx_x : x ∈ Tx.1 := (mem_filter.mp hTx_m).2
  have hTx_34 : Tx.1.card = 3 ∨ Tx.1.card = 4 := by
    have h3 : 3 ≤ Tx.1.card := (mem_filter.mp Tx.2).2
    have h4 : Tx.1.card ≤ 4 := QuadFrame.maxSize hL Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1)
    omega
  obtain ⟨p₁, p₂, hp12, haiEq⟩ := card_eq_two.mp (show (ai A x).card = 2 from hax)
  have hp₁m : p₁ ∈ ai A x := haiEq ▸ mem_insert_self _ _
  have hp₂m : p₂ ∈ ai A x := haiEq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hp₁A : p₁ ∈ A := (mem_filter.mp hp₁m).1
  have hp₂A : p₂ ∈ A := (mem_filter.mp hp₂m).1
  have hxp₁ : x ∈ p₁.1 := (mem_filter.mp hp₁m).2
  have hxp₂ : x ∈ p₂.1 := (mem_filter.mp hp₂m).2
  obtain ⟨a₁, ha₁x, hp₁1⟩ := ends (pair2 (hA.1 p₁ hp₁A).1) hxp₁
  obtain ⟨a₂, ha₂x, hp₂1⟩ := ends (pair2 (hA.1 p₂ hp₂A).1) hxp₂
  have hp₁A' : (({x, a₁} : B), p₁.2) ∈ A := by simpa [← hp₁1] using hp₁A
  have hp₂A' : (({x, a₂} : B), p₂.2) ∈ A := by simpa [← hp₂1] using hp₂A
  set i₀ := c Tx; set j₁ := p₁.2; set j₂ := p₂.2
  have hi01 : i₀ ≠ j₁ := fun h => disjoint_left.mp ((hA.1 p₁ hp₁A).2 Tx h) hTx_x hxp₁
  have hi02 : i₀ ≠ j₂ := fun h => disjoint_left.mp ((hA.1 p₂ hp₂A).2 Tx h) hTx_x hxp₂
  have hj12 : j₁ ≠ j₂ := fun h => disjoint_left.mp ((hA.2 p₁ hp₁A p₂ hp₂A hp12).2 h) hxp₁ hxp₂
  have ha12 : a₁ ≠ a₂ := fun h => (hA.2 p₁ hp₁A p₂ hp₂A hp12).1 (by rw [hp₁1, hp₂1, h])
  have husedx_eq : used c A x = {i₀, j₁, j₂} := by
    ext j; simp only [used, mem_union, mem_tc, mem_pc, mem_insert, mem_singleton]
    constructor
    · rintro (⟨T, hxT, rfl⟩ | ⟨q, hqA, hxq, rfl⟩)
      · have hm : T ∈ ({Tx} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hxT⟩
        rw [show T = Tx by simpa using hm]; exact Or.inl rfl
      · have hm : q ∈ ({p₁, p₂} : Assign) := haiEq ▸ mem_filter.mpr ⟨hqA, hxq⟩
        rcases (show q = p₁ ∨ q = p₂ by simpa using hm) with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨Tx, hTx_x, rfl⟩
      · exact Or.inr ⟨p₁, hp₁A, hxp₁, rfl⟩
      · exact Or.inr ⟨p₂, hp₂A, hxp₂, rfl⟩
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  have hY : Y.card = 6 := by change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hxY, hY]
  have hF : F.card = 4 := by
    change ((univ : Finset I) \ used c A x).card = 4
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
  have hTx_subW : Tx.1.erase x ⊆ W := fun u hu => by
    obtain ⟨hux, huTx⟩ := mem_erase.mp hu
    exact mem_sdiff.mpr ⟨mem_univ _, by
      simp only [mem_insert, hux, false_or]
      intro h; exact lin_disj_pair_triple hL hM hux.symm hTx_x huTx (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have ha₁W : a₁ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, not_or]
    exact ⟨ha₁x, fun h => (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨p₁, hp₁A, hp₁1⟩)⟩⟩
  have ha₂W : a₂ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, not_or]
    exact ⟨ha₂x, fun h => (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨p₂, hp₂A, hp₂1⟩)⟩⟩
  have ha₁nTx : a₁ ∉ Tx.1 := fun h => lin_disj_pair_triple hL hM ha₁x.symm hTx_x h (hp₁1 ▸ (hA.1 p₁ hp₁A).1)
  have ha₂nTx : a₂ ∉ Tx.1 := fun h => lin_disj_pair_triple hL hM ha₂x.symm hTx_x h (hp₂1 ▸ (hA.1 p₂ hp₂A).1)
  -- Color class counts
  have hc0_pos := csz_pos_of_no6 hc hno6 i₀
  have hc1_pos := csz_pos_of_no6 hc hno6 j₁
  have hc2_pos := csz_pos_of_no6 hc hno6 j₂
  have hsumR : R.card = ∑ j ∈ F, csz c j := by
    rw [show R = F.biUnion (cblk c) from by ext b; simp [R, F, cblk]]
    rw [card_biUnion (fun a _ b _ hab => disjoint_left.mpr fun T hTa hTb =>
      hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
    rfl
  have htot_M : (Triples M).card = R.card + csz c i₀ + csz c j₁ + csz c j₂ := by
    have h1 : (Triples M).card = ∑ j : I, csz c j := by
      rw [← card_attach, show (Triples M).attach = (univ : Finset I).biUnion (cblk c) from by ext b; simp [cblk],
        card_biUnion (fun a _ b _ hab => disjoint_left.mpr fun T hTa hTb =>
          hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
      rfl
    have h2 : ∑ j : I, csz c j = ∑ j ∈ used c A x, csz c j + ∑ j ∈ F, csz c j := by
      rw [← sum_sdiff (subset_univ (used c A x))]; ring
    have h3 : ∑ j ∈ used c A x, csz c j = csz c i₀ + csz c j₁ + csz c j₂ := by
      rw [husedx_eq, sum_insert (by simp [hi01, hi02]), sum_pair hj12]; ring
    rw [h1, h2, h3, hsumR]; omega
  have hM_le13 := large_count hL hM
  have hR_le10 : R.card ≤ 10 := by omega
  -- Helper: given (b₁, b₂, k₁, k₂) (either original or swapped) and T₁ ∈ cblk k₁, T₂ ∈ cblk k₂, build ordering v
  have horder_tx4 (hTx4 : Tx.1.card = 4) (b₁ b₂ : V) (hb₁W : b₁ ∈ W) (hb₂W : b₂ ∈ W) (hb12 : b₁ ≠ b₂)
      (hb₁nTx : b₁ ∉ Tx.1) (hb₂nTx : b₂ ∉ Tx.1)
      (T₁ T₂ : ↑(Triples M)) (hT1ne : T₁ ≠ Tx) (hT2ne : T₂ ≠ Tx) :
      ∃ v : Nat → V, (∀ i < 5, ∀ j < 5, v i = v j → i = j) ∧
        W = {v 0, v 1, v 2, v 3, v 4} ∧
        v 3 = b₁ ∧ v 4 = b₂ ∧
        (∀ w < 5, v w ∈ Tx.1 ↔ w < 3) ∧
        v 1 ∉ T₁.1 ∧ v 2 ∉ T₁.1 ∧ v 2 ∉ T₂.1 := by
    let S0 := Tx.1.erase x
    have hS0_3 : S0.card = 3 := by rw [card_erase_of_mem hTx_x, hTx4]
    have hlin1 : (T₁.1 ∩ S0).card ≤ 1 :=
      (card_le_card (inter_subset_inter_left (erase_subset x Tx.1))).trans
        (QuadFrame.linear hL T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1)
          Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) (fun e => hT1ne (Subtype.ext e)))
    have hlin2 : (T₂.1 ∩ S0).card ≤ 1 :=
      (card_le_card (inter_subset_inter_left (erase_subset x Tx.1))).trans
        (QuadFrame.linear hL T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1)
          Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) (fun e => hT2ne (Subtype.ext e)))
    have hex_u0 : ∃ u0 ∈ S0, ∀ u ∈ S0.erase u0, u ∉ T₁.1 := by
      by_cases hne : (T₁.1 ∩ S0).Nonempty
      · obtain ⟨u0, hu0⟩ := hne
        refine ⟨u0, (mem_inter.mp hu0).2, fun u hu huT1 => ?_⟩
        have heq := Finset.card_le_one.mp hlin1 u (mem_inter.mpr ⟨huT1, (mem_erase.mp hu).2⟩) u0 hu0
        exact (mem_erase.mp hu).1 heq
      · obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < S0.card)
        exact ⟨u0, hu0, fun u hu huT1 => hne ⟨u, mem_inter.mpr ⟨huT1, (mem_erase.mp hu).2⟩⟩⟩
    obtain ⟨u0, hu0S, hu0_T1⟩ := hex_u0
    let S1 := S0.erase u0
    have hS1_2 : S1.card = 2 := by rw [card_erase_of_mem hu0S, hS0_3]
    have hex_u1 : ∃ u1 ∈ S1, ∀ u ∈ S1.erase u1, u ∉ T₂.1 := by
      by_cases hne : (T₂.1 ∩ S1).Nonempty
      · obtain ⟨u1, hu1⟩ := hne
        refine ⟨u1, (mem_inter.mp hu1).2, fun u hu huT2 => ?_⟩
        have heq := Finset.card_le_one.mp hlin2 u (mem_inter.mpr ⟨huT2, erase_subset _ _ (mem_erase.mp hu).2⟩)
          u1 (mem_inter.mpr ⟨(mem_inter.mp hu1).1, erase_subset _ _ (mem_inter.mp hu1).2⟩)
        exact (mem_erase.mp hu).1 heq
      · obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < S1.card)
        exact ⟨u1, hu1, fun u hu huT2 => hne ⟨u, mem_inter.mpr ⟨huT2, (mem_erase.mp hu).2⟩⟩⟩
    obtain ⟨u1, hu1S1, hu1_T2⟩ := hex_u1
    obtain ⟨u2, hu2eq⟩ := card_eq_one.mp (show (S1.erase u1).card = 1 by rw [card_erase_of_mem hu1S1, hS1_2])
    have hu2S1 : u2 ∈ S1.erase u1 := hu2eq ▸ mem_singleton_self u2
    have hu1S : u1 ∈ S0 := (mem_erase.mp hu1S1).2
    have hu2S : u2 ∈ S0 := (mem_erase.mp (mem_erase.mp hu2S1).2).2
    have h01 : u0 ≠ u1 := (mem_erase.mp hu1S1).1.symm
    have h02 : u0 ≠ u2 := (mem_erase.mp (mem_erase.mp hu2S1).2).1.symm
    have h12 : u1 ≠ u2 := (mem_erase.mp hu2S1).1.symm
    have hu0Tx : u0 ∈ Tx.1 := (mem_erase.mp hu0S).2
    have hu1Tx : u1 ∈ Tx.1 := (mem_erase.mp hu1S).2
    have hu2Tx : u2 ∈ Tx.1 := (mem_erase.mp hu2S).2
    let v : Nat → V | 0 => u0 | 1 => u1 | 2 => u2 | 3 => b₁ | _ => b₂
    have hne_b (u : V) (hu : u ∈ Tx.1) : u ≠ b₁ ∧ u ≠ b₂ := ⟨fun e => hb₁nTx (e ▸ hu), fun e => hb₂nTx (e ▸ hu)⟩
    have hv_inj : ∀ i < 5, ∀ j < 5, v i = v j → i = j := by
      intro i hi j hj heq
      match i, hi, j, hj with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => rfl
      | 0, _, 1, _ => exact absurd heq h01 | 1, _, 0, _ => exact absurd heq.symm h01
      | 0, _, 2, _ => exact absurd heq h02 | 2, _, 0, _ => exact absurd heq.symm h02
      | 1, _, 2, _ => exact absurd heq h12 | 2, _, 1, _ => exact absurd heq.symm h12
      | 0, _, 3, _ => exact absurd heq (hne_b u0 hu0Tx).1 | 3, _, 0, _ => exact absurd heq.symm (hne_b u0 hu0Tx).1
      | 0, _, 4, _ => exact absurd heq (hne_b u0 hu0Tx).2 | 4, _, 0, _ => exact absurd heq.symm (hne_b u0 hu0Tx).2
      | 1, _, 3, _ => exact absurd heq (hne_b u1 hu1Tx).1 | 3, _, 1, _ => exact absurd heq.symm (hne_b u1 hu1Tx).1
      | 1, _, 4, _ => exact absurd heq (hne_b u1 hu1Tx).2 | 4, _, 1, _ => exact absurd heq.symm (hne_b u1 hu1Tx).2
      | 2, _, 3, _ => exact absurd heq (hne_b u2 hu2Tx).1 | 3, _, 2, _ => exact absurd heq.symm (hne_b u2 hu2Tx).1
      | 2, _, 4, _ => exact absurd heq (hne_b u2 hu2Tx).2 | 4, _, 2, _ => exact absurd heq.symm (hne_b u2 hu2Tx).2
      | 3, _, 4, _ => exact absurd heq hb12 | 4, _, 3, _ => exact absurd heq.symm hb12
    have hW5 : W = {v 0, v 1, v 2, v 3, v 4} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro z hz; rcases (show z = u0 ∨ z = u1 ∨ z = u2 ∨ z = b₁ ∨ z = b₂ by simpa [v] using hz) with
          rfl | rfl | rfl | rfl | rfl
        · exact hTx_subW hu0S
        · exact hTx_subW hu1S
        · exact hTx_subW hu2S
        · exact hb₁W
        · exact hb₂W
      · have h5 : ({v 0, v 1, v 2, v 3, v 4} : B).card = 5 := by
          have heq : ({v 0, v 1, v 2, v 3, v 4} : B) = (Finset.range 5).image v := by
            ext z; simp only [mem_insert, mem_singleton, mem_image, mem_range]
            constructor
            · rintro (rfl | rfl | rfl | rfl | rfl)
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨2, by omega, rfl⟩
              · exact ⟨3, by omega, rfl⟩
              · exact ⟨4, by omega, rfl⟩
            · rintro ⟨i, hi, rfl⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
          rw [heq, card_image_of_injOn (fun a ha b hb h => hv_inj a (mem_range.mp ha) b (mem_range.mp hb) h), card_range]
        rw [hW, h5]
    refine ⟨v, hv_inj, hW5, rfl, rfl, fun w hw => ?_, hu0_T1 u1 hu1S1, hu0_T1 u2 (mem_erase.mp hu2S1).2, hu1_T2 u2 hu2S1⟩
    match w, hw with
    | 0, _ => simp [v, hu0Tx]
    | 1, _ => simp [v, hu1Tx]
    | 2, _ => simp [v, hu2Tx]
    | 3, _ => simp [v, hb₁nTx]
    | 4, _ => simp [v, hb₂nTx]
  have horder_tx3 (hTx3 : Tx.1.card = 3) (b₁ b₂ : V) (hb₁W : b₁ ∈ W) (hb₂W : b₂ ∈ W) (hb12 : b₁ ≠ b₂)
      (hb₁nTx : b₁ ∉ Tx.1) (hb₂nTx : b₂ ∉ Tx.1)
      (T₁ : ↑(Triples M)) (hT1ne : T₁ ≠ Tx) :
      ∃ v : Nat → V, (∀ i < 5, ∀ j < 5, v i = v j → i = j) ∧
        W = {v 0, v 1, v 2, v 3, v 4} ∧
        v 2 = b₁ ∧ v 3 = b₂ ∧
        (∀ w < 5, v w ∈ Tx.1 ↔ w < 2) ∧
        v 1 ∉ T₁.1 := by
    let S0 := Tx.1.erase x
    have hS0_2 : S0.card = 2 := by rw [card_erase_of_mem hTx_x, hTx3]
    have hlin1 : (T₁.1 ∩ S0).card ≤ 1 :=
      (card_le_card (inter_subset_inter_left (erase_subset x Tx.1))).trans
        (QuadFrame.linear hL T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1)
          Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) (fun e => hT1ne (Subtype.ext e)))
    have hex_u0 : ∃ u0 ∈ S0, ∀ u ∈ S0.erase u0, u ∉ T₁.1 := by
      by_cases hne : (T₁.1 ∩ S0).Nonempty
      · obtain ⟨u0, hu0⟩ := hne
        refine ⟨u0, (mem_inter.mp hu0).2, fun u hu huT1 => ?_⟩
        have heq := Finset.card_le_one.mp hlin1 u (mem_inter.mpr ⟨huT1, (mem_erase.mp hu).2⟩) u0 hu0
        exact (mem_erase.mp hu).1 heq
      · obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < S0.card)
        exact ⟨u0, hu0, fun u hu huT1 => hne ⟨u, mem_inter.mpr ⟨huT1, (mem_erase.mp hu).2⟩⟩⟩
    obtain ⟨u0, hu0S, hu0_T1⟩ := hex_u0
    obtain ⟨u1, hu1eq⟩ := card_eq_one.mp (show (S0.erase u0).card = 1 by rw [card_erase_of_mem hu0S, hS0_2])
    have hu1S0 : u1 ∈ S0.erase u0 := hu1eq ▸ mem_singleton_self u1
    have hu1S : u1 ∈ S0 := (mem_erase.mp hu1S0).2
    have h01 : u0 ≠ u1 := (mem_erase.mp hu1S0).1.symm
    have hu0Tx : u0 ∈ Tx.1 := (mem_erase.mp hu0S).2
    have hu1Tx : u1 ∈ Tx.1 := (mem_erase.mp hu1S).2
    have hne_b (u : V) (hu : u ∈ Tx.1) : u ≠ b₁ ∧ u ≠ b₂ := ⟨fun e => hb₁nTx (e ▸ hu), fun e => hb₂nTx (e ▸ hu)⟩
    have hsub4 : ({u0, u1, b₁, b₂} : B) ⊆ W := fun z hz => by
      rcases (show z = u0 ∨ z = u1 ∨ z = b₁ ∨ z = b₂ by simpa using hz) with rfl | rfl | rfl | rfl
      · exact hTx_subW hu0S
      · exact hTx_subW hu1S
      · exact hb₁W
      · exact hb₂W
    have hcard4 : ({u0, u1, b₁, b₂} : B).card = 4 := by
      simp only [card_insert_of_notMem, mem_insert, mem_singleton, not_or, card_singleton,
        h01, hb12, (hne_b u0 hu0Tx).1, (hne_b u0 hu0Tx).2, (hne_b u1 hu1Tx).1, (hne_b u1 hu1Tx).2,
        not_false_eq_true, and_self]
    obtain ⟨w4, hw4eq⟩ := card_eq_one.mp (show (W \ {u0, u1, b₁, b₂}).card = 1 by
      rw [card_sdiff_of_subset hsub4, hW, hcard4])
    have hw4m : w4 ∈ W \ {u0, u1, b₁, b₂} := hw4eq ▸ mem_singleton_self w4
    obtain ⟨hw4W, hw4not⟩ := mem_sdiff.mp hw4m
    simp only [mem_insert, mem_singleton, not_or] at hw4not
    have hw4nTx : w4 ∉ Tx.1 := fun h => by
      have hw4x : w4 ≠ x := fun e => (mem_sdiff.mp hw4W).2 (by simp [e])
      have hm : w4 ∈ S0 := mem_erase.mpr ⟨hw4x, h⟩
      have hS0eq : S0 = {u0, u1} := by rw [← insert_erase hu0S, hu1eq]
      rw [hS0eq] at hm
      rcases (show w4 = u0 ∨ w4 = u1 by simpa using hm) with rfl | rfl
      · exact hw4not.1 rfl
      · exact hw4not.2.1 rfl
    let v : Nat → V | 0 => u0 | 1 => u1 | 2 => b₁ | 3 => b₂ | _ => w4
    have hv_inj : ∀ i < 5, ∀ j < 5, v i = v j → i = j := by
      intro i hi j hj heq
      match i, hi, j, hj with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => rfl
      | 0, _, 1, _ => exact absurd heq h01 | 1, _, 0, _ => exact absurd heq.symm h01
      | 0, _, 2, _ => exact absurd heq (hne_b u0 hu0Tx).1 | 2, _, 0, _ => exact absurd heq.symm (hne_b u0 hu0Tx).1
      | 0, _, 3, _ => exact absurd heq (hne_b u0 hu0Tx).2 | 3, _, 0, _ => exact absurd heq.symm (hne_b u0 hu0Tx).2
      | 0, _, 4, _ => exact absurd heq.symm hw4not.1 | 4, _, 0, _ => exact absurd heq hw4not.1
      | 1, _, 2, _ => exact absurd heq (hne_b u1 hu1Tx).1 | 2, _, 1, _ => exact absurd heq.symm (hne_b u1 hu1Tx).1
      | 1, _, 3, _ => exact absurd heq (hne_b u1 hu1Tx).2 | 3, _, 1, _ => exact absurd heq.symm (hne_b u1 hu1Tx).2
      | 1, _, 4, _ => exact absurd heq.symm hw4not.2.1 | 4, _, 1, _ => exact absurd heq hw4not.2.1
      | 2, _, 3, _ => exact absurd heq hb12 | 3, _, 2, _ => exact absurd heq.symm hb12
      | 2, _, 4, _ => exact absurd heq.symm hw4not.2.2.1 | 4, _, 2, _ => exact absurd heq hw4not.2.2.1
      | 3, _, 4, _ => exact absurd heq.symm hw4not.2.2.2 | 4, _, 3, _ => exact absurd heq hw4not.2.2.2
    have hW5 : W = {v 0, v 1, v 2, v 3, v 4} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro z hz; rcases (show z = u0 ∨ z = u1 ∨ z = b₁ ∨ z = b₂ ∨ z = w4 by simpa [v] using hz) with
          rfl | rfl | rfl | rfl | rfl
        · exact hTx_subW hu0S
        · exact hTx_subW hu1S
        · exact hb₁W
        · exact hb₂W
        · exact hw4W
      · have h5 : ({v 0, v 1, v 2, v 3, v 4} : B).card = 5 := by
          have heq : ({v 0, v 1, v 2, v 3, v 4} : B) = (Finset.range 5).image v := by
            ext z; simp only [mem_insert, mem_singleton, mem_image, mem_range]
            constructor
            · rintro (rfl | rfl | rfl | rfl | rfl)
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨2, by omega, rfl⟩
              · exact ⟨3, by omega, rfl⟩
              · exact ⟨4, by omega, rfl⟩
            · rintro ⟨i, hi, rfl⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
          rw [heq, card_image_of_injOn (fun a ha b hb h => hv_inj a (mem_range.mp ha) b (mem_range.mp hb) h), card_range]
        rw [hW, h5]
    refine ⟨v, hv_inj, hW5, rfl, rfl, fun w hw => ?_, hu0_T1 u1 hu1S0⟩
    match w, hw with
    | 0, _ => simp [v, hu0Tx]
    | 1, _ => simp [v, hu1Tx]
    | 2, _ => simp [v, hb₁nTx]
    | 3, _ => simp [v, hb₂nTx]
    | 4, _ => simp [v, hw4nTx]
  -- Pick default T₁ ∈ cblk j₁, T₂ ∈ cblk j₂
  obtain ⟨T₁, hT₁⟩ := card_pos.mp hc1_pos
  obtain ⟨T₂, hT₂⟩ := card_pos.mp hc2_pos
  have hT1c : c T₁ = j₁ := (mem_filter.mp hT₁).2
  have hT2c : c T₂ = j₂ := (mem_filter.mp hT₂).2
  -- Helper: from k distinct colors in F hitting u in tc c u, get ≥ k triples in R containing u
  have htdR_from_cols (u : V) (cols : Finset I) (hcolsF : cols ⊆ F) (hcols_tc : ∀ k ∈ cols, k ∈ tc c u) :
      cols.card ≤ ((Triples M).attach.filter fun b => c b ∉ used c A x ∧ u ∈ b.1).card := by
    have h1 (k : I) (hk : k ∈ cols) : ∃ T : ↑(Triples M), u ∈ T.1 ∧ c T = k := mem_tc.mp (hcols_tc k hk)
    choose f hf using h1
    refine card_le_card_of_injOn (fun k => if hk : k ∈ cols then f k hk else Tx) ?_ ?_
    · intro k hk
      have hk' : k ∈ cols := mem_coe.mp hk
      simp only [hk', dite_true]
      exact mem_filter.mpr ⟨mem_attach _ _, by rw [(hf k hk').2]; exact (mem_sdiff.mp (hcolsF hk')).2, (hf k hk').1⟩
    · intro k1 hk1 k2 hk2 heq
      have hk1' : k1 ∈ cols := mem_coe.mp hk1
      have hk2' : k2 ∈ cols := mem_coe.mp hk2
      simp only [hk1', hk2', dite_true] at heq
      rw [← (hf k1 hk1').2, ← (hf k2 hk2').2, heq]
  -- Dispatch on Tx.1.card = 4 vs 3, and R.card = 10 vs 9 vs ≤ 8!
  rcases hTx_34 with hTx3 | hTx4
  · -- Case Tx.1.card = 3 (tx4 = false)
    by_cases hR10 : R.card = 10
    · -- Impossible by pigeonhole_triple_not_size3!
      have hc0_1 : csz c i₀ = 1 := by omega
      obtain ⟨jStar, hjStarF, hjStar3⟩ := sum_csz_exists_ge3 hF (by rw [← hsumR]; omega)
      have hjStarx : jStar ∉ tc c x := fun h => (mem_sdiff.mp hjStarF).2 (mem_union_left _ h)
      have hle2 := pigeonhole_triple_not_size3 hc hbal hTx_x hTx3 hc0_1 hjStarx
      omega
    by_cases hR9 : R.card = 9
    · -- Forces csz i₀ ≥ 2 (by pigeonhole_triple_not_size3), so csz i₀ = 2, csz j₁ = 1, csz j₂ = 1, |Triples M| = 13, ≤ 1 quad!
      obtain ⟨jStar, hjStarF, hjStar3⟩ := sum_csz_exists_ge3 hF (by rw [← hsumR]; omega)
      have hjStarx : jStar ∉ tc c x := fun h => (mem_sdiff.mp hjStarF).2 (mem_union_left _ h)
      have hc0_ne1 : csz c i₀ ≠ 1 := fun h1 => by
        have := pigeonhole_triple_not_size3 hc hbal hTx_x hTx3 h1 hjStarx; omega
      have hc0_2 : csz c i₀ = 2 := by omega
      have hc1_1 : csz c j₁ = 1 := by omega
      have hc2_1 : csz c j₂ = 1 := by omega
      have hM13 : (Triples M).card = 13 := by omega
      have hq_le1 : (M.filter fun b => b.card = 4).card ≤ 1 := by
        have := quad_budget_M hL hM; omega
      -- Pick T0p ∈ (cblk c i₀).erase Tx
      have hTxm0 : Tx ∈ cblk c i₀ := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
      obtain ⟨T0p, hT0p⟩ := card_pos.mp (show 0 < ((cblk c i₀).erase Tx).card by
        rw [card_erase_of_mem hTxm0]; change 0 < csz c i₀ - 1; omega)
      obtain ⟨hT0ne, hT0m⟩ := mem_erase.mp hT0p
      have hT0c : c T0p = i₀ := (mem_filter.mp hT0m).2
      -- At most one of T₁, T₂ is a quad; swap (1 ↔ 2) if T₂ is a quad!
      have hnot_both_q : ¬(T₁.1.card = 4 ∧ T₂.1.card = 4) := by
        rintro ⟨h1, h2⟩
        have hne : T₁.1 ≠ T₂.1 := fun e => hj12 (hT1c.symm.trans (Subtype.ext e ▸ hT2c))
        have hsub : ({T₁.1, T₂.1} : Finset B) ⊆ M.filter fun b => b.card = 4 := by
          intro b hb; rcases (show b = T₁.1 ∨ b = T₂.1 by simpa using hb) with rfl | rfl
          · exact mem_filter.mpr ⟨(mem_filter.mp T₁.2).1, h1⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp T₂.2).1, h2⟩
        have hle := card_le_card hsub; rw [card_pair hne] at hle; omega
      have hrun_39 (b₁ b₂ : V) (hb₁W : b₁ ∈ W) (hb₂W : b₂ ∈ W) (hb12 : b₁ ≠ b₂)
          (hb₁nTx : b₁ ∉ Tx.1) (hb₂nTx : b₂ ∉ Tx.1)
          (k₁ k₂ : I) (hi0k1 : i₀ ≠ k₁) (hi0k2 : i₀ ≠ k₂) (hk12 : k₁ ≠ k₂)
          (hux_eq : used c A x = {i₀, k₁, k₂})
          (hpb₁ : (({x, b₁} : B), k₁) ∈ A) (hpb₂ : (({x, b₂} : B), k₂) ∈ A)
          (U₁ U₂ : ↑(Triples M)) (hU1c : c U₁ = k₁) (hU2c : c U₂ = k₂)
          (hcU1 : csz c k₁ = 1) (hcU2 : csz c k₂ = 1) (hU2_3 : U₂.1.card = 3) : False := by
        have hU1_34 : U₁.1.card = 3 ∨ U₁.1.card = 4 := by
          have h3 := (mem_filter.mp U₁.2).2
          have h4 := QuadFrame.maxSize hL U₁.1 (QuadCore.subset hM (mem_filter.mp U₁.2).1)
          omega
        obtain ⟨v, hv_inj, hW5, hv2, hv3, hTx_W, hv1U1⟩ :=
          horder_tx3 hTx3 b₁ b₂ hb₁W hb₂W hb12 hb₁nTx hb₂nTx U₁ (fun e => hi0k1 (show c Tx = k₁ by rw [← e]; exact hU1c))
        have hcovU2 : ∀ u ∈ U₂.1, jStar ∈ tc c u :=
          (pigeonhole_cover_of_csz3 hc hbal (Subset.refl _) hU2_3 (hU2c ▸ hcU2) hjStar3 (fun _ _ => inter_subset_right)).2
        rcases hU1_34 with hU1_3 | hU1_4
        · have hcovU1 : ∀ u ∈ U₁.1, jStar ∈ tc c u :=
            (pigeonhole_cover_of_csz3 hc hbal (Subset.refl _) hU1_3 (hU1c ▸ hcU1) hjStar3 (fun _ _ => inter_subset_right)).2
          exact td1_contradiction hL hM hd hno6 hc hA hmin hrx hax htx false true false 9 Td1Decide.chk_3_9_f
            v hv_inj hW5 Tx U₁ U₂ (some T0p) i₀ k₁ k₂ hi0k1 hi0k2 hk12 hux_eq hTx_x rfl
            (by simpa using hTx3) (fun w hw => by simpa using hTx_W w hw)
            (by simpa [hv2] using hpb₁) (by simpa [hv3] using hpb₂)
            (fun _ => ⟨T0p, rfl, hT0c, hT0ne⟩) (fun h => absurd h (by decide))
            hU1c hU2c (fun h => absurd h (by decide))
            (fun w hw h1 => by simp only [Bool.false_eq_true, ite_false] at h1; subst h1; exact hv1U1)
            (fun h => absurd h (by decide)) (by change R.card ≤ 9; omega) (by omega)
            (fun _ => ⟨hc0_2, hcU1, hcU2, fun _ => hU1_3, hU2_3⟩)
            (fun _ _ _ => by simp)
            (fun w _ hwU1 _ _ => by
              simp only [Bool.false_eq_true, Bool.false_and, ite_false, Bool.not_false, Bool.true_and,
                beq_self_eq_true, ite_true]
              have := htdR_from_cols (v w) {jStar} (singleton_subset_iff.mpr hjStarF)
                (fun k hk => by rw [mem_singleton.mp hk]; exact hcovU1 (v w) hwU1)
              simpa using this)
            (fun w _ hwU2 _ => by
              simp only [Bool.false_eq_true, Bool.false_and, ite_false, Bool.not_false, Bool.true_and,
                beq_self_eq_true, ite_true]
              have := htdR_from_cols (v w) {jStar} (singleton_subset_iff.mpr hjStarF)
                (fun k hk => by rw [mem_singleton.mp hk]; exact hcovU2 (v w) hwU2)
              simpa using this)
        · exact td1_contradiction hL hM hd hno6 hc hA hmin hrx hax htx false true true 9 Td1Decide.chk_3_9_t
            v hv_inj hW5 Tx U₁ U₂ (some T0p) i₀ k₁ k₂ hi0k1 hi0k2 hk12 hux_eq hTx_x rfl
            (by simpa using hTx3) (fun w hw => by simpa using hTx_W w hw)
            (by simpa [hv2] using hpb₁) (by simpa [hv3] using hpb₂)
            (fun _ => ⟨T0p, rfl, hT0c, hT0ne⟩) (fun h => absurd h (by decide))
            hU1c hU2c (fun _ => hU1_4)
            (fun w hw h1 => by simp only [Bool.false_eq_true, ite_false] at h1; subst h1; exact hv1U1)
            (fun h => absurd h (by decide)) (by change R.card ≤ 9; omega) (by omega)
            (fun _ => ⟨hc0_2, hcU1, hcU2, fun h => absurd h (by decide), hU2_3⟩)
            (fun _ _ _ => by simp)
            (fun _ _ _ _ h => absurd h (by decide))
            (fun w _ hwU2 _ => by
              simp only [Bool.false_eq_true, Bool.false_and, ite_false, Bool.not_false, Bool.true_and,
                beq_self_eq_true, ite_true]
              have := htdR_from_cols (v w) {jStar} (singleton_subset_iff.mpr hjStarF)
                (fun k hk => by rw [mem_singleton.mp hk]; exact hcovU2 (v w) hwU2)
              simpa using this)
      by_cases hT2_3 : T₂.1.card = 3
      · exact hrun_39 a₁ a₂ ha₁W ha₂W ha12 ha₁nTx ha₂nTx j₁ j₂ hi01 hi02 hj12 husedx_eq hp₁A' hp₂A' T₁ T₂ hT1c hT2c hc1_1 hc2_1 hT2_3
      · have hT2_4 : T₂.1.card = 4 := by
          have h3 := (mem_filter.mp T₂.2).2
          have h4 := QuadFrame.maxSize hL T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1)
          omega
        have hT1_3 : T₁.1.card = 3 := by
          have h3 := (mem_filter.mp T₁.2).2
          have h4 := QuadFrame.maxSize hL T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1)
          by_contra hne; exact hnot_both_q ⟨by omega, hT2_4⟩
        have hux_sw : used c A x = {i₀, j₂, j₁} := by rw [husedx_eq]; ext u; simp; tauto
        exact hrun_39 a₂ a₁ ha₂W ha₁W ha12.symm ha₂nTx ha₁nTx j₂ j₁ hi02 hi01 hj12.symm hux_sw hp₂A' hp₁A' T₂ T₁ hT2c hT1c hc2_1 hc1_1 hT1_3
    · -- R.card ≤ 8 → use chk_3_8!
      obtain ⟨v, hv_inj, hW5, hv2, hv3, hTx_W, hv1T1⟩ :=
        horder_tx3 hTx3 a₁ a₂ ha₁W ha₂W ha12 ha₁nTx ha₂nTx T₁ (fun e => hi01 (show c Tx = j₁ by rw [← e]; exact hT1c))
      exact td1_contradiction hL hM hd hno6 hc hA hmin hrx hax htx false false false 8 Td1Decide.chk_3_8
        v hv_inj hW5 Tx T₁ T₂ none i₀ j₁ j₂ hi01 hi02 hj12 husedx_eq hTx_x rfl
        (by simpa using hTx3) (fun w hw => by simpa using hTx_W w hw)
        (by simpa [hv2] using hp₁A') (by simpa [hv3] using hp₂A')
        (fun h => absurd h (by decide)) (fun _ => rfl)
        hT1c hT2c (fun h => absurd h (by decide))
        (fun w hw h1 => by simp only [Bool.false_eq_true, ite_false] at h1; subst h1; exact hv1T1)
        (fun h => absurd h (by decide)) (by change R.card ≤ 8; omega) (by omega)
        (fun h => absurd h (by decide)) (fun _ _ _ => by simp)
        (fun _ _ _ h _ => absurd h (by decide)) (fun _ _ _ h => absurd h (by decide))
  · -- Case Tx.1.card = 4 (tx4 = true)
    obtain ⟨v, hv_inj, hW5, hv3, hv4, hTx_W, hv1T1, hv2T1, hv2T2⟩ :=
      horder_tx4 hTx4 a₁ a₂ ha₁W ha₂W ha12 ha₁nTx ha₂nTx T₁ T₂
        (fun e => hi01 (show c Tx = j₁ by rw [← e]; exact hT1c)) (fun e => hi02 (show c Tx = j₂ by rw [← e]; exact hT2c))
    by_cases hR10 : R.card = 10
    · -- |Triples M| = 13, csz i₀ = csz j₁ = csz j₂ = 1, Tx is unique quad → |T₁|=|T₂|=3, two colors in F have csz = 3!
      have hc0_1 : csz c i₀ = 1 := by omega
      have hc1_1 : csz c j₁ = 1 := by omega
      have hc2_1 : csz c j₂ = 1 := by omega
      have hM13 : (Triples M).card = 13 := by omega
      have hq_le1 : (M.filter fun b => b.card = 4).card ≤ 1 := by
        have := quad_budget_M hL hM; omega
      have hT_card3 (U : ↑(Triples M)) (hne : U ≠ Tx) : U.1.card = 3 := by
        have h3 := (mem_filter.mp U.2).2
        have h4 := QuadFrame.maxSize hL U.1 (QuadCore.subset hM (mem_filter.mp U.2).1)
        by_contra hne3
        have hU4 : U.1.card = 4 := by omega
        have hsub : ({Tx.1, U.1} : Finset B) ⊆ M.filter fun b => b.card = 4 := fun b hb => by
          rcases (show b = Tx.1 ∨ b = U.1 by simpa using hb) with rfl | rfl
          · exact mem_filter.mpr ⟨(mem_filter.mp Tx.2).1, hTx4⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp U.2).1, hU4⟩
        have hle := card_le_card hsub; rw [card_pair (fun e => hne (Subtype.ext e.symm))] at hle; omega
      have hT1_3 := hT_card3 T₁ (fun e => hi01 (show c Tx = j₁ by rw [← e]; exact hT1c))
      have hT2_3 := hT_card3 T₂ (fun e => hi02 (show c Tx = j₂ by rw [← e]; exact hT2c))
      have hTx_er3 : (Tx.1.erase x).card = 3 := by rw [card_erase_of_mem hTx_x, hTx4]
      have hmeet_Tx (k : I) (hkF : k ∈ F) (U : ↑(Triples M)) (hU : U ∈ cblk c k) : U.1 ∩ Tx.1 ⊆ Tx.1.erase x :=
        fun u hu => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hkF).2 (mem_union_left _ (mem_tc.mpr ⟨U, e ▸ (mem_inter.mp hu).1, (mem_filter.mp hU).2⟩)), (mem_inter.mp hu).2⟩
      have hub3 (k : I) (hkF : k ∈ F) : csz c k ≤ 3 := by
        by_cases h3 : 3 ≤ csz c k
        · exact (pigeonhole_cover_of_csz3 hc hbal (erase_subset x Tx.1) hTx_er3 hc0_1 h3 (hmeet_Tx k hkF)).1.le
        · omega
      obtain ⟨k₁, hk1F, k₂, hk2F, hk12, hk1_3, hk2_3⟩ := sum_csz_exists_two_eq3 hF (by rw [← hsumR]; omega) hub3
      have hcov_Tx (k : I) (hkF : k ∈ F) (hk3 : csz c k = 3) : ∀ u ∈ Tx.1.erase x, k ∈ tc c u :=
        (pigeonhole_cover_of_csz3 hc hbal (erase_subset x Tx.1) hTx_er3 hc0_1 hk3.ge (hmeet_Tx k hkF)).2
      have hcov_T1 (k : I) (hk3 : csz c k = 3) : ∀ u ∈ T₁.1, k ∈ tc c u :=
        (pigeonhole_cover_of_csz3 hc hbal (Subset.refl _) hT1_3 (hT1c ▸ hc1_1) hk3.ge (fun _ _ => inter_subset_right)).2
      have hcov_T2 (k : I) (hk3 : csz c k = 3) : ∀ u ∈ T₂.1, k ∈ tc c u :=
        (pigeonhole_cover_of_csz3 hc hbal (Subset.refl _) hT2_3 (hT2c ▸ hc2_1) hk3.ge (fun _ _ => inter_subset_right)).2
      have hsub2F : ({k₁, k₂} : Finset I) ⊆ F := insert_subset_iff.mpr ⟨hk1F, singleton_subset_iff.mpr hk2F⟩
      exact td1_contradiction hL hM hd hno6 hc hA hmin hrx hax htx true false false 10 Td1Decide.chk_4_10
        v hv_inj hW5 Tx T₁ T₂ none i₀ j₁ j₂ hi01 hi02 hj12 husedx_eq hTx_x rfl
        (by simpa using hTx4) (fun w hw => by simpa using hTx_W w hw)
        (by simpa [hv3] using hp₁A') (by simpa [hv4] using hp₂A')
        (fun h => absurd h (by decide)) (fun _ => rfl)
        hT1c hT2c (fun h => absurd h (by decide))
        (fun w hw h12 => by simp only [ite_true] at h12; rcases h12 with rfl | rfl; exact hv1T1; exact hv2T1)
        (fun _ => hv2T2) (by change R.card ≤ 10; omega) (by omega)
        (fun _ => ⟨hc0_1, hc1_1, hc2_1, fun _ => hT1_3, hT2_3⟩)
        (fun w hw hwTx => by
          have hvx : v w ≠ x := fun e => by
            have hvW : v w ∈ W := by rw [hW5]; match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
            exact (mem_sdiff.mp hvW).2 (by simp [e])
          have h := htdR_from_cols (v w) {k₁, k₂} hsub2F (fun k hk => by
            rcases (show k = k₁ ∨ k = k₂ by simpa using hk) with rfl | rfl
            · exact hcov_Tx k hk1F hk1_3 (v w) (mem_erase.mpr ⟨hvx, hwTx⟩)
            · exact hcov_Tx k hk2F hk2_3 (v w) (mem_erase.mpr ⟨hvx, hwTx⟩))
          rw [card_pair hk12] at h; simpa using h)
        (fun w _ hwT1 _ _ => by
          have h := htdR_from_cols (v w) {k₁, k₂} hsub2F (fun k hk => by
            rcases (show k = k₁ ∨ k = k₂ by simpa using hk) with rfl | rfl
            · exact hcov_T1 k hk1_3 (v w) hwT1
            · exact hcov_T1 k hk2_3 (v w) hwT1)
          rw [card_pair hk12] at h; simpa using h)
        (fun w _ hwT2 _ => by
          have h := htdR_from_cols (v w) {k₁, k₂} hsub2F (fun k hk => by
            rcases (show k = k₁ ∨ k = k₂ by simpa using hk) with rfl | rfl
            · exact hcov_T2 k hk1_3 (v w) hwT2
            · exact hcov_T2 k hk2_3 (v w) hwT2)
          rw [card_pair hk12] at h; simpa using h)
    by_cases hR9 : R.card = 9
    · by_cases hc0_1 : csz c i₀ = 1
      · -- (true, false, false, 9): tx4R9 = true, some jStar ∈ F has csz ≥ 3, covers Tx \ {x}!
        obtain ⟨jStar, hjStarF, hjStar3⟩ := sum_csz_exists_ge3 hF (by rw [← hsumR]; omega)
        have hTx_er3 : (Tx.1.erase x).card = 3 := by rw [card_erase_of_mem hTx_x, hTx4]
        have hmeet_Tx (U : ↑(Triples M)) (hU : U ∈ cblk c jStar) : U.1 ∩ Tx.1 ⊆ Tx.1.erase x :=
          fun u hu => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hjStarF).2 (mem_union_left _ (mem_tc.mpr ⟨U, e ▸ (mem_inter.mp hu).1, (mem_filter.mp hU).2⟩)), (mem_inter.mp hu).2⟩
        have hcov_Tx : ∀ u ∈ Tx.1.erase x, jStar ∈ tc c u :=
          (pigeonhole_cover_of_csz3 hc hbal (erase_subset x Tx.1) hTx_er3 hc0_1 hjStar3 hmeet_Tx).2
        exact td1_contradiction hL hM hd hno6 hc hA hmin hrx hax htx true false false 9 Td1Decide.chk_4_9_f
          v hv_inj hW5 Tx T₁ T₂ none i₀ j₁ j₂ hi01 hi02 hj12 husedx_eq hTx_x rfl
          (by simpa using hTx4) (fun w hw => by simpa using hTx_W w hw)
          (by simpa [hv3] using hp₁A') (by simpa [hv4] using hp₂A')
          (fun h => absurd h (by decide)) (fun _ => rfl)
          hT1c hT2c (fun h => absurd h (by decide))
          (fun w hw h12 => by simp only [ite_true] at h12; rcases h12 with rfl | rfl; exact hv1T1; exact hv2T1)
          (fun _ => hv2T2) (by change R.card ≤ 9; omega) (by omega)
          (fun h => absurd h (by decide))
          (fun w hw hwTx => by
            have hvx : v w ≠ x := fun e => by
              have hvW : v w ∈ W := by rw [hW5]; match w, hw with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
              exact (mem_sdiff.mp hvW).2 (by simp [e])
            have h := htdR_from_cols (v w) {jStar} (singleton_subset_iff.mpr hjStarF)
              (fun k hk => by rw [mem_singleton.mp hk]; exact hcov_Tx (v w) (mem_erase.mpr ⟨hvx, hwTx⟩))
            simpa using h)
          (fun _ _ _ h _ => absurd h (by decide)) (fun _ _ _ h => absurd h (by decide))
      · -- (true, true, false, 9): csz i₀ ≥ 2, pick T0p ∈ (cblk c i₀).erase Tx
        have hTxm0 : Tx ∈ cblk c i₀ := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
        obtain ⟨T0p, hT0p⟩ := card_pos.mp (show 0 < ((cblk c i₀).erase Tx).card by
          rw [card_erase_of_mem hTxm0]; change 0 < csz c i₀ - 1; omega)
        obtain ⟨hT0ne, hT0m⟩ := mem_erase.mp hT0p
        have hT0c : c T0p = i₀ := (mem_filter.mp hT0m).2
        exact td1_contradiction hL hM hd hno6 hc hA hmin hrx hax htx true true false 9 Td1Decide.chk_4_9_t
          v hv_inj hW5 Tx T₁ T₂ (some T0p) i₀ j₁ j₂ hi01 hi02 hj12 husedx_eq hTx_x rfl
          (by simpa using hTx4) (fun w hw => by simpa using hTx_W w hw)
          (by simpa [hv3] using hp₁A') (by simpa [hv4] using hp₂A')
          (fun _ => ⟨T0p, rfl, hT0c, hT0ne⟩) (fun h => absurd h (by decide))
          hT1c hT2c (fun h => absurd h (by decide))
          (fun w hw h12 => by simp only [ite_true] at h12; rcases h12 with rfl | rfl; exact hv1T1; exact hv2T1)
          (fun _ => hv2T2) (by change R.card ≤ 9; omega) (by omega)
          (fun h => absurd h (by decide)) (fun _ _ _ => by simp)
          (fun _ _ _ h _ => absurd h (by decide)) (fun _ _ _ h => absurd h (by decide))
    · -- R.card ≤ 8 → use chk_4_8!
      exact td1_contradiction hL hM hd hno6 hc hA hmin hrx hax htx true false false 8 Td1Decide.chk_4_8
        v hv_inj hW5 Tx T₁ T₂ none i₀ j₁ j₂ hi01 hi02 hj12 husedx_eq hTx_x rfl
        (by simpa using hTx4) (fun w hw => by simpa using hTx_W w hw)
        (by simpa [hv3] using hp₁A') (by simpa [hv4] using hp₂A')
        (fun h => absurd h (by decide)) (fun _ => rfl)
        hT1c hT2c (fun h => absurd h (by decide))
        (fun w hw h12 => by simp only [ite_true] at h12; rcases h12 with rfl | rfl; exact hv1T1; exact hv2T1)
        (fun _ => hv2T2) (by change R.card ≤ 8; omega) (by omega)
        (fun h => absurd h (by decide)) (fun _ _ _ => by simp)
        (fun _ _ _ h _ => absurd h (by decide)) (fun _ _ _ h => absurd h (by decide))

-- ============================================================
-- Section 4: Combined Step 1 theorem
-- ============================================================

theorem step1_no_rdeg6_ac2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 8) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (x : V) (hrx : rdeg M A x = 6) (hax : ac A x = 2) : False := by
  have hsp := residual_split hA x
  have hbv := d_bound hM x
  have htd_le1 : td M x ≤ 1 := by omega
  by_cases h0 : td M x = 0
  · exact step1_td0 hL hM hd hno6 hc hA hmin hrx hax h0
  · exact step1_td1 hL hM hd hno6 hc hbal hA hmin hrx hax (by omega)

end E19H4Step1No62

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 :=
  fun L M hL hM hd hno6 c hc hbal A hA hmin v hv6 hva2 =>
    E19H4Step1No62.step1_no_rdeg6_ac2 hL hM hd hno6 hc hbal hA hmin v hv6 hva2
