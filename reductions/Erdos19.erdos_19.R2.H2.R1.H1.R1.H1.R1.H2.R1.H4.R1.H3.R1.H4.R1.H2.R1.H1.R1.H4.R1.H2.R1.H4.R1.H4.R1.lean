import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

/-! Reduction of P4.H4.R1.H4 (no C_5, C_6, C_7 at k = 7, pd <= 9) into no_c3 + certificate batches. -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree QuadFrame QuadCore
  QuadFrame.vertexBudget QuadFrame.maxSize QuadFrame.hasQuad QuadFrame.enoughLarge QuadFrame.linear
  QuadCore.subset QuadCore.vertexBudget
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi cblk csz balScore nb S5 e5 phi2 IsChordlessCycle cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace E19CycCert

private def popc7 (x : Nat) : Nat :=
  let a := (x &&& 0x55) + ((x >>> 1) &&& 0x55)
  let b := (a &&& 0x33) + ((a >>> 2) &&& 0x33)
  (b &&& 0x0f) + (b >>> 4)

private def popc12 (x : Nat) : Nat :=
  let a := (x &&& 0x555) + ((x >>> 1) &&& 0x555)
  let b := (a &&& 0x333) + ((a >>> 2) &&& 0x333)
  let c := (b &&& 0x0f0f) + ((b >>> 4) &&& 0x0f0f)
  (c &&& 0x00ff) + (c >>> 8)

private def get12 (m v : Nat) : Nat := (m >>> (v * 12)) &&& 0xfff
private def get7  (m v : Nat) : Nat := (m >>> (v * 7)) &&& 0x7f
private def get3  (m v : Nat) : Nat := (m >>> (v * 3)) &&& 7
private def set3  (m v val : Nat) : Nat :=
  let sh := v * 3
  let cur := (m >>> sh) &&& 7
  (m - (cur <<< sh)) ||| ((val &&& 7) <<< sh)

private def or12 (m u v : Nat) : Nat :=
  m ||| (1 <<< (u * 12 + v)) ||| (1 <<< (v * 12 + u))

private def or7 (m v bits : Nat) : Nat := m ||| ((bits &&& 0x7f) <<< (v * 7))

private def orMaskRYes (rYes : Nat) (v mask : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc =>
      let acc' := if (mask &&& (1 <<< i)) != 0 then or12 acc v i else acc
      go i acc'
  go 12 rYes

private structure State where
  m      : Nat
  rYes   : Nat
  rNo    : Nat
  uYes   : Nat
  uNo    : Nat
  rdLo   : Nat
  rdHi   : Nat
  aMask  : Nat
  aNbr   : Nat
  acCnt  : Nat
  cap8   : Nat
  aEdges : List (Nat × Nat × Nat)

private def sumCap (s : State) (v : Nat) : Nat :=
  if (s.cap8 &&& (1 <<< v)) != 0 then 9 else 10

private def pdMax (s : State) (v : Nat) : Nat :=
  if (s.cap8 &&& (1 <<< v)) != 0 then 8 else 9

private def setRdLo (s : State) (v val : Nat) : State :=
  let old := get3 s.rdLo v
  if val > old then { s with rdLo := set3 s.rdLo v val } else s

private def setRdHi (s : State) (v val : Nat) : State :=
  let old := get3 s.rdHi v
  if val < old then { s with rdHi := set3 s.rdHi v val } else s

private def sameW (s : State) (a b : Nat) : Bool :=
  if a < s.m || b < s.m then false
  else if get3 s.acCnt a != 0 || get3 s.acCnt b != 0 then false
  else if get12 s.aNbr a != 0 || get12 s.aNbr b != 0 then false
  else if get7 s.aMask a != 0 || get7 s.aMask b != 0 then false
  else
    let ab := (1 <<< a) ||| (1 <<< b)
    let mask := 0xfff - ab
    let rya := get12 s.rYes a
    let ryb := get12 s.rYes b
    let rna := get12 s.rNo a
    let rnb := get12 s.rNo b
    (rya &&& mask) == (ryb &&& mask) &&
    (rna &&& mask) == (rnb &&& mask) &&
    (((rya >>> a) &&& 1) == ((ryb >>> b) &&& 1)) &&
    (((rna >>> a) &&& 1) == ((rnb >>> b) &&& 1)) &&
    get7 s.uYes a == get7 s.uYes b &&
    get7 s.uNo a == get7 s.uNo b &&
    get3 s.rdLo a == get3 s.rdLo b &&
    get3 s.rdHi a == get3 s.rdHi b &&
    (((s.cap8 >>> a) &&& 1) == ((s.cap8 >>> b) &&& 1))

private def mkMustD9 (s : State) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | v + 1, acc =>
      let acc' := if get3 s.rdLo v + popc7 (get7 s.uYes v) >= 10 then acc ||| (1 <<< v) else acc
      go v acc'
  go 12 0

private def sumRdUy (s : State) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | v + 1, acc => go v (acc + get3 s.rdLo v + popc7 (get7 s.uYes v))
  go 12 0

private def getAEdge (es : List (Nat × Nat × Nat)) (k : Nat) : Option (Nat × Nat × Nat) :=
  match es.drop k with
  | e :: _ => some e
  | [] => none

private def ctz12 (mask : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, _ => 12
    | rem + 1, i => if (mask &&& (1 <<< i)) != 0 then i else go rem (i + 1)
  go 12 0

private def tvExtract (s : State) (v : Nat) : Option (Nat × Nat × Nat) :=
  let ryv := get12 s.rYes v
  let anv := get12 s.aNbr v
  let uyv := get7 s.uYes v
  let amv := get7 s.aMask v
  let vbit := 1 <<< v
  if get3 s.rdLo v != 5 || popc7 uyv != 5 || get3 s.acCnt v != 4 then none
  else if popc12 ryv != 5 || popc12 anv != 4 then none
  else if (ryv &&& vbit) != 0 || (anv &&& vbit) != 0 || (ryv &&& anv) != 0 then none
  else if popc7 amv != 4 || (amv &&& uyv) != amv then none
  else
    let usedV := ryv ||| anv ||| vbit
    let rem := 0xfff - usedV
    if popc12 rem != 2 then none
    else
      let x := ctz12 rem
      let y := ctz12 (rem - (1 <<< x))
      let cMask := uyv - amv
      if x >= 12 || y >= 12 || popc7 cMask != 1 then none
      else some (x, y, cMask)

private def addAEdge (s : State) (a b c : Nat) : Option State :=
  let rya := get12 s.rYes a
  let ana := get12 s.aNbr a
  let ama := get7 s.aMask a
  let amb := get7 s.aMask b
  let una := get7 s.uNo a
  let unb := get7 s.uNo b
  let cbit := 1 <<< c
  if a == b || (rya &&& (1 <<< b)) != 0 || (ana &&& (1 <<< b)) != 0 ||
     (ama &&& cbit) != 0 || (amb &&& cbit) != 0 ||
     (una &&& cbit) != 0 || (unb &&& cbit) != 0 || s.aEdges.length >= 32 then none
  else
    some { s with
      rNo := or12 s.rNo a b
      aNbr := or12 s.aNbr a b
      aMask := or7 (or7 s.aMask a cbit) b cbit
      uYes := or7 (or7 s.uYes a cbit) b cbit
      acCnt := set3 (set3 s.acCnt a (get3 s.acCnt a + 1)) b (get3 s.acCnt b + 1)
      aEdges := s.aEdges ++ [(a, b, c)]
    }

private structure CycCache where
  m : Nat
  un0 : Nat
  un1 : Nat
  un2 : Nat
  un3 : Nat
  un4 : Nat
  un5 : Nat
  uy0 : Nat
  uy1 : Nat
  uy2 : Nat
  uy3 : Nat
  uy4 : Nat
  uy5 : Nat
  sc0 : Nat
  sc1 : Nat
  sc2 : Nat
  sc3 : Nat
  sc4 : Nat
  sc5 : Nat

private def mkCycCache (s : State) : CycCache :=
  { m := s.m
    un0 := get7 s.uNo 0, un1 := get7 s.uNo 1, un2 := get7 s.uNo 2
    un3 := get7 s.uNo 3, un4 := get7 s.uNo 4, un5 := get7 s.uNo 5
    uy0 := get7 s.uYes 0, uy1 := get7 s.uYes 1, uy2 := get7 s.uYes 2
    uy3 := get7 s.uYes 3, uy4 := get7 s.uYes 4, uy5 := get7 s.uYes 5
    sc0 := sumCap s 0, sc1 := sumCap s 1, sc2 := sumCap s 2
    sc3 := sumCap s 3, sc4 := sumCap s 4, sc5 := sumCap s 5 }

private def CycCache.un (cc : CycCache) : Nat → Nat
  | 0 => cc.un0 | 1 => cc.un1 | 2 => cc.un2 | 3 => cc.un3 | 4 => cc.un4 | _ => cc.un5
private def CycCache.uy (cc : CycCache) : Nat → Nat
  | 0 => cc.uy0 | 1 => cc.uy1 | 2 => cc.uy2 | 3 => cc.uy3 | 4 => cc.uy4 | _ => cc.uy5
private def CycCache.sc (cc : CycCache) : Nat → Nat
  | 0 => cc.sc0 | 1 => cc.sc1 | 2 => cc.sc2 | 3 => cc.sc3 | 4 => cc.sc4 | _ => cc.sc5

private def okPairFast (cc : CycCache) (sw T uNew rdMin : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 =>
      if (T &&& (1 <<< k)) != 0 then
        if popc7 (uNew &&& cc.uy k) + rdMin + 5 > sw + cc.sc k - 7 then false else go k
      else go k
  go cc.m

private def hasCycEdge (m T : Nat) : Bool :=
  if m == 6 then
    (T &&& ((T >>> 1) ||| ((T &&& 1) <<< 5))) != 0
  else
    (T &&& ((T >>> 1) ||| ((T &&& 1) <<< 4))) != 0

private def foldValidFast {α : Type*} (cc : CycCache) (free rdLoW rdHiW sCapW uNoW ryW : Nat)
    (step : Nat → Nat → Nat → α → α) : Nat → Nat → Nat → Nat → α → α
  | 0, T, d, uCur, acc =>
    let rdMin := max rdLoW (d + ryW)
    let rdMax := if hasCycEdge cc.m T then min rdHiW 4 else rdHiW
    if rdMin > rdMax then acc
    else
      let uyNew := popc7 uCur
      if rdMin + uyNew > sCapW then acc
      else if !okPairFast cc sCapW T uCur rdMin then acc
      else step T d (rdMin + uyNew) acc
  | k + 1, T, d, uCur, acc =>
    let bit := 1 <<< k
    if (T &&& bit) != 0 then
      foldValidFast cc free rdLoW rdHiW sCapW uNoW ryW step k T d uCur acc
    else
      let acc1 := foldValidFast cc free rdLoW rdHiW sCapW uNoW ryW step k T d uCur acc
      if (free &&& bit) != 0 then
        let uNext := uCur ||| cc.un k
        if (uNext &&& uNoW) != 0 || d + 1 + ryW > rdHiW || max rdLoW (d + 1 + ryW) + popc7 uNext > sCapW then acc1
        else foldValidFast cc free rdLoW rdHiW sCapW uNoW ryW step k (T ||| bit) (d + 1) uNext acc1
      else acc1

private def initReqInfo (cc : CycCache) (req uYesW : Nat) : Nat × Nat :=
  let rec go : Nat → Nat → Nat → Nat × Nat
    | 0, d, u => (d, u)
    | k + 1, d, u =>
      if (req &&& (1 <<< k)) != 0 then go k (d + 1) (u ||| cc.un k)
      else go k d u
  go cc.m 0 uYesW

private structure WParams where
  req : Nat
  avail : Nat
  ryW : Nat
  rdLoW : Nat
  rdHiW : Nat
  uYesW : Nat
  uNoW : Nat
  sCapW : Nat

private instance : BEq WParams where
  beq a b := a.req == b.req && a.avail == b.avail && a.ryW == b.ryW &&
    a.rdLoW == b.rdLoW && a.rdHiW == b.rdHiW && a.uYesW == b.uYesW &&
    a.uNoW == b.uNoW && a.sCapW == b.sCapW

private def getWParams (s : State) (cMask w : Nat) : WParams :=
  let ryw := get12 s.rYes w
  let rnw := get12 s.rNo w
  { req := ryw &&& cMask
    avail := (0xfff - rnw) &&& cMask
    ryW := popc12 (ryw &&& (0xfff - cMask))
    rdLoW := get3 s.rdLo w
    rdHiW := get3 s.rdHi w
    uYesW := get7 s.uYes w
    uNoW := get7 s.uNo w
    sCapW := sumCap s w }

private def computeMaxDP (cc : CycCache) (wp : WParams) : Bool × Nat :=
  if (wp.req &&& wp.avail) != wp.req then (false, 0)
  else
    let free := wp.avail - wp.req
    let (d0, u0) := initReqInfo cc wp.req wp.uYesW
    if (u0 &&& wp.uNoW) != 0 || d0 + wp.ryW > wp.rdHiW then (false, 0)
    else
      foldValidFast cc free wp.rdLoW wp.rdHiW wp.sCapW wp.uNoW wp.ryW
        (fun _ d _ (found, maxD) => (true, if found then max maxD d else d))
        cc.m wp.req d0 u0 (false, 0)

private def computeDualWP (cc : CycCache) (wp : WParams) (a b : Nat) : Bool × Nat :=
  if (wp.req &&& wp.avail) != wp.req then (false, 100000)
  else
    let free := wp.avail - wp.req
    let (d0, u0) := initReqInfo cc wp.req wp.uYesW
    if (u0 &&& wp.uNoW) != 0 || d0 + wp.ryW > wp.rdHiW then (false, 100000)
    else
      foldValidFast cc free wp.rdLoW wp.rdHiW wp.sCapW wp.uNoW wp.ryW
        (fun _ d cost (found, best) =>
          let is9 := if cost >= 10 then 1 else 0
          let v := 50 + cost + b * is9 - a * d
          (true, if found then min best v else v))
        cc.m wp.req d0 u0 (false, 100000)

private def sumCAndD9 (s : State) : Nat × Nat :=
  let rec go : Nat → Nat → Nat → Nat × Nat
    | 0, sumC, d9C => (sumC, d9C)
    | k + 1, sumC, d9C =>
      let c := 5 + popc7 (get7 s.uYes k)
      go k (sumC + c) (if c >= 10 then d9C + 1 else d9C)
  go s.m 0 0

private def checkDualDC (s : State) (code : Nat) : Bool :=
  let m := s.m
  let (sumC, d9C) := sumCAndD9 s
  if code == 66 then d9C > 5
  else if d9C > 5 then false
  else
    let cc := mkCycCache s
    let cMask := (1 <<< m) - 1
    if code == 64 then
      let rec anyEmpty : Nat → Bool
        | 0 => false
        | rem + 1 =>
          let w := 11 - rem
          if w < m then anyEmpty rem
          else if !(computeMaxDP cc (getWParams s cMask w)).1 then true else anyEmpty rem
      anyEmpty 12
    else if code == 65 then
      let rec goSum : Nat → Nat → Option (WParams × Nat) → Bool
        | 0, tot, _ => tot < 3 * m
        | rem + 1, tot, prev =>
          let w := 11 - rem
          if w < m then goSum rem tot prev
          else
            let wp := getWParams s cMask w
            match prev with
            | some (pwp, pmd) =>
              if wp == pwp then goSum rem (tot + pmd) prev
              else
                let (found, md) := computeMaxDP cc wp
                if !found then true else goSum rem (tot + md) (some (wp, md))
            | none =>
              let (found, md) := computeMaxDP cc wp
              if !found then true else goSum rem (tot + md) (some (wp, md))
      goSum 12 0 none
    else
      let a := code &&& 7
      let b := (code >>> 3) &&& 7
      let remD9 := 5 - d9C
      let nW := 12 - m
      let rhs := nW * 50 + (100 - sumC) + b * remD9 - a * (3 * m)
      let rec goDual : Nat → Nat → Option (WParams × Nat) → Bool
        | 0, lhs, _ => lhs > rhs
        | rem + 1, lhs, prev =>
          let w := 11 - rem
          if w < m then goDual rem lhs prev
          else
            let wp := getWParams s cMask w
            match prev with
            | some (pwp, pbw) =>
              if wp == pwp then goDual rem (lhs + pbw) prev
              else
                let (found, bw) := computeDualWP cc wp a b
                if !found then true else goDual rem (lhs + bw) (some (wp, bw))
            | none =>
              let (found, bw) := computeDualWP cc wp a b
              if !found then true else goDual rem (lhs + bw) (some (wp, bw))
      goDual 12 0 none

private def hasDupW (s : State) (seenW w : Nat) : Bool :=
  if w < s.m then false
  else
    let rec go : Nat → Bool
      | 0 => false
      | rem + 1 =>
        let w2 := w - 1 - rem
        if w2 >= s.m && (seenW &&& (1 <<< w2)) != 0 && sameW s w2 w then true
        else go rem
    go w

private def setRNoSameW (s : State) (a w : Nat) : State :=
  let rn0 := or12 s.rNo a w
  if w < s.m then { s with rNo := rn0 }
  else
    let rec go : Nat → Nat → Nat
      | 0, rn => rn
      | u + 1, rn =>
        if u >= s.m && sameW s w u then go u (or12 rn a u)
        else go u rn
    { s with rNo := go 12 rn0 }

private def runBranchAW (step : State → List Nat → Option (List Nat)) (s : State) (a c : Nat) :
    Nat → Nat → List Nat → Option (List Nat)
  | 0, _, ts => some ts
  | rem + 1, seenW, ts =>
    let w := 11 - rem
    let rya := get12 s.rYes a
    let ana := get12 s.aNbr a
    let amb := get7 s.aMask w
    let unb := get7 s.uNo w
    let cbit := 1 <<< c
    if w == a || (rya &&& (1 <<< w)) != 0 || (ana &&& (1 <<< w)) != 0 ||
       (amb &&& cbit) != 0 || (unb &&& cbit) != 0 then
      runBranchAW step s a c rem seenW ts
    else if hasDupW s seenW w then
      runBranchAW step s a c rem seenW ts
    else
      match addAEdge s a w c with
      | none => none
      | some ns =>
        match step ns ts with
        | none => none
        | some ts' => runBranchAW step s a c rem (seenW ||| (1 <<< w)) ts'

private def runBranchAC (step : State → List Nat → Option (List Nat)) (s : State) (a cMask avail : Nat) :
    Nat → List Nat → Option (List Nat)
  | 0, ts => some ts
  | rem + 1, ts =>
    let c := 6 - rem
    if ((cMask &&& avail) &&& (1 <<< c)) != 0 then
      match runBranchAW step s a c 12 0 ts with
      | none => none
      | some ts' => runBranchAC step s a cMask avail rem ts'
    else runBranchAC step s a cMask avail rem ts

private def runBranchE (step : State → List Nat → Option (List Nat)) (a : Nat) :
    Nat → State → List Nat → Option (List Nat)
  | 0, _, ts => some ts
  | rem + 1, cur, ts =>
    let w := 11 - rem
    if ((get12 cur.rYes a ||| get12 cur.rNo a) &&& (1 <<< w)) != 0 then
      runBranchE step a rem cur ts
    else
      match step { cur with rYes := or12 cur.rYes a w } ts with
      | none => none
      | some ts' => runBranchE step a rem (setRNoSameW cur a w) ts'

private def runStep (fuel : Nat) (s : State) (toks : List Nat) : Option (List Nat) :=
  match fuel, toks with
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tok :: rest =>
    let op := tok &&& 31
    match op with
    | 0 => -- OP_DEAD_V
      let a := (tok >>> 5) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a)
      let rn := popc12 (get12 s.rNo a)
      let uy := popc7 (get7 s.uYes a)
      let un := popc7 (get7 s.uNo a)
      let sCap := sumCap s a
      let pMax := pdMax s a
      let nLo := max (get3 s.rdLo a) ry
      let nHi := min (get3 s.rdHi a) (min 5 (min (12 - rn) (min (sCap - uy) (pMax - get3 s.acCnt a))))
      let uHi := min (7 - un) (sCap - nLo)
      if (get12 s.rYes a &&& get12 s.rNo a) != 0 || (get7 s.uYes a &&& get7 s.uNo a) != 0 ||
         (get7 s.aMask a &&& get7 s.uNo a) != 0 || (get12 s.aNbr a &&& get12 s.rYes a) != 0 ||
         nLo > nHi || uy > uHi then some rest else none
    | 1 => -- OP_DEAD_SUM
      if sumRdUy s > 100 then some rest else none
    | 2 => -- OP_DEAD_D9
      if popc12 (mkMustD9 s) > 5 then some rest else none
    | 3 => -- OP_DEAD_C3
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      let c := (tok >>> 13) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 5 && get3 s.rdLo b == 5 && get3 s.rdLo c == 5 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0 &&
         (get12 s.rYes b &&& (1 <<< c)) != 0 then some rest else none
    | 4 => -- OP_DEAD_PAIR
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 then none else
      if (get12 s.rYes a &&& (1 <<< b)) != 0 &&
         popc7 (get7 s.uYes a &&& get7 s.uYes b) + get3 s.rdLo a + get3 s.rdLo b > sumCap s a + sumCap s b - 7
      then some rest else none
    | 5 => -- OP_DEAD_DC
      let code := (tok >>> 5) &&& 127
      if checkDualDC s code then some rest else none
    | 6 => -- OP_V_UPD
      let a := (tok >>> 5) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a)
      let rn := popc12 (get12 s.rNo a)
      let uy := popc7 (get7 s.uYes a)
      let un := popc7 (get7 s.uNo a)
      let sCap := sumCap s a
      let pMax := pdMax s a
      let s1 := setRdLo s a ry
      let rh := min (get3 s1.rdHi a) (min 5 (min (12 - rn) (min (sCap - uy) (pMax - get3 s1.acCnt a))))
      let s2 := setRdHi s1 a rh
      let uHi := min (7 - un) (sCap - get3 s2.rdLo a)
      let s3 := if uy == uHi then { s2 with uNo := or7 s2.uNo a (0x7f - get7 s2.uYes a) } else s2
      let s4 := if get3 s3.rdLo a == 12 - rn then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3
      let s5 := if ry == get3 s4.rdHi a then { s4 with rNo := orMaskRYes s4.rNo a (0xfff - get12 s4.rYes a) } else s4
      runStep fuel s5 rest
    | 7 => -- OP_CAP8
      let m9 := mkMustD9 s
      if popc12 m9 != 5 then none
      else runStep fuel { s with cap8 := s.cap8 ||| (0xfff - m9) } rest
    | 8 => -- OP_C3_HI
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      let c := (tok >>> 13) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 5 && get3 s.rdLo b == 5 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0 &&
         (get12 s.rYes b &&& (1 <<< c)) != 0
      then runStep fuel (setRdHi s c 4) rest else none
    | 9 => -- OP_C3_NO
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      let c := (tok >>> 13) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 5 && get3 s.rdLo b == 5 && get3 s.rdLo c == 5 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0
      then runStep fuel { s with rNo := or12 s.rNo b c } rest else none
    | 10 => -- OP_PAIR_Y
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 || (get12 s.rYes a &&& (1 <<< b)) == 0 then none else
      let ov := popc7 (get7 s.uYes a &&& get7 s.uYes b)
      let lim := sumCap s a + sumCap s b - 7
      let s1 := { s with uYes := or7 (or7 s.uYes a (get7 s.uNo b)) b (get7 s.uNo a) }
      let s2 := if lim >= ov + get3 s1.rdLo b then setRdHi s1 a (lim - ov - get3 s1.rdLo b) else s1
      let s3 := if lim >= ov + get3 s2.rdLo a then setRdHi s2 b (lim - ov - get3 s2.rdLo a) else s2
      runStep fuel s3 rest
    | 11 => -- OP_PAIR_N
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 then none else
      let ov := popc7 (get7 s.uYes a &&& get7 s.uYes b)
      let lim := sumCap s a + sumCap s b - 7
      if (get7 s.uNo a &&& get7 s.uNo b) != 0 || ov + get3 s.rdLo a + get3 s.rdLo b > lim then
        runStep fuel { s with rNo := or12 s.rNo a b } rest
      else none
    | 12 => -- OP_A_TRIG
      let k := (tok >>> 5) &&& 31
      let dir := (tok >>> 10) &&& 1
      let u := (tok >>> 11) &&& 15
      if u >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if u == v || u == w || (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else
          let s1 := { s with uYes := or7 (or7 s.uYes w (get7 s.uNo v)) v (get7 s.uNo w) }
          let rlu := get3 s1.rdLo u
          let s2 := if rlu > 0 then setRdLo s1 w (rlu - 1) else s1
          runStep fuel s2 rest
    | 13 => -- OP_L3
      let k := (tok >>> 5) &&& 31
      let dir := (tok >>> 10) &&& 1
      let u := (tok >>> 11) &&& 15
      let z := (tok >>> 15) &&& 15
      if u >= 12 || z >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if u == v || u == w || z == u || z == v || z == w ||
           (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else
          let s1 := if (get12 s.rYes w &&& (1 <<< z)) != 0 then { s with uYes := or7 s.uYes z (1 <<< col) } else s
          let s2 := if (get7 s1.uNo z &&& (1 <<< col)) != 0 then { s1 with rNo := or12 s1.rNo w z } else s1
          runStep fuel s2 rest
    | 16 => -- OP_BRANCH_A
      let a := (tok >>> 5) &&& 15
      let cMask := (tok >>> 9) &&& 127
      if a >= 12 then none else
      let uy := popc7 (get7 s.uYes a)
      let need := 2 * uy + get3 s.rdLo a
      if need <= 11 + get3 s.acCnt a then none
      else
        let rem := need - 11 - get3 s.acCnt a
        let avail := 0x7f - (get7 s.uNo a ||| get7 s.aMask a)
        if popc7 (avail &&& (0x7f - cMask)) >= rem then none
        else runBranchAC (fun t ts => runStep fuel t ts) s a cMask avail 7 rest
    | 17 => -- OP_BRANCH_E
      let a := (tok >>> 5) &&& 15
      if a >= 12 || popc12 (get12 s.rYes a) >= get3 s.rdLo a then none
      else runBranchE (fun t ts => runStep fuel t ts) a 12 s rest
    | 18 => -- OP_TV_UPD
      let v := (tok >>> 5) &&& 15
      if v >= 12 then none else
      match tvExtract s v with
      | none => none
      | some (x, y, cMask) =>
        let s1 := { s with rNo := or12 s.rNo x y, uYes := or7 (or7 s.uYes x cMask) y cMask }
        runStep fuel s1 rest
    | 19 => -- OP_DEAD_TV
      let v := (tok >>> 5) &&& 15
      if v >= 12 then none else
      match tvExtract s v with
      | none => none
      | some (x, y, cMask) =>
        if (get12 s.rYes x &&& (1 <<< y)) != 0 || (get12 s.aNbr x &&& (1 <<< y)) != 0 ||
           (get7 s.aMask x &&& cMask) != 0 || (get7 s.aMask y &&& cMask) != 0 ||
           (get7 s.uNo x &&& cMask) != 0 || (get7 s.uNo y &&& cMask) != 0 then some rest else none
    | _ => none

private def unpackChunk : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, w, acc => (w &&& 0xfffff) :: unpackChunk k (w >>> 20) acc

private def unpackStream : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | rem, w :: ws =>
    let k := min 32 rem
    unpackChunk k w (unpackStream (rem - k) ws)

private def sigToU (packedSig rot k m : Nat) : Nat :=
  let src := (k + rot) % m
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | c + 1, acc =>
      let zc := (packedSig >>> (6 * (6 - c))) &&& 0x3f
      let acc' := if (zc &&& (1 <<< src)) == 0 then acc ||| (1 <<< c) else acc
      go c acc'
  go 7 0

private def mkBase (m packedSig rot : Nat) : State :=
  let rec diag : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc => diag i (acc ||| (1 <<< (i * 12 + i)))
  let rec cycEdges : Nat → Nat → Nat → Nat × Nat
    | 0, ry, rn => (ry, rn)
    | i + 1, ry, rn =>
      let rec inner : Nat → Nat → Nat → Nat × Nat
        | 0, ry', rn' => (ry', rn')
        | j + 1, ry', rn' =>
          if j <= i then inner j ry' rn'
          else if (i + 1) % m == j || (j + 1) % m == i then inner j (or12 ry' i j) rn'
          else inner j ry' (or12 rn' i j)
      let (ry1, rn1) := inner m ry rn
      cycEdges i ry1 rn1
  let (ry0, rn0) := cycEdges m 0 (diag 12 0)
  let ry1 := or12 (or12 (or12 ry0 0 m) 0 (m + 1)) 0 (m + 2)
  let rec setUs : Nat → Nat → Nat → Nat → Nat × Nat × Nat
    | 0, uy, un, rl => (uy, un, rl)
    | k + 1, uy, un, rl =>
      let uk := sigToU packedSig rot k m
      setUs k (or7 uy k uk) (or7 un k (0x7f - uk)) (set3 rl k 5)
  let (uy0, un0, rl0) := setUs m 0 0 0
  let rec all5 : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc => all5 i (set3 acc i 5)
  { m := m, rYes := ry1, rNo := rn0, uYes := uy0, uNo := un0,
    rdLo := rl0, rdHi := all5 12 0, aMask := 0, aNbr := 0, acCnt := 0,
    cap8 := 0, aEdges := [] }

private abbrev PackedStream := Nat × List Nat

private def checkStream (s : State) (ps : PackedStream) : Bool :=
  let ts := unpackStream ps.1 ps.2
  match runStep ts.length s ts with
  | some [] => true
  | _ => false

private def checkOrbits (m : Nat) (orbs : List (Nat × Nat)) (certs : List PackedStream) : Bool :=
  orbs.length == certs.length &&
  (orbs.zip certs).all fun ((sig, rot), ps) => checkStream (mkBase m sig rot) ps

private inductive SigTree
  | leaf
  | node (val : Nat) (l r : SigTree)

private def SigTree.has (x : Nat) : SigTree → Bool
  | .leaf => false
  | .node v l r =>
    if x == v then true
    else if x < v then l.has x
    else r.has x

private def SigTree.toList : SigTree → List Nat
  | .leaf => []
  | .node v l r => l.toList ++ v :: r.toList

private def rot1_6 (x : Nat) : Nat := x / 2 + (x % 2) * 32
private def rev_6 : Nat → Nat
  | 0 => 0 | 1 => 32 | 2 => 16 | 4 => 8 | 5 => 40 | 8 => 4 | 9 => 36 | 10 => 20
  | 16 => 2 | 17 => 34 | 18 => 18 | 20 => 10 | 21 => 42 | 32 => 1 | 34 => 17 | 36 => 9 | 40 => 5 | 42 => 21
  | x => (x % 2) * 32 + (x / 2 % 2) * 16 + (x / 4 % 2) * 8 + (x / 8 % 2) * 4 + (x / 16 % 2) * 2 + (x / 32 % 2)

private def rot1_5 (x : Nat) : Nat := x / 2 + (x % 2) * 16
private def rev_5 : Nat → Nat
  | 0 => 0 | 1 => 16 | 2 => 8 | 4 => 4 | 5 => 20 | 8 => 2 | 9 => 18 | 10 => 10 | 16 => 1 | 18 => 9 | 20 => 5
  | x => (x % 2) * 16 + (x / 2 % 2) * 8 + (x / 4 % 2) * 4 + (x / 8 % 2) * 2 + (x / 16 % 2)

private def cswap (a b : Nat) : Nat × Nat := if a <= b then (a, b) else (b, a)

private def sort7Pack (a0 a1 a2 a3 a4 a5 a6 : Nat) : Nat :=
  let (a0, a1) := cswap a0 a1; let (a2, a3) := cswap a2 a3; let (a4, a5) := cswap a4 a5
  let (a0, a2) := cswap a0 a2; let (a1, a3) := cswap a1 a3; let (a4, a6) := cswap a4 a6
  let (a1, a2) := cswap a1 a2; let (a5, a6) := cswap a5 a6
  let (a0, a4) := cswap a0 a4; let (a1, a5) := cswap a1 a5; let (a2, a6) := cswap a2 a6
  let (a2, a4) := cswap a2 a4; let (a3, a5) := cswap a3 a5
  let (a3, a4) := cswap a3 a4
  let (a1, a2) := cswap a1 a2; let (a3, a4) := cswap a3 a4; let (a5, a6) := cswap a5 a6
  let (a2, a3) := cswap a2 a3; let (a4, a5) := cswap a4 a5
  ((((((a0 * 64 + a1) * 64 + a2) * 64 + a3) * 64 + a4) * 64 + a5) * 64 + a6)

private def hasAnyRot (tree : SigTree) (f : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _ => false
  | r + 1, a0, a1, a2, a3, a4, a5, a6 =>
    tree.has (sort7Pack a0 a1 a2 a3 a4 a5 a6) ||
    hasAnyRot tree f r (f a0) (f a1) (f a2) (f a3) (f a4) (f a5) (f a6)

private def hasAnyDm6 (tree : SigTree) (z0 z1 z2 z3 z4 z5 z6 : Nat) : Bool :=
  hasAnyRot tree rot1_6 6 z0 z1 z2 z3 z4 z5 z6 ||
  hasAnyRot tree rot1_6 6 (rev_6 z0) (rev_6 z1) (rev_6 z2) (rev_6 z3) (rev_6 z4) (rev_6 z5) (rev_6 z6)

private def hasAnyDm5 (tree : SigTree) (z0 z1 z2 z3 z4 z5 z6 : Nat) : Bool :=
  hasAnyRot tree rot1_5 5 z0 z1 z2 z3 z4 z5 z6 ||
  hasAnyRot tree rot1_5 5 (rev_5 z0) (rev_5 z1) (rev_5 z2) (rev_5 z3) (rev_5 z4) (rev_5 z5) (rev_5 z6)

private structure Ind6 where
  mask : Nat
  p : Nat
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat

private def mkI6 (mask p : Nat) : Ind6 :=
  ⟨mask, p, mask % 2, mask / 2 % 2, mask / 4 % 2, mask / 8 % 2, mask / 16 % 2, mask / 32 % 2⟩

private def goTails6 (f : Ind6 → List Ind6 → Bool) : List Ind6 → Bool
  | [] => true
  | x :: rest => f x rest && goTails6 f rest

private def cov6Aux (tree : SigTree) : Nat → List Ind6 → List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, [z0, z1, z2, z3, z4, z5, z6], d0, d1, d2, d3, d4, d5 =>
    if 2 <= d0 && d0 <= 5 && 2 <= d1 && d1 <= 5 && 2 <= d2 && d2 <= 5 &&
       2 <= d3 && d3 <= 5 && 2 <= d4 && d4 <= 5 && 2 <= d5 && d5 <= 5 &&
       (if d0 == 2 then 1 else 0) + (if d1 == 2 then 1 else 0) + (if d2 == 2 then 1 else 0) +
       (if d3 == 2 then 1 else 0) + (if d4 == 2 then 1 else 0) + (if d5 == 2 then 1 else 0) <= 5
    then hasAnyDm6 tree z0 z1 z2 z3 z4 z5 z6 else true
  | 0, _, _, _, _, _, _, _, _ => true
  | _, [], _, _, _, _, _, _, _ => true
  | rem + 1, x0 :: rest0, chosen, d0, d1, d2, d3, d4, d5 =>
    if d0 > 5 || d1 > 5 || d2 > 5 || d3 > 5 || d4 > 5 || d5 > 5 ||
       d0 + rem + 1 < 2 || d1 + rem + 1 < 2 || d2 + rem + 1 < 2 ||
       d3 + rem + 1 < 2 || d4 + rem + 1 < 2 || d5 + rem + 1 < 2 ||
       (2 - d0) + (2 - d1) + (2 - d2) + (2 - d3) + (2 - d4) + (2 - d5) > x0.p * (rem + 1)
    then true
    else goTails6 (fun x rest =>
      cov6Aux tree rem (x :: rest) (x.mask :: chosen)
        (d0 + x.b0) (d1 + x.b1) (d2 + x.b2) (d3 + x.b3) (d4 + x.b4) (d5 + x.b5)) (x0 :: rest0)

private def indep6I : List Ind6 := [
  mkI6 42 3, mkI6 21 3, mkI6 5 2, mkI6 10 2, mkI6 20 2, mkI6 40 2, mkI6 17 2, mkI6 34 2,
  mkI6 9 2, mkI6 18 2, mkI6 36 2, mkI6 1 1, mkI6 2 1, mkI6 4 1, mkI6 8 1, mkI6 16 1, mkI6 32 1, mkI6 0 0]

private def cov5Aux (tree : SigTree) : Nat → List Ind6 → List Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, [z0, z1, z2, z3, z4, z5, z6], d0, d1, d2, d3, d4 =>
    if 2 <= d0 && d0 <= 5 && 2 <= d1 && d1 <= 5 && 2 <= d2 && d2 <= 5 &&
       2 <= d3 && d3 <= 5 && 2 <= d4 && d4 <= 5
    then hasAnyDm5 tree z0 z1 z2 z3 z4 z5 z6 else true
  | 0, _, _, _, _, _, _, _ => true
  | _, [], _, _, _, _, _, _ => true
  | rem + 1, x0 :: rest0, chosen, d0, d1, d2, d3, d4 =>
    if d0 > 5 || d1 > 5 || d2 > 5 || d3 > 5 || d4 > 5 ||
       d0 + rem + 1 < 2 || d1 + rem + 1 < 2 || d2 + rem + 1 < 2 ||
       d3 + rem + 1 < 2 || d4 + rem + 1 < 2 ||
       (2 - d0) + (2 - d1) + (2 - d2) + (2 - d3) + (2 - d4) > x0.p * (rem + 1)
    then true
    else goTails6 (fun x rest =>
      cov5Aux tree rem (x :: rest) (x.mask :: chosen)
        (d0 + x.b0) (d1 + x.b1) (d2 + x.b2) (d3 + x.b3) (d4 + x.b4)) (x0 :: rest0)

private def indep5I : List Ind6 := [
  mkI6 5 2, mkI6 10 2, mkI6 20 2, mkI6 9 2, mkI6 18 2,
  mkI6 1 1, mkI6 2 1, mkI6 4 1, mkI6 8 1, mkI6 16 1, mkI6 0 0]

end E19CycCert

namespace E19CycCert

private def orbits6_0 : List (Nat × Nat) := [
  (0x15555555aaa, 0), (0x5555555aaa, 3), (0x5155555aaa, 2), (0x5145555aaa, 2), (0x9555555aaa, 0), (0x5255555aaa, 0), (0x5149555aaa, 0), (0x9255555aaa, 0),
  (0x5249555aaa, 0), (0x9249555aaa, 0), (0x5455555aaa, 1), (0x5151555aaa, 1), (0x5145455aaa, 0), (0x5251555aaa, 0), (0x5149455aaa, 0), (0x5249455aaa, 0),
  (0x5151455aaa, 0), (0x5145451aaa, 0), (0x5149451aaa, 0), (0x1555555aaa, 0), (0x1155555aaa, 0), (0x1145555aaa, 0), (0x1255555aaa, 0), (0x1149555aaa, 0),
  (0x1249555aaa, 0), (0x1151555aaa, 0), (0x1145455aaa, 0), (0x1149455aaa, 0), (0x1145451aaa, 1), (0x1055555aaa, 0), (0x1045555aaa, 0), (0x1049555aaa, 0),
  (0x1045455aaa, 0), (0x1041555aaa, 0), (0x1555556aaaa, 0), (0x555556aaaa, 2), (0x515556aaaa, 3), (0x955556aaaa, 0), (0x525556aaaa, 3), (0x545556aaaa, 5),
  (0x515156aaaa, 4), (0x525156aaaa, 3), (0x515146aaaa, 1), (0x155556aaaa, 1), (0x115556aaaa, 3), (0x125556aaaa, 3), (0x115156aaaa, 1), (0x105556aaaa, 1),
  (0x5555aaaaaa, 3), (0x5455aaaaaa, 1), (0x1555aaaaaa, 1), (0x5295555aaa, 5), (0x514a555aaa, 5), (0x524a555aaa, 3), (0x5555568aaa, 0), (0x5291555aaa, 5),
  (0x514a455aaa, 4), (0x5255568aaa, 0), (0x524a455aaa, 3), (0x5155568aaa, 0), (0x5151568aaa, 2), (0x514a451aaa, 4), (0x1295555aaa, 5), (0x114a555aaa, 3)
]
private def orbits6_1 : List (Nat × Nat) := [
  (0x124a555aaa, 3), (0x1155568aaa, 2), (0x114a455aaa, 2), (0x104a555aaa, 1), (0x529156aaaa, 3), (0x129556aaaa, 3), (0x514a555a2a, 4), (0x128a555aaa, 1),
  (0x5495555aaa, 3), (0x5152555aaa, 3), (0x5145495aaa, 2), (0x9495555aaa, 3), (0x5252555aaa, 4), (0x5149495aaa, 5), (0x9252555aaa, 0), (0x5249495aaa, 5),
  (0x5254555aaa, 5), (0x5151495aaa, 3), (0x5145452aaa, 0), (0x5255564aaa, 0), (0x5251495aaa, 2), (0x5149452aaa, 1), (0x5149515aaa, 0), (0x5149514aaa, 5),
  (0x1495555aaa, 2), (0x1152555aaa, 0), (0x1145495aaa, 0), (0x1252555aaa, 0), (0x1149495aaa, 1), (0x1155564aaa, 0), (0x1151495aaa, 3), (0x1145452aaa, 2),
  (0x1052555aaa, 0), (0x1045495aaa, 0), (0x549556aaaa, 1), (0x515256aaaa, 1), (0x525256aaaa, 1), (0x525456aaaa, 3), (0x51514aaaaa, 1), (0x149556aaaa, 1),
  (0x115256aaaa, 1), (0x5495aaaaaa, 1), (0x5255562aaa, 4), (0x514a495aaa, 5), (0x524a495aaa, 1), (0x5254568aaa, 1), (0x514a452aaa, 2), (0x1292555aaa, 1),
  (0x114a495aaa, 2), (0x52555558aa, 0), (0x51495558aa, 0), (0x5492555aaa, 4), (0x5152495aaa, 3), (0x5145492aaa, 0), (0x5252495aaa, 1), (0x5149492aaa, 3),
  (0x5249515aaa, 0), (0x5151492aaa, 3), (0x1492555aaa, 1), (0x1152495aaa, 3), (0x1145492aaa, 2), (0x549256aaaa, 1), (0x51524aaaaa, 1), (0x52495558aa, 0)
]
private def orbits6_2 : List (Nat × Nat) := [
  (0x514a492aaa, 1), (0x5492495aaa, 4), (0x5152492aaa, 1), (0x52515558aa, 0), (0x51494558aa, 0), (0x52494558aa, 0), (0x51494518aa, 0), (0x12555558aa, 0),
  (0x11495558aa, 0), (0x12495558aa, 0), (0x11494558aa, 0), (0x10495558aa, 0), (0x5294555aaa, 5), (0x514a515aaa, 4), (0x5251562aaa, 3), (0x514a514aaa, 4),
  (0x1555562aaa, 0), (0x1155562aaa, 4), (0x1255562aaa, 3), (0x1151562aaa, 2), (0x1055562aaa, 1), (0x529456aaaa, 3), (0x15558aaaaa, 1), (0x514a5558aa, 0),
  (0x524a515aaa, 3), (0x52915558aa, 2), (0x514a4558aa, 0), (0x524a4558aa, 2), (0x514a515a2a, 4), (0x514a4518aa, 1), (0x12955558aa, 2), (0x114a5558aa, 0),
  (0x124a5558aa, 0), (0x1155562a2a, 4), (0x114a4558aa, 3), (0x104a5558aa, 0), (0x1295562aaa, 3), (0x128a5558aa, 5), (0x52525558aa, 5), (0x51494958aa, 4),
  (0x52494958aa, 1), (0x524a4958aa, 1), (0x51494528aa, 2), (0x12525558aa, 1), (0x11494958aa, 5), (0x514a494aaa, 0), (0x1495562aaa, 1), (0x1152562aaa, 2),
  (0x514a4958aa, 0), (0x514a4528aa, 1), (0x12925558aa, 1), (0x114a4958aa, 1), (0x51494928aa, 3), (0x514a4928aa, 1), (0x12495558a2, 3), (0x12555628aa, 2),
  (0x15558a2aaa, 5), (0x124a5558a2, 2), (0x12955628aa, 4), (0x128a5558a2, 2), (0x1095555aaa, 2), (0x1085555aaa, 0), (0x1089555aaa, 0), (0x108a555aaa, 1)
]
private def orbits6_3 : List (Nat × Nat) := [
  (0x1085455aaa, 3), (0x1042555aaa, 0), (0x1085495aaa, 1), (0x5454555aaa, 0), (0x5151515aaa, 3), (0x5145454aaa, 0), (0x5251515aaa, 0), (0x5149454aaa, 0),
  (0x5249454aaa, 0), (0x5151454aaa, 3), (0x1515555aaa, 0), (0x1154555aaa, 2), (0x1145515aaa, 0), (0x1254555aaa, 0), (0x1149515aaa, 0), (0x1249515aaa, 0),
  (0x1151515aaa, 0), (0x1145454aaa, 0), (0x1149454aaa, 0), (0x1054555aaa, 0), (0x1045515aaa, 0), (0x1049515aaa, 0), (0x1045454aaa, 0), (0x1041515aaa, 0),
  (0x545456aaaa, 0), (0x515152aaaa, 4), (0x525152aaaa, 1), (0x151556aaaa, 2), (0x115456aaaa, 3), (0x125456aaaa, 3), (0x115152aaaa, 0), (0x105456aaaa, 0),
  (0x5454aaaaaa, 1), (0x1515aaaaaa, 1), (0x5291515aaa, 2), (0x514a454aaa, 4), (0x524a454aaa, 3), (0x5151528aaa, 0), (0x1294555aaa, 5), (0x114a515aaa, 0),
  (0x124a515aaa, 3), (0x1154568aaa, 0), (0x114a454aaa, 1), (0x104a515aaa, 0), (0x529152aaaa, 3), (0x129456aaaa, 3), (0x514a5558a8, 0), (0x128a515aaa, 5),
  (0x5252515aaa, 5), (0x5149494aaa, 5), (0x5249494aaa, 1), (0x5151494aaa, 3), (0x5251494aaa, 2), (0x1494555aaa, 4), (0x1152515aaa, 0), (0x1145494aaa, 0),
  (0x1252515aaa, 1), (0x1149494aaa, 1), (0x1154564aaa, 2), (0x1151494aaa, 3), (0x1052515aaa, 2), (0x1045494aaa, 2), (0x525252aaaa, 1), (0x149456aaaa, 1)
]
private def orbits6_4 : List (Nat × Nat) := [
  (0x115252aaaa, 0), (0x524a494aaa, 0), (0x1292515aaa, 0), (0x114a494aaa, 5), (0x1492515aaa, 3), (0x1152494aaa, 3), (0x5495555a2a, 2), (0x52545558aa, 0),
  (0x51495158aa, 0), (0x5492555a2a, 4), (0x52495158aa, 0), (0x5492495a2a, 1), (0x52515158aa, 0), (0x51494548aa, 0), (0x52494548aa, 0), (0x12545558aa, 0),
  (0x11495158aa, 0), (0x12495158aa, 0), (0x11494548aa, 0), (0x10495158aa, 0), (0x5495568aaa, 0), (0x5254562aaa, 4), (0x5251522aaa, 2), (0x1515562aaa, 1),
  (0x1154562aaa, 2), (0x1254562aaa, 3), (0x1151522aaa, 1), (0x1054562aaa, 0), (0x15158aaaaa, 1), (0x524a5158aa, 4), (0x5291555a2a, 0), (0x52915158aa, 3),
  (0x514a4548aa, 3), (0x5254562a2a, 1), (0x524a4548aa, 2), (0x514a455a2a, 4), (0x514a454a2a, 3), (0x12945558aa, 5), (0x114a5158aa, 3), (0x124a5158aa, 1),
  (0x1154562a2a, 1), (0x114a4548aa, 4), (0x104a5158aa, 0), (0x5291522aaa, 3), (0x1294562aaa, 4), (0x514a4558a8, 0), (0x128a5158aa, 4), (0x5252555a2a, 5),
  (0x52525158aa, 3), (0x51494948aa, 5), (0x5252495a2a, 2), (0x52494948aa, 1), (0x524a45592a, 0), (0x524a45492a, 1), (0x12525158aa, 1), (0x11494948aa, 2),
  (0x5252522aaa, 1), (0x1494562aaa, 1), (0x1152522aaa, 3), (0x524a4558a4, 0), (0x524a455a2a, 0), (0x524a454a2a, 1), (0x12925158aa, 0), (0x114a4948aa, 0)
]
private def orbits6_5 : List (Nat × Nat) := [
  (0x5249495a2a, 0), (0x5249494a2a, 2), (0x51524a8aaa, 1), (0x514a492a2a, 3), (0x5152492a2a, 1), (0x514a4928a8, 1), (0x12495158a2, 0), (0x5152568aaa, 3),
  (0x514a495a2a, 4), (0x5152495a2a, 3), (0x514a4958a8, 4), (0x12545628aa, 2), (0x5152555a2a, 2), (0x15158a2aaa, 5), (0x51514a8aaa, 2), (0x514a494a2a, 3),
  (0x5151492a2a, 3), (0x514a452a2a, 3), (0x514a4528a8, 2), (0x124a5158a2, 4), (0x5151495a2a, 3), (0x12945628aa, 1), (0x51495148aa, 1), (0x514a451a2a, 1),
  (0x514a4518a8, 0), (0x128a5158a2, 1), (0x5149492a2a, 3), (0x51494928a8, 2), (0x5149495a2a, 0), (0x51494958a8, 3), (0x5149452a2a, 2), (0x51494528a8, 2),
  (0x5145492a2a, 0), (0x5145495a2a, 0), (0x5145452a2a, 0), (0x1295564aaa, 3), (0x129556292a, 4), (0x129556492a, 3), (0x1295568aaa, 1), (0x1295562a2a, 2),
  (0x12955628a8, 2), (0x1292555a2a, 2), (0x12925558a8, 2), (0x128a555a2a, 5), (0x128a5558a8, 0), (0x1094555aaa, 2), (0x1085515aaa, 3), (0x1089515aaa, 1),
  (0x108a555a2a, 4), (0x1085454aaa, 3), (0x1042515aaa, 0), (0x129555592a, 0), (0x1295555a2a, 0), (0x12955558a8, 0), (0x109456aaaa, 1), (0x114a55592a, 3),
  (0x114a555a2a, 4), (0x114a5558a8, 0), (0x108a515aaa, 1), (0x124a55592a, 0), (0x124a5558a4, 0), (0x124a555a2a, 0), (0x124a5558a8, 0), (0x1089555a2a, 0)
]
private def orbits6_6 : List (Nat × Nat) := [
  (0x1085494aaa, 1), (0x1152568aaa, 2), (0x1152562a2a, 3), (0x1152495a2a, 3), (0x114a495a2a, 3), (0x114a4958a8, 2), (0x1085495a2a, 2), (0x1152555a2a, 3),
  (0x1085555a2a, 0), (0x114a45592a, 3), (0x114a455a2a, 5), (0x114a4558a8, 3), (0x1085455a2a, 0), (0x1149495a2a, 0), (0x11494958a8, 0), (0x1145492a2a, 2),
  (0x1145495a2a, 0), (0x1145452a2a, 0), (0x104a55592a, 0), (0x104a555a2a, 0), (0x104a5558a8, 0), (0x1042555a2a, 0), (0x1045495a2a, 0), (0x1514555aaa, 2),
  (0x1154515aaa, 2), (0x1145514aaa, 2), (0x1254515aaa, 1), (0x1149514aaa, 5), (0x1249514aaa, 3), (0x1151514aaa, 2), (0x1054515aaa, 2), (0x1045514aaa, 2),
  (0x1049514aaa, 0), (0x1041514aaa, 0), (0x151456aaaa, 0), (0x115452aaaa, 0), (0x125452aaaa, 3), (0x105452aaaa, 0), (0x1294515aaa, 0), (0x114a514aaa, 5),
  (0x124a514aaa, 5), (0x1154528aaa, 5), (0x104a514aaa, 0), (0x1494515aaa, 3), (0x1152514aaa, 1), (0x1252514aaa, 5), (0x1154524aaa, 1), (0x1052514aaa, 5),
  (0x5151494a2a, 3), (0x12545158aa, 5), (0x11495148aa, 1), (0x12495148aa, 0), (0x10495148aa, 0), (0x1514562aaa, 0), (0x1154522aaa, 3), (0x1254522aaa, 5),
  (0x1054522aaa, 0), (0x12945158aa, 1), (0x114a5148aa, 4), (0x124a5148aa, 5), (0x1154522a2a, 1), (0x104a5148aa, 3), (0x5149494a2a, 5), (0x12525148aa, 5)
]
private def orbits6_7 : List (Nat × Nat) := [
  (0x5152495a28, 1), (0x514a492a28, 1), (0x5152492a28, 0), (0x12495148a2, 0), (0x5152568a2a, 2), (0x514a495a28, 4), (0x12545228aa, 0), (0x514a494a28, 0),
  (0x514a452a28, 2), (0x124a5148a2, 4), (0x5149492a28, 2), (0x5145492a28, 0), (0x128a55592a, 4), (0x128a5558a4, 2), (0x128a555924, 4), (0x128a555928, 0),
  (0x128a555a28, 0), (0x1094515aaa, 5), (0x1085514aaa, 3), (0x1089514aaa, 5), (0x108a555a28, 4), (0x1042514aaa, 0), (0x1152568a2a, 4), (0x1152562a28, 2),
  (0x1152495a28, 2), (0x114a495a28, 2), (0x1085495a28, 2), (0x1145492a28, 2), (0x1514515aaa, 2), (0x1154514aaa, 2), (0x1254514aaa, 2), (0x1054514aaa, 2),
  (0x12545148aa, 2), (0x949555592a, 4), (0x525255592a, 2), (0x514949592a, 4), (0x925255592a, 0), (0x524949592a, 4), (0x924949592a, 0), (0x525149592a, 5),
  (0x514945292a, 0), (0x524945292a, 0), (0x125255592a, 0), (0x114949592a, 0), (0x124949592a, 0), (0x114945292a, 0), (0x104949592a, 0), (0x9495564aaa, 0),
  (0x5252564aaa, 4), (0x52514a4aaa, 0), (0x1495564aaa, 3), (0x1152564aaa, 3), (0x1252564aaa, 1), (0x11514a4aaa, 1), (0x1052564aaa, 1), (0x149592aaaa, 0),
  (0x524a49592a, 0), (0x5252564a2a, 0), (0x524a45292a, 0), (0x129255592a, 5), (0x114a49592a, 3), (0x124a49592a, 4), (0x1152564a2a, 3), (0x114a45292a, 3)
]
private def orbits6_8 : List (Nat × Nat) := [
  (0x104a49592a, 1), (0x1292564aaa, 0), (0x128a49592a, 0), (0x525249592a, 2), (0x514949292a, 3), (0x925249592a, 2), (0x524949292a, 5), (0x524949492a, 0),
  (0x125249592a, 2), (0x114949292a, 2), (0x52524a4aaa, 1), (0x1492564aaa, 5), (0x11524a4aaa, 3), (0x52494958a4, 4), (0x129249592a, 0), (0x114a49292a, 0),
  (0x525249292a, 1), (0x52494528a4, 0), (0x12494958a4, 0), (0x524a49492a, 0), (0x125256292a, 1), (0x14958a4aaa, 0), (0x524a4528a4, 0), (0x124a4958a4, 4),
  (0x129256292a, 0), (0x128a4958a4, 0), (0x52494928a4, 2), (0x108955592a, 0), (0x108945592a, 0), (0x1095564aaa, 0), (0x108a55592a, 2), (0x108a45592a, 3),
  (0x108949592a, 2), (0x129455592a, 2), (0x114a51592a, 2), (0x124a51592a, 5), (0x1152515a2a, 3), (0x114a45492a, 1), (0x1149494a2a, 1), (0x1145494a2a, 0),
  (0x104a51592a, 0), (0x1045494a2a, 0), (0x1294564aaa, 0), (0x1152528aaa, 5), (0x128a51592a, 0), (0x1152528a2a, 0), (0x525149492a, 5), (0x125251592a, 2),
  (0x114949492a, 1), (0x124949492a, 0), (0x104949492a, 0), (0x1494564aaa, 0), (0x1152524aaa, 0), (0x1252524aaa, 5), (0x1052524aaa, 5), (0x129251592a, 0),
  (0x114a49492a, 0), (0x124a49492a, 5), (0x1152524a2a, 0), (0x104a49492a, 0), (0x125249492a, 2), (0x52525158a8, 3), (0x524a4548a4, 0), (0x52494948a8, 2)
]
private def orbits6_9 : List (Nat × Nat) := [
  (0x51494948a8, 3), (0x124a5158a4, 1), (0x11494948a8, 0), (0x129456292a, 0), (0x1152522a2a, 0), (0x128a5158a4, 0), (0x1152522a28, 0), (0x5252495928, 2),
  (0x52494948a4, 0), (0x5252492928, 1), (0x12494948a4, 3), (0x125252292a, 3), (0x524a452928, 0), (0x124a4948a4, 0), (0x5249492928, 2), (0x5149492928, 3),
  (0x129256492a, 0), (0x1292564a2a, 0), (0x1292562928, 0), (0x1292495928, 0), (0x128a495928, 5), (0x108951592a, 0), (0x108945492a, 0), (0x1292555928, 1),
  (0x1094564aaa, 3), (0x108a555928, 0), (0x114a495928, 1), (0x108a51592a, 0), (0x108a45492a, 0), (0x124a495924, 2), (0x124a495928, 1), (0x108949492a, 5),
  (0x11524a4a2a, 0), (0x114a492928, 0), (0x114a452928, 0), (0x1149492928, 1), (0x104a495928, 0), (0x129451592a, 1), (0x114a51492a, 2), (0x124a51492a, 1),
  (0x1152514a2a, 3), (0x104a51492a, 2), (0x125251492a, 0), (0x124a5148a4, 4), (0x128a495924, 5), (0x108951492a, 0), (0x11524a4a28, 0), (0x9252495924, 0),
  (0x5249492924, 3), (0x9249492924, 0), (0x1249492924, 3), (0x12524a492a, 3), (0x124a492924, 2), (0x129456492a, 2), (0x1152494a2a, 0), (0x128a515924, 2),
  (0x1152494a28, 0), (0x124a494924, 0), (0x1115555aaa, 0), (0x1105555aaa, 0), (0x1109555aaa, 5), (0x1111555aaa, 0), (0x1105455aaa, 0), (0x1109455aaa, 0)
]
private def orbits6_10 : List (Nat × Nat) := [
  (0x1111455aaa, 0), (0x1105451aaa, 0), (0x1044555aaa, 0), (0x1044455aaa, 0), (0x111556aaaa, 3), (0x111156aaaa, 0), (0x110a555aaa, 0), (0x110a455aaa, 1),
  (0x1112555aaa, 0), (0x1105495aaa, 0), (0x1109495aaa, 1), (0x1111495aaa, 3), (0x1105452aaa, 2), (0x1044495aaa, 2), (0x111256aaaa, 0), (0x110a495aaa, 1),
  (0x1112495aaa, 3), (0x1105492aaa, 0), (0x11095558aa, 0), (0x11094558aa, 0), (0x110a515aaa, 3), (0x110a5558aa, 2), (0x110a4558aa, 4), (0x11094958aa, 1),
  (0x110a4958aa, 0), (0x1084555aaa, 3), (0x1084455aaa, 3), (0x1084495aaa, 1), (0x1109515aaa, 5), (0x1111515aaa, 4), (0x1105454aaa, 1), (0x1109454aaa, 1),
  (0x1111454aaa, 4), (0x1044515aaa, 2), (0x1044454aaa, 0), (0x111152aaaa, 1), (0x110a454aaa, 5), (0x1109494aaa, 5), (0x1111494aaa, 3), (0x1044494aaa, 5),
  (0x11095158aa, 1), (0x11094548aa, 0), (0x110a4548aa, 3), (0x11094948aa, 2), (0x1084454aaa, 1), (0x1109514aaa, 4), (0x1044514aaa, 1), (0x11095148aa, 4),
  (0x110949592a, 4), (0x110945292a, 0), (0x110949292a, 2), (0x1294555a2a, 1), (0x114a515a2a, 5), (0x124a515a2a, 3), (0x114a454a2a, 1), (0x104a515a2a, 0),
  (0x1294568aaa, 5), (0x128a515a2a, 4), (0x1292515a2a, 0), (0x114a494a2a, 0), (0x52915158a8, 3), (0x514a4548a8, 0), (0x524a4548a8, 1), (0x12945558a8, 0)
]
private def orbits6_11 : List (Nat × Nat) := [
  (0x114a5158a8, 4), (0x124a5158a8, 1), (0x114a4548a8, 0), (0x104a5158a8, 0), (0x1294562a2a, 4), (0x128a5158a8, 1), (0x12925158a8, 0), (0x114a4948a8, 0),
  (0x12945628a8, 1), (0x1094555a2a, 0), (0x1085515a2a, 2), (0x1089515a2a, 1), (0x108a515a2a, 4), (0x1085454a2a, 4), (0x1042515a2a, 0), (0x1085494a2a, 0),
  (0x1294515a2a, 1), (0x114a514a2a, 0), (0x124a514a2a, 0), (0x104a514a2a, 0), (0x12945158a8, 2), (0x114a5148a8, 3), (0x124a5148a8, 1), (0x128a515928, 3),
  (0x128a515a28, 3), (0x1094515a2a, 2), (0x1085514a2a, 2), (0x1089514a2a, 1), (0x108a515a28, 2), (0x114a494a28, 0), (0x1292515928, 0), (0x114a494928, 0),
  (0x124a494928, 0), (0x1094564a2a, 0), (0x108a515928, 0), (0x1115568aaa, 0), (0x1111568aaa, 1), (0x110a555a2a, 0), (0x110a455a2a, 1), (0x1112555a2a, 3),
  (0x1105495a2a, 0), (0x1109495a2a, 2), (0x1111495a2a, 1), (0x1105452a2a, 0), (0x1044495a2a, 0), (0x1112568aaa, 3), (0x110a495a2a, 0), (0x1112495a2a, 0),
  (0x1105492a2a, 0), (0x110a515a2a, 0), (0x110a5558a8, 4), (0x110a4558a8, 3), (0x11094958a8, 0), (0x110a4958a8, 0), (0x1084555a2a, 0), (0x1084455a2a, 4),
  (0x1084495a2a, 5), (0x1111528aaa, 1), (0x110a454a2a, 5), (0x1109494a2a, 1), (0x1111494a2a, 3), (0x1112568a2a, 0), (0x110a495a28, 1), (0x1112495a28, 0)
]
private def orbits6_12 : List (Nat × Nat) := [
  (0x1215555aaa, 0), (0x1148555aaa, 5), (0x1209555aaa, 0), (0x1148455aaa, 1), (0x1048555aaa, 2), (0x1212555aaa, 0), (0x1148495aaa, 1), (0x121456aaaa, 1),
  (0x11485558aa, 0), (0x1209515aaa, 3), (0x11484558aa, 0), (0x10485558aa, 0), (0x1214555aaa, 4), (0x1148515aaa, 5), (0x1212515aaa, 1), (0x11484958aa, 1),
  (0x1209514aaa, 0), (0x1214515aaa, 1), (0x1148514aaa, 5), (0x1088555aaa, 4), (0x1085415aaa, 3), (0x1148454aaa, 1), (0x1048515aaa, 0), (0x1148494aaa, 5),
  (0x12145558aa, 0), (0x11485158aa, 2), (0x12095158aa, 0), (0x11484548aa, 0), (0x10485158aa, 0), (0x12125158aa, 1), (0x11484948aa, 2), (0x12095148aa, 3),
  (0x12145158aa, 2), (0x11485148aa, 0), (0x1088515aaa, 5), (0x1085415a2a, 1), (0x1048514aaa, 0), (0x1148495a2a, 2), (0x121255592a, 2), (0x114849592a, 4),
  (0x120949592a, 0), (0x114845292a, 0), (0x104849592a, 0), (0x121249592a, 0), (0x114849292a, 0), (0x1148494a2a, 0), (0x120949492a, 0), (0x121251592a, 0),
  (0x114849492a, 0), (0x108855592a, 4), (0x108845592a, 2), (0x108849592a, 0), (0x108851592a, 5), (0x1088555a2a, 4), (0x1088515a2a, 4), (0x1085414aaa, 3),
  (0x1110555aaa, 0), (0x1105415aaa, 2), (0x1109415aaa, 1), (0x1105411aaa, 1), (0x1044415aaa, 0), (0x111056aaaa, 1), (0x110a415aaa, 3), (0x1105412aaa, 0)
]
private def orbits6_13 : List (Nat × Nat) := [
  (0x11094158aa, 1), (0x110a4158aa, 3), (0x1084415aaa, 1), (0x555555aaa, 1), (0x155555aaa, 0), (0x145555aaa, 0), (0x255555aaa, 0), (0x149555aaa, 4),
  (0x249555aaa, 0), (0x151555aaa, 0), (0x145455aaa, 2), (0x149455aaa, 1), (0x145451aaa, 2), (0x55555aaa, 0), (0x45555aaa, 0), (0x49555aaa, 0),
  (0x45455aaa, 2), (0x41555aaa, 2), (0x55556aaaa, 0), (0x15556aaaa, 3), (0x15156aaaa, 1), (0x5556aaaa, 1), (0x14a555aaa, 0), (0x155568aaa, 1),
  (0x14a455aaa, 3), (0x4a555aaa, 1), (0x152555aaa, 0), (0x145495aaa, 2), (0x252555aaa, 2), (0x149495aaa, 1), (0x149515aaa, 5), (0x145452aaa, 2),
  (0x52555aaa, 2), (0x45495aaa, 2), (0x15256aaaa, 1), (0x1495558aa, 4), (0x152495aaa, 1), (0x145492aaa, 1), (0x1494558aa, 0), (0x495558aa, 0),
  (0x14a515aaa, 3), (0x55562aaa, 1), (0x14a4558aa, 5), (0x4a5558aa, 0), (0x1494958aa, 2), (0x42555aaa, 2), (0x151515aaa, 0), (0x145454aaa, 2),
  (0x149454aaa, 1), (0x54555aaa, 4), (0x45515aaa, 2), (0x49515aaa, 0), (0x45454aaa, 2), (0x41515aaa, 2), (0x15152aaaa, 1), (0x5456aaaa, 1),
  (0x14a454aaa, 1), (0x4a515aaa, 1), (0x149494aaa, 3), (0x52515aaa, 0), (0x45494aaa, 0), (0x152555a2a, 1), (0x1495158aa, 2), (0x152495a2a, 1)
]
private def orbits6_14 : List (Nat × Nat) := [
  (0x1494548aa, 0), (0x495158aa, 0), (0x54562aaa, 1), (0x14a455a2a, 1), (0x14a4548aa, 3), (0x4a5158aa, 2), (0x149495a2a, 0), (0x1494948aa, 2),
  (0x145492a2a, 0), (0x145495a2a, 2), (0x145452a2a, 2), (0x4a55592a, 0), (0x4a555a2a, 0), (0x4a5558a8, 1), (0x42515aaa, 1), (0x45495a2a, 2),
  (0x54515aaa, 2), (0x45514aaa, 2), (0x49514aaa, 1), (0x25255592a, 0), (0x14949592a, 0), (0x24949592a, 0), (0x14945292a, 5), (0x4949592a, 3),
  (0x52564aaa, 1), (0x4a49592a, 0), (0x14949292a, 4), (0x4a51592a, 0), (0x44555aaa, 0), (0x44455aaa, 2), (0x44495aaa, 0), (0x4a515a2a, 0),
  (0x48555aaa, 2), (0x48515aaa, 2), (0x15555aaa, 0), (0x5555aaa, 0), (0x9555aaa, 0), (0x5455aaa, 0), (0x1555aaa, 2), (0x5495aaa, 1)
]
private def orbits6 : List (Nat × Nat) := orbits6_0 ++ orbits6_1 ++ orbits6_2 ++ orbits6_3 ++ orbits6_4 ++ orbits6_5 ++ orbits6_6 ++ orbits6_7 ++ orbits6_8 ++ orbits6_9 ++ orbits6_10 ++ orbits6_11 ++ orbits6_12 ++ orbits6_13 ++ orbits6_14

private def orbits5Lo_0 : List (Nat × Nat) := [
  (0x5145249492, 3), (0x1145249492, 2), (0x514524a492, 3), (0x514924a492, 2), (0x114524a492, 3), (0x514528a492, 3), (0x114528a492, 3), (0x514524a494, 2),
  (0x514924a494, 0), (0x114524a494, 0), (0x104524a494, 3), (0x514928a494, 4), (0x114528a494, 4), (0x114928a494, 4), (0x104528a494, 4), (0x114a28a494, 4),
  (0x1149292494, 2), (0x114a292494, 0), (0x1085249494, 2), (0x108524a494, 3), (0x114528a514, 3), (0x114928a514, 1), (0x104528a514, 3), (0x104128a514, 2),
  (0x114a28a514, 0), (0x114a294514, 0), (0x104a28a514, 0), (0x114a292514, 0), (0x104a292514, 0), (0x108524a514, 1), (0x108924a514, 1), (0x104224a514, 3),
  (0x108528a514, 0), (0x104228a514, 0), (0x1089294514, 3), (0x1105249492, 2), (0x110524a492, 3), (0x110528a492, 2), (0x110524a494, 3), (0x110924a494, 1),
  (0x104424a494, 1), (0x110928a494, 4), (0x104428a494, 0), (0x1109252494, 2), (0x1084249494, 4), (0x108424a494, 4), (0x104428a514, 0), (0x1085209494, 2),
  (0x108520a514, 0), (0x108824a514, 0), (0x104220a514, 0), (0x104420a494, 0), (0x1084209494, 0), (0x145249492, 0), (0x14524a492, 0), (0x14524a494, 0),
  (0x4524a494, 0), (0x4528a494, 0), (0x4528a514, 0), (0x4128a514, 0), (0x4224a514, 0), (0x4424a494, 0)
]
private def orbits5Lo : List (Nat × Nat) := orbits5Lo_0

private def orbits5Hi_0 : List (Nat × Nat) := [
  (0x524a494, 0)
]
private def orbits5Hi : List (Nat × Nat) := orbits5Hi_0

private def tree5Lit : SigTree := (.node 0x108528a514 (.node 0x104424a494 (.node 0x145249492 (.node 0x4424a494 (.node 0x4128a514 (.node 0x524a494 .leaf .leaf) (.node 0x4224a514 .leaf .leaf)) (.node 0x4528a494 (.node 0x4524a494 .leaf .leaf) (.node 0x4528a514 .leaf .leaf))) (.node 0x104220a514 (.node 0x14524a494 (.node 0x14524a492 .leaf .leaf) (.node 0x104128a514 .leaf .leaf)) (.node 0x104228a514 (.node 0x104224a514 .leaf .leaf) (.node 0x104420a494 .leaf .leaf)))) (.node 0x1084209494 (.node 0x104528a494 (.node 0x104428a514 (.node 0x104428a494 .leaf .leaf) (.node 0x104524a494 .leaf .leaf)) (.node 0x104a28a514 (.node 0x104528a514 .leaf .leaf) (.node 0x104a292514 .leaf .leaf))) (.node 0x108520a514 (.node 0x108424a494 (.node 0x1084249494 .leaf .leaf) (.node 0x1085209494 .leaf .leaf)) (.node 0x108524a494 (.node 0x1085249494 .leaf .leaf) (.node 0x108524a514 .leaf .leaf))))) (.node 0x114528a514 (.node 0x110924a494 (.node 0x1105249492 (.node 0x108924a514 (.node 0x108824a514 .leaf .leaf) (.node 0x1089294514 .leaf .leaf)) (.node 0x110524a494 (.node 0x110524a492 .leaf .leaf) (.node 0x110528a492 .leaf .leaf))) (.node 0x114524a492 (.node 0x110928a494 (.node 0x1109252494 .leaf .leaf) (.node 0x1145249492 .leaf .leaf)) (.node 0x114528a492 (.node 0x114524a494 .leaf .leaf) (.node 0x114528a494 .leaf .leaf)))) (.node 0x114a294514 (.node 0x114a28a494 (.node 0x114928a514 (.node 0x114928a494 .leaf .leaf) (.node 0x1149292494 .leaf .leaf)) (.node 0x114a292494 (.node 0x114a28a514 .leaf .leaf) (.node 0x114a292514 .leaf .leaf))) (.node 0x514528a492 (.node 0x514524a492 (.node 0x5145249492 .leaf .leaf) (.node 0x514524a494 .leaf .leaf)) (.node 0x514924a494 (.node 0x514924a492 .leaf .leaf) (.node 0x514928a494 .leaf .leaf))))))
private def tree6Lit : SigTree := (.node 0x1154528aaa (.node 0x1094555a2a (.node 0x1044555aaa (.node 0x145555aaa (.node 0x4a49592a (.node 0x45455aaa (.node 0x41555aaa (.node 0x5555aaa (.node 0x5455aaa (.node 0x1555aaa .leaf .leaf) (.node 0x5495aaa .leaf .leaf)) (.node 0x15555aaa (.node 0x9555aaa .leaf .leaf) (.node 0x41515aaa .leaf .leaf))) (.node 0x44495aaa (.node 0x42555aaa (.node 0x42515aaa .leaf .leaf) (.node 0x44455aaa .leaf .leaf)) (.node 0x45454aaa (.node 0x44555aaa .leaf .leaf) .leaf))) (.node 0x48555aaa (.node 0x45514aaa (.node 0x45495a2a (.node 0x45494aaa .leaf .leaf) (.node 0x45495aaa .leaf .leaf)) (.node 0x45555aaa (.node 0x45515aaa .leaf .leaf) (.node 0x48515aaa .leaf .leaf))) (.node 0x49515aaa (.node 0x49514aaa (.node 0x4949592a .leaf .leaf) (.node 0x495158aa .leaf .leaf)) (.node 0x49555aaa (.node 0x495558aa .leaf .leaf) .leaf)))) (.node 0x54562aaa (.node 0x4a555a2a (.node 0x4a515aaa (.node 0x4a51592a (.node 0x4a5158aa .leaf .leaf) (.node 0x4a515a2a .leaf .leaf)) (.node 0x4a5558aa (.node 0x4a5558a8 .leaf .leaf) (.node 0x4a55592a .leaf .leaf))) (.node 0x52564aaa (.node 0x52515aaa (.node 0x4a555aaa .leaf .leaf) (.node 0x52555aaa .leaf .leaf)) (.node 0x54555aaa (.node 0x54515aaa .leaf .leaf) .leaf))) (.node 0x145452aaa (.node 0x5556aaaa (.node 0x55555aaa (.node 0x5456aaaa .leaf .leaf) (.node 0x55562aaa .leaf .leaf)) (.node 0x145452a2a (.node 0x145451aaa .leaf .leaf) .leaf)) (.node 0x145492aaa (.node 0x145455aaa (.node 0x145454aaa .leaf .leaf) (.node 0x145492a2a .leaf .leaf)) (.node 0x145495aaa (.node 0x145495a2a .leaf .leaf) .leaf))))) (.node 0x152555a2a (.node 0x1495558aa (.node 0x149494aaa (.node 0x1494558aa (.node 0x1494548aa (.node 0x14945292a .leaf .leaf) (.node 0x149454aaa .leaf .leaf)) (.node 0x14949292a (.node 0x149455aaa .leaf .leaf) (.node 0x1494948aa .leaf .leaf))) (.node 0x149495aaa (.node 0x14949592a (.node 0x1494958aa .leaf .leaf) (.node 0x149495a2a .leaf .leaf)) (.node 0x149515aaa (.node 0x1495158aa .leaf .leaf) .leaf))) (.node 0x14a555aaa (.node 0x14a4558aa (.node 0x14a4548aa (.node 0x149555aaa .leaf .leaf) (.node 0x14a454aaa .leaf .leaf)) (.node 0x14a455aaa (.node 0x14a455a2a .leaf .leaf) (.node 0x14a515aaa .leaf .leaf))) (.node 0x15156aaaa (.node 0x15152aaaa (.node 0x151515aaa .leaf .leaf) (.node 0x151555aaa .leaf .leaf)) (.node 0x152495aaa (.node 0x152495a2a .leaf .leaf) .leaf)))) (.node 0x1041555aaa (.node 0x25255592a (.node 0x155568aaa (.node 0x15256aaaa (.node 0x152555aaa .leaf .leaf) (.node 0x155555aaa .leaf .leaf)) (.node 0x24949592a (.node 0x15556aaaa .leaf .leaf) (.node 0x249555aaa .leaf .leaf))) (.node 0x55556aaaa (.node 0x255555aaa (.node 0x252555aaa .leaf .leaf) (.node 0x555555aaa .leaf .leaf)) (.node 0x1041515aaa (.node 0x1041514aaa .leaf .leaf) .leaf))) (.node 0x1044454aaa (.node 0x1042555a2a (.node 0x1042515a2a (.node 0x1042514aaa .leaf .leaf) (.node 0x1042515aaa .leaf .leaf)) (.node 0x1044415aaa (.node 0x1042555aaa .leaf .leaf) .leaf)) (.node 0x1044495aaa (.node 0x1044494aaa (.node 0x1044455aaa .leaf .leaf) (.node 0x1044495a2a .leaf .leaf)) (.node 0x1044515aaa (.node 0x1044514aaa .leaf .leaf) .leaf)))))) (.node 0x1084455aaa (.node 0x104a514aaa (.node 0x1048555aaa (.node 0x1045515aaa (.node 0x1045494aaa (.node 0x1045455aaa (.node 0x1045454aaa .leaf .leaf) (.node 0x1045494a2a .leaf .leaf)) (.node 0x1045495aaa (.node 0x1045495a2a .leaf .leaf) (.node 0x1045514aaa .leaf .leaf))) (.node 0x10485158aa (.node 0x104849592a (.node 0x1045555aaa .leaf .leaf) (.node 0x1048514aaa .leaf .leaf)) (.node 0x10485558aa (.node 0x1048515aaa .leaf .leaf) .leaf))) (.node 0x1049555aaa (.node 0x1049514aaa (.node 0x104949592a (.node 0x104949492a .leaf .leaf) (.node 0x10495148aa .leaf .leaf)) (.node 0x1049515aaa (.node 0x10495158aa .leaf .leaf) (.node 0x10495558aa .leaf .leaf))) (.node 0x104a5148aa (.node 0x104a495928 (.node 0x104a49492a .leaf .leaf) (.node 0x104a49592a .leaf .leaf)) (.node 0x104a514a2a (.node 0x104a51492a .leaf .leaf) .leaf)))) (.node 0x1052564aaa (.node 0x104a55592a (.node 0x104a515a2a (.node 0x104a5158aa (.node 0x104a5158a8 .leaf .leaf) (.node 0x104a51592a .leaf .leaf)) (.node 0x104a5558a8 (.node 0x104a515aaa .leaf .leaf) (.node 0x104a5558aa .leaf .leaf))) (.node 0x1052515aaa (.node 0x104a555aaa (.node 0x104a555a2a .leaf .leaf) (.node 0x1052514aaa .leaf .leaf)) (.node 0x1052555aaa (.node 0x1052524aaa .leaf .leaf) .leaf))) (.node 0x105456aaaa (.node 0x105452aaaa (.node 0x1054515aaa (.node 0x1054514aaa .leaf .leaf) (.node 0x1054522aaa .leaf .leaf)) (.node 0x1054562aaa (.node 0x1054555aaa .leaf .leaf) .leaf)) (.node 0x1084415aaa (.node 0x1055562aaa (.node 0x1055555aaa .leaf .leaf) (.node 0x105556aaaa .leaf .leaf)) (.node 0x1084455a2a (.node 0x1084454aaa .leaf .leaf) .leaf))))) (.node 0x1088555a2a (.node 0x1085495a2a (.node 0x1085454a2a (.node 0x1084555aaa (.node 0x1084495aaa (.node 0x1084495a2a .leaf .leaf) (.node 0x1084555a2a .leaf .leaf)) (.node 0x1085415a2a (.node 0x1085414aaa .leaf .leaf) (.node 0x1085415aaa .leaf .leaf))) (.node 0x1085494a2a (.node 0x1085455a2a (.node 0x1085454aaa .leaf .leaf) (.node 0x1085455aaa .leaf .leaf)) (.node 0x1085495a28 (.node 0x1085494aaa .leaf .leaf) .leaf))) (.node 0x1085555aaa (.node 0x1085515a2a (.node 0x1085514a2a (.node 0x1085495aaa .leaf .leaf) (.node 0x1085514aaa .leaf .leaf)) (.node 0x1085555a2a (.node 0x1085515aaa .leaf .leaf) .leaf)) (.node 0x1088515a2a (.node 0x108849592a (.node 0x108845592a .leaf .leaf) (.node 0x108851592a .leaf .leaf)) (.node 0x108855592a (.node 0x1088515aaa .leaf .leaf) .leaf)))) (.node 0x108a45492a (.node 0x1089514aaa (.node 0x108949492a (.node 0x108945492a (.node 0x1088555aaa .leaf .leaf) (.node 0x108945592a .leaf .leaf)) (.node 0x108951492a (.node 0x108949592a .leaf .leaf) (.node 0x1089514a2a .leaf .leaf))) (.node 0x108955592a (.node 0x1089515a2a (.node 0x108951592a .leaf .leaf) (.node 0x1089515aaa .leaf .leaf)) (.node 0x1089555aaa (.node 0x1089555a2a .leaf .leaf) .leaf))) (.node 0x108a555928 (.node 0x108a515a28 (.node 0x108a515928 (.node 0x108a45592a .leaf .leaf) (.node 0x108a51592a .leaf .leaf)) (.node 0x108a515aaa (.node 0x108a515a2a .leaf .leaf) .leaf)) (.node 0x108a555aaa (.node 0x108a555a28 (.node 0x108a55592a .leaf .leaf) (.node 0x108a555a2a .leaf .leaf)) (.node 0x1094515aaa (.node 0x1094515a2a .leaf .leaf) .leaf))))))) (.node 0x1148514aaa (.node 0x110a5558aa (.node 0x1109494aaa (.node 0x1105492a2a (.node 0x1105412aaa (.node 0x109456aaaa (.node 0x1094564a2a (.node 0x1094555aaa .leaf .leaf) (.node 0x1094564aaa .leaf .leaf)) (.node 0x1095564aaa (.node 0x1095555aaa .leaf .leaf) (.node 0x1105411aaa .leaf .leaf))) (.node 0x1105452aaa (.node 0x1105451aaa (.node 0x1105415aaa .leaf .leaf) (.node 0x1105452a2a .leaf .leaf)) (.node 0x1105455aaa (.node 0x1105454aaa .leaf .leaf) .leaf))) (.node 0x11094548aa (.node 0x1105555aaa (.node 0x1105495a2a (.node 0x1105492aaa .leaf .leaf) (.node 0x1105495aaa .leaf .leaf)) (.node 0x1109415aaa (.node 0x11094158aa .leaf .leaf) (.node 0x110945292a .leaf .leaf))) (.node 0x110949292a (.node 0x11094558aa (.node 0x1109454aaa .leaf .leaf) (.node 0x1109455aaa .leaf .leaf)) (.node 0x1109494a2a (.node 0x11094948aa .leaf .leaf) .leaf)))) (.node 0x110a454a2a (.node 0x11095158aa (.node 0x1109495a2a (.node 0x11094958aa (.node 0x11094958a8 .leaf .leaf) (.node 0x110949592a .leaf .leaf)) (.node 0x11095148aa (.node 0x1109495aaa .leaf .leaf) (.node 0x1109514aaa .leaf .leaf))) (.node 0x110a4158aa (.node 0x11095558aa (.node 0x1109515aaa .leaf .leaf) (.node 0x1109555aaa .leaf .leaf)) (.node 0x110a4548aa (.node 0x110a415aaa .leaf .leaf) .leaf))) (.node 0x110a4958aa (.node 0x110a455a2a (.node 0x110a4558a8 (.node 0x110a454aaa .leaf .leaf) (.node 0x110a4558aa .leaf .leaf)) (.node 0x110a4958a8 (.node 0x110a455aaa .leaf .leaf) .leaf)) (.node 0x110a515a2a (.node 0x110a495a2a (.node 0x110a495a28 .leaf .leaf) (.node 0x110a495aaa .leaf .leaf)) (.node 0x110a5558a8 (.node 0x110a515aaa .leaf .leaf) .leaf))))) (.node 0x1145452a2a (.node 0x1111568aaa (.node 0x1111494aaa (.node 0x111056aaaa (.node 0x110a555aaa (.node 0x110a555a2a .leaf .leaf) (.node 0x1110555aaa .leaf .leaf)) (.node 0x1111455aaa (.node 0x1111454aaa .leaf .leaf) (.node 0x1111494a2a .leaf .leaf))) (.node 0x1111528aaa (.node 0x1111495aaa (.node 0x1111495a2a .leaf .leaf) (.node 0x1111515aaa .leaf .leaf)) (.node 0x1111555aaa (.node 0x111152aaaa .leaf .leaf) .leaf))) (.node 0x1112568a2a (.node 0x1112495aaa (.node 0x1112495a28 (.node 0x111156aaaa .leaf .leaf) (.node 0x1112495a2a .leaf .leaf)) (.node 0x1112555aaa (.node 0x1112555a2a .leaf .leaf) .leaf)) (.node 0x1115568aaa (.node 0x111256aaaa (.node 0x1112568aaa .leaf .leaf) (.node 0x1115555aaa .leaf .leaf)) (.node 0x1145451aaa (.node 0x111556aaaa .leaf .leaf) .leaf)))) (.node 0x11484548aa (.node 0x1145494aaa (.node 0x1145492a28 (.node 0x1145454aaa (.node 0x1145452aaa .leaf .leaf) (.node 0x1145455aaa .leaf .leaf)) (.node 0x1145492aaa (.node 0x1145492a2a .leaf .leaf) (.node 0x1145494a2a .leaf .leaf))) (.node 0x1145515aaa (.node 0x1145495aaa (.node 0x1145495a2a .leaf .leaf) (.node 0x1145514aaa .leaf .leaf)) (.node 0x114845292a (.node 0x1145555aaa .leaf .leaf) .leaf))) (.node 0x1148494a2a (.node 0x114849292a (.node 0x11484558aa (.node 0x1148454aaa .leaf .leaf) (.node 0x1148455aaa .leaf .leaf)) (.node 0x114849492a (.node 0x11484948aa .leaf .leaf) .leaf)) (.node 0x1148495a2a (.node 0x11484958aa (.node 0x1148494aaa .leaf .leaf) (.node 0x114849592a .leaf .leaf)) (.node 0x11485148aa (.node 0x1148495aaa .leaf .leaf) .leaf)))))) (.node 0x114a514a2a (.node 0x114a4548a8 (.node 0x1149494a2a (.node 0x11494558aa (.node 0x1148555aaa (.node 0x1148515aaa (.node 0x11485158aa .leaf .leaf) (.node 0x11485558aa .leaf .leaf)) (.node 0x11494548aa (.node 0x114945292a .leaf .leaf) (.node 0x1149454aaa .leaf .leaf))) (.node 0x11494948a8 (.node 0x1149492928 (.node 0x1149455aaa .leaf .leaf) (.node 0x114949292a .leaf .leaf)) (.node 0x114949492a (.node 0x11494948aa .leaf .leaf) .leaf))) (.node 0x1149514aaa (.node 0x114949592a (.node 0x11494958a8 (.node 0x1149494aaa .leaf .leaf) (.node 0x11494958aa .leaf .leaf)) (.node 0x1149495aaa (.node 0x1149495a2a .leaf .leaf) (.node 0x11495148aa .leaf .leaf))) (.node 0x1149555aaa (.node 0x1149515aaa (.node 0x11495158aa .leaf .leaf) (.node 0x11495558aa .leaf .leaf)) (.node 0x114a45292a (.node 0x114a452928 .leaf .leaf) .leaf)))) (.node 0x114a49492a (.node 0x114a455a2a (.node 0x114a454aaa (.node 0x114a45492a (.node 0x114a4548aa .leaf .leaf) (.node 0x114a454a2a .leaf .leaf)) (.node 0x114a4558aa (.node 0x114a4558a8 .leaf .leaf) (.node 0x114a45592a .leaf .leaf))) (.node 0x114a4948a8 (.node 0x114a492928 (.node 0x114a455aaa .leaf .leaf) (.node 0x114a49292a .leaf .leaf)) (.node 0x114a494928 (.node 0x114a4948aa .leaf .leaf) .leaf))) (.node 0x114a49592a (.node 0x114a4958a8 (.node 0x114a494a2a (.node 0x114a494a28 .leaf .leaf) (.node 0x114a494aaa .leaf .leaf)) (.node 0x114a495928 (.node 0x114a4958aa .leaf .leaf) .leaf)) (.node 0x114a5148a8 (.node 0x114a495a2a (.node 0x114a495a28 .leaf .leaf) (.node 0x114a495aaa .leaf .leaf)) (.node 0x114a51492a (.node 0x114a5148aa .leaf .leaf) .leaf))))) (.node 0x11524a4a2a (.node 0x1151514aaa (.node 0x114a5558aa (.node 0x114a51592a (.node 0x114a5158a8 (.node 0x114a514aaa .leaf .leaf) (.node 0x114a5158aa .leaf .leaf)) (.node 0x114a515aaa (.node 0x114a515a2a .leaf .leaf) (.node 0x114a5558a8 .leaf .leaf))) (.node 0x1151494aaa (.node 0x114a555a2a (.node 0x114a55592a .leaf .leaf) (.node 0x114a555aaa .leaf .leaf)) (.node 0x11514a4aaa (.node 0x1151495aaa .leaf .leaf) .leaf))) (.node 0x1152494a28 (.node 0x1151555aaa (.node 0x1151522aaa (.node 0x1151515aaa .leaf .leaf) (.node 0x115152aaaa .leaf .leaf)) (.node 0x115156aaaa (.node 0x1151562aaa .leaf .leaf) .leaf)) (.node 0x1152495a2a (.node 0x1152494aaa (.node 0x1152494a2a .leaf .leaf) (.node 0x1152495a28 .leaf .leaf)) (.node 0x11524a4a28 (.node 0x1152495aaa .leaf .leaf) .leaf)))) (.node 0x1152555aaa (.node 0x1152522aaa (.node 0x1152515a2a (.node 0x1152514a2a (.node 0x11524a4aaa .leaf .leaf) (.node 0x1152514aaa .leaf .leaf)) (.node 0x1152522a28 (.node 0x1152515aaa .leaf .leaf) (.node 0x1152522a2a .leaf .leaf))) (.node 0x1152528aaa (.node 0x1152524aaa (.node 0x1152524a2a .leaf .leaf) (.node 0x1152528a2a .leaf .leaf)) (.node 0x1152555a2a (.node 0x115252aaaa .leaf .leaf) .leaf))) (.node 0x1152568aaa (.node 0x1152564a2a (.node 0x1152562a2a (.node 0x1152562a28 .leaf .leaf) (.node 0x1152562aaa .leaf .leaf)) (.node 0x1152568a2a (.node 0x1152564aaa .leaf .leaf) .leaf)) (.node 0x1154522a2a (.node 0x1154514aaa (.node 0x115256aaaa .leaf .leaf) (.node 0x1154515aaa .leaf .leaf)) (.node 0x1154524aaa (.node 0x1154522aaa .leaf .leaf) .leaf)))))))) (.node 0x51494548aa (.node 0x128a5158aa (.node 0x124a5148aa (.node 0x1214555aaa (.node 0x120949592a (.node 0x1155555aaa (.node 0x1154562aaa (.node 0x1154555aaa (.node 0x115452aaaa .leaf .leaf) (.node 0x1154562a2a .leaf .leaf)) (.node 0x1154568aaa (.node 0x1154564aaa .leaf .leaf) (.node 0x115456aaaa .leaf .leaf))) (.node 0x1155568aaa (.node 0x1155562aaa (.node 0x1155562a2a .leaf .leaf) (.node 0x1155564aaa .leaf .leaf)) (.node 0x120949492a (.node 0x115556aaaa .leaf .leaf) .leaf))) (.node 0x121251592a (.node 0x1209515aaa (.node 0x1209514aaa (.node 0x12095148aa .leaf .leaf) (.node 0x12095158aa .leaf .leaf)) (.node 0x121249592a (.node 0x1209555aaa .leaf .leaf) (.node 0x12125158aa .leaf .leaf))) (.node 0x12145158aa (.node 0x121255592a (.node 0x1212515aaa .leaf .leaf) (.node 0x1212555aaa .leaf .leaf)) (.node 0x12145558aa (.node 0x1214515aaa .leaf .leaf) .leaf)))) (.node 0x12495558aa (.node 0x12495148a2 (.node 0x12494948a4 (.node 0x1215555aaa (.node 0x121456aaaa .leaf .leaf) (.node 0x1249492924 .leaf .leaf)) (.node 0x12494958a4 (.node 0x124949492a .leaf .leaf) (.node 0x124949592a .leaf .leaf))) (.node 0x12495158aa (.node 0x1249514aaa (.node 0x12495148aa .leaf .leaf) (.node 0x12495158a2 .leaf .leaf)) (.node 0x12495558a2 (.node 0x1249515aaa .leaf .leaf) .leaf))) (.node 0x124a4958a4 (.node 0x124a494924 (.node 0x124a492924 (.node 0x1249555aaa .leaf .leaf) (.node 0x124a4948a4 .leaf .leaf)) (.node 0x124a49492a (.node 0x124a494928 .leaf .leaf) .leaf)) (.node 0x124a5148a2 (.node 0x124a495928 (.node 0x124a495924 .leaf .leaf) (.node 0x124a49592a .leaf .leaf)) (.node 0x124a5148a8 (.node 0x124a5148a4 .leaf .leaf) .leaf))))) (.node 0x12525558aa (.node 0x124a55592a (.node 0x124a51592a (.node 0x124a5158a2 (.node 0x124a514a2a (.node 0x124a51492a .leaf .leaf) (.node 0x124a514aaa .leaf .leaf)) (.node 0x124a5158a8 (.node 0x124a5158a4 .leaf .leaf) (.node 0x124a5158aa .leaf .leaf))) (.node 0x124a5558a4 (.node 0x124a515aaa (.node 0x124a515a2a .leaf .leaf) (.node 0x124a5558a2 .leaf .leaf)) (.node 0x124a5558aa (.node 0x124a5558a8 .leaf .leaf) .leaf))) (.node 0x125251492a (.node 0x125249592a (.node 0x124a555aaa (.node 0x124a555a2a .leaf .leaf) (.node 0x125249492a .leaf .leaf)) (.node 0x12525148aa (.node 0x12524a492a .leaf .leaf) .leaf)) (.node 0x1252515aaa (.node 0x12525158aa (.node 0x1252514aaa .leaf .leaf) (.node 0x125251592a .leaf .leaf)) (.node 0x1252524aaa (.node 0x125252292a .leaf .leaf) .leaf)))) (.node 0x1254562aaa (.node 0x1254515aaa (.node 0x1252564aaa (.node 0x1252555aaa (.node 0x125255592a .leaf .leaf) (.node 0x125256292a .leaf .leaf)) (.node 0x1254514aaa (.node 0x12545148aa .leaf .leaf) (.node 0x12545158aa .leaf .leaf))) (.node 0x12545558aa (.node 0x1254522aaa (.node 0x12545228aa .leaf .leaf) (.node 0x125452aaaa .leaf .leaf)) (.node 0x12545628aa (.node 0x1254555aaa .leaf .leaf) .leaf))) (.node 0x128a4958a4 (.node 0x12555628aa (.node 0x12555558aa (.node 0x125456aaaa .leaf .leaf) (.node 0x1255555aaa .leaf .leaf)) (.node 0x125556aaaa (.node 0x1255562aaa .leaf .leaf) .leaf)) (.node 0x128a5158a2 (.node 0x128a495928 (.node 0x128a495924 .leaf .leaf) (.node 0x128a49592a .leaf .leaf)) (.node 0x128a5158a8 (.node 0x128a5158a4 .leaf .leaf) .leaf)))))) (.node 0x1295555aaa (.node 0x1292555aaa (.node 0x128a555a2a (.node 0x128a5558a4 (.node 0x128a515a28 (.node 0x128a515928 (.node 0x128a515924 .leaf .leaf) (.node 0x128a51592a .leaf .leaf)) (.node 0x128a515aaa (.node 0x128a515a2a .leaf .leaf) (.node 0x128a5558a2 .leaf .leaf))) (.node 0x128a555928 (.node 0x128a5558aa (.node 0x128a5558a8 .leaf .leaf) (.node 0x128a555924 .leaf .leaf)) (.node 0x128a555a28 (.node 0x128a55592a .leaf .leaf) .leaf))) (.node 0x1292515a2a (.node 0x12925158a8 (.node 0x1292495928 (.node 0x128a555aaa .leaf .leaf) (.node 0x129249592a .leaf .leaf)) (.node 0x1292515928 (.node 0x12925158aa .leaf .leaf) (.node 0x129251592a .leaf .leaf))) (.node 0x1292555928 (.node 0x12925558a8 (.node 0x1292515aaa .leaf .leaf) (.node 0x12925558aa .leaf .leaf)) (.node 0x1292555a2a (.node 0x129255592a .leaf .leaf) .leaf)))) (.node 0x1294555aaa (.node 0x129451592a (.node 0x1292564a2a (.node 0x129256292a (.node 0x1292562928 .leaf .leaf) (.node 0x129256492a .leaf .leaf)) (.node 0x12945158a8 (.node 0x1292564aaa .leaf .leaf) (.node 0x12945158aa .leaf .leaf))) (.node 0x12945558aa (.node 0x1294515aaa (.node 0x1294515a2a .leaf .leaf) (.node 0x12945558a8 .leaf .leaf)) (.node 0x1294555a2a (.node 0x129455592a .leaf .leaf) .leaf))) (.node 0x1294564aaa (.node 0x1294562a2a (.node 0x12945628aa (.node 0x12945628a8 .leaf .leaf) (.node 0x129456292a .leaf .leaf)) (.node 0x129456492a (.node 0x1294562aaa .leaf .leaf) .leaf)) (.node 0x12955558aa (.node 0x129456aaaa (.node 0x1294568aaa .leaf .leaf) (.node 0x12955558a8 .leaf .leaf)) (.node 0x1295555a2a (.node 0x129555592a .leaf .leaf) .leaf))))) (.node 0x1515562aaa (.node 0x1494562aaa (.node 0x1295568aaa (.node 0x1295562a2a (.node 0x12955628aa (.node 0x12955628a8 .leaf .leaf) (.node 0x129556292a .leaf .leaf)) (.node 0x129556492a (.node 0x1295562aaa .leaf .leaf) (.node 0x1295564aaa .leaf .leaf))) (.node 0x1492564aaa (.node 0x1492515aaa (.node 0x129556aaaa .leaf .leaf) (.node 0x1492555aaa .leaf .leaf)) (.node 0x1494555aaa (.node 0x1494515aaa .leaf .leaf) .leaf))) (.node 0x14958a4aaa (.node 0x1495562aaa (.node 0x149456aaaa (.node 0x1494564aaa .leaf .leaf) (.node 0x1495555aaa .leaf .leaf)) (.node 0x149556aaaa (.node 0x1495564aaa .leaf .leaf) .leaf)) (.node 0x1514562aaa (.node 0x1514515aaa (.node 0x149592aaaa .leaf .leaf) (.node 0x1514555aaa .leaf .leaf)) (.node 0x1515555aaa (.node 0x151456aaaa .leaf .leaf) .leaf)))) (.node 0x5145455aaa (.node 0x15558a2aaa (.node 0x1515aaaaaa (.node 0x15158a2aaa (.node 0x151556aaaa .leaf .leaf) (.node 0x15158aaaaa .leaf .leaf)) (.node 0x1555562aaa (.node 0x1555555aaa .leaf .leaf) (.node 0x155556aaaa .leaf .leaf))) (.node 0x5145452a2a (.node 0x1555aaaaaa (.node 0x15558aaaaa .leaf .leaf) (.node 0x5145451aaa .leaf .leaf)) (.node 0x5145454aaa (.node 0x5145452aaa .leaf .leaf) .leaf))) (.node 0x51494518aa (.node 0x5145495a2a (.node 0x5145492a2a (.node 0x5145492a28 .leaf .leaf) (.node 0x5145492aaa .leaf .leaf)) (.node 0x5145555aaa (.node 0x5145495aaa .leaf .leaf) .leaf)) (.node 0x514945292a (.node 0x51494528a8 (.node 0x5149451aaa .leaf .leaf) (.node 0x51494528aa .leaf .leaf)) (.node 0x5149452aaa (.node 0x5149452a2a .leaf .leaf) .leaf))))))) (.node 0x52495158aa (.node 0x514a5558a8 (.node 0x514a4528a8 (.node 0x51494958a8 (.node 0x5149492a28 (.node 0x51494928a8 (.node 0x51494558aa (.node 0x5149454aaa .leaf .leaf) (.node 0x5149455aaa .leaf .leaf)) (.node 0x5149492928 (.node 0x51494928aa .leaf .leaf) (.node 0x514949292a .leaf .leaf))) (.node 0x51494948aa (.node 0x5149492aaa (.node 0x5149492a2a .leaf .leaf) (.node 0x51494948a8 .leaf .leaf)) (.node 0x5149494aaa (.node 0x5149494a2a .leaf .leaf) .leaf))) (.node 0x5149515aaa (.node 0x5149495aaa (.node 0x514949592a (.node 0x51494958aa .leaf .leaf) (.node 0x5149495a2a .leaf .leaf)) (.node 0x5149514aaa (.node 0x51495148aa .leaf .leaf) (.node 0x51495158aa .leaf .leaf))) (.node 0x514a4518aa (.node 0x5149555aaa (.node 0x51495558aa .leaf .leaf) (.node 0x514a4518a8 .leaf .leaf)) (.node 0x514a451aaa (.node 0x514a451a2a .leaf .leaf) .leaf)))) (.node 0x514a492a28 (.node 0x514a454aaa (.node 0x514a452aaa (.node 0x514a452a28 (.node 0x514a4528aa .leaf .leaf) (.node 0x514a452a2a .leaf .leaf)) (.node 0x514a4548aa (.node 0x514a4548a8 .leaf .leaf) (.node 0x514a454a2a .leaf .leaf))) (.node 0x514a455aaa (.node 0x514a4558aa (.node 0x514a4558a8 .leaf .leaf) (.node 0x514a455a2a .leaf .leaf)) (.node 0x514a4928aa (.node 0x514a4928a8 .leaf .leaf) .leaf))) (.node 0x514a4958aa (.node 0x514a494a2a (.node 0x514a492aaa (.node 0x514a492a2a .leaf .leaf) (.node 0x514a494a28 .leaf .leaf)) (.node 0x514a4958a8 (.node 0x514a494aaa .leaf .leaf) .leaf)) (.node 0x514a514aaa (.node 0x514a495a2a (.node 0x514a495a28 .leaf .leaf) (.node 0x514a495aaa .leaf .leaf)) (.node 0x514a515aaa (.node 0x514a515a2a .leaf .leaf) .leaf))))) (.node 0x5152555a2a (.node 0x5151515aaa (.node 0x5151492aaa (.node 0x5151454aaa (.node 0x514a555a2a (.node 0x514a5558aa .leaf .leaf) (.node 0x514a555aaa .leaf .leaf)) (.node 0x515146aaaa (.node 0x5151455aaa .leaf .leaf) (.node 0x5151492a2a .leaf .leaf))) (.node 0x5151495aaa (.node 0x5151494aaa (.node 0x5151494a2a .leaf .leaf) (.node 0x5151495a2a .leaf .leaf)) (.node 0x51514aaaaa (.node 0x51514a8aaa .leaf .leaf) .leaf))) (.node 0x5152492a2a (.node 0x5151568aaa (.node 0x515152aaaa (.node 0x5151528aaa .leaf .leaf) (.node 0x5151555aaa .leaf .leaf)) (.node 0x5152492a28 (.node 0x515156aaaa .leaf .leaf) .leaf)) (.node 0x5152495aaa (.node 0x5152495a28 (.node 0x5152492aaa .leaf .leaf) (.node 0x5152495a2a .leaf .leaf)) (.node 0x51524aaaaa (.node 0x51524a8aaa .leaf .leaf) .leaf)))) (.node 0x5249492924 (.node 0x52494528a4 (.node 0x515256aaaa (.node 0x5152568a2a (.node 0x5152555aaa .leaf .leaf) (.node 0x5152568aaa .leaf .leaf)) (.node 0x5155568aaa (.node 0x5155555aaa .leaf .leaf) (.node 0x515556aaaa .leaf .leaf))) (.node 0x52494558aa (.node 0x52494548aa (.node 0x524945292a .leaf .leaf) (.node 0x5249454aaa .leaf .leaf)) (.node 0x52494928a4 (.node 0x5249455aaa .leaf .leaf) .leaf))) (.node 0x5249494a2a (.node 0x52494948a8 (.node 0x524949292a (.node 0x5249492928 .leaf .leaf) (.node 0x52494948a4 .leaf .leaf)) (.node 0x524949492a (.node 0x52494948aa .leaf .leaf) .leaf)) (.node 0x524949592a (.node 0x52494958a4 (.node 0x5249494aaa .leaf .leaf) (.node 0x52494958aa .leaf .leaf)) (.node 0x5249495aaa (.node 0x5249495a2a .leaf .leaf) .leaf)))))) (.node 0x5254555aaa (.node 0x52514a4aaa (.node 0x524a45592a (.node 0x524a4548a8 (.node 0x524a4528a4 (.node 0x52495558aa (.node 0x5249515aaa .leaf .leaf) (.node 0x5249555aaa .leaf .leaf)) (.node 0x524a45292a (.node 0x524a452928 .leaf .leaf) (.node 0x524a4548a4 .leaf .leaf))) (.node 0x524a454aaa (.node 0x524a45492a (.node 0x524a4548aa .leaf .leaf) (.node 0x524a454a2a .leaf .leaf)) (.node 0x524a4558aa (.node 0x524a4558a4 .leaf .leaf) .leaf))) (.node 0x524a5158aa (.node 0x524a494aaa (.node 0x524a455aaa (.node 0x524a455a2a .leaf .leaf) (.node 0x524a49492a .leaf .leaf)) (.node 0x524a49592a (.node 0x524a4958aa .leaf .leaf) (.node 0x524a495aaa .leaf .leaf))) (.node 0x5251494aaa (.node 0x524a555aaa (.node 0x524a515aaa .leaf .leaf) (.node 0x525149492a .leaf .leaf)) (.node 0x5251495aaa (.node 0x525149592a .leaf .leaf) .leaf)))) (.node 0x52524a4aaa (.node 0x525156aaaa (.node 0x525152aaaa (.node 0x5251515aaa (.node 0x52515158aa .leaf .leaf) (.node 0x5251522aaa .leaf .leaf)) (.node 0x5251555aaa (.node 0x52515558aa .leaf .leaf) (.node 0x5251562aaa .leaf .leaf))) (.node 0x525249592a (.node 0x525249292a (.node 0x5252492928 .leaf .leaf) (.node 0x5252495928 .leaf .leaf)) (.node 0x5252495aaa (.node 0x5252495a2a .leaf .leaf) .leaf))) (.node 0x525255592a (.node 0x5252522aaa (.node 0x52525158aa (.node 0x52525158a8 .leaf .leaf) (.node 0x5252515aaa .leaf .leaf)) (.node 0x52525558aa (.node 0x525252aaaa .leaf .leaf) .leaf)) (.node 0x5252564aaa (.node 0x5252555aaa (.node 0x5252555a2a .leaf .leaf) (.node 0x5252564a2a .leaf .leaf)) (.node 0x52545558aa (.node 0x525256aaaa .leaf .leaf) .leaf))))) (.node 0x5492495a2a (.node 0x529152aaaa (.node 0x5255564aaa (.node 0x525456aaaa (.node 0x5254562aaa (.node 0x5254562a2a .leaf .leaf) (.node 0x5254568aaa .leaf .leaf)) (.node 0x5255555aaa (.node 0x52555558aa .leaf .leaf) (.node 0x5255562aaa .leaf .leaf))) (.node 0x52915158aa (.node 0x525556aaaa (.node 0x5255568aaa .leaf .leaf) (.node 0x52915158a8 .leaf .leaf)) (.node 0x5291522aaa (.node 0x5291515aaa .leaf .leaf) .leaf))) (.node 0x5295555aaa (.node 0x529156aaaa (.node 0x5291555a2a (.node 0x52915558aa .leaf .leaf) (.node 0x5291555aaa .leaf .leaf)) (.node 0x529456aaaa (.node 0x5294555aaa .leaf .leaf) .leaf)) (.node 0x5455555aaa (.node 0x545456aaaa (.node 0x5454555aaa .leaf .leaf) (.node 0x5454aaaaaa .leaf .leaf)) (.node 0x5455aaaaaa (.node 0x545556aaaa .leaf .leaf) .leaf)))) (.node 0x924949592a (.node 0x549556aaaa (.node 0x549256aaaa (.node 0x5492555a2a (.node 0x5492495aaa .leaf .leaf) (.node 0x5492555aaa .leaf .leaf)) (.node 0x5495555aaa (.node 0x5495555a2a .leaf .leaf) (.node 0x5495568aaa .leaf .leaf))) (.node 0x555556aaaa (.node 0x5555555aaa (.node 0x5495aaaaaa .leaf .leaf) (.node 0x5555568aaa .leaf .leaf)) (.node 0x9249492924 (.node 0x5555aaaaaa .leaf .leaf) .leaf))) (.node 0x949555592a (.node 0x925255592a (.node 0x9252495924 (.node 0x9249555aaa .leaf .leaf) (.node 0x925249592a .leaf .leaf)) (.node 0x9255555aaa (.node 0x9252555aaa .leaf .leaf) .leaf)) (.node 0x955556aaaa (.node 0x9495564aaa (.node 0x9495555aaa .leaf .leaf) (.node 0x9555555aaa .leaf .leaf)) (.node 0x1555556aaaa (.node 0x15555555aaa .leaf .leaf) .leaf)))))))))

end E19CycCert

namespace E19H4Cyc
open Finset E19QuadTight E19H4Absorb7Pd9 E19CycCert
open scoped Classical

lemma pd_eq_pairDegree (M : S) (v : V) : pd M v = pairDegree M v := by
  unfold pd PairDegree Pairs pairDegree
  congr 1; ext e; simp [mem_filter, and_assoc]

lemma td_le_largeDegree {L M : S} (hM : QuadCore L M) (v : V) :
    td M v ≤ largeDegree L v := by
  unfold td Triples largeDegree
  refine card_le_card fun b hb => ?_
  obtain ⟨hb1, hv⟩ := mem_filter.mp hb
  obtain ⟨hbM, hb3⟩ := mem_filter.mp hb1
  exact mem_filter.mpr ⟨QuadCore.subset hM hbM, hb3, hv⟩

lemma largeDegree_le_five {L : S} (hL : QuadFrame L) (v : V) : largeDegree L v ≤ 5 := by
  have hb := QuadFrame.vertexBudget hL v
  omega

lemma sum_largeDegree_eq {L : S} (hL : QuadFrame L) :
    ∑ v : V, largeDegree L v = 3 * (large L).card + (L.filter fun b => b.card = 4).card := by
  have h1 : ∑ v : V, largeDegree L v = ∑ b ∈ large L, b.card := by
    unfold largeDegree large
    calc ∑ v : V, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card
        = ∑ v : V, ∑ b ∈ L.filter (fun b => 3 ≤ b.card), if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, filter_filter, card_eq_sum_ones]
      _ = ∑ b ∈ L.filter (fun b => 3 ≤ b.card), ∑ v : V, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L.filter (fun b => 3 ≤ b.card), b.card := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  rw [h1]
  have hq : L.filter (fun b => b.card = 4) = (large L).filter (fun b => b.card = 4) := by
    ext b; simp only [large, mem_filter]; constructor
    · rintro ⟨hb, h4⟩; exact ⟨⟨hb, by omega⟩, h4⟩
    · rintro ⟨⟨hb, _⟩, h4⟩; exact ⟨hb, h4⟩
  rw [hq]
  calc ∑ b ∈ large L, b.card
      = ∑ b ∈ large L, (3 + if b.card = 4 then 1 else 0) := by
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨hbL, hb3⟩ := mem_filter.mp hb
        have hb4 := QuadFrame.maxSize hL b hbL
        interval_cases b.card <;> decide
    _ = 3 * (large L).card + ((large L).filter fun b => b.card = 4).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]

lemma sum_quadDegree_eq {L : S} :
    ∑ v : V, quadDegree L v = 4 * (L.filter fun b => b.card = 4).card := by
  have h1 : ∑ v : V, quadDegree L v = ∑ b ∈ L.filter (fun b => b.card = 4), b.card := by
    unfold quadDegree
    calc ∑ v : V, (L.filter fun b => b.card = 4 ∧ v ∈ b).card
        = ∑ v : V, ∑ b ∈ L.filter (fun b => b.card = 4), if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, filter_filter, card_eq_sum_ones]
      _ = ∑ b ∈ L.filter (fun b => b.card = 4), ∑ v : V, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L.filter (fun b => b.card = 4), b.card := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  rw [h1]
  calc ∑ b ∈ L.filter (fun b => b.card = 4), b.card
      = ∑ _b ∈ L.filter (fun b => b.card = 4), 4 :=
        sum_congr rfl fun b hb => (mem_filter.mp hb).2
    _ = 4 * (L.filter fun b => b.card = 4).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma sum_pd_add_6m_6q_le_132 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (∑ v : V, pd M v) + 6 * (large L).card + 6 * (L.filter fun b => b.card = 4).card ≤ 132 := by
  have hsum : ∑ v : V, (pd M v + 2 * largeDegree L v + quadDegree L v) ≤ ∑ _v : V, 11 := by
    refine sum_le_sum fun v _ => ?_
    rw [pd_eq_pairDegree]
    exact QuadCore.vertexBudget hM v
  have h132 : ∑ _v : V, (11 : ℕ) = 132 := by decide
  rw [h132, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_largeDegree_eq hL, sum_quadDegree_eq] at hsum
  omega

lemma sum_rdeg_add_used_le_132 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) :
    (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) +
      3 * (large L).card + 5 * (L.filter fun b => b.card = 4).card ≤ 132 := by
  have hpd := sum_pd_add_6m_6q_le_132 hL hM
  have hsplit : ∑ v : V, pd M v = (∑ v : V, rdeg M A v) + (∑ v : V, ac A v) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => (residual_split hA v).symm
  have hused : ∑ v : V, (used c A v).card = (∑ v : V, td M v) + (∑ v : V, ac A v) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => used_card hc hA v
  have htd : ∑ v : V, td M v ≤ ∑ v : V, largeDegree L v :=
    sum_le_sum fun v _ => td_le_largeDegree hM v
  rw [sum_largeDegree_eq hL] at htd
  omega

lemma sum_rdeg_eq_two_mul {M : S} {A : Assign} :
    ∑ v : V, rdeg M A v = 2 * (remaining M A).card := by
  calc ∑ v : V, rdeg M A v
      = ∑ v : V, ∑ e ∈ remaining M A, if v ∈ e then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        unfold rdeg PairDegree
        rw [← sum_filter, card_eq_sum_ones]
    _ = ∑ e ∈ remaining M A, ∑ v : V, if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ remaining M A, e.card := by
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
    _ = ∑ _e ∈ remaining M A, 2 :=
        sum_congr rfl fun e he => pair2 (mem_sdiff.mp he).1
    _ = 2 * (remaining M A).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma sum_ac_eq_two_mul {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) :
    ∑ v : V, ac A v = 2 * A.card := by
  calc ∑ v : V, ac A v
      = ∑ v : V, ∑ p ∈ A, if v ∈ p.1 then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        unfold ac ai
        rw [← sum_filter, card_eq_sum_ones]
    _ = ∑ p ∈ A, ∑ v : V, if v ∈ p.1 then 1 else 0 := sum_comm
    _ = ∑ p ∈ A, p.1.card := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
    _ = ∑ _p ∈ A, 2 := sum_congr rfl fun p hp => pair2 (hA.1 p hp).1
    _ = 2 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma one_le_quad_card {L : S} (hL : QuadFrame L) :
    1 ≤ (L.filter fun b => b.card = 4).card := by
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  exact card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩

lemma sum_rdeg_add_used_le_100 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) :
    (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) ≤ 100 := by
  have h1 := sum_rdeg_add_used_le_132 hL hM hc hA
  have hm := QuadFrame.enoughLarge hL
  have hq := one_le_quad_card hL
  omega

lemma card_D9_le_five {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (univ.filter fun v : V => pd M v = 9).card ≤ 5 := by
  let D9 : B := univ.filter fun v : V => pd M v = 9
  change D9.card ≤ 5
  by_contra! hgt
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  have hQ_disj : Disjoint D9 Q := by
    refine disjoint_left.mpr fun v hvD hvQ => ?_
    have hpd9 : pd M v = 9 := (mem_filter.mp hvD).2
    rw [pd_eq_pairDegree] at hpd9
    have hqd1 : 1 ≤ quadDegree L v := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4, hvQ⟩⟩
    have hld1 : 1 ≤ largeDegree L v := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, by omega, hvQ⟩⟩
    have hvb := QuadCore.vertexBudget hM v
    omega
  have hD9_sub : D9 ⊆ (univ : B) \ Q := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ v, disjoint_left.mp hQ_disj hv⟩
  have hVQ_card : ((univ : B) \ Q).card = 8 := by
    rw [card_sdiff_of_subset (subset_univ Q), hQ4]; decide
  have hD9_le8 : D9.card ≤ 8 := (card_le_card hD9_sub).trans_eq hVQ_card
  have hld_D9 : ∀ v ∈ D9, largeDegree L v ≤ 1 := by
    intro v hv
    have hpd9 : pd M v = 9 := (mem_filter.mp hv).2
    rw [pd_eq_pairDegree] at hpd9
    have hvb := QuadCore.vertexBudget hM v
    omega
  have hQ_in_large : Q ∈ large L := mem_filter.mpr ⟨hQL, by omega⟩
  let L0 := (large L).erase Q
  have hL0_card : 8 ≤ L0.card := by
    have h := card_erase_of_mem hQ_in_large
    change L0.card = (large L).card - 1 at h
    have hm := QuadFrame.enoughLarge hL
    omega
  have hbmQ : ∀ b ∈ L0, 2 ≤ (b \ Q).card := by
    intro b hb
    obtain ⟨hbne, hbL⟩ := mem_erase.mp hb
    obtain ⟨hbM, hb3⟩ := mem_filter.mp hbL
    have hinter : (b ∩ Q).card ≤ 1 := QuadFrame.linear hL b hbM Q hQL hbne
    have hsd := card_sdiff_add_card_inter b Q
    omega
  let R := ((univ : B) \ Q) \ D9
  have hR_card : R.card = 8 - D9.card := by
    rw [card_sdiff_of_subset hD9_sub, hVQ_card]
  by_cases hD6 : D9.card = 6
  · let Lhit := L0.filter fun b => (b ∩ D9).Nonempty
    let Lin := L0.filter fun b => ¬ (b ∩ D9).Nonempty
    have hL0_part : L0.card = Lhit.card + Lin.card :=
      (card_filter_add_card_filter_not (s := L0) (p := fun b => (b ∩ D9).Nonempty)).symm
    have hhit_le : Lhit.card ≤ 6 := by
      calc Lhit.card
          ≤ ∑ b ∈ Lhit, (b ∩ D9).card := by
            rw [card_eq_sum_ones]
            exact sum_le_sum fun b hb => card_pos.mpr (mem_filter.mp hb).2
        _ = ∑ v ∈ D9, (Lhit.filter fun b => v ∈ b).card := by
            calc ∑ b ∈ Lhit, (b ∩ D9).card
                = ∑ b ∈ Lhit, ∑ v ∈ D9, if v ∈ b then 1 else 0 := by
                  refine sum_congr rfl fun b _ => ?_
                  rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [and_comm]
              _ = ∑ v ∈ D9, ∑ b ∈ Lhit, if v ∈ b then 1 else 0 := sum_comm
              _ = ∑ v ∈ D9, (Lhit.filter fun b => v ∈ b).card := by
                  refine sum_congr rfl fun v _ => ?_
                  rw [← sum_filter, card_eq_sum_ones]
        _ ≤ ∑ v ∈ D9, largeDegree L v := by
            refine sum_le_sum fun v _ => card_le_card fun b hb => ?_
            obtain ⟨hb1, hvb⟩ := mem_filter.mp hb
            obtain ⟨hbL, hb3⟩ := mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb1).1)
            exact mem_filter.mpr ⟨hbL, hb3, hvb⟩
        _ ≤ ∑ _v ∈ D9, 1 := sum_le_sum hld_D9
        _ = 6 := by rw [sum_const, smul_eq_mul, mul_one, hD6]
    have hR2 : R.card = 2 := by omega
    have hin_le : Lin.card ≤ 1 := by
      by_contra! h2
      obtain ⟨b1, hb1, b2, hb2, hne⟩ := one_lt_card.mp h2
      have hsub1 : R ⊆ b1 := by
        have h1 : b1 \ Q ⊆ R := by
          intro v hv
          obtain ⟨hvb, hvQ⟩ := mem_sdiff.mp hv
          refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvQ⟩, fun hvD => ?_⟩
          exact (mem_filter.mp hb1).2 ⟨v, mem_inter.mpr ⟨hvb, hvD⟩⟩
        have heq := eq_of_subset_of_card_le h1 (by have := hbmQ b1 (mem_filter.mp hb1).1; omega)
        exact heq ▸ sdiff_subset
      have hsub2 : R ⊆ b2 := by
        have h1 : b2 \ Q ⊆ R := by
          intro v hv
          obtain ⟨hvb, hvQ⟩ := mem_sdiff.mp hv
          refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvQ⟩, fun hvD => ?_⟩
          exact (mem_filter.mp hb2).2 ⟨v, mem_inter.mpr ⟨hvb, hvD⟩⟩
        have heq := eq_of_subset_of_card_le h1 (by have := hbmQ b2 (mem_filter.mp hb2).1; omega)
        exact heq ▸ sdiff_subset
      have hRsub : R ⊆ b1 ∩ b2 := subset_inter hsub1 hsub2
      have hb1L := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb1).1)).1
      have hb2L := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb2).1)).1
      have hlin := QuadFrame.linear hL b1 hb1L b2 hb2L hne
      have hle := card_le_card hRsub
      omega
    omega
  · have hD7 : 7 ≤ D9.card := by omega
    have hlow : 2 * L0.card ≤ ∑ b ∈ L0, (b \ Q).card := by
      calc 2 * L0.card = ∑ _b ∈ L0, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ L0, (b \ Q).card := sum_le_sum hbmQ
    have hswap : ∑ b ∈ L0, (b \ Q).card ≤ ∑ v ∈ (univ : B) \ Q, largeDegree L v := by
      calc ∑ b ∈ L0, (b \ Q).card
          = ∑ b ∈ L0, ∑ v ∈ (univ : B) \ Q, if v ∈ b then 1 else 0 := by
            refine sum_congr rfl fun b _ => ?_
            rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [and_comm]
        _ = ∑ v ∈ (univ : B) \ Q, ∑ b ∈ L0, if v ∈ b then 1 else 0 := sum_comm
        _ = ∑ v ∈ (univ : B) \ Q, (L0.filter fun b => v ∈ b).card := by
            refine sum_congr rfl fun v _ => ?_
            rw [← sum_filter, card_eq_sum_ones]
        _ ≤ ∑ v ∈ (univ : B) \ Q, largeDegree L v := by
            refine sum_le_sum fun v _ => card_le_card fun b hb => ?_
            obtain ⟨hb1, hvb⟩ := mem_filter.mp hb
            obtain ⟨hbL, hb3⟩ := mem_filter.mp (mem_of_mem_erase hb1)
            exact mem_filter.mpr ⟨hbL, hb3, hvb⟩
    have hsplit : ∑ v ∈ (univ : B) \ Q, largeDegree L v =
        (∑ v ∈ D9, largeDegree L v) + (∑ v ∈ R, largeDegree L v) := by
      have hun : D9 ∪ R = (univ : B) \ Q := union_sdiff_of_subset hD9_sub
      rw [← hun, sum_union disjoint_sdiff]
    have hs1 : ∑ v ∈ D9, largeDegree L v ≤ D9.card := by
      calc _ ≤ ∑ _v ∈ D9, 1 := sum_le_sum hld_D9
        _ = D9.card := by rw [sum_const, smul_eq_mul, mul_one]
    have hs2 : ∑ v ∈ R, largeDegree L v ≤ 5 * R.card := by
      calc _ ≤ ∑ _v ∈ R, 5 := sum_le_sum fun v _ => largeDegree_le_five hL v
        _ = 5 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega


-- ============================================================
-- Section 2: no_c7 from no_c3 (pure math)
-- ============================================================

private lemma fin7_has_adj (T : Finset (Fin 7)) (h5 : 5 ≤ T.card) :
    ∃ j ∈ T, ∃ k ∈ T, (j.val + 1) % 7 = k.val := by
  by_contra! h
  let nxt : Fin 7 → Fin 7 := fun j => ⟨(j.val + 1) % 7, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective nxt := by
    intro a b hab
    have hv : (a.val + 1) % 7 = (b.val + 1) % 7 := congrArg Fin.val hab
    have ha := a.isLt; have hb := b.isLt
    exact Fin.ext (by omega)
  have hdisj : Disjoint T (T.image nxt) := by
    rw [disjoint_left]
    intro x hxT hxI
    obtain ⟨j, hjT, rfl⟩ := mem_image.mp hxI
    exact h j hjT (nxt j) hxT rfl
  have hcard : (T ∪ T.image nxt).card = 2 * T.card := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj]; omega
  have hle7 : (T ∪ T.image nxt).card ≤ 7 := (card_le_univ _).trans_eq (by decide)
  omega

lemma no_c7_of_no_c3 {M : S} {A : Assign}
    (hr5_all : ∀ v, rdeg M A v ≤ 5)
    (hno3 : ∀ g : Fin 3 → V, ¬ IsChordlessCycle M A 3 g)
    {f : Fin 7 → V} (hC : IsChordlessCycle M A 7 f) : False := by
  let C := (univ : Finset (Fin 7)).image f
  let W := (univ : B) \ C
  have hsum := cycle_out_edges_eq hC
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hcardC : C.card = 7 := by rw [card_image_of_injective _ hC.2.1, card_univ, Fintype.card_fin]
  have hcardW : W.card = 5 := by
    have h := card_sdiff_of_subset (subset_univ C)
    have h12 : (univ : B).card = 12 := by simp
    change W.card = _ at h; omega
  have hle4 : ∀ w ∈ W, (nb (remaining M A) w ∩ C).card ≤ 4 := by
    intro w hw
    by_contra! hgt
    let T := (univ : Finset (Fin 7)).filter fun k => ({w, f k} : B) ∈ remaining M A
    have hTcard : T.card = (nb (remaining M A) w ∩ C).card := by
      refine card_bij (fun k _ => f k) ?_ ?_ ?_
      · intro k hk; exact mem_inter.mpr ⟨mem_nb.mpr (mem_filter.mp hk).2, mem_image.mpr ⟨k, mem_univ _, rfl⟩⟩
      · intro j _ k _ h; exact hC.2.1 h
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        obtain ⟨k, _, rfl⟩ := mem_image.mp hx2
        exact ⟨k, mem_filter.mpr ⟨mem_univ _, mem_nb.mp hx1⟩, rfl⟩
    obtain ⟨j, hj, k, hk, hjk⟩ := fin7_has_adj T (by omega)
    have h5w : rdeg M A w = 5 := by
      have h1 : (nb (remaining M A) w ∩ C).card ≤ (nb (remaining M A) w).card := card_le_card inter_subset_left
      rw [nb_card hrem2] at h1
      have h2 := hr5_all w
      change (nb (remaining M A) w ∩ C).card ≤ rdeg M A w at h1
      omega
    have hw_not_C : w ∉ C := (mem_sdiff.mp hw).2
    have hfj_ne_w : f j ≠ w := fun h => hw_not_C (h ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    have hfk_ne_w : f k ≠ w := fun h => hw_not_C (h ▸ mem_image.mpr ⟨k, mem_univ _, rfl⟩)
    have hj_ne_k : j ≠ k := by intro h; subst h; omega
    have hfj_ne_fk : f j ≠ f k := fun h => hj_ne_k (hC.2.1 h)
    let g : Fin 3 → V := ![w, f j, f k]
    have hwfj : ({w, f j} : B) ∈ remaining M A := (mem_filter.mp hj).2
    have hwfk : ({w, f k} : B) ∈ remaining M A := (mem_filter.mp hk).2
    have hfjfk : ({f j, f k} : B) ∈ remaining M A := (hC.2.2.2 j k).mpr (Or.inl hjk)
    refine hno3 g ⟨by omega, ?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
      · exact (hfj_ne_w hab.symm).elim
      · exact (hfk_ne_w hab.symm).elim
      · exact (hfj_ne_w hab).elim
      · exact (hfj_ne_fk hab).elim
      · exact (hfk_ne_w hab).elim
      · exact (hfj_ne_fk hab.symm).elim
    · intro a; fin_cases a
      · exact h5w
      · exact hC.2.2.1 j
      · exact hC.2.2.1 k
    · intro a b
      fin_cases a <;> fin_cases b <;> dsimp only [g]
      · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
      · exact ⟨fun _ => by decide, fun _ => hwfj⟩
      · exact ⟨fun _ => by decide, fun _ => hwfk⟩
      · exact ⟨fun _ => by decide, fun _ => E19H4Absorb7Pd9.pair_comm (f j) w ▸ hwfj⟩
      · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
      · exact ⟨fun _ => by decide, fun _ => hfjfk⟩
      · exact ⟨fun _ => by decide, fun _ => E19H4Absorb7Pd9.pair_comm (f k) w ▸ hwfk⟩
      · exact ⟨fun _ => by decide, fun _ => E19H4Absorb7Pd9.pair_comm (f k) (f j) ▸ hfjfk⟩
      · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
  have hle : ∑ w ∈ W, (nb (remaining M A) w ∩ C).card ≤ 4 * W.card := by
    calc _ ≤ ∑ _w ∈ W, 4 := sum_le_sum hle4
      _ = 4 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  change ∑ w ∈ W, (nb (remaining M A) w ∩ C).card = 3 * 7 at hsum
  omega

-- ============================================================
-- Section 3: Bit-level lemmas
-- ============================================================

lemma testBit_sub_two_pow {m k : Nat} (hk : m.testBit k = true) (j : Nat) :
    (m - 2 ^ k).testBit j = if j = k then false else m.testBit j := by
  have hle : 2 ^ k ≤ m := by
    by_contra! hlt
    have hf : m.testBit k = false := Nat.testBit_lt_two_pow hlt
    rw [hf] at hk; exact Bool.noConfusion hk
  have hadd : (m - 2 ^ k) + 2 ^ k = m := Nat.sub_add_cancel hle
  have hdiv_eq : ∀ n, (m - 2 ^ k) / 2 ^ n = m / 2 ^ n - if n ≤ k then 2 ^ (k - n) else 0 := by
    intro n
    split_ifs with hnk
    · have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by rw [← Nat.pow_add, Nat.add_sub_of_le hnk]
      have h1 : m = (m - 2 ^ k) + 2 ^ n * 2 ^ (k - n) := by rw [← hpow, hadd]
      have h2 : m / 2 ^ n = (m - 2 ^ k) / 2 ^ n + 2 ^ (k - n) := by
        conv_lhs => rw [h1]
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2))]
      exact Nat.eq_sub_of_add_eq h2.symm
    · have hlt : k < n := by omega
      have hmod_ge : 2 ^ k ≤ m % 2 ^ n := by
        by_contra! hmlt
        have h1 : (m % 2 ^ n).testBit k = true := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true hlt]; exact hk
        have hf : (m % 2 ^ n).testBit k = false := Nat.testBit_lt_two_pow hmlt
        rw [hf] at h1; exact Bool.noConfusion h1
      have hq : m - 2 ^ k = (m % 2 ^ n - 2 ^ k) + 2 ^ n * (m / 2 ^ n) := by
        have hm := Nat.mod_add_div m (2 ^ n)
        omega
      rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)),
          Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt m (Nat.pow_pos (by omega : 0 < 2)))),
          zero_add, Nat.sub_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq j]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos (le_refl j), if_pos rfl, Nat.sub_self, Nat.pow_zero]
    have h1 : m / 2 ^ j % 2 = 1 := of_decide_eq_true (by simpa [Nat.testBit_eq_decide_div_mod_eq] using hk)
    simp only [decide_eq_false_iff_not]; omega
  · rw [if_neg hjk]
    by_cases hle' : j ≤ k
    · rw [if_pos hle']
      have hlt : j < k := by omega
      have heven : 2 ∣ 2 ^ (k - j) := by
        have : k - j = (k - j - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      obtain ⟨t, ht⟩ := heven
      have hge : 2 ^ (k - j) ≤ m / 2 ^ j := by
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le hle']
        rw [hpow] at hle
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < 2))).mpr (by rw [mul_comm]; exact hle)
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rw [ht] at hge ⊢
      have hsub := Nat.sub_add_cancel hge
      have hm : (m / 2 ^ j - 2 * t) % 2 = m / 2 ^ j % 2 := by omega
      rw [hm]
    · rw [if_neg hle', Nat.sub_zero, ← Nat.testBit_eq_decide_div_mod_eq]

lemma testBit_one_shiftLeft (k j : Nat) : (1 <<< k).testBit j = decide (k = j) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

lemma bne_zero_and_shiftLeft (m k : Nat) : ((m &&& (1 <<< k)) != 0) = m.testBit k := by
  rw [Nat.shiftLeft_eq, one_mul]
  by_cases h : m.testBit k = true
  · rw [h]; simp only [bne_iff_ne, ne_eq]
    intro hz
    have := congrArg (fun n => n.testBit k) hz
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, h] at this
    simp at this
  · have hf : m.testBit k = false := Bool.eq_false_iff.mpr h
    rw [hf]; simp only [bne_eq_false_iff_eq]
    apply Nat.eq_of_testBit_eq; intro x
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkx : k = x
    · subst hkx; simp [hf]
    · simp [hkx]

lemma testBit_clrBit (m k j : Nat) :
    (if (m &&& (1 <<< k)) != 0 then m - (1 <<< k) else m).testBit j =
    if j = k then false else m.testBit j := by
  rw [bne_zero_and_shiftLeft]
  by_cases h : m.testBit k = true
  · simp only [h, ↓reduceIte, Nat.shiftLeft_eq, one_mul]
    exact testBit_sub_two_pow h j
  · have hf : m.testBit k = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hjk
    · subst hjk; exact hf
    · rfl

lemma get12_lt (m v : Nat) : get12 m v < 4096 := by
  unfold get12
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

lemma get7_lt (m v : Nat) : get7 m v < 128 := by
  unfold get7
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

lemma get3_lt (m v : Nat) : get3 m v < 8 := by
  unfold get3
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

lemma testBit_get12 (m v j : Nat) :
    (get12 m v).testBit j = if j < 12 then m.testBit (v * 12 + j) else false := by
  unfold get12
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (0xfff : Nat).testBit j = decide (j < 12) := by
    change (2 ^ 12 - 1 : Nat).testBit j = decide (j < 12)
    rw [Nat.testBit_two_pow_sub_one]
  rw [hmask]
  split_ifs with h <;> simp [h]

lemma testBit_get7 (m v j : Nat) :
    (get7 m v).testBit j = if j < 7 then m.testBit (v * 7 + j) else false := by
  unfold get7
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (0x7f : Nat).testBit j = decide (j < 7) := by
    change (2 ^ 7 - 1 : Nat).testBit j = decide (j < 7)
    rw [Nat.testBit_two_pow_sub_one]
  rw [hmask]
  split_ifs with h <;> simp [h]

lemma testBit_get3 (m v j : Nat) :
    (get3 m v).testBit j = if j < 3 then m.testBit (v * 3 + j) else false := by
  unfold get3
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (7 : Nat).testBit j = decide (j < 3) := by
    change (2 ^ 3 - 1 : Nat).testBit j = decide (j < 3)
    rw [Nat.testBit_two_pow_sub_one]
  rw [hmask]
  split_ifs with h <;> simp [h]

lemma testBit_or12 {m a b u v : Nat} (_ha : a < 12) (hb : b < 12) (_hu : u < 12) (hv : v < 12) :
    (get12 (or12 m a b) u).testBit v =
    ((get12 m u).testBit v || (decide (u = a ∧ v = b) || decide (u = b ∧ v = a))) := by
  rw [testBit_get12, testBit_get12, if_pos hv, if_pos hv]
  unfold or12
  rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
  have h1 : (a * 12 + b = u * 12 + v) ↔ (u = a ∧ v = b) := by omega
  have h2 : (b * 12 + a = u * 12 + v) ↔ (u = b ∧ v = a) := by omega
  simp only [h1, h2, Bool.or_assoc]


lemma testBit_or7 {m a bits u j : Nat} (_ha : a < 12) (_hu : u < 12) (hj : j < 7) :
    (get7 (or7 m a bits) u).testBit j =
    if u = a then ((get7 m u).testBit j || bits.testBit j) else (get7 m u).testBit j := by
  rw [testBit_get7, testBit_get7, if_pos hj, if_pos hj]
  unfold or7
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hua : u = a
  · subst hua
    rw [if_pos rfl, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left, Nat.testBit_and]
    have h7 : (0x7f : Nat).testBit j = true := by
      change (2 ^ 7 - 1 : Nat).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
    rw [h7, Bool.and_true]
  · rw [if_neg hua]
    by_cases hge : a * 7 ≤ u * 7 + j
    · have hout : ¬ (u * 7 + j - a * 7 < 7) := by omega
      rw [decide_eq_true hge, Bool.true_and, Nat.testBit_and]
      have h7 : (0x7f : Nat).testBit (u * 7 + j - a * 7) = false := by
        change (2 ^ 7 - 1 : Nat).testBit _ = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hout
      rw [h7, Bool.and_false, Bool.or_false]
    · simp [hge]


lemma get3_set3 {m a val v : Nat} (_ha : a < 12) (_hv : v < 12) :
    get3 (set3 m a val) v = if v = a then val &&& 7 else get3 m v := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 3
  · rw [testBit_get3, if_pos hj]
    unfold set3
    have hsub_eq : ∀ k, (m - (((m >>> (a * 3)) &&& 7) <<< (a * 3))).testBit k =
        if a * 3 ≤ k ∧ k < a * 3 + 3 then false else m.testBit k := by
      intro k
      let sh := a * 3
      let cur := (m >>> sh) &&& 7
      have hsh_eq : cur <<< sh = (m / 2 ^ sh % 8) * 2 ^ sh := by
        simp only [cur, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        change ((m / 2 ^ sh) &&& (2 ^ 3 - 1)) * 2 ^ sh = _
        rw [Nat.and_two_pow_sub_one_eq_mod]
      have hdecomp : m - (cur <<< sh) = m % 2 ^ sh + (m / 2 ^ (sh + 3)) * 2 ^ (sh + 3) := by
        rw [hsh_eq]
        have h1 := Nat.mod_add_div m (2 ^ sh)
        have h2 := Nat.mod_add_div (m / 2 ^ sh) 8
        have hpow : 2 ^ (sh + 3) = 2 ^ sh * 8 := by rw [Nat.pow_add]
        have hdiv : m / 2 ^ (sh + 3) = (m / 2 ^ sh) / 8 := by rw [hpow, Nat.div_div_eq_div_mul]
        rw [hdiv, hpow]
        have hmul : 2 ^ sh * (m / 2 ^ sh) = (m / 2 ^ sh % 8) * 2 ^ sh + (m / 2 ^ sh / 8) * (2 ^ sh * 8) := by
          calc 2 ^ sh * (m / 2 ^ sh) = 2 ^ sh * (m / 2 ^ sh % 8 + 8 * (m / 2 ^ sh / 8)) :=
                congrArg (2 ^ sh * ·) h2.symm
            _ = (m / 2 ^ sh % 8) * 2 ^ sh + (m / 2 ^ sh / 8) * (2 ^ sh * 8) := by ring
        omega
      rw [hdecomp]
      have hlt_low : m % 2 ^ sh < 2 ^ sh := Nat.mod_lt m (Nat.pow_pos (by omega : 0 < 2))
      by_cases hk1 : k < sh
      · have hnot : ¬ (sh ≤ k ∧ k < sh + 3) := by omega
        rw [if_neg hnot, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ (sh + 3) = 2 ^ k * 2 ^ (sh + 3 - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hrw : (m / 2 ^ (sh + 3)) * 2 ^ (sh + 3) = 2 ^ k * (2 ^ (sh + 3 - k) * (m / 2 ^ (sh + 3))) := by
          have := congrArg ((m / 2 ^ (sh + 3)) * ·) hpow; linarith
        rw [hrw, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2))]
        have heven : 2 ∣ 2 ^ (sh + 3 - k) := by
          have : sh + 3 - k = (sh + 2 - k) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        obtain ⟨t, ht⟩ := heven
        have h1 : (m % 2 ^ sh) / 2 ^ k % 2 = m / 2 ^ k % 2 := by
          have htb : (m % 2 ^ sh).testBit k = (decide (k < sh) && m.testBit k) := Nat.testBit_mod_two_pow m sh k
          rw [decide_eq_true hk1, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at htb
          by_cases hodd : m / 2 ^ k % 2 = 1
          · rw [decide_eq_true hodd] at htb; rw [hodd]; exact of_decide_eq_true htb
          · rw [decide_eq_false hodd] at htb; have hf := of_decide_eq_false htb; omega
        rw [ht, mul_assoc]; have hm : (m % 2 ^ sh / 2 ^ k + 2 * (t * (m / 2 ^ (sh + 3)))) % 2 = m / 2 ^ k % 2 := by omega
        rw [hm]
      · by_cases hk2 : k < sh + 3
        · rw [if_pos ⟨by omega, hk2⟩, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ (sh + 3) = 2 ^ k * 2 ^ (sh + 3 - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          have hrw : (m / 2 ^ (sh + 3)) * 2 ^ (sh + 3) = 2 ^ k * (2 ^ (sh + 3 - k) * (m / 2 ^ (sh + 3))) := by
            have := congrArg ((m / 2 ^ (sh + 3)) * ·) hpow; linarith
          rw [hrw, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)),
              Nat.div_eq_of_lt (lt_of_lt_of_le hlt_low (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : sh ≤ k))), zero_add]
          have heven : 2 ∣ 2 ^ (sh + 3 - k) := by
            have : sh + 3 - k = (sh + 2 - k) + 1 := by omega
            rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
          obtain ⟨t, ht⟩ := heven
          rw [ht, mul_assoc]; simp only [decide_eq_false_iff_not]; omega
        · have hnot : ¬ (sh ≤ k ∧ k < sh + 3) := by omega
          rw [if_neg hnot, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ k = 2 ^ (sh + 3) * 2 ^ (k - (sh + 3)) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          have hlow_lt : m % 2 ^ sh < 2 ^ (sh + 3) :=
            lt_of_lt_of_le hlt_low (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : sh ≤ sh + 3))
          rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm (m / 2 ^ (sh + 3)),
              Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)),
              Nat.div_eq_of_lt hlow_lt, zero_add, Nat.div_div_eq_div_mul]
    rw [Nat.testBit_or, hsub_eq, Nat.testBit_shiftLeft]
    by_cases hva : v = a
    · subst hva
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩, Bool.false_or]
      have hge : v * 3 ≤ v * 3 + j := by omega
      have hsub : v * 3 + j - v * 3 = j := by omega
      rw [decide_eq_true hge, Bool.true_and, hsub]
    · rw [if_neg hva, if_neg (by omega), testBit_get3, if_pos hj]
      by_cases hge : a * 3 ≤ v * 3 + j
      · have hgt3 : ¬ (v * 3 + j - a * 3 < 3) := by omega
        rw [Nat.testBit_and]
        have h3 : (7 : Nat).testBit (v * 3 + j - a * 3) = false := by
          change (2 ^ 3 - 1 : Nat).testBit _ = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hgt3
        rw [h3, Bool.and_false, Bool.and_false, Bool.or_false]
      · simp [hge]
  · rw [testBit_get3, if_neg hj]
    split_ifs
    · rw [Nat.testBit_and]
      have h3 : (7 : Nat).testBit j = false := by
        change (2 ^ 3 - 1 : Nat).testBit _ = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hj
      rw [h3, Bool.and_false]
    · rw [testBit_get3, if_neg hj]

lemma popc7_eq_card {m : Nat} (hm : m < 128) :
    E19CycCert.popc7 m = ((univ : Finset (Fin 7)).filter fun j => m.testBit j.val = true).card := by
  have hall : ∀ x : Fin 128, E19CycCert.popc7 x.val =
      ((univ : Finset (Fin 7)).filter fun j => x.val.testBit j.val = true).card := by
    decide +kernel
  exact hall ⟨m, hm⟩

lemma popc12_split {m : Nat} (hm : m < 4096) :
    E19CycCert.popc12 m = E19CycCert.popc7 (m % 64) + E19CycCert.popc7 (m / 64) := by
  have h1 : ∀ a : Fin 64, ∀ b : Fin 64,
      E19CycCert.popc12 (a.val + 64 * b.val) = E19CycCert.popc7 a.val + E19CycCert.popc7 b.val := by
    decide +kernel
  have hq : m % 64 + 64 * (m / 64) = m := Nat.mod_add_div m 64
  have ha : m % 64 < 64 := Nat.mod_lt m (by omega)
  have hb : m / 64 < 64 := by omega
  have h := h1 ⟨m % 64, ha⟩ ⟨m / 64, hb⟩
  dsimp only at h
  rwa [hq] at h

lemma popc12_eq_card {m : Nat} (hm : m < 4096) :
    E19CycCert.popc12 m = ((univ : Finset (Fin 12)).filter fun j => m.testBit j.val = true).card := by
  rw [popc12_split hm, popc7_eq_card (by omega), popc7_eq_card (by omega)]
  let S0 := (univ : Finset (Fin 12)).filter fun j => j.val < 6 ∧ m.testBit j.val = true
  let S1 := (univ : Finset (Fin 12)).filter fun j => 6 ≤ j.val ∧ m.testBit j.val = true
  have hdisj : Disjoint S0 S1 := by
    rw [disjoint_left]; intro j hj0 hj1
    have h1 := (mem_filter.mp hj0).2.1; have h2 := (mem_filter.mp hj1).2.1; omega
  have hun : S0 ∪ S1 = (univ : Finset (Fin 12)).filter fun j => m.testBit j.val = true := by
    ext j; simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]; by_cases h : j.val < 6 <;> simp [h, show 6 ≤ j.val ↔ ¬(j.val < 6) by omega]
  rw [← hun, card_union_of_disjoint hdisj]
  congr 1
  · refine card_bij (fun (j : Fin 7) _ => (⟨j.val, by have := j.isLt; omega⟩ : Fin 12)) ?_ ?_ ?_
    · intro j hj
      have htb := (mem_filter.mp hj).2
      have hlt6 : j.val < 6 := by
        by_contra! hge
        have hf : (m % 64).testBit j.val = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt m (by omega)) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
        rw [hf] at htb; exact Bool.noConfusion htb
      have htb2 : m.testBit j.val = true := by
        change (m % 2 ^ 6).testBit j.val = true at htb
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt6, Bool.true_and] at htb
        exact htb
      exact mem_filter.mpr ⟨mem_univ _, by dsimp only; exact hlt6, by dsimp only; exact htb2⟩
    · intro a _ b _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      obtain ⟨hlt6, htb⟩ := (mem_filter.mp hj).2
      refine ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext rfl⟩
      change (m % 2 ^ 6).testBit j.val = true
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt6, Bool.true_and]; exact htb
  · refine card_bij (fun j _ => (⟨j.val % 6 + 6, by omega⟩ : Fin 12)) ?_ ?_ ?_
    · intro j hj
      have htb := (mem_filter.mp hj).2
      have hlt6 : j.val < 6 := by
        by_contra! hge
        have hf : (m / 64).testBit j.val = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show m / 64 < 64 by omega) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
        rw [hf] at htb; exact Bool.noConfusion htb
      have htb2 : m.testBit (j.val + 6) = true := by
        change (m / 2 ^ 6).testBit j.val = true at htb
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm] at htb
        exact htb
      refine mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩
      simpa [Nat.mod_eq_of_lt hlt6] using htb2
    · intro a ha b hb h
      have ha6 : a.val < 6 := by
        by_contra! hge
        have hf : (m / 64).testBit a.val = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show m / 64 < 64 by omega) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
        have h1 := (mem_filter.mp ha).2; rw [hf] at h1; exact Bool.noConfusion h1
      have hb6 : b.val < 6 := by
        by_contra! hge
        have hf : (m / 64).testBit b.val = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show m / 64 < 64 by omega) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
        have h1 := (mem_filter.mp hb).2; rw [hf] at h1; exact Bool.noConfusion h1
      have hv := congrArg Fin.val h
      dsimp only at hv
      rw [Nat.mod_eq_of_lt ha6, Nat.mod_eq_of_lt hb6] at hv
      exact Fin.ext (by omega)
    · intro j hj
      obtain ⟨hge6, htb⟩ := (mem_filter.mp hj).2
      have hj12 := j.isLt
      refine ⟨⟨j.val - 6, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
      change (m / 2 ^ 6).testBit (j.val - 6) = true
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 6 + (j.val - 6) = j.val by omega]
      exact htb

lemma testBit_compl12 {m j : Nat} (hm : m < 4096) (hj : j < 12) :
    (0xfff - m).testBit j = !m.testBit j := by
  have hall6 : ∀ a : Fin 64, ∀ k : Fin 6, (63 - a.val).testBit k.val = !a.val.testBit k.val := by
    decide +kernel
  have hdecomp : 0xfff - m = (63 - m % 64) + 64 * (63 - m / 64) := by omega
  have hlo : 63 - m % 64 < 64 := by omega
  by_cases hj6 : j < 6
  · have h1 : (0xfff - m) % 2 ^ 6 = 63 - m % 64 := by
      rw [hdecomp]; change ((63 - m % 64) + 2 ^ 6 * (63 - m / 64)) % 2 ^ 6 = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have h2 : (0xfff - m).testBit j = (63 - m % 64).testBit j := by
      have := Nat.testBit_mod_two_pow (0xfff - m) 6 j
      rw [decide_eq_true hj6, Bool.true_and, h1] at this; exact this.symm
    have h3 : m.testBit j = (m % 64).testBit j := by
      have := Nat.testBit_mod_two_pow m 6 j
      rw [decide_eq_true hj6, Bool.true_and] at this; exact this.symm
    rw [h2, h3]
    exact hall6 ⟨m % 64, Nat.mod_lt m (by omega)⟩ ⟨j, hj6⟩
  · have h1 : (0xfff - m) / 2 ^ 6 = 63 - m / 64 := by
      rw [hdecomp]; change ((63 - m % 64) + 2 ^ 6 * (63 - m / 64)) / 2 ^ 6 = _
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2 ^ 6), Nat.div_eq_of_lt (by omega), zero_add]
    have h2 : (0xfff - m).testBit j = (63 - m / 64).testBit (j - 6) := by
      have : ((0xfff - m) >>> 6).testBit (j - 6) = (0xfff - m).testBit (6 + (j - 6)) := Nat.testBit_shiftRight (0xfff - m)
      rw [Nat.shiftRight_eq_div_pow, h1, show 6 + (j - 6) = j by omega] at this; exact this.symm
    have h3 : m.testBit j = (m / 64).testBit (j - 6) := by
      have : (m >>> 6).testBit (j - 6) = m.testBit (6 + (j - 6)) := Nat.testBit_shiftRight m
      rw [Nat.shiftRight_eq_div_pow, show 6 + (j - 6) = j by omega] at this; exact this.symm
    rw [h2, h3]
    exact hall6 ⟨m / 64, by omega⟩ ⟨j - 6, by omega⟩

lemma testBit_compl7 {m j : Nat} (hm : m < 128) (hj : j < 7) :
    (0x7f - m).testBit j = !m.testBit j := by
  have hall : ∀ x : Fin 128, ∀ k : Fin 7, (0x7f - x.val).testBit k.val = !x.val.testBit k.val := by
    decide +kernel
  exact hall ⟨m, hm⟩ ⟨j, hj⟩

lemma sub_lt_4096 (m : Nat) : 0xfff - m < 4096 := by omega
lemma sub_lt_128 (m : Nat) : 0x7f - m < 128 := by omega
lemma and_lt_4096 {a b : Nat} (hb : b < 4096) : (a &&& b) < 4096 :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma and_lt_128 {a b : Nat} (hb : b < 128) : (a &&& b) < 128 :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma or_lt_4096 {a b : Nat} (ha : a < 4096) (hb : b < 4096) : (a ||| b) < 4096 :=
  Nat.or_lt_two_pow (n := 12) ha hb
lemma or_lt_128 {a b : Nat} (ha : a < 128) (hb : b < 128) : (a ||| b) < 128 :=
  Nat.or_lt_two_pow (n := 7) ha hb

lemma testBit_orMaskRYes {rYes v mask u w : Nat} (hv : v < 12) (hu : u < 12) (hw : w < 12) :
    (get12 (orMaskRYes rYes v mask) u).testBit w =
    ((get12 rYes u).testBit w ||
      ((decide (u = v) && mask.testBit w) || (decide (w = v) && mask.testBit u))) := by
  unfold orMaskRYes
  suffices h : ∀ (n : Nat) (_hn : n ≤ 12) (acc : Nat),
      (get12 (orMaskRYes.go v mask n acc) u).testBit w =
      ((get12 acc u).testBit w ||
        ((decide (u = v) && decide (w < n) && mask.testBit w) ||
         (decide (w = v) && decide (u < n) && mask.testBit u))) by
    have h12 := h 12 (le_refl 12) rYes
    simp only [hu, hw, decide_true, Bool.and_true] at h12
    exact h12
  intro n
  induction n with
  | zero => intro _ acc; simp [orMaskRYes.go]
  | succ n ih =>
    intro hn acc
    unfold orMaskRYes.go
    rw [ih (by omega), bne_zero_and_shiftLeft]
    have hlw : decide (w < n + 1) = (decide (w < n) || decide (w = n)) := by
      by_cases h1 : w < n <;> by_cases h2 : w = n <;> simp [h1, h2] <;> omega
    have hlu : decide (u < n + 1) = (decide (u < n) || decide (u = n)) := by
      by_cases h1 : u < n <;> by_cases h2 : u = n <;> simp [h1, h2] <;> omega
    by_cases hm : mask.testBit n = true
    · simp only [hm, ↓reduceIte, testBit_or12 hv (show n < 12 by omega) hu hw]
      have hmw : (decide (w < n + 1) && mask.testBit w) = (decide (w < n) && mask.testBit w || decide (w = n)) := by
        by_cases h1 : w = n
        · subst h1; simp [hm]
        · have : (w < n + 1) ↔ (w < n) := by omega
          simp [this, h1]
      have hmu : (decide (u < n + 1) && mask.testBit u) = (decide (u < n) && mask.testBit u || decide (u = n)) := by
        by_cases h1 : u = n
        · subst h1; simp [hm]
        · have : (u < n + 1) ↔ (u < n) := by omega
          simp [this, h1]
      have hd1 : decide (u = v ∧ w = n) = (decide (u = v) && decide (w = n)) := by simp
      have hd2 : decide (u = n ∧ w = v) = (decide (w = v) && decide (u = n)) := by
        by_cases a : u = n <;> by_cases b : w = v <;> simp [a, b]
      simp only [Bool.and_assoc, hmw, hmu, hd1, hd2]
      cases (get12 acc u).testBit w <;> cases decide (u = v) <;> cases decide (w = v) <;>
        cases (decide (w < n) && mask.testBit w) <;> cases (decide (u < n) && mask.testBit u) <;>
        cases decide (w = n) <;> cases decide (u = n) <;> rfl
    · have hmf : mask.testBit n = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      have hlw' : (decide (w < n) && mask.testBit w) = (decide (w < n + 1) && mask.testBit w) := by
        by_cases hwn : w = n
        · subst hwn; simp [hmf]
        · have : (w < n) ↔ (w < n + 1) := by omega
          simp [this]
      have hlu' : (decide (u < n) && mask.testBit u) = (decide (u < n + 1) && mask.testBit u) := by
        by_cases hun : u = n
        · subst hun; simp [hmf]
        · have : (u < n) ↔ (u < n + 1) := by omega
          simp [this]
      simp only [Bool.and_assoc, hlw', hlu']

end E19H4Cyc

namespace E19H4Cyc
open Finset E19QuadTight E19H4Absorb7Pd9 E19CycCert
open scoped Classical

-- ============================================================
-- Section 4: Soundness of E19CycCert
-- ============================================================

lemma testBit_sub_of_and_eq_128 {a b : Nat} (ha : a < 128) (hb : b < 128)
    (h : (a &&& b) = b) (j : Nat) (hj : j < 7) :
    (a - b).testBit j = (a.testBit j && !b.testBit j) := by
  have hall : ∀ (x y : Fin 128), (x.val &&& y.val) = y.val →
      ∀ k : Fin 7, (x.val - y.val).testBit k.val = (x.val.testBit k.val && !y.val.testBit k.val) := by
    decide +kernel
  exact hall ⟨a, ha⟩ ⟨b, hb⟩ h ⟨j, hj⟩

lemma testBit_mkMustD9 (s : State) (v : Nat) (hv : v < 12) :
    (mkMustD9 s).testBit v = decide (get3 s.rdLo v + popc7 (get7 s.uYes v) ≥ 10) := by
  have hgo : ∀ (k acc : Nat),
      (mkMustD9.go s k acc).testBit v =
      (acc.testBit v || decide (v < k ∧ get3 s.rdLo v + popc7 (get7 s.uYes v) ≥ 10)) := by
    intro k
    induction k with
    | zero => intro acc; simp [mkMustD9.go]
    | succ k ih =>
      intro acc
      unfold mkMustD9.go
      rw [ih]
      split_ifs with hc
      · rw [Nat.testBit_or, testBit_one_shiftLeft]
        by_cases hvk : v = k
        · subst hvk; simp [hc]
        · have : (v < k + 1) ↔ (v < k) := by omega
          simp [Ne.symm hvk, this]
      · by_cases hvk : v = k
        · subst hvk; simp [hc]
        · have : (v < k + 1) ↔ (v < k) := by omega
          simp [this]
  unfold mkMustD9
  rw [hgo 12 0, Nat.zero_testBit, Bool.false_or]
  simp [hv]

lemma mkMustD9_lt (s : State) : mkMustD9 s < 4096 := by
  have hgo : ∀ (k acc : Nat), k ≤ 12 → acc < 4096 → mkMustD9.go s k acc < 4096 := by
    intro k
    induction k with
    | zero => intro acc _ h; exact h
    | succ k ih =>
      intro acc hk hacc
      unfold mkMustD9.go
      apply ih _ (by omega)
      split_ifs
      · refine or_lt_4096 hacc ?_
        rw [Nat.shiftLeft_eq, one_mul]
        calc 2 ^ k ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
          _ < 4096 := by decide
      · exact hacc
  exact hgo 12 0 (le_refl 12) (by omega)

lemma sumRdUy_eq (s : State) :
    sumRdUy s = ∑ v : Fin 12, (get3 s.rdLo v.val + popc7 (get7 s.uYes v.val)) := by
  have hgo : ∀ (k acc : Nat) (hk : k ≤ 12),
      sumRdUy.go s k acc = acc + ∑ v ∈ univ.filter (fun v : Fin 12 => v.val < k),
        (get3 s.rdLo v.val + popc7 (get7 s.uYes v.val)) := by
    intro k
    induction k with
    | zero =>
      intro acc _
      unfold sumRdUy.go
      have hemp : univ.filter (fun v : Fin 12 => v.val < 0) = ∅ := by ext x; simp
      rw [hemp, sum_empty, add_zero]
    | succ k ih =>
      intro acc hk
      unfold sumRdUy.go
      rw [ih _ (by omega)]
      have hsplit : univ.filter (fun v : Fin 12 => v.val < k + 1) =
          insert ⟨k, hk⟩ (univ.filter (fun v : Fin 12 => v.val < k)) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hnot : (⟨k, hk⟩ : Fin 12) ∉ univ.filter (fun v : Fin 12 => v.val < k) := by simp
      rw [hsplit, sum_insert hnot]
      dsimp only; omega
  unfold sumRdUy
  rw [hgo 12 0 (le_refl 12), zero_add]
  have hun : univ.filter (fun v : Fin 12 => v.val < 12) = univ := by ext v; simp
  rw [hun]

lemma ctz12_spec {m : Nat} (hm : m < 4096) (hne : m ≠ 0) :
    ctz12 m < 12 ∧ m.testBit (ctz12 m) = true := by
  have hgo : ∀ (rem i : Nat), rem + i = 12 →
      (∃ j, i ≤ j ∧ j < 12 ∧ m.testBit j = true) →
      ctz12.go m rem i < 12 ∧ m.testBit (ctz12.go m rem i) = true := by
    intro rem
    induction rem with
    | zero => intro i hi ⟨j, hj1, hj2, _⟩; omega
    | succ rem ih =>
      intro i hi ⟨j, hj1, hj2, hjb⟩
      unfold ctz12.go
      rw [bne_zero_and_shiftLeft]
      by_cases hit : m.testBit i = true
      · rw [if_pos hit]; exact ⟨by omega, hit⟩
      · rw [if_neg hit]
        have hne_ij : j ≠ i := fun h => hit (h ▸ hjb)
        exact ih (i + 1) (by omega) ⟨j, by omega, hj2, hjb⟩
  apply hgo 12 0 (by omega)
  by_contra! hall
  apply hne
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.zero_testBit]
  by_cases hj : j < 12
  · exact Bool.eq_false_iff.mpr (hall j (Nat.zero_le j) hj)
  · have h12 : 12 ≤ j := Nat.not_lt.mp hj
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show m < 2 ^ 12 by omega) (Nat.pow_le_pow_right (by omega) h12))

lemma hasCycEdge_6_iff {T : Nat} (hT : T < 64) :
    hasCycEdge 6 T = true ↔ ∃ k : Fin 6, T.testBit k.val = true ∧ T.testBit ((k.val + 1) % 6) = true := by
  have hall : ∀ x : Fin 64,
      (hasCycEdge 6 x.val = true) ↔ ∃ k : Fin 6, x.val.testBit k.val = true ∧ x.val.testBit ((k.val + 1) % 6) = true := by
    decide +kernel
  exact hall ⟨T, hT⟩

lemma hasCycEdge_5_iff {T : Nat} (hT : T < 32) :
    hasCycEdge 5 T = true ↔ ∃ k : Fin 5, T.testBit k.val = true ∧ T.testBit ((k.val + 1) % 5) = true := by
  have hall : ∀ x : Fin 32,
      (hasCycEdge 5 x.val = true) ↔ ∃ k : Fin 5, x.val.testBit k.val = true ∧ x.val.testBit ((k.val + 1) % 5) = true := by
    decide +kernel
  exact hall ⟨T, hT⟩

lemma rdeg_add_used_le_ten {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) (v : V) :
    rdeg M A v + (used c A v).card ≤ 10 := by
  have h1 := residual_split hA v
  have h2 := used_card hc hA v
  have h3 := d_bound_quad hM v
  have h4 := pd_le_nine hM v
  omega

lemma rdeg_add_used_le_nine_of_pd_le_eight {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) {v : V} (hv : pd M v ≤ 8) :
    rdeg M A v + (used c A v).card ≤ 9 := by
  have h1 := residual_split hA v
  have h2 := used_card hc hA v
  have h3 := d_bound_quad hM v
  omega

lemma pd_eq_nine_of_rdeg_add_used_ge_ten {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) {v : V}
    (hge : 10 ≤ rdeg M A v + (used c A v).card) : pd M v = 9 := by
  have hle9 := pd_le_nine hM v
  by_contra hne
  have := rdeg_add_used_le_nine_of_pd_le_eight hM hc hA (by omega : pd M v ≤ 8)
  omega

lemma inter_used_add_rdeg_le_cap {L M : S} (_hM : QuadCore L M)
    {c : Paint M 7} (_hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {u v : V} (he : ({u, v} : B) ∈ remaining M A)
    {cu cv : Nat} (hcu : rdeg M A u + (used c A u).card ≤ cu)
    (hcv : rdeg M A v + (used c A v).card ≤ cv) :
    (used c A u ∩ used c A v).card + rdeg M A u + rdeg M A v ≤ cu + cv - 7 := by
  have hna := no_add hA hmin he
  have h7 : (used c A u ∪ used c A v).card = 7 := by rw [hna, card_univ, Fintype.card_fin]
  have hui := card_union_add_card_inter (used c A u) (used c A v)
  omega

lemma ac_ge_of_rdeg_used_pd9 {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) (v : V) :
    2 * (used c A v).card + rdeg M A v ≤ 11 + ac A v := by
  have h1 := residual_split hA v
  have h2 := used_card hc hA v
  have h3 := d_bound_quad hM v
  omega

private structure Sound {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (m : Nat) (hm : m = 5 ∨ m = 6)
    (vmap : Fin 12 ≃ V) (cmap : Fin 7 ≃ I) (A : Assign) (s : State) : Prop where
  hA : Valid c A
  hmin : ∀ D, Valid c D → phi M A ≤ phi M D
  hr5 : ∀ x, rdeg M A x ≤ 5
  hno3 : ∀ g : Fin 3 → V, ¬ IsChordlessCycle M A 3 g
  hs_m : s.m = m
  hrYes : ∀ u v : Fin 12, (get12 s.rYes u.val).testBit v.val = true → ({vmap u, vmap v} : B) ∈ remaining M A
  hrNo : ∀ u v : Fin 12, (get12 s.rNo u.val).testBit v.val = true → ({vmap u, vmap v} : B) ∉ remaining M A
  hrYes_sym : ∀ u v : Fin 12, (get12 s.rYes u.val).testBit v.val = (get12 s.rYes v.val).testBit u.val
  hrNo_sym : ∀ u v : Fin 12, (get12 s.rNo u.val).testBit v.val = (get12 s.rNo v.val).testBit u.val
  hrNo_diag : ∀ v : Fin 12, (get12 s.rNo v.val).testBit v.val = true
  huYes : ∀ (v : Fin 12) (j : Fin 7), (get7 s.uYes v.val).testBit j.val = true → cmap j ∈ used c A (vmap v)
  huNo : ∀ (v : Fin 12) (j : Fin 7), (get7 s.uNo v.val).testBit j.val = true → cmap j ∉ used c A (vmap v)
  hrdLo : ∀ v : Fin 12, get3 s.rdLo v.val ≤ rdeg M A (vmap v)
  hrdHi : ∀ v : Fin 12, rdeg M A (vmap v) ≤ get3 s.rdHi v.val
  haMask : ∀ (v : Fin 12) (j : Fin 7), (get7 s.aMask v.val).testBit j.val = true → cmap j ∈ pc A (vmap v)
  haMask_edge : ∀ (v : Fin 12) (j : Fin 7), (get7 s.aMask v.val).testBit j.val = true →
    ∃ u : Fin 12, (get7 s.aMask u.val).testBit j.val = true ∧ (({vmap v, vmap u} : B), cmap j) ∈ A
  haNbr : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true → ({vmap u, vmap v} : B) ∈ A.image Prod.fst
  haNbr_aMask : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true →
    ∃ j : Fin 7, (get7 s.aMask u.val).testBit j.val = true ∧ (({vmap u, vmap v} : B), cmap j) ∈ A
  haNbr_sym : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = (get12 s.aNbr v.val).testBit u.val
  hacCnt_eq : ∀ v : Fin 12, get3 s.acCnt v.val = popc7 (get7 s.aMask v.val)
  hcap8 : ∀ v : Fin 12, s.cap8.testBit v.val = true → pd M (vmap v) ≤ 8
  haEdges : ∀ e ∈ s.aEdges, ∃ hu : e.1 < 12, ∃ hv : e.2.1 < 12, ∃ hc' : e.2.2 < 7,
    ({vmap ⟨e.1, hu⟩, vmap ⟨e.2.1, hv⟩}, cmap ⟨e.2.2, hc'⟩) ∈ A ∧
    (get12 s.aNbr e.1).testBit e.2.1 = true
  hcyc_edge : ∀ k : Fin 12, k.val < m →
    ({vmap k, vmap ⟨(k.val + 1) % m, by have := Nat.mod_lt (k.val + 1) (by omega : 0 < m); omega⟩} : B) ∈ remaining M A
  hcyc_rdeg : ∀ k : Fin 12, k.val < m → rdeg M A (vmap k) = 5
  hcyc_out : ∑ w ∈ (univ : Finset (Fin 12)).filter (fun w => m ≤ w.val),
    ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card = 3 * m

lemma Sound.hacCnt {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) (v : Fin 12) :
    get3 s.acCnt v.val ≤ ac A (vmap v) := by
  rw [hs.hacCnt_eq v, popc7_eq_card (get7_lt s.aMask v.val)]
  have hpc_card : (pc A (vmap v)).card = ac A (vmap v) := by
    unfold pc
    exact card_image_of_injOn fun a ha b hb he => by
      by_contra hn
      exact disjoint_left.mp ((hs.hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [← hpc_card]
  have hsub : (univ.filter fun j : Fin 7 => (get7 s.aMask v.val).testBit j.val = true).image cmap ⊆
      pc A (vmap v) := by
    intro col hcol
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol
    exact hs.haMask v j (mem_filter.mp hj).2
  calc _ = ((univ.filter fun j : Fin 7 => (get7 s.aMask v.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (pc A (vmap v)).card := card_le_card hsub

lemma Sound.sumCap_bound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) (v : Fin 12) :
    rdeg M A (vmap v) + (used c A (vmap v)).card ≤ sumCap s v.val := by
  unfold sumCap
  rw [bne_zero_and_shiftLeft]
  split_ifs with h
  · exact rdeg_add_used_le_nine_of_pd_le_eight hM hc hs.hA (hs.hcap8 v h)
  · exact rdeg_add_used_le_ten hM hc hs.hA (vmap v)

lemma Sound.pdMax_bound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) (v : Fin 12) :
    pd M (vmap v) ≤ pdMax s v.val := by
  unfold pdMax
  rw [bne_zero_and_shiftLeft]
  split_ifs with h
  · exact hs.hcap8 v h
  · exact pd_le_nine hM (vmap v)

lemma Sound.ry_le_rdeg {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) (a : Fin 12) :
    popc12 (get12 s.rYes a.val) ≤ rdeg M A (vmap a) := by
  rw [popc12_eq_card (get12_lt s.rYes a.val)]
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  rw [show rdeg M A (vmap a) = (nb (remaining M A) (vmap a)).card from (nb_card hrem2 (vmap a)).symm]
  have hsub : (univ.filter fun w : Fin 12 => (get12 s.rYes a.val).testBit w.val = true).image vmap ⊆
      nb (remaining M A) (vmap a) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    exact mem_nb.mpr (hs.hrYes a w (mem_filter.mp hw).2)
  calc (univ.filter fun w : Fin 12 => (get12 s.rYes a.val).testBit w.val = true).card
      = ((univ.filter fun w : Fin 12 => (get12 s.rYes a.val).testBit w.val = true).image vmap).card :=
        (card_image_of_injective _ vmap.injective).symm
    _ ≤ (nb (remaining M A) (vmap a)).card := card_le_card hsub

lemma Sound.rdeg_le_twelve_sub_rn {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) (a : Fin 12) :
    rdeg M A (vmap a) ≤ 12 - popc12 (get12 s.rNo a.val) := by
  rw [popc12_eq_card (get12_lt s.rNo a.val)]
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  rw [show rdeg M A (vmap a) = (nb (remaining M A) (vmap a)).card from (nb_card hrem2 (vmap a)).symm]
  let S_no := (univ.filter fun w : Fin 12 => (get12 s.rNo a.val).testBit w.val = true).image vmap
  have hdisj : Disjoint (nb (remaining M A) (vmap a)) S_no := by
    rw [disjoint_left]
    intro x hxn hxno
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hxno
    exact hs.hrNo a w (mem_filter.mp hw).2 (mem_nb.mp hxn)
  have hle12 : (nb (remaining M A) (vmap a)).card + S_no.card ≤ 12 := by
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_univ _).trans_eq (by decide)
  rw [card_image_of_injective _ vmap.injective] at hle12
  omega

lemma Sound.uy_le_used {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) (a : Fin 12) :
    popc7 (get7 s.uYes a.val) ≤ (used c A (vmap a)).card := by
  rw [popc7_eq_card (get7_lt s.uYes a.val)]
  have hsub : (univ.filter fun j : Fin 7 => (get7 s.uYes a.val).testBit j.val = true).image cmap ⊆
      used c A (vmap a) := by
    intro col hcol
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol
    exact hs.huYes a j (mem_filter.mp hj).2
  calc (univ.filter fun j : Fin 7 => (get7 s.uYes a.val).testBit j.val = true).card
      = ((univ.filter fun j : Fin 7 => (get7 s.uYes a.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (used c A (vmap a)).card := card_le_card hsub

lemma Sound.used_le_seven_sub_un {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) (a : Fin 12) :
    (used c A (vmap a)).card ≤ 7 - popc7 (get7 s.uNo a.val) := by
  rw [popc7_eq_card (get7_lt s.uNo a.val)]
  let S_no := (univ.filter fun j : Fin 7 => (get7 s.uNo a.val).testBit j.val = true).image cmap
  have hdisj : Disjoint (used c A (vmap a)) S_no := by
    rw [disjoint_left]
    intro col hcu hcno
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hcno
    exact hs.huNo a j (mem_filter.mp hj).2 hcu
  have hle7 : (used c A (vmap a)).card + S_no.card ≤ 7 := by
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_univ _).trans_eq (by decide)
  rw [card_image_of_injective _ cmap.injective] at hle7
  omega

lemma Sound.inter_uYes_le {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) (a b : Fin 12) :
    popc7 (get7 s.uYes a.val &&& get7 s.uYes b.val) ≤ (used c A (vmap a) ∩ used c A (vmap b)).card := by
  rw [popc7_eq_card (and_lt_128 (get7_lt s.uYes b.val))]
  have hsub : (univ.filter fun j : Fin 7 => (get7 s.uYes a.val &&& get7 s.uYes b.val).testBit j.val = true).image cmap ⊆
      used c A (vmap a) ∩ used c A (vmap b) := by
    intro col hcol
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol
    have htb := (mem_filter.mp hj).2
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    exact mem_inter.mpr ⟨hs.huYes a j htb.1, hs.huYes b j htb.2⟩
  calc _ = ((univ.filter fun j : Fin 7 => (get7 s.uYes a.val &&& get7 s.uYes b.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (used c A (vmap a) ∩ used c A (vmap b)).card := card_le_card hsub

-- Soundness of swapping two indistinguishable W-vertices!
lemma Sound.swap_sameW {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {a b : Fin 12}
    (hsame : sameW s a.val b.val = true) :
    Sound hL hM hc m hm ((Equiv.swap a b).trans vmap) cmap A s := by
  have hs_m := hs.hs_m
  unfold sameW at hsame
  rw [hs_m] at hsame
  by_cases hlt : a.val < m ∨ b.val < m
  · have : (a.val < m || b.val < m) = true := by
      rcases hlt with h | h <;> simp [h]
    rw [if_pos this] at hsame; exact Bool.noConfusion hsame
  push Not at hlt
  have ham : m ≤ a.val := hlt.1
  have hbm : m ≤ b.val := hlt.2
  have hcond1 : (a.val < m || b.val < m) = false := by simp [Nat.not_lt.mpr ham, Nat.not_lt.mpr hbm]
  rw [if_neg (by simp [hcond1])] at hsame
  by_cases hac : get3 s.acCnt a.val ≠ 0 ∨ get3 s.acCnt b.val ≠ 0
  · have : (get3 s.acCnt a.val != 0 || get3 s.acCnt b.val != 0) = true := by
      rcases hac with h | h <;> simp [h]
    rw [if_pos this] at hsame; exact Bool.noConfusion hsame
  push Not at hac
  rw [if_neg (by simp [hac.1, hac.2])] at hsame
  by_cases han : get12 s.aNbr a.val ≠ 0 ∨ get12 s.aNbr b.val ≠ 0
  · have : (get12 s.aNbr a.val != 0 || get12 s.aNbr b.val != 0) = true := by
      rcases han with h | h <;> simp [h]
    rw [if_pos this] at hsame; exact Bool.noConfusion hsame
  push Not at han
  rw [if_neg (by simp [han.1, han.2])] at hsame
  by_cases hama : get7 s.aMask a.val ≠ 0 ∨ get7 s.aMask b.val ≠ 0
  · have : (get7 s.aMask a.val != 0 || get7 s.aMask b.val != 0) = true := by
      rcases hama with h | h <;> simp [h]
    rw [if_pos this] at hsame; exact Bool.noConfusion hsame
  push Not at hama
  rw [if_neg (by simp [hama.1, hama.2])] at hsame
  simp only [Bool.and_eq_true, beq_iff_eq] at hsame
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hryM, hrnM⟩, hryD⟩, hrnD⟩, huyE⟩, hunE⟩, hrlE⟩, hrhE⟩, hcapE⟩ := hsame
  let σ : Fin 12 ≃ Fin 12 := Equiv.swap a b
  let vmap' : Fin 12 ≃ V := σ.trans vmap
  have hσ_fix : ∀ k : Fin 12, k.val < m → σ k = k := by
    intro k hk
    exact Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega)
  have hmask_tb : ∀ w : Fin 12, w ≠ a → w ≠ b →
      (0xfff - ((1 <<< a.val) ||| (1 <<< b.val))).testBit w.val = true := by
    intro w hwa hwb
    have hab_lt : ((1 <<< a.val) ||| (1 <<< b.val)) < 4096 := by
      refine or_lt_4096 ?_ ?_
      · rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : a.val ≤ 11)).trans_lt (by decide)
      · rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : b.val ≤ 11)).trans_lt (by decide)
    rw [testBit_compl12 hab_lt w.isLt, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
    have h1 : a.val ≠ w.val := fun h => hwa (Fin.ext h.symm)
    have h2 : b.val ≠ w.val := fun h => hwb (Fin.ext h.symm)
    simp [h1, h2]
  have hrow_eq : ∀ (mat : Nat),
      (∀ u v : Fin 12, (get12 mat u.val).testBit v.val = (get12 mat v.val).testBit u.val) →
      ((get12 mat a.val &&& (0xfff - ((1 <<< a.val) ||| (1 <<< b.val)))) =
       (get12 mat b.val &&& (0xfff - ((1 <<< a.val) ||| (1 <<< b.val))))) →
      (((get12 mat a.val >>> a.val) &&& 1) = ((get12 mat b.val >>> b.val) &&& 1)) →
      ∀ u v : Fin 12, (get12 mat u.val).testBit v.val = (get12 mat (σ u).val).testBit (σ v).val := by
    intro mat hsym hM hD u v
    have hDtb : (get12 mat a.val).testBit a.val = (get12 mat b.val).testBit b.val := by
      have := congrArg (fun n => n.testBit 0) hD
      simpa [Nat.testBit_and, Nat.testBit_shiftRight] using this
    have hMtb : ∀ w : Fin 12, w ≠ a → w ≠ b →
        (get12 mat a.val).testBit w.val = (get12 mat b.val).testBit w.val := by
      intro w hwa hwb
      have := congrArg (fun n => n.testBit w.val) hM
      rw [Nat.testBit_and, Nat.testBit_and, hmask_tb w hwa hwb, Bool.and_true, Bool.and_true] at this
      exact this
    by_cases hua : u = a
    · rw [hua]; simp only [σ, Equiv.swap_apply_left]
      by_cases hva : v = a
      · rw [hva]; simp only [Equiv.swap_apply_left]; exact hDtb
      · by_cases hvb : v = b
        · rw [hvb]; simp only [Equiv.swap_apply_right]; exact hsym a b
        · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]; exact hMtb v hva hvb
    · by_cases hub : u = b
      · rw [hub]; simp only [σ, Equiv.swap_apply_right]
        by_cases hva : v = a
        · rw [hva]; simp only [Equiv.swap_apply_left]; exact hsym b a
        · by_cases hvb : v = b
          · rw [hvb]; simp only [Equiv.swap_apply_right]; exact hDtb.symm
          · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]; exact (hMtb v hva hvb).symm
      · rw [show σ u = u from Equiv.swap_apply_of_ne_of_ne hua hub]
        by_cases hva : v = a
        · rw [hva]; simp only [σ, Equiv.swap_apply_left]
          rw [hsym u a, hsym u b]; exact hMtb u hua hub
        · by_cases hvb : v = b
          · rw [hvb]; simp only [σ, Equiv.swap_apply_right]
            rw [hsym u b, hsym u a]; exact (hMtb u hua hub).symm
          · rw [show σ v = v from Equiv.swap_apply_of_ne_of_ne hva hvb]
  have hry_inv := hrow_eq s.rYes hs.hrYes_sym hryM hryD
  have hrn_inv := hrow_eq s.rNo hs.hrNo_sym hrnM hrnD
  have hfn_inv : ∀ (f : Fin 12 → Nat), f a = f b → ∀ v : Fin 12, f v = f (σ v) := by
    intro f hfab v
    by_cases hva : v = a
    · subst hva; simp [σ, hfab]
    · by_cases hvb : v = b
      · subst hvb; simp [σ, hfab]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hva hvb]
  have hcap_tb : s.cap8.testBit a.val = s.cap8.testBit b.val := by
    have := congrArg (fun n => n.testBit 0) hcapE
    simpa [Nat.testBit_and, Nat.testBit_shiftRight] using this
  have haNbr_zero : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true → u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b := by
    intro u v huv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; subst h; rw [han.1, Nat.zero_testBit] at huv; exact Bool.noConfusion huv
    · intro h; subst h; rw [han.2, Nat.zero_testBit] at huv; exact Bool.noConfusion huv
    · intro h; subst h; rw [hs.haNbr_sym, han.1, Nat.zero_testBit] at huv; exact Bool.noConfusion huv
    · intro h; subst h; rw [hs.haNbr_sym, han.2, Nat.zero_testBit] at huv; exact Bool.noConfusion huv
  refine
    { hA := hs.hA
      hmin := hs.hmin
      hr5 := hs.hr5
      hno3 := hs.hno3
      hs_m := hs.hs_m
      hrYes := fun u v huv => by
        rw [hry_inv u v] at huv; exact hs.hrYes (σ u) (σ v) huv
      hrNo := fun u v huv => by
        rw [hrn_inv u v] at huv; exact hs.hrNo (σ u) (σ v) huv
      hrYes_sym := hs.hrYes_sym
      hrNo_sym := hs.hrNo_sym
      hrNo_diag := hs.hrNo_diag
      huYes := fun v j hvj => by
        rw [hfn_inv (fun x => get7 s.uYes x.val) huyE v] at hvj; exact hs.huYes (σ v) j hvj
      huNo := fun v j hvj => by
        rw [hfn_inv (fun x => get7 s.uNo x.val) hunE v] at hvj; exact hs.huNo (σ v) j hvj
      hrdLo := fun v => by
        rw [hfn_inv (fun x => get3 s.rdLo x.val) hrlE v]; exact hs.hrdLo (σ v)
      hrdHi := fun v => by
        rw [hfn_inv (fun x => get3 s.rdHi x.val) hrhE v]; exact hs.hrdHi (σ v)
      haMask := fun v j hvj => by
        have hEq : get7 s.aMask a.val = get7 s.aMask b.val := by rw [hama.1, hama.2]
        rw [hfn_inv (fun x => get7 s.aMask x.val) hEq v] at hvj; exact hs.haMask (σ v) j hvj
      haMask_edge := fun v j hvj => by
        have hne_v : v ≠ a ∧ v ≠ b := ⟨fun h => by subst h; rw [hama.1, Nat.zero_testBit] at hvj; exact Bool.noConfusion hvj,
          fun h => by subst h; rw [hama.2, Nat.zero_testBit] at hvj; exact Bool.noConfusion hvj⟩
        obtain ⟨u, huj, hmem⟩ := hs.haMask_edge v j hvj
        have hne_u : u ≠ a ∧ u ≠ b := ⟨fun h => by subst h; rw [hama.1, Nat.zero_testBit] at huj; exact Bool.noConfusion huj,
          fun h => by subst h; rw [hama.2, Nat.zero_testBit] at huj; exact Bool.noConfusion huj⟩
        refine ⟨u, huj, ?_⟩
        change (({vmap (σ v), vmap (σ u)} : B), cmap j) ∈ A
        rw [Equiv.swap_apply_of_ne_of_ne hne_v.1 hne_v.2, Equiv.swap_apply_of_ne_of_ne hne_u.1 hne_u.2]
        exact hmem
      haNbr := fun u v huv => by
        obtain ⟨hua, hub, hva, hvb⟩ := haNbr_zero u v huv
        have h1 : σ u = u := Equiv.swap_apply_of_ne_of_ne hua hub
        have h2 : σ v = v := Equiv.swap_apply_of_ne_of_ne hva hvb
        change ({vmap (σ u), vmap (σ v)} : B) ∈ A.image Prod.fst
        rw [h1, h2]; exact hs.haNbr u v huv
      haNbr_aMask := fun u v huv => by
        obtain ⟨hua, hub, hva, hvb⟩ := haNbr_zero u v huv
        have h1 : σ u = u := Equiv.swap_apply_of_ne_of_ne hua hub
        have h2 : σ v = v := Equiv.swap_apply_of_ne_of_ne hva hvb
        obtain ⟨j, hjm, hjA⟩ := hs.haNbr_aMask u v huv
        refine ⟨j, hjm, ?_⟩
        change (({vmap (σ u), vmap (σ v)} : B), cmap j) ∈ A
        rw [h1, h2]; exact hjA
      haNbr_sym := hs.haNbr_sym
      hacCnt_eq := hs.hacCnt_eq
      hcap8 := fun v hv => by
        have hv' : s.cap8.testBit (σ v).val = true := by
          by_cases hva : v = a
          · subst hva; simp [σ, ← hcap_tb, hv]
          · by_cases hvb : v = b
            · subst hvb; simp [σ, hcap_tb, hv]
            · rwa [show σ v = v from Equiv.swap_apply_of_ne_of_ne hva hvb]
        exact hs.hcap8 (σ v) hv'
      haEdges := fun e he => by
        obtain ⟨hu, hv, hc', hmem, hnb⟩ := hs.haEdges e he
        obtain ⟨hua, hub, hva, hvb⟩ := haNbr_zero ⟨e.1, hu⟩ ⟨e.2.1, hv⟩ hnb
        refine ⟨hu, hv, hc', ?_, hnb⟩
        change ({vmap (σ ⟨e.1, hu⟩), vmap (σ ⟨e.2.1, hv⟩)}, cmap ⟨e.2.2, hc'⟩) ∈ A
        rw [Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_of_ne_of_ne hva hvb]
        exact hmem
      hcyc_edge := fun k hk => by
        have hk1 : (k.val + 1) % m < m := Nat.mod_lt _ (by omega)
        change ({vmap (σ k), vmap (σ ⟨(k.val + 1) % m, by omega⟩)} : B) ∈ remaining M A
        rw [hσ_fix k hk, hσ_fix ⟨(k.val + 1) % m, by omega⟩ hk1]
        exact hs.hcyc_edge k hk
      hcyc_rdeg := fun k hk => by
        change rdeg M A (vmap (σ k)) = 5
        rw [hσ_fix k hk]; exact hs.hcyc_rdeg k hk
      hcyc_out := by
        have hbij : ∑ w ∈ (univ : Finset (Fin 12)).filter (fun w => m ≤ w.val),
              ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap (σ w), vmap (σ k)} : B) ∈ remaining M A).card =
            ∑ w ∈ (univ : Finset (Fin 12)).filter (fun w => m ≤ w.val),
              ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card := by
          refine sum_bij (fun w _ => σ w) ?_ ?_ ?_ ?_
          · intro w hw
            simp only [mem_filter, mem_univ, true_and] at hw ⊢
            by_cases hwa : w = a
            · subst hwa; simp [σ, hbm]
            · by_cases hwb : w = b
              · subst hwb; simp [σ, ham]
              · rw [Equiv.swap_apply_of_ne_of_ne hwa hwb]; exact hw
          · intro w1 _ w2 _ h; exact σ.injective h
          · intro w hw
            refine ⟨σ w, ?_, σ.apply_symm_apply w⟩
            simp only [mem_filter, mem_univ, true_and] at hw ⊢
            by_cases hwa : w = a
            · subst hwa; simp [σ, hbm]
            · by_cases hwb : w = b
              · subst hwb; simp [σ, ham]
              · rw [Equiv.swap_apply_of_ne_of_ne hwa hwb]; exact hw
          · intro w _
            congr 1; ext k; simp only [mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hk, hr⟩; rw [hσ_fix k hk] at hr; exact ⟨hk, hr⟩
            · rintro ⟨hk, hr⟩; rw [hσ_fix k hk]; exact ⟨hk, hr⟩
        exact hbij.trans hs.hcyc_out }

-- ============================================================
-- Soundness of tvExtract (unique triple T_v when pd = 9, td = 1)
-- ============================================================

lemma tvExtract_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {v : Fin 12} {x y cMask : Nat}
    (htv : tvExtract s v.val = some (x, y, cMask)) :
    ∃ (hx : x < 12) (hy : y < 12) (j : Fin 7),
      cMask = 1 <<< j.val ∧
      ({vmap ⟨x, hx⟩, vmap ⟨y, hy⟩} : B) ∉ remaining M A ∧
      ({vmap ⟨x, hx⟩, vmap ⟨y, hy⟩} : B) ∉ A.image Prod.fst ∧
      cmap j ∈ used c A (vmap ⟨x, hx⟩) ∧
      cmap j ∈ used c A (vmap ⟨y, hy⟩) ∧
      cmap j ∉ pc A (vmap ⟨x, hx⟩) ∧
      cmap j ∉ pc A (vmap ⟨y, hy⟩) := by
  unfold tvExtract at htv
  dsimp only at htv
  set ryv := get12 s.rYes v.val
  set anv := get12 s.aNbr v.val
  set uyv := get7 s.uYes v.val
  set amv := get7 s.aMask v.val
  set vbit := 1 <<< v.val
  split_ifs at htv with h1 h2 h3 h4 h5 h6
  simp only [Option.some.injEq, Prod.mk.injEq] at htv
  obtain ⟨hx_def, hy_def, hcM_def⟩ := htv
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not, decide_eq_true_eq, not_le] at h1 h2 h3 h4 h5 h6
  obtain ⟨⟨hrl5, huy5⟩, hac4⟩ := h1
  obtain ⟨hry5, han4⟩ := h2
  obtain ⟨⟨hry_v, han_v⟩, hry_an⟩ := h3
  obtain ⟨ham4, ham_sub⟩ := h4
  obtain ⟨⟨hx12, hy12⟩, hc1⟩ := h6
  rw [hx_def] at hx12 hy_def hy12
  rw [hy_def] at hy12
  have hrdeg5 : rdeg M A (vmap v) = 5 := le_antisymm (hs.hr5 (vmap v)) (hrl5 ▸ hs.hrdLo v)
  have hused5 : (used c A (vmap v)).card = 5 := by
    have hlo := hs.uy_le_used v
    have hhi := rdeg_add_used_le_ten hM hc hs.hA (vmap v)
    dsimp only [uyv] at huy5
    omega
  have hac_eq4 : ac A (vmap v) = 4 := by
    have hlo := hs.hacCnt v
    have hsp := residual_split hs.hA (vmap v)
    have hpd := pd_le_nine hM (vmap v)
    omega
  have htd1 : td M (vmap v) = 1 := by
    have hu := used_card hc hs.hA (vmap v)
    omega
  have hpd9 : pd M (vmap v) = 9 := by
    have hsp := residual_split hs.hA (vmap v)
    omega
  -- Find unique color j in cMask = uyv - amv
  have hcMask_lt : uyv - amv < 128 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (get7_lt s.uYes v.val)
  have hcMask_card : (univ.filter fun j : Fin 7 => (uyv - amv).testBit j.val = true).card = 1 := by
    rw [← popc7_eq_card hcMask_lt]; exact hc1
  obtain ⟨j, hj_eq⟩ := card_eq_one.mp hcMask_card
  have hj_tb : ∀ k : Fin 7, (uyv - amv).testBit k.val = decide (k = j) := by
    intro k
    have hmem : k ∈ univ.filter (fun k' : Fin 7 => (uyv - amv).testBit k'.val = true) ↔ k = j := by
      rw [hj_eq, mem_singleton]
    simp only [mem_filter, mem_univ, true_and] at hmem
    by_cases hkj : k = j
    · subst hkj; simp [hmem.mpr rfl]
    · simp [hkj, Bool.eq_false_iff.mpr (fun h => hkj (hmem.mp h))]
  have hcMask_eq : uyv - amv = 1 <<< j.val := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_one_shiftLeft]
    by_cases hk : k < 7
    · rw [hj_tb ⟨k, hk⟩]; simp [Fin.ext_iff, eq_comm]
    · have hk7 : 7 ≤ k := Nat.not_lt.mp hk
      have h1' : (uyv - amv).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show uyv - amv < 2 ^ 7 by omega) (Nat.pow_le_pow_right (by omega) hk7))
      rw [h1']; simp [show j.val ≠ k by omega]
  -- Show cmap j ∈ tc c (vmap v)
  have hj_uy : uyv.testBit j.val = true := by
    have h := testBit_sub_of_and_eq_128 (get7_lt s.uYes v.val) (get7_lt s.aMask v.val) (Nat.and_comm uyv amv ▸ ham_sub) j.val j.isLt
    rw [hj_tb j] at h; simp only [decide_true] at h
    exact (Bool.and_eq_true _ _ |>.mp h.symm).1
  have hj_not_am : amv.testBit j.val = false := by
    have h := testBit_sub_of_and_eq_128 (get7_lt s.uYes v.val) (get7_lt s.aMask v.val) (Nat.and_comm uyv amv ▸ ham_sub) j.val j.isLt
    rw [hj_tb j] at h; simp only [decide_true] at h
    simpa using (Bool.and_eq_true _ _ |>.mp h.symm).2
  have hpc_eq_am : pc A (vmap v) = (univ.filter fun k : Fin 7 => amv.testBit k.val = true).image cmap := by
    refine (eq_of_subset_of_card_le (fun col hcol => ?_) ?_).symm
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hcol
      exact hs.haMask v k (mem_filter.mp hk).2
    · rw [card_image_of_injective _ cmap.injective, ← popc7_eq_card (get7_lt s.aMask v.val), ham4]
      have hpc_card : (pc A (vmap v)).card = ac A (vmap v) := by
        unfold pc
        exact card_image_of_injOn fun a ha b hb he => by
          by_contra hn
          exact disjoint_left.mp ((hs.hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
            (mem_filter.mp ha).2 (mem_filter.mp hb).2
      omega
  have hj_not_pc : cmap j ∉ pc A (vmap v) := by
    rw [hpc_eq_am]; rintro h
    obtain ⟨k, hk, hkj⟩ := mem_image.mp h
    have := cmap.injective hkj; subst this
    rw [(mem_filter.mp hk).2] at hj_not_am; exact Bool.noConfusion hj_not_am
  have hj_tc : cmap j ∈ tc c (vmap v) := by
    rcases mem_union.mp (hs.huYes v j hj_uy) with h | h
    · exact h
    · exact (hj_not_pc h).elim
  obtain ⟨T, hvT, hTj⟩ := mem_tc.mp hj_tc
  -- T is a triple of size 3!
  have hT3 : T.1.card = 3 := by
    have hTge3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    have hTL : T.1 ∈ L := QuadCore.subset hM (mem_filter.mp T.2).1
    have hTle4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 hTL
    by_contra hne3
    have hT4 : T.1.card = 4 := by omega
    have hqd1 : 1 ≤ quadDegree L (vmap v) := card_pos.mpr ⟨T.1, mem_filter.mpr ⟨hTL, hT4, hvT⟩⟩
    have hld1 : 1 ≤ largeDegree L (vmap v) := card_pos.mpr ⟨T.1, mem_filter.mpr ⟨hTL, hTge3, hvT⟩⟩
    have hvb := QuadCore.vertexBudget hM (vmap v)
    rw [← pd_eq_pairDegree] at hvb
    omega
  -- Show T.1 \ {vmap v} = {vmap x, vmap y}!
  set usedV := ryv ||| anv ||| vbit
  have husedV_lt : usedV < 4096 := by
    refine or_lt_4096 (or_lt_4096 (get12_lt s.rYes v.val) (get12_lt s.aNbr v.val)) ?_
    dsimp only [vbit]; rw [Nat.shiftLeft_eq, one_mul]
    exact (Nat.pow_le_pow_right (by omega) (by omega : v.val ≤ 11)).trans_lt (by decide)
  set rem := 0xfff - usedV
  have hrem_lt : rem < 4096 := sub_lt_4096 usedV
  have hx_tb : rem.testBit x = true := by
    rw [← hx_def]; exact (ctz12_spec hrem_lt (by intro h; rw [h] at h5; simp [popc12] at h5)).2
  have hrem2_lt : rem - (1 <<< x) < 4096 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrem_lt
  have hrem2_ne : rem - (1 <<< x) ≠ 0 := by
    intro hz
    have hpop : popc12 rem = 1 := by
      have hle : 1 <<< x ≤ rem := by
        rw [Nat.shiftLeft_eq, one_mul]
        by_contra! hlt; have := Nat.testBit_lt_two_pow hlt; rw [this] at hx_tb; exact Bool.noConfusion hx_tb
      have hreq : rem = 1 <<< x := by omega
      rw [hreq, popc12_eq_card (by rw [← hreq]; exact hrem_lt)]
      have heq : (univ.filter fun w : Fin 12 => (1 <<< x).testBit w.val = true) = {⟨x, hx12⟩} := by
        ext w; simp only [mem_filter, mem_univ, true_and, mem_singleton, testBit_one_shiftLeft, Fin.ext_iff, decide_eq_true_eq]
        exact eq_comm
      rw [heq, card_singleton]
    omega
  have hy_tb2 : (rem - (1 <<< x)).testBit y = true := by
    rw [← hy_def]; exact (ctz12_spec hrem2_lt hrem2_ne).2
  have hxy_ne : y ≠ x := by
    intro h; subst h
    have := testBit_sub_two_pow hx_tb y
    rw [if_pos rfl] at this
    rw [Nat.shiftLeft_eq, one_mul] at hy_tb2
    rw [this] at hy_tb2; exact Bool.noConfusion hy_tb2
  have hy_tb : rem.testBit y = true := by
    have := testBit_sub_two_pow hx_tb y
    rw [if_neg hxy_ne] at this
    rw [Nat.shiftLeft_eq, one_mul] at hy_tb2
    exact this ▸ hy_tb2
  have hrem_set : (univ.filter fun w : Fin 12 => rem.testBit w.val = true) = {⟨x, hx12⟩, ⟨y, hy12⟩} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_filter.mpr ⟨mem_univ _, hx_tb⟩
      · rw [mem_singleton.mp hw]; exact mem_filter.mpr ⟨mem_univ _, hy_tb⟩
    · rw [← popc12_eq_card hrem_lt, h5, card_pair (fun h => hxy_ne (congrArg Fin.val h).symm)]
  -- Every z ∈ T.1 \ {vmap v} has vmap.symm z in rem!
  have hT_sub_rem : T.1.erase (vmap v) ⊆ {vmap ⟨x, hx12⟩, vmap ⟨y, hy12⟩} := by
    intro z hz
    obtain ⟨hzne, hzT⟩ := mem_erase.mp hz
    let w : Fin 12 := vmap.symm z
    have hzw : vmap w = z := vmap.apply_symm_apply z
    have hw_ne_v : w ≠ v := fun h => hzne (by rw [← hzw, h])
    have hw_not_pair : ({vmap v, vmap w} : B) ∉ Pairs M := by
      intro hp
      have hpM : ({vmap v, vmap w} : B) ∈ M := (mem_filter.mp hp).1
      have hTM : T.1 ∈ M := (mem_filter.mp T.2).1
      have hneT : ({vmap v, vmap w} : B) ≠ T.1 := by
        intro h; have h2 : ({vmap v, vmap w} : B).card = 2 := (mem_filter.mp hp).2
        rw [h, hT3] at h2; omega
      have hlin := QuadFrame.linear hL _ (QuadCore.subset hM hpM) _ (QuadCore.subset hM hTM) hneT
      have h2sub : ({vmap v, vmap w} : B) ⊆ ({vmap v, vmap w} : B) ∩ T.1 := by
        intro q hq
        refine mem_inter.mpr ⟨hq, ?_⟩
        rcases mem_insert.mp hq with rfl | hq
        · exact hvT
        · rw [mem_singleton.mp hq, hzw]; exact hzT
      have h2card : ({vmap v, vmap w} : B).card = 2 := (mem_filter.mp hp).2
      have := card_le_card h2sub
      omega
    have hw_rem : rem.testBit w.val = true := by
      rw [testBit_compl12 husedV_lt w.isLt, Bool.not_eq_true']
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft]
      have h1' : ryv.testBit w.val = false := Bool.eq_false_iff.mpr fun h =>
        hw_not_pair (mem_sdiff.mp (hs.hrYes v w h)).1
      have h2' : anv.testBit w.val = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨p, hpA, hpe⟩ := mem_image.mp (hs.haNbr v w h)
        exact hw_not_pair (hpe ▸ (hs.hA.1 p hpA).1)
      have h3' : decide (v.val = w.val) = false := decide_eq_false (fun h => hw_ne_v (Fin.ext h.symm))
      simp [h1', h2', h3']
    have hw_in : w ∈ ({⟨x, hx12⟩, ⟨y, hy12⟩} : Finset (Fin 12)) := by
      rw [← hrem_set]; exact mem_filter.mpr ⟨mem_univ _, hw_rem⟩
    rcases mem_insert.mp hw_in with h | h
    · rw [← hzw, h]; simp
    · rw [← hzw, mem_singleton.mp h]; simp
  have hT_eq : T.1.erase (vmap v) = {vmap ⟨x, hx12⟩, vmap ⟨y, hy12⟩} := by
    refine eq_of_subset_of_card_le hT_sub_rem ?_
    rw [card_erase_of_mem hvT, hT3, card_pair (fun h => hxy_ne (congrArg Fin.val (vmap.injective h)).symm)]
  have hxT : vmap ⟨x, hx12⟩ ∈ T.1 := mem_of_mem_erase (hT_eq.symm ▸ (by simp : vmap ⟨x, hx12⟩ ∈ ({vmap ⟨x, hx12⟩, vmap ⟨y, hy12⟩} : B)))
  have hyT : vmap ⟨y, hy12⟩ ∈ T.1 := mem_of_mem_erase (hT_eq.symm ▸ (by simp : vmap ⟨y, hy12⟩ ∈ ({vmap ⟨x, hx12⟩, vmap ⟨y, hy12⟩} : B)))
  have hxy_not_pair : ({vmap ⟨x, hx12⟩, vmap ⟨y, hy12⟩} : B) ∉ Pairs M := by
    intro hp
    have hpM : ({vmap ⟨x, hx12⟩, vmap ⟨y, hy12⟩} : B) ∈ M := (mem_filter.mp hp).1
    have hTM : T.1 ∈ M := (mem_filter.mp T.2).1
    have hneT : ({vmap ⟨x, hx12⟩, vmap ⟨y, hy12⟩} : B) ≠ T.1 := by
      intro h; have h2 := (mem_filter.mp hp).2; rw [h, hT3] at h2; omega
    have hlin := QuadFrame.linear hL _ (QuadCore.subset hM hpM) _ (QuadCore.subset hM hTM) hneT
    have h2sub : ({vmap ⟨x, hx12⟩, vmap ⟨y, hy12⟩} : B) ⊆ ({vmap ⟨x, hx12⟩, vmap ⟨y, hy12⟩} : B) ∩ T.1 := by
      intro q hq
      refine mem_inter.mpr ⟨hq, ?_⟩
      rcases mem_insert.mp hq with rfl | hq
      · exact hxT
      · rw [mem_singleton.mp hq]; exact hyT
    have h2card := (mem_filter.mp hp).2
    have := card_le_card h2sub
    omega
  refine ⟨hx12, hy12, j, hcM_def ▸ hcMask_eq,
    fun h => hxy_not_pair (mem_sdiff.mp h).1,
    fun h => by obtain ⟨p, hpA, hpe⟩ := mem_image.mp h; exact hxy_not_pair (hpe ▸ (hs.hA.1 p hpA).1),
    mem_union_left _ (mem_tc.mpr ⟨T, hxT, hTj⟩),
    mem_union_left _ (mem_tc.mpr ⟨T, hyT, hTj⟩),
    fun h => by
      obtain ⟨p, hpA, hxp, hpj⟩ := mem_pc.mp h
      exact disjoint_left.mp ((hs.hA.1 p hpA).2 T (hTj.trans hpj.symm)) hxT hxp,
    fun h => by
      obtain ⟨p, hpA, hyp, hpj⟩ := mem_pc.mp h
      exact disjoint_left.mp ((hs.hA.1 p hpA).2 T (hTj.trans hpj.symm)) hyT hyp⟩

-- ============================================================
-- Soundness of checkDualDC (linear dual bound on W)
-- ============================================================

lemma foldValidFast_sound {α : Type*} {cc : CycCache} {free rdLoW rdHiW sCapW uNoW ryW : Nat}
    {step : Nat → Nat → Nat → α → α} {P : α → Prop}
    {Tstar dstar ustar : Nat}
    (hstep_pres : ∀ T d c a, P a → P (step T d c a))
    (hstep_hit : ∀ a, P (step Tstar dstar (max rdLoW (dstar + ryW) + popc7 ustar) a)) :
    ∀ (k T0 d0 u0 : Nat) (acc : α),
      (∀ i, k ≤ i → Tstar.testBit i = T0.testBit i) →
      (∀ i < k, T0.testBit i = true → Tstar.testBit i = true) →
      (∀ i < k, T0.testBit i = false → Tstar.testBit i = true → free.testBit i = true) →
      (∀ i, Tstar.testBit i = false → T0.testBit i = false) →
      (d0 + (univ.filter fun i : Fin k => T0.testBit i.val = false ∧ Tstar.testBit i.val = true).card = dstar) →
      (∀ j, ustar.testBit j = (u0.testBit j || decide (∃ i < k, T0.testBit i = false ∧ Tstar.testBit i = true ∧ (cc.un i).testBit j = true))) →
      (ustar &&& uNoW) = 0 →
      max rdLoW (dstar + ryW) ≤ (if hasCycEdge cc.m Tstar then min rdHiW 4 else rdHiW) →
      max rdLoW (dstar + ryW) + popc7 ustar ≤ sCapW →
      okPairFast cc sCapW Tstar ustar (max rdLoW (dstar + ryW)) = true →
      u0 < 128 → ustar < 128 → (∀ i < k, cc.un i < 128) →
      P (foldValidFast cc free rdLoW rdHiW sCapW uNoW ryW step k T0 d0 u0 acc) := by
  intro k
  induction k with
  | zero =>
    intro T0 d0 u0 acc hge _ _ _ hd hu _ hle1 hle2 hok hu0 hust _
    have hTeq : T0 = Tstar := Nat.eq_of_testBit_eq fun i => (hge i (Nat.zero_le i)).symm
    have hdeq : d0 = dstar := by simpa using hd
    have hueq : u0 = ustar := Nat.eq_of_testBit_eq fun j => by
      have := hu j; simp at this; exact this.symm
    subst hTeq; subst hdeq; subst hueq
    unfold foldValidFast
    have h1 : ¬ (max rdLoW (d0 + ryW) > if hasCycEdge cc.m T0 then min rdHiW 4 else rdHiW) := by omega
    have h2 : ¬ (max rdLoW (d0 + ryW) + popc7 u0 > sCapW) := by omega
    simp only [h1, h2, hok, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    exact hstep_hit acc
  | succ k ih =>
    intro T0 d0 u0 acc hge hsub hfree hzero hd hu hdisj hle1 hle2 hok hu0 hust hun_lt
    -- Helper: foldValidFast preserves P!
    have hpres : ∀ (n T d u : Nat) (a : α), P a → P (foldValidFast cc free rdLoW rdHiW sCapW uNoW ryW step n T d u a) := by
      intro n
      induction n with
      | zero =>
        intro T d u a ha; unfold foldValidFast; dsimp only
        split_ifs <;> first | exact ha | exact hstep_pres _ _ _ _ ha
      | succ n ihn =>
        intro T d u a ha; unfold foldValidFast; dsimp only
        split_ifs <;> first | exact ihn _ _ _ _ ha | exact ihn _ _ _ _ (ihn _ _ _ _ ha)
    unfold foldValidFast; dsimp only
    rw [bne_zero_and_shiftLeft, bne_zero_and_shiftLeft]
    by_cases hT0k : T0.testBit k = true
    · rw [if_pos hT0k]
      have hTsk : Tstar.testBit k = true := hsub k (Nat.lt_succ_self k) hT0k
      refine ih T0 d0 u0 acc ?_ ?_ ?_ hzero ?_ ?_ hdisj hle1 hle2 hok hu0 hust (fun i hi => hun_lt i (by omega))
      · intro i hi; by_cases hik : i = k
        · subst hik; rw [hTsk, hT0k]
        · exact hge i (by omega)
      · intro i hi; exact hsub i (by omega)
      · intro i hi; exact hfree i (by omega)
      · rw [← hd]; congr 1
        refine card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          have hne : i.val ≠ k := fun h => by rw [h, hT0k] at hi; exact Bool.noConfusion hi.1
          exact ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, Fin.ext rfl⟩
      · intro j; rw [hu j]; congr 1; simp only [decide_eq_decide]
        constructor
        · rintro ⟨i, hik, h1, h2, h3⟩
          have hne : i ≠ k := fun h => by subst h; rw [hT0k] at h1; exact Bool.noConfusion h1
          exact ⟨i, by omega, h1, h2, h3⟩
        · rintro ⟨i, hik, h1, h2, h3⟩; exact ⟨i, by omega, h1, h2, h3⟩
    · have hT0kf : T0.testBit k = false := Bool.eq_false_iff.mpr hT0k
      rw [if_neg (by simp [hT0kf])]
      by_cases hTsk : Tstar.testBit k = true
      · have hfk : free.testBit k = true := hfree k (Nat.lt_succ_self k) hT0kf hTsk
        rw [if_pos hfk]
        set uNext := u0 ||| cc.un k
        have huNext_lt : uNext < 128 := or_lt_128 hu0 (hun_lt k (Nat.lt_succ_self k))
        have huNext_sub : ∀ j, uNext.testBit j = true → ustar.testBit j = true := by
          intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          rw [hu j, Bool.or_eq_true]
          rcases hj with h | h
          · exact Or.inl h
          · exact Or.inr (decide_eq_true ⟨k, Nat.lt_succ_self k, hT0kf, hTsk, h⟩)
        have hdisj_next : (uNext &&& uNoW) = 0 := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hj : uNext.testBit j = true
          · have hst := huNext_sub j hj
            have hz := congrArg (fun n => n.testBit j) hdisj
            rw [Nat.testBit_and, Nat.zero_testBit, hst, Bool.true_and] at hz
            simp [hz]
          · simp [Bool.eq_false_iff.mpr hj]
        have hd_le_star : d0 + 1 ≤ dstar := by
          have hmem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈
              univ.filter (fun i : Fin (k + 1) => T0.testBit i.val = false ∧ Tstar.testBit i.val = true) :=
            mem_filter.mpr ⟨mem_univ _, hT0kf, hTsk⟩
          have hpos : 1 ≤ (univ.filter fun i : Fin (k + 1) => T0.testBit i.val = false ∧ Tstar.testBit i.val = true).card :=
            card_pos.mpr ⟨_, hmem⟩
          omega
        have hpop_le : popc7 uNext ≤ popc7 ustar := by
          rw [popc7_eq_card huNext_lt, popc7_eq_card hust]
          exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, huNext_sub j.val (mem_filter.mp hj).2⟩
        have hrdHi_ge : d0 + 1 + ryW ≤ rdHiW := by
          have : (if hasCycEdge cc.m Tstar then min rdHiW 4 else rdHiW) ≤ rdHiW := by split_ifs <;> omega
          omega
        have hcap_le : max rdLoW (d0 + 1 + ryW) + popc7 uNext ≤ sCapW := by omega
        have hcond_f : ((uNext &&& uNoW) != 0 || d0 + 1 + ryW > rdHiW || max rdLoW (d0 + 1 + ryW) + popc7 uNext > sCapW) = false := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_lt]
          exact ⟨⟨hdisj_next, hrdHi_ge⟩, hcap_le⟩
        rw [if_neg (by simp [hcond_f])]
        refine ih (T0 ||| (1 <<< k)) (d0 + 1) uNext _ ?_ ?_ ?_ ?_ ?_ ?_ hdisj hle1 hle2 hok huNext_lt hust (fun i hi => hun_lt i (by omega))
        · intro i hi; rw [Nat.testBit_or, testBit_one_shiftLeft]
          by_cases hik : i = k
          · subst hik; simp [hTsk]
          · simp [Ne.symm hik, hge i (by omega)]
        · intro i hi htb; rw [Nat.testBit_or, testBit_one_shiftLeft] at htb
          have hne : k ≠ i := by omega
          simp [hne] at htb; exact hsub i (by omega) htb
        · intro i hi h1 h2; rw [Nat.testBit_or, testBit_one_shiftLeft] at h1
          have hne : k ≠ i := by omega
          simp [hne] at h1; exact hfree i (by omega) h1 h2
        · intro i hi; rw [Nat.testBit_or, testBit_one_shiftLeft]
          have hne : k ≠ i := fun h => by subst h; rw [hTsk] at hi; exact Bool.noConfusion hi
          simp [hne, hzero i hi]
        · have hcard : (univ.filter fun i : Fin (k + 1) => T0.testBit i.val = false ∧ Tstar.testBit i.val = true).card =
              (univ.filter fun i : Fin k => (T0 ||| (1 <<< k)).testBit i.val = false ∧ Tstar.testBit i.val = true).card + 1 := by
            have hk_in : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈
                univ.filter (fun i : Fin (k + 1) => T0.testBit i.val = false ∧ Tstar.testBit i.val = true) :=
              mem_filter.mpr ⟨mem_univ _, hT0kf, hTsk⟩
            rw [← card_erase_add_one hk_in]
            congr 1
            refine card_bij (fun i _ => ⟨i.val, by
              have hne : i ≠ ⟨k, Nat.lt_succ_self k⟩ := (mem_erase.mp ‹_›).1
              have hik : i.val ≠ k := fun h => hne (Fin.ext h)
              have := i.isLt; omega⟩) ?_ ?_ ?_
            · intro i hi
              obtain ⟨hne, hf⟩ := mem_erase.mp hi
              have hkv : i.val ≠ k := fun h => hne (Fin.ext h)
              simp only [mem_filter, mem_univ, true_and] at hf ⊢
              rw [Nat.testBit_or, testBit_one_shiftLeft]
              simp [Ne.symm hkv, hf.1, hf.2]
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi
              simp only [mem_filter, mem_univ, true_and] at hi
              have hne : k ≠ i.val := by omega
              rw [Nat.testBit_or, testBit_one_shiftLeft] at hi
              simp [hne] at hi
              exact ⟨⟨i.val, by omega⟩, mem_erase.mpr ⟨fun h => hne (congrArg Fin.val h).symm,
                mem_filter.mpr ⟨mem_univ _, hi.1, hi.2⟩⟩, Fin.ext rfl⟩
          omega
        · intro j; rw [hu j]; simp only [uNext, Nat.testBit_or]
          by_cases h1 : u0.testBit j = true
          · simp [h1]
          · have h1f := Bool.eq_false_iff.mpr h1
            simp only [h1f, Bool.false_or]
            by_cases h2 : (cc.un k).testBit j = true
            · simp only [h2, Bool.true_or, decide_eq_true_eq]
              exact ⟨k, Nat.lt_succ_self k, hT0kf, hTsk, h2⟩
            · have h2f := Bool.eq_false_iff.mpr h2
              simp only [h2f, Bool.false_or, decide_eq_decide]
              constructor
              · rintro ⟨i, hik, hi1, hi2, hi3⟩
                have hne : i ≠ k := fun h => by subst h; rw [hi3] at h2f; exact Bool.noConfusion h2f
                refine ⟨i, by omega, ?_, hi2, hi3⟩
                rw [testBit_one_shiftLeft]; simp [Ne.symm hne, hi1]
              · rintro ⟨i, hik, hi1, hi2, hi3⟩
                rw [testBit_one_shiftLeft] at hi1
                have hne : k ≠ i := by omega
                simp [hne] at hi1
                exact ⟨i, by omega, hi1, hi2, hi3⟩
      · have hTskf : Tstar.testBit k = false := Bool.eq_false_iff.mpr hTsk
        have hP1 : P (foldValidFast cc free rdLoW rdHiW sCapW uNoW ryW step k T0 d0 u0 acc) := by
          refine ih T0 d0 u0 acc ?_ ?_ ?_ hzero ?_ ?_ hdisj hle1 hle2 hok hu0 hust (fun i hi => hun_lt i (by omega))
          · intro i hi; by_cases hik : i = k
            · subst hik; rw [hTskf, hT0kf]
            · exact hge i (by omega)
          · intro i hi; exact hsub i (by omega)
          · intro i hi; exact hfree i (by omega)
          · rw [← hd]; congr 1
            refine card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
            · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi
              simp only [mem_filter, mem_univ, true_and] at hi
              have hne : i.val ≠ k := fun h => by rw [h, hTskf] at hi; exact Bool.noConfusion hi.2
              exact ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, Fin.ext rfl⟩
          · intro j; rw [hu j]; congr 1; simp only [decide_eq_decide]
            constructor
            · rintro ⟨i, hik, h1, h2, h3⟩
              have hne : i ≠ k := fun h => by subst h; rw [hTskf] at h2; exact Bool.noConfusion h2
              exact ⟨i, by omega, h1, h2, h3⟩
            · rintro ⟨i, hik, h1, h2, h3⟩; exact ⟨i, by omega, h1, h2, h3⟩
        split_ifs
        · exact hP1
        · exact hpres _ _ _ _ _ hP1
        · exact hP1

lemma computeW_real_T {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) (w : Fin 12) (hwm : m ≤ w.val) :
    let cc := mkCycCache s
    let cMask := (1 <<< m) - 1
    let wp := getWParams s cMask w.val
    let dC := ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card
    let costW := rdeg M A (vmap w) + (used c A (vmap w)).card
    let is9W := if costW ≥ 10 then 1 else 0
    (computeMaxDP cc wp).1 = true ∧ dC ≤ (computeMaxDP cc wp).2 ∧
    ∀ a b : Nat, (computeDualWP cc wp a b).1 = true ∧
      (computeDualWP cc wp a b).2 ≤ 50 + costW + b * is9W - a * dC := by
  intro cc cMask wp dC costW is9W
  have hs_m := hs.hs_m
  -- Build true mask Tstar of C_m neighbors of w!
  let S_C : Finset (Fin 12) := univ.filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A
  let Tstar : Nat := ∑ k ∈ S_C, 2 ^ k.val
  have hTstar_tb : ∀ i : Nat, Tstar.testBit i = decide (∃ k ∈ S_C, k.val = i) := by
    have hgen : ∀ (X : Finset (Fin 12)) (i : Nat), (∑ k ∈ X, 2 ^ k.val).testBit i = decide (∃ k ∈ X, k.val = i) := by
      intro X
      induction X using Finset.induction with
      | empty => intro i; simp
      | @insert a X ha ih =>
        intro i
        have hdisj : (∑ k ∈ X, 2 ^ k.val).testBit a.val = false := by
          rw [ih, decide_eq_false_iff_not]; rintro ⟨k, hkX, hka⟩; exact ha (Fin.ext hka ▸ hkX)
        have hadd_or : 2 ^ a.val + ∑ k ∈ X, 2 ^ k.val = 2 ^ a.val ||| ∑ k ∈ X, 2 ^ k.val := by
          set Sx := ∑ k ∈ X, 2 ^ k.val
          have hor_tb : (2 ^ a.val ||| Sx).testBit a.val = true := by
            rw [Nat.testBit_or, Nat.testBit_two_pow]; simp
          have hsub_eq : (2 ^ a.val ||| Sx) - 2 ^ a.val = Sx := by
            apply Nat.eq_of_testBit_eq; intro x
            rw [testBit_sub_two_pow hor_tb x, Nat.testBit_or, Nat.testBit_two_pow]
            by_cases hx : x = a.val
            · subst hx; simp [hdisj]
            · simp [hx, Ne.symm hx]
          have hle_or : 2 ^ a.val ≤ 2 ^ a.val ||| Sx := by
            by_contra! hlt; have := Nat.testBit_lt_two_pow hlt; rw [this] at hor_tb; exact Bool.noConfusion hor_tb
          omega
        rw [sum_insert ha, hadd_or, Nat.testBit_or, Nat.testBit_two_pow, ih]
        by_cases hai : a.val = i
        · subst hai; simp
        · simp [hai]
    exact hgen S_C
  have hTstar_lt : Tstar < 2 ^ m := by
    have hpow : ∀ i, m ≤ i → Tstar.testBit i = false := fun i hi => by
      rw [hTstar_tb, decide_eq_false_iff_not]; rintro ⟨k, hk, rfl⟩; have := (mem_filter.mp hk).2.1; omega
    by_contra! h
    have hpos : Tstar / 2 ^ m ≠ 0 := by
      intro hz
      have hlt2 := (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by omega : 0 < 2))).mp hz
      omega
    obtain ⟨j, hj⟩ : ∃ j, (Tstar / 2 ^ m).testBit j = true := by
      by_contra! hall
      have hz : Tstar / 2 ^ m = 0 := Nat.eq_of_testBit_eq fun j => by
        rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall j)
      exact hpos hz
    have hitb : Tstar.testBit (m + j) = true := by
      rw [Nat.testBit_div_two_pow] at hj
      rwa [Nat.add_comm] at hj
    rw [hpow (m + j) (by omega)] at hitb; exact Bool.noConfusion hitb
  have hcMask_eq : cMask = 2 ^ m - 1 := by simp [cMask, Nat.shiftLeft_eq]
  have hcMask_lt : cMask < 64 := by rcases hm with rfl | rfl <;> decide
  have hcMask_tb : ∀ i : Nat, cMask.testBit i = decide (i < m) := by
    intro i; rcases hm with rfl | rfl
    · have : cMask = 31 := by decide
      rw [this]; by_cases hi : i < 5
      · interval_cases i <;> decide
      · rw [decide_eq_false hi]
        refine Nat.testBit_lt_two_pow ?_
        calc 31 < 2 ^ 5 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    · have : cMask = 63 := by decide
      rw [this]; by_cases hi : i < 6
      · interval_cases i <;> decide
      · rw [decide_eq_false hi]
        refine Nat.testBit_lt_two_pow ?_
        calc 63 < 2 ^ 6 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
  -- Verify wp.req ⊆ Tstar ⊆ wp.avail
  have hreq_sub_T : ∀ i : Nat, wp.req.testBit i = true → Tstar.testBit i = true := by
    intro i hi
    simp only [wp, getWParams, Nat.testBit_and, hcMask_tb, Bool.and_eq_true, decide_eq_true_eq] at hi
    rw [hTstar_tb, decide_eq_true_eq]
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi.2, hs.hrYes w ⟨i, by omega⟩ hi.1⟩, rfl⟩
  have hT_sub_avail : ∀ i : Nat, Tstar.testBit i = true → wp.avail.testBit i = true := by
    intro i hi
    rw [hTstar_tb, decide_eq_true_eq] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    obtain ⟨hkm, hrwk⟩ := (mem_filter.mp hk).2
    simp only [wp, getWParams, Nat.testBit_and, hcMask_tb, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, hkm⟩
    rw [testBit_compl12 (get12_lt s.rNo w.val) k.isLt, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun h => hs.hrNo w k h hrwk
  have hreq_and_avail : (wp.req &&& wp.avail) = wp.req := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    by_cases h : wp.req.testBit i = true
    · simp [h, hT_sub_avail i (hreq_sub_T i h)]
    · simp [Bool.eq_false_iff.mpr h]
  have hreq_lt128 : wp.req < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (lt_trans hcMask_lt (by omega))
  have havail_lt128 : wp.avail < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (lt_trans hcMask_lt (by omega))
  -- Build ustar = wp.uYesW ||| union_{k in S_C} uNo[k]
  let foldUn : Nat → Nat := Nat.rec 0 fun k acc =>
    if Tstar.testBit k then acc ||| cc.un k else acc
  let ustar : Nat := wp.uYesW ||| foldUn m
  have hcc_un : ∀ i < m, cc.un i = get7 s.uNo i := by
    intro i hi; rcases hm with rfl | rfl <;> interval_cases i <;> rfl
  have hcc_uy : ∀ i < m, cc.uy i = get7 s.uYes i := by
    intro i hi; rcases hm with rfl | rfl <;> interval_cases i <;> rfl
  have hcc_sc : ∀ i < m, cc.sc i = sumCap s i := by
    intro i hi; rcases hm with rfl | rfl <;> interval_cases i <;> rfl
  have hfold_tb : ∀ (n j : Nat),
      (foldUn n).testBit j =
      decide (∃ i < n, Tstar.testBit i = true ∧ (cc.un i).testBit j = true) := by
    intro n
    induction n with
    | zero => intro j; simp [foldUn]
    | succ n ih =>
      intro j
      change (if Tstar.testBit n then foldUn n ||| cc.un n else foldUn n).testBit j = _
      by_cases hTn : Tstar.testBit n = true
      · rw [if_pos hTn, Nat.testBit_or, ih j]
        by_cases hcn : (cc.un n).testBit j = true
        · rw [hcn, Bool.or_true]
          exact (decide_eq_true ⟨n, Nat.lt_succ_self n, hTn, hcn⟩).symm
        · have hcnf := Bool.eq_false_iff.mpr hcn
          rw [hcnf, Bool.or_false]; simp only [decide_eq_decide]
          constructor
          · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
          · rintro ⟨i, hi, h1, h2⟩
            have hne : i ≠ n := fun h => by subst h; rw [h2] at hcnf; exact Bool.noConfusion hcnf
            exact ⟨i, by omega, h1, h2⟩
      · have hTnf := Bool.eq_false_iff.mpr hTn
        rw [if_neg hTn, ih j]; simp only [decide_eq_decide]
        constructor
        · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
        · rintro ⟨i, hi, h1, h2⟩
          have hne : i ≠ n := fun h => by subst h; rw [h1] at hTnf; exact Bool.noConfusion hTnf
          exact ⟨i, by omega, h1, h2⟩
  have hustar_tb : ∀ j : Nat, ustar.testBit j =
      (wp.uYesW.testBit j || decide (∃ k ∈ S_C, (cc.un k.val).testBit j = true)) := by
    intro j
    simp only [ustar, Nat.testBit_or, hfold_tb]
    congr 1; simp only [decide_eq_decide]
    constructor
    · rintro ⟨i, _, hTi, hci⟩
      rw [hTstar_tb, decide_eq_true_eq] at hTi
      obtain ⟨k, hk, hki⟩ := hTi
      exact ⟨k, hk, hki.symm ▸ hci⟩
    · rintro ⟨k, hk, hck⟩
      exact ⟨k.val, (mem_filter.mp hk).2.1, by rw [hTstar_tb, decide_eq_true_eq]; exact ⟨k, hk, rfl⟩, hck⟩
  have hustar_sub_used : ∀ j : Fin 7, ustar.testBit j.val = true → cmap j ∈ used c A (vmap w) := by
    intro j hj
    rw [hustar_tb, Bool.or_eq_true, decide_eq_true_eq] at hj
    rcases hj with h | ⟨k, hk, hkj⟩
    · exact hs.huYes w j h
    · obtain ⟨hkm, hrwk⟩ := (mem_filter.mp hk).2
      rw [hcc_un k.val hkm] at hkj
      have hna := no_add hs.hA hs.hmin hrwk
      have hmem : cmap j ∈ used c A (vmap w) ∪ used c A (vmap k) := hna ▸ mem_univ _
      exact (mem_union.mp hmem).resolve_right (hs.huNo k j hkj)
  have hustar_lt : ustar < 128 := by
    have hfold_lt : ∀ n ≤ m, foldUn n < 128 := by
      intro n
      induction n with
      | zero => intro _; simp [foldUn]
      | succ n ih =>
        intro hnm
        change (if Tstar.testBit n then foldUn n ||| cc.un n else foldUn n) < 128
        split_ifs
        · refine or_lt_128 (ih (by omega)) ?_
          rw [hcc_un n (by omega)]; exact get7_lt s.uNo n
        · exact ih (by omega)
    exact or_lt_128 (get7_lt s.uYes w.val) (hfold_lt m (le_refl m))
  have hpop_ustar : popc7 ustar ≤ (used c A (vmap w)).card := by
    rw [popc7_eq_card hustar_lt]
    have hsub : (univ.filter fun j : Fin 7 => ustar.testBit j.val = true).image cmap ⊆ used c A (vmap w) := by
      intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hustar_sub_used j (mem_filter.mp hj).2
    calc _ = ((univ.filter fun j : Fin 7 => ustar.testBit j.val = true).image cmap).card :=
          (card_image_of_injective _ cmap.injective).symm
      _ ≤ (used c A (vmap w)).card := card_le_card hsub
  have hustar_disj : (ustar &&& wp.uNoW) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j < 7
    · by_cases h1 : ustar.testBit j = true
      · have h2 : wp.uNoW.testBit j = false := Bool.eq_false_iff.mpr fun hu =>
          hs.huNo w ⟨j, hj⟩ hu (hustar_sub_used ⟨j, hj⟩ h1)
        simp [h2]
      · simp [Bool.eq_false_iff.mpr h1]
    · have hj7 : 7 ≤ j := Nat.not_lt.mp hj
      have : ustar.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show ustar < 2 ^ 7 by omega) (Nat.pow_le_pow_right (by omega) hj7))
      simp [this]
  -- Bound dC + ryW <= rdeg M A (vmap w)
  have hdC_add_ryW : dC + wp.ryW ≤ rdeg M A (vmap w) := by
    have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
    rw [show rdeg M A (vmap w) = (nb (remaining M A) (vmap w)).card from (nb_card hrem2 (vmap w)).symm]
    let S_W : Finset (Fin 12) := univ.filter fun u => (get12 s.rYes w.val &&& (0xfff - cMask)).testBit u.val = true
    have hryW_eq : wp.ryW = S_W.card := popc12_eq_card (and_lt_4096 (sub_lt_4096 cMask))
    rw [hryW_eq]
    have hdisj : Disjoint S_C S_W := by
      rw [disjoint_left]; intro u huC huW
      have h1 : u.val < m := (mem_filter.mp huC).2.1
      have h2 := (mem_filter.mp huW).2
      rw [Nat.testBit_and, testBit_compl12 (lt_trans hcMask_lt (by omega)) u.isLt, hcMask_tb, decide_eq_true h1] at h2
      simp at h2
    have hsub : (S_C ∪ S_W).image vmap ⊆ nb (remaining M A) (vmap w) := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hu with h | h
      · exact mem_nb.mpr (mem_filter.mp h).2.2
      · have htb := (mem_filter.mp h).2
        rw [Nat.testBit_and, Bool.and_eq_true] at htb
        exact mem_nb.mpr (hs.hrYes w u htb.1)
    calc dC + S_W.card = (S_C ∪ S_W).card := (card_union_of_disjoint hdisj).symm
      _ = ((S_C ∪ S_W).image vmap).card := (card_image_of_injective _ vmap.injective).symm
      _ ≤ (nb (remaining M A) (vmap w)).card := card_le_card hsub
  have hrdMin_le : max wp.rdLoW (dC + wp.ryW) ≤ rdeg M A (vmap w) :=
    max_le (hs.hrdLo w) hdC_add_ryW
  -- If hasCycEdge m Tstar, then rdeg M A (vmap w) <= 4 (by no_c3!)
  have hcyc_rdeg_le : rdeg M A (vmap w) ≤ if hasCycEdge cc.m Tstar then min wp.rdHiW 4 else wp.rdHiW := by
    split_ifs with he
    · refine le_min (hs.hrdHi w) ?_
      by_contra! hgt
      have h5w : rdeg M A (vmap w) = 5 := le_antisymm (hs.hr5 (vmap w)) hgt
      have hex : ∃ k : Fin 12, k.val < m ∧ Tstar.testBit k.val = true ∧ Tstar.testBit ((k.val + 1) % m) = true := by
        rw [show cc.m = m from hs_m] at he
        rcases hm with rfl | rfl
        · obtain ⟨k, hk1, hk2⟩ := (hasCycEdge_5_iff hTstar_lt).mp he
          exact ⟨⟨k.val, by omega⟩, k.isLt, hk1, hk2⟩
        · obtain ⟨k, hk1, hk2⟩ := (hasCycEdge_6_iff hTstar_lt).mp he
          exact ⟨⟨k.val, by omega⟩, k.isLt, hk1, hk2⟩
      obtain ⟨k, hkm, hk1, hk2⟩ := hex
      let k1 : Fin 12 := ⟨(k.val + 1) % m, by have := Nat.mod_lt (k.val + 1) (by omega : 0 < m); omega⟩
      have hwk : ({vmap w, vmap k} : B) ∈ remaining M A := by
        rw [hTstar_tb, decide_eq_true_eq] at hk1
        obtain ⟨k', hk', heq⟩ := hk1; have : k' = k := Fin.ext heq; subst this; exact (mem_filter.mp hk').2.2
      have hwk1 : ({vmap w, vmap k1} : B) ∈ remaining M A := by
        rw [hTstar_tb, decide_eq_true_eq] at hk2
        obtain ⟨k', hk', heq⟩ := hk2; have : k' = k1 := Fin.ext heq; subst this; exact (mem_filter.mp hk').2.2
      have hkk1 : ({vmap k, vmap k1} : B) ∈ remaining M A := hs.hcyc_edge k hkm
      have hne_wk : w ≠ k := fun h => by subst h; omega
      have hne_wk1 : w ≠ k1 := fun h => by
        have := congrArg Fin.val h; have : k1.val < m := Nat.mod_lt _ (by omega); omega
      have hne_kk1 : k ≠ k1 := fun h => mem_pair_ne (mem_sdiff.mp hkk1).1 (congrArg vmap h)
      let g : Fin 3 → V := ![vmap w, vmap k, vmap k1]
      refine hs.hno3 g ⟨by omega, ?_, ?_, ?_⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
        · exact (hne_wk hab).elim
        · exact (hne_wk1 hab).elim
        · exact (hne_wk hab.symm).elim
        · exact (hne_kk1 hab).elim
        · exact (hne_wk1 hab.symm).elim
        · exact (hne_kk1 hab.symm).elim
      · intro a; fin_cases a
        · exact h5w
        · exact hs.hcyc_rdeg k hkm
        · exact hs.hcyc_rdeg k1 (Nat.mod_lt _ (by omega))
      · intro a b; fin_cases a <;> fin_cases b <;> dsimp only [g]
        · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
        · exact ⟨fun _ => by decide, fun _ => hwk⟩
        · exact ⟨fun _ => by decide, fun _ => hwk1⟩
        · exact ⟨fun _ => by decide, fun _ => E19H4Absorb7Pd9.pair_comm (vmap k) (vmap w) ▸ hwk⟩
        · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
        · exact ⟨fun _ => by decide, fun _ => hkk1⟩
        · exact ⟨fun _ => by decide, fun _ => E19H4Absorb7Pd9.pair_comm (vmap k1) (vmap w) ▸ hwk1⟩
        · exact ⟨fun _ => by decide, fun _ => E19H4Absorb7Pd9.pair_comm (vmap k1) (vmap k) ▸ hkk1⟩
        · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
    · exact hs.hrdHi w
  have hle1 : max wp.rdLoW (dC + wp.ryW) ≤ if hasCycEdge cc.m Tstar then min wp.rdHiW 4 else wp.rdHiW :=
    hrdMin_le.trans hcyc_rdeg_le
  have hcost_le : max wp.rdLoW (dC + wp.ryW) + popc7 ustar ≤ costW := add_le_add hrdMin_le hpop_ustar
  have hle2 : max wp.rdLoW (dC + wp.ryW) + popc7 ustar ≤ wp.sCapW := hcost_le.trans (hs.sumCap_bound w)
  have hok : okPairFast cc wp.sCapW Tstar ustar (max wp.rdLoW (dC + wp.ryW)) = true := by
    have hgo : ∀ k ≤ m, okPairFast.go cc wp.sCapW Tstar ustar (max wp.rdLoW (dC + wp.ryW)) k = true := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkm
        unfold okPairFast.go
        rw [bne_zero_and_shiftLeft]
        split_ifs with hTk hbad
        · exfalso
          rw [hTstar_tb, decide_eq_true_eq] at hTk
          obtain ⟨k', hk', heq⟩ := hTk
          have hk'eq : k' = ⟨k, by omega⟩ := Fin.ext heq; rw [hk'eq] at hk'
          have hrwk := (mem_filter.mp hk').2.2
          have hpair := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin hrwk (hs.sumCap_bound w) (hs.sumCap_bound ⟨k, by omega⟩)
          have hov : popc7 (ustar &&& cc.uy k) ≤ (used c A (vmap w) ∩ used c A (vmap ⟨k, by omega⟩)).card := by
            rw [hcc_uy k (by omega), popc7_eq_card (and_lt_128 (get7_lt s.uYes k))]
            have hsub : (univ.filter fun j : Fin 7 => (ustar &&& get7 s.uYes k).testBit j.val = true).image cmap ⊆
                used c A (vmap w) ∩ used c A (vmap ⟨k, by omega⟩) := by
              intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol
              have htb := (mem_filter.mp hj).2; rw [Nat.testBit_and, Bool.and_eq_true] at htb
              exact mem_inter.mpr ⟨hustar_sub_used j htb.1, hs.huYes ⟨k, by omega⟩ j htb.2⟩
            calc _ = ((univ.filter fun j : Fin 7 => (ustar &&& get7 s.uYes k).testBit j.val = true).image cmap).card :=
                  (card_image_of_injective _ cmap.injective).symm
              _ ≤ _ := card_le_card hsub
          have hrk5 := hs.hcyc_rdeg ⟨k, by omega⟩ (by omega)
          rw [hcc_sc k (by omega)] at hbad
          have hsc : wp.sCapW = sumCap s w.val := rfl
          rw [hsc] at hbad
          dsimp only at hpair
          omega
        · exact ih (by omega)
        · exact ih (by omega)
    unfold okPairFast; rw [show cc.m = m from hs_m]; exact hgo m (le_refl m)
  -- Check initReqInfo properties (generalizing accumulator)
  have hinit_gen : ∀ (k dA uA : Nat), k ≤ m → uA < 128 →
      let res := initReqInfo.go cc wp.req k dA uA
      res.1 = dA + (univ.filter fun i : Fin k => wp.req.testBit i.val = true).card ∧
      res.2 < 128 ∧
      ∀ j, res.2.testBit j = (uA.testBit j || decide (∃ i < k, wp.req.testBit i = true ∧ (cc.un i).testBit j = true)) := by
    intro k
    induction k with
    | zero =>
      intro dA uA _ huA
      refine ⟨by simp [initReqInfo.go], huA, fun j => by simp [initReqInfo.go]⟩
    | succ k ih =>
      intro dA uA hkm huA
      unfold initReqInfo.go
      rw [bne_zero_and_shiftLeft]
      by_cases hreqk : wp.req.testBit k = true
      · rw [if_pos hreqk]
        have hunk_lt : cc.un k < 128 := by rw [hcc_un k (by omega)]; exact get7_lt s.uNo k
        obtain ⟨h1, h2, h3⟩ := ih (dA + 1) (uA ||| cc.un k) (by omega) (or_lt_128 huA hunk_lt)
        refine ⟨?_, h2, ?_⟩
        · rw [h1]
          have hcard : (univ.filter fun i : Fin (k + 1) => wp.req.testBit i.val = true).card =
              (univ.filter fun i : Fin k => wp.req.testBit i.val = true).card + 1 := by
            have hk_in : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈
                univ.filter (fun i : Fin (k + 1) => wp.req.testBit i.val = true) :=
              mem_filter.mpr ⟨mem_univ _, hreqk⟩
            rw [← card_erase_add_one hk_in]; congr 1
            refine card_bij (fun i _ => ⟨i.val, by
              have hne : i ≠ ⟨k, Nat.lt_succ_self k⟩ := (mem_erase.mp ‹_›).1
              have hik : i.val ≠ k := fun h => hne (Fin.ext h)
              have := i.isLt; omega⟩) ?_ ?_ ?_
            · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_erase.mp hi).2).2⟩
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi
              exact ⟨⟨i.val, by omega⟩, mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩⟩, Fin.ext rfl⟩
          omega
        · intro j; rw [h3 j, Nat.testBit_or]
          by_cases hu : uA.testBit j = true
          · simp [hu]
          · have huf := Bool.eq_false_iff.mpr hu
            simp only [huf, Bool.false_or]
            by_cases hk : (cc.un k).testBit j = true
            · simp only [hk, Bool.true_or]
              exact (decide_eq_true ⟨k, Nat.lt_succ_self k, hreqk, hk⟩).symm
            · have hkf := Bool.eq_false_iff.mpr hk
              simp only [hkf, Bool.false_or, decide_eq_decide]
              constructor
              · rintro ⟨i, hik, h1', h2'⟩; exact ⟨i, by omega, h1', h2'⟩
              · rintro ⟨i, hik, h1', h2'⟩
                have hne : i ≠ k := fun h => by subst h; rw [h2'] at hkf; exact Bool.noConfusion hkf
                exact ⟨i, by omega, h1', h2'⟩
      · have hreqkf := Bool.eq_false_iff.mpr hreqk
        rw [if_neg (by simp [hreqkf])]
        obtain ⟨h1, h2, h3⟩ := ih dA uA (by omega) huA
        refine ⟨?_, h2, ?_⟩
        · rw [h1]; congr 1
          refine card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
          · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i hi
            have hne : i.val ≠ k := fun h => by
              have hf := (mem_filter.mp hi).2; rw [h, hreqkf] at hf; exact Bool.noConfusion hf
            exact ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, Fin.ext rfl⟩
        · intro j; rw [h3 j]; congr 1; simp only [decide_eq_decide]
          constructor
          · rintro ⟨i, hik, h1', h2'⟩; exact ⟨i, by omega, h1', h2'⟩
          · rintro ⟨i, hik, h1', h2'⟩
            have hne : i ≠ k := fun h => by subst h; rw [hreqkf] at h1'; exact Bool.noConfusion h1'
            exact ⟨i, by omega, h1', h2'⟩
  obtain ⟨hd0_eq, hu0_lt, hu0_tb⟩ := hinit_gen m 0 wp.uYesW (le_refl m) (get7_lt s.uYes w.val)
  change (initReqInfo.go cc wp.req m 0 wp.uYesW).1 = _ at hd0_eq
  have hinit_eq : initReqInfo cc wp.req wp.uYesW = initReqInfo.go cc wp.req m 0 wp.uYesW := by
    unfold initReqInfo; rw [show cc.m = m from hs_m]
  rw [← hinit_eq] at hd0_eq hu0_lt hu0_tb
  rw [zero_add] at hd0_eq
  set d0 := (initReqInfo cc wp.req wp.uYesW).1
  set u0 := (initReqInfo cc wp.req wp.uYesW).2
  -- Verify u0 <= ustar and d0 <= dC
  have hu0_sub_ustar : ∀ j, u0.testBit j = true → ustar.testBit j = true := by
    intro j hj
    rw [hu0_tb j, Bool.or_eq_true, decide_eq_true_eq] at hj
    rw [hustar_tb j, Bool.or_eq_true, decide_eq_true_eq]
    rcases hj with h | ⟨i, him, hreqi, huni⟩
    · exact Or.inl h
    · right
      have hTi := hreq_sub_T i hreqi
      rw [hTstar_tb, decide_eq_true_eq] at hTi
      obtain ⟨k, hk, hki⟩ := hTi
      exact ⟨k, hk, hki.symm ▸ huni⟩
  have hu0_disj : (u0 &&& wp.uNoW) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : u0.testBit j = true
    · have hst := hu0_sub_ustar j hj
      have hz := congrArg (fun n => n.testBit j) hustar_disj
      rw [Nat.testBit_and, Nat.zero_testBit, hst, Bool.true_and] at hz
      simp [hz]
    · simp [Bool.eq_false_iff.mpr hj]
  have hd0_add_diff : d0 + (univ.filter fun i : Fin m => wp.req.testBit i.val = false ∧ Tstar.testBit i.val = true).card = dC := by
    rw [hd0_eq]
    have hdisj : Disjoint (univ.filter fun i : Fin m => wp.req.testBit i.val = true)
        (univ.filter fun i : Fin m => wp.req.testBit i.val = false ∧ Tstar.testBit i.val = true) := by
      rw [disjoint_left]; intro i h1 h2
      have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2.1
      rw [h1'] at h2'; exact Bool.noConfusion h2'
    rw [← card_union_of_disjoint hdisj]
    refine card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro i hi
      have hTi : Tstar.testBit i.val = true := by
        rcases mem_union.mp hi with h | h
        · exact hreq_sub_T i.val (mem_filter.mp h).2
        · exact (mem_filter.mp h).2.2
      rw [hTstar_tb, decide_eq_true_eq] at hTi
      obtain ⟨k, hk, hki⟩ := hTi
      have : k = ⟨i.val, by omega⟩ := Fin.ext hki; exact this ▸ hk
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk
      have hkm : k.val < m := (mem_filter.mp hk).2.1
      have hTk : Tstar.testBit k.val = true := by rw [hTstar_tb, decide_eq_true_eq]; exact ⟨k, hk, rfl⟩
      refine ⟨⟨k.val, hkm⟩, ?_, Fin.ext rfl⟩
      by_cases hr : wp.req.testBit k.val = true
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hr⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Bool.eq_false_iff.mpr hr, hTk⟩)
  have hd0_le_rdHi : d0 + wp.ryW ≤ wp.rdHiW := by
    have : (if hasCycEdge cc.m Tstar then min wp.rdHiW 4 else wp.rdHiW) ≤ wp.rdHiW := by split_ifs <;> omega
    omega
  have hu0_cond_f : ((u0 &&& wp.uNoW) != 0 || d0 + wp.ryW > wp.rdHiW) = false := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_lt]
    exact ⟨hu0_disj, hd0_le_rdHi⟩
  have hge_m : ∀ i, m ≤ i → Tstar.testBit i = wp.req.testBit i := by
    intro i hi
    have h1 : Tstar.testBit i = false := by
      rw [hTstar_tb, decide_eq_false_iff_not]; rintro ⟨k, hk, rfl⟩; have := (mem_filter.mp hk).2.1; omega
    have h2 : wp.req.testBit i = false := by
      simp only [wp, getWParams, Nat.testBit_and, hcMask_tb, decide_eq_false (Nat.not_lt.mpr hi), Bool.and_false]
    rw [h1, h2]
  have hfree_m : ∀ i < m, wp.req.testBit i = false → Tstar.testBit i = true → (wp.avail - wp.req).testBit i = true := by
    intro i him hrf hTt
    have h7 : i < 7 := by omega
    rw [testBit_sub_of_and_eq_128 havail_lt128 hreq_lt128 (Nat.and_comm wp.avail wp.req ▸ hreq_and_avail) i h7]
    simp [hT_sub_avail i hTt, hrf]
  have hzero_m : ∀ i, Tstar.testBit i = false → wp.req.testBit i = false := by
    intro i hTf
    by_contra h
    have hrt : wp.req.testBit i = true := Bool.eq_true_of_not_eq_false h
    rw [hreq_sub_T i hrt] at hTf; exact Bool.noConfusion hTf
  have hustar_eq_u0 : ∀ j, ustar.testBit j =
      (u0.testBit j || decide (∃ i < m, wp.req.testBit i = false ∧ Tstar.testBit i = true ∧ (cc.un i).testBit j = true)) := by
    intro j
    rw [hustar_tb j, hu0_tb j]
    by_cases hw : wp.uYesW.testBit j = true
    · simp [hw]
    · have hwf := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.false_or]
      rw [← Bool.decide_or]
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨k, hk, hkj⟩
        have hkm := (mem_filter.mp hk).2.1
        have hTk : Tstar.testBit k.val = true := by rw [hTstar_tb, decide_eq_true_eq]; exact ⟨k, hk, rfl⟩
        by_cases hr : wp.req.testBit k.val = true
        · exact Or.inl ⟨k.val, hkm, hr, hkj⟩
        · exact Or.inr ⟨k.val, hkm, Bool.eq_false_iff.mpr hr, hTk, hkj⟩
      · rintro (⟨i, him, hri, huni⟩ | ⟨i, him, _, hTi, huni⟩)
        · have hTi := hreq_sub_T i hri
          rw [hTstar_tb, decide_eq_true_eq] at hTi
          obtain ⟨k, hk, hki⟩ := hTi; exact ⟨k, hk, hki.symm ▸ huni⟩
        · rw [hTstar_tb, decide_eq_true_eq] at hTi
          obtain ⟨k, hk, hki⟩ := hTi; exact ⟨k, hk, hki.symm ▸ huni⟩
  have hun_lt_m : ∀ i < m, cc.un i < 128 := fun i hi => by rw [hcc_un i hi]; exact get7_lt s.uNo i
  -- Part 1: computeMaxDP
  have hmaxD : (computeMaxDP cc wp).1 = true ∧ dC ≤ (computeMaxDP cc wp).2 := by
    unfold computeMaxDP
    rw [if_neg (by simp [hreq_and_avail])]
    dsimp only
    rw [if_neg (by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_ne_iff, not_lt]
      exact ⟨hu0_disj, hd0_le_rdHi⟩)]
    rw [show cc.m = m from hs_m]
    exact foldValidFast_sound (P := fun p : Bool × Nat => p.1 = true ∧ dC ≤ p.2)
      (Tstar := Tstar) (dstar := dC) (ustar := ustar)
      (fun _ d _ p hp => ⟨rfl, by rw [hp.1]; simp only [↓reduceIte]; exact hp.2.trans (le_max_left _ _)⟩)
      (fun p => ⟨rfl, by split_ifs <;> [exact le_max_right _ _; exact le_refl dC]⟩)
      m wp.req d0 u0 (false, 0) hge_m (fun i _ h => hreq_sub_T i h) hfree_m hzero_m
      hd0_add_diff hustar_eq_u0 hustar_disj hle1 hle2 hok hu0_lt hustar_lt hun_lt_m
  -- Part 2: computeDualWP
  refine ⟨hmaxD.1, hmaxD.2, fun a b => ?_⟩
  unfold computeDualWP
  rw [if_neg (by simp [hreq_and_avail])]
  dsimp only
  rw [if_neg (by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_ne_iff, not_lt]
    exact ⟨hu0_disj, hd0_le_rdHi⟩)]
  rw [show cc.m = m from hs_m]
  have hcost_star : max wp.rdLoW (dC + wp.ryW) + popc7 ustar ≤ costW := hcost_le
  have his9_le : (if max wp.rdLoW (dC + wp.ryW) + popc7 ustar ≥ 10 then 1 else 0) ≤ is9W := by
    dsimp only [is9W]; split_ifs <;> omega
  have hv_le : 50 + (max wp.rdLoW (dC + wp.ryW) + popc7 ustar) + b * (if max wp.rdLoW (dC + wp.ryW) + popc7 ustar ≥ 10 then 1 else 0) - a * dC ≤
      50 + costW + b * is9W - a * dC := by
    have : b * (if max wp.rdLoW (dC + wp.ryW) + popc7 ustar ≥ 10 then 1 else 0) ≤ b * is9W := Nat.mul_le_mul_left b his9_le
    omega
  exact foldValidFast_sound
    (P := fun p : Bool × Nat => p.1 = true ∧ p.2 ≤ 50 + costW + b * is9W - a * dC)
    (Tstar := Tstar) (dstar := dC) (ustar := ustar)
    (fun _ d cost p hp => ⟨rfl, by rw [hp.1]; simp only [↓reduceIte]; exact (min_le_left _ _).trans hp.2⟩)
    (fun p => ⟨rfl, by
      by_cases hp1 : p.1 = true
      · rw [if_pos hp1]; exact (min_le_right _ _).trans hv_le
      · rw [if_neg hp1]; exact hv_le⟩)
    m wp.req d0 u0 (false, 100000) hge_m (fun i _ h => hreq_sub_T i h) hfree_m hzero_m
    hd0_add_diff hustar_eq_u0 hustar_disj hle1 hle2 hok hu0_lt hustar_lt hun_lt_m

lemma WParams.eq_of_beq {a b : WParams} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  change (((((((a1 == b1 && a2 == b2) && a3 == b3) && a4 == b4) && a5 == b5) && a6 == b6) && a7 == b7) && a8 == b8) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

lemma checkDualDC_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {code : Nat}
    (hdead : checkDualDC s code = true) : False := by
  have hs_m := hs.hs_m
  -- First prove sumCAndD9 bounds: sumC <= ∑_{k<m} (rdeg + |used|), d9C <= |D9 ∩ C|
  have hsumC_gen : ∀ (n sA dA : Nat), n ≤ m →
      let r := sumCAndD9.go s n sA dA
      r.1 = sA + ∑ k ∈ (univ : Finset (Fin 12)).filter (fun k => k.val < n), (5 + popc7 (get7 s.uYes k.val)) ∧
      r.2 = dA + ((univ : Finset (Fin 12)).filter (fun k => k.val < n ∧ 5 + popc7 (get7 s.uYes k.val) ≥ 10)).card := by
    intro n
    induction n with
    | zero =>
      intro sA dA _
      unfold sumCAndD9.go
      have h1 : (univ : Finset (Fin 12)).filter (fun k => k.val < 0) = ∅ := by ext x; simp
      have h2 : (univ : Finset (Fin 12)).filter (fun k => k.val < 0 ∧ 5 + popc7 (get7 s.uYes k.val) ≥ 10) = ∅ := by ext x; simp
      rw [h1, h2, sum_empty, card_empty, add_zero, add_zero]; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro sA dA hnm
      unfold sumCAndD9.go
      obtain ⟨h1, h2⟩ := ih (sA + (5 + popc7 (get7 s.uYes n))) (if 5 + popc7 (get7 s.uYes n) ≥ 10 then dA + 1 else dA) (by omega)
      refine ⟨?_, ?_⟩
      · rw [h1]
        have hsp : (univ : Finset (Fin 12)).filter (fun k => k.val < n + 1) =
            insert ⟨n, by omega⟩ ((univ : Finset (Fin 12)).filter (fun k => k.val < n)) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hsp, sum_insert (by simp)]; dsimp only; omega
      · rw [h2]
        by_cases h10 : 5 + popc7 (get7 s.uYes n) ≥ 10
        · rw [if_pos h10]
          have hsp : (univ : Finset (Fin 12)).filter (fun k => k.val < n + 1 ∧ 5 + popc7 (get7 s.uYes k.val) ≥ 10) =
              insert ⟨n, by omega⟩ ((univ : Finset (Fin 12)).filter (fun k => k.val < n ∧ 5 + popc7 (get7 s.uYes k.val) ≥ 10)) := by
            ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
            constructor
            · rintro ⟨hx, hge⟩; by_cases hxn : x.val = n; exact Or.inl hxn; exact Or.inr ⟨by omega, hge⟩
            · rintro (rfl | ⟨hx, hge⟩); exact ⟨by omega, h10⟩; exact ⟨by omega, hge⟩
          rw [hsp, card_insert_of_notMem (by simp)]; omega
        · rw [if_neg h10]
          have hsp : (univ : Finset (Fin 12)).filter (fun k => k.val < n + 1 ∧ 5 + popc7 (get7 s.uYes k.val) ≥ 10) =
              (univ : Finset (Fin 12)).filter (fun k => k.val < n ∧ 5 + popc7 (get7 s.uYes k.val) ≥ 10) := by
            ext x; simp only [mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hx, hge⟩
              have hne : x.val ≠ n := fun h => h10 (h ▸ hge)
              exact ⟨by omega, hge⟩
            · rintro ⟨hx, hge⟩; exact ⟨by omega, hge⟩
          rw [hsp]
  obtain ⟨hsumC_eq, hd9C_eq⟩ := hsumC_gen m 0 0 (le_refl m)
  rw [zero_add] at hsumC_eq hd9C_eq
  set sumC := (sumCAndD9 s).1
  set d9C := (sumCAndD9 s).2
  have hsumC_unfold : sumCAndD9 s = sumCAndD9.go s m 0 0 := by unfold sumCAndD9; rw [hs_m]
  rw [← hsumC_unfold] at hsumC_eq hd9C_eq
  let C_idx : Finset (Fin 12) := univ.filter fun k => k.val < m
  let W_idx : Finset (Fin 12) := univ.filter fun w => m ≤ w.val
  have hsumC_le : sumC ≤ ∑ k ∈ C_idx, (rdeg M A (vmap k) + (used c A (vmap k)).card) := by
    show (sumCAndD9 s).1 ≤ _
    rw [hsumC_eq]
    refine sum_le_sum fun k hk => ?_
    have hkm : k.val < m := (mem_filter.mp hk).2
    rw [hs.hcyc_rdeg k hkm]
    exact Nat.add_le_add_left (hs.uy_le_used k) 5
  let D9_idx : Finset (Fin 12) := univ.filter fun v => pd M (vmap v) = 9
  have hD9_le5 : D9_idx.card ≤ 5 := by
    have hbij : D9_idx.card = (univ.filter fun v : V => pd M v = 9).card := by
      refine card_bij (fun v _ => vmap v) ?_ (fun a _ b _ h => vmap.injective h) ?_
      · intro v hv; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
      · intro x hx; exact ⟨vmap.symm x, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hx).2⟩, vmap.apply_symm_apply x⟩
    rw [hbij]; exact card_D9_le_five hL hM
  have hd9C_le : d9C ≤ (D9_idx ∩ C_idx).card := by
    show (sumCAndD9 s).2 ≤ _
    rw [hd9C_eq]
    refine card_le_card fun k hk => ?_
    obtain ⟨hkm, h10⟩ := (mem_filter.mp hk).2
    have hge : 10 ≤ rdeg M A (vmap k) + (used c A (vmap k)).card := by
      rw [hs.hcyc_rdeg k hkm]; have := hs.uy_le_used k; omega
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, pd_eq_nine_of_rdeg_add_used_ge_ten hM hc hs.hA hge⟩,
      mem_filter.mpr ⟨mem_univ _, hkm⟩⟩
  have hd9C_le5 : d9C ≤ 5 := hd9C_le.trans ((card_le_card inter_subset_left).trans hD9_le5)
  have htot_le100 : (∑ k ∈ C_idx, (rdeg M A (vmap k) + (used c A (vmap k)).card)) +
      (∑ w ∈ W_idx, (rdeg M A (vmap w) + (used c A (vmap w)).card)) ≤ 100 := by
    have hdisj : Disjoint C_idx W_idx := by
      rw [disjoint_left]; intro x h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : C_idx ∪ W_idx = univ := by
      ext x; simp only [C_idx, W_idx, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
    rw [← sum_union hdisj, hun, sum_add_distrib]
    have h1 : (∑ v : Fin 12, rdeg M A (vmap v)) = ∑ x : V, rdeg M A x :=
      Equiv.sum_comp vmap (rdeg M A)
    have h2 : (∑ v : Fin 12, (used c A (vmap v)).card) = ∑ x : V, (used c A x).card :=
      Equiv.sum_comp vmap (fun x => (used c A x).card)
    have h100 := sum_rdeg_add_used_le_100 hL hM hc hs.hA
    omega
  unfold checkDualDC at hdead
  dsimp only at hdead
  rw [hs_m] at hdead
  by_cases hc66 : code = 66
  · rw [if_pos (by simp [hc66])] at hdead
    have := of_decide_eq_true hdead; omega
  rw [if_neg (by simp [hc66]), if_neg (by omega : ¬ d9C > 5)] at hdead
  let cc := mkCycCache s
  let cMask := (1 <<< m) - 1
  by_cases hc64 : code = 64
  · rw [if_pos (by simp [hc64])] at hdead
    have hgo : ∀ rem ≤ 12, checkDualDC.anyEmpty s m cc cMask rem = false := by
      intro rem
      induction rem with
      | zero => intro _; rfl
      | succ rem ih =>
        intro hle
        unfold checkDualDC.anyEmpty
        by_cases hwm : 11 - rem < m
        · rw [if_pos hwm]; exact ih (by omega)
        · rw [if_neg hwm]
          have hreal := (computeW_real_T hs ⟨11 - rem, by omega⟩ (by show m ≤ 11 - rem; omega)).1
          change (computeMaxDP cc (getWParams s cMask (11 - rem))).1 = true at hreal
          rw [hreal]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih (by omega)
    rw [hgo 12 (le_refl 12)] at hdead; exact Bool.noConfusion hdead
  rw [if_neg (by simp [hc64])] at hdead
  by_cases hc65 : code = 65
  · rw [if_pos (by simp [hc65])] at hdead
    have hgo : ∀ (rem tot : Nat) (prev : Option (WParams × Nat)), rem ≤ 12 →
        (∀ pwp pmd, prev = some (pwp, pmd) → computeMaxDP cc pwp = (true, pmd)) →
        (∑ w ∈ W_idx.filter (fun w => w.val < 12 - rem),
          ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card) ≤ tot →
        checkDualDC.goSum s m cc cMask rem tot prev = false := by
      intro rem
      induction rem with
      | zero =>
        intro tot prev _ _ hle
        unfold checkDualDC.goSum
        have hflt : W_idx.filter (fun w => w.val < 12 - 0) = W_idx := by
          ext w; simp
        rw [hflt, hs.hcyc_out] at hle
        simp only [decide_eq_false_iff_not, not_lt]; exact hle
      | succ rem ih =>
        intro tot prev hrem hprev hle
        unfold checkDualDC.goSum
        set wv := 11 - rem
        have hwv12 : wv < 12 := by omega
        by_cases hwm : wv < m
        · rw [if_pos hwm]
          refine ih tot prev (by omega) hprev ?_
          have hflt : W_idx.filter (fun w => w.val < 12 - rem) = W_idx.filter (fun w => w.val < 12 - (rem + 1)) := by
            ext w; simp only [W_idx, mem_filter, mem_univ, true_and]; omega
          rw [hflt]; exact hle
        · rw [if_neg hwm]
          have hw_ge : m ≤ wv := by omega
          have hreal := computeW_real_T hs ⟨wv, hwv12⟩ hw_ge
          set wp := getWParams s cMask wv
          have hstep_sum : ∀ md, ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap ⟨wv, hwv12⟩, vmap k} : B) ∈ remaining M A).card ≤ md →
              (∑ w ∈ W_idx.filter (fun w => w.val < 12 - rem),
                ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card) ≤ tot + md := by
            intro md hmd
            have hsp : W_idx.filter (fun w => w.val < 12 - rem) =
                insert ⟨wv, hwv12⟩ (W_idx.filter (fun w => w.val < 12 - (rem + 1))) := by
              ext w; simp only [W_idx, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
            rw [hsp, sum_insert (by simp; omega)]; omega
          cases prev with
          | none =>
            dsimp only
            have h1 : (computeMaxDP cc wp).1 = true := hreal.1
            have h2 : ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap ⟨wv, hwv12⟩, vmap k} : B) ∈ remaining M A).card ≤ (computeMaxDP cc wp).2 := hreal.2.1
            simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ih (tot + (computeMaxDP cc wp).2) (some (wp, (computeMaxDP cc wp).2)) (by omega)
              (fun pwp pmd heq => by cases heq; exact Prod.ext h1 rfl) (hstep_sum _ h2)
          | some p =>
            rcases p with ⟨pwp, pmd⟩
            dsimp only
            by_cases heq : (wp == pwp) = true
            · rw [if_pos heq]
              have hwp_eq : wp = pwp := WParams.eq_of_beq heq
              have hcomp : computeMaxDP cc wp = (true, pmd) := hwp_eq ▸ hprev pwp pmd rfl
              have h2 : ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap ⟨wv, hwv12⟩, vmap k} : B) ∈ remaining M A).card ≤ pmd := by
                have := hreal.2.1; rw [hcomp] at this; exact this
              exact ih (tot + pmd) (some (pwp, pmd)) (by omega) hprev (hstep_sum pmd h2)
            · rw [if_neg heq]
              have h1 : (computeMaxDP cc wp).1 = true := hreal.1
              have h2 : ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap ⟨wv, hwv12⟩, vmap k} : B) ∈ remaining M A).card ≤ (computeMaxDP cc wp).2 := hreal.2.1
              simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact ih (tot + (computeMaxDP cc wp).2) (some (wp, (computeMaxDP cc wp).2)) (by omega)
                (fun pwp' pmd' heq' => by cases heq'; exact Prod.ext h1 rfl) (hstep_sum _ h2)
    have h0 := hgo 12 0 none (le_refl 12) (fun _ _ h => nomatch h) (by
      have : W_idx.filter (fun w => w.val < 12 - 12) = ∅ := by ext x; simp
      rw [this, sum_empty])
    rw [h0] at hdead; exact Bool.noConfusion hdead
  -- General dual case (a, b)!
  rw [if_neg (by simp [hc65])] at hdead
  set a := code &&& 7
  set b := (code >>> 3) &&& 7
  set remD9 := 5 - d9C
  set nW := 12 - m
  set rhs := nW * 50 + (100 - sumC) + b * remD9 - a * (3 * m)
  have hgo : ∀ (rem lhs : Nat) (prev : Option (WParams × Nat)), rem ≤ 12 →
      (∀ pwp pbw, prev = some (pwp, pbw) → computeDualWP cc pwp a b = (true, pbw)) →
      lhs ≤ ∑ w ∈ W_idx.filter (fun w => w.val < 12 - rem),
        (50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) +
         b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) -
         a * ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card) →
      checkDualDC.goDual s m cc cMask a b rhs rem lhs prev = false := by
    intro rem
    induction rem with
    | zero =>
      intro lhs prev _ _ hle
      unfold checkDualDC.goDual
      have hflt : W_idx.filter (fun w => w.val < 12 - 0) = W_idx := by ext w; simp
      rw [hflt] at hle
      -- Show ∑_W (50 + costW + b*is9W - a*dC) <= rhs!
      have hW_card : W_idx.card = nW := by
        rcases hm with rfl | rfl <;> decide
      have hsum_le : ∑ w ∈ W_idx,
          (50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) +
           b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) -
           a * ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card) ≤ rhs := by
        have hterm : ∀ w ∈ W_idx,
            a * ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card ≤ 50 := by
          intro w _
          have ha7 : a ≤ 7 := by have : a < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega); omega
          have hd_le6 : ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card ≤ 6 := by
            have hsub : ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A) ⊆ C_idx :=
              fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.1⟩
            have hCcard : C_idx.card = m := by rcases hm with rfl | rfl <;> decide
            exact (card_le_card hsub).trans (by omega)
          nlinarith
        have hadd_eq : (∑ w ∈ W_idx,
            (50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) +
             b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) -
             a * ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card)) +
            a * (∑ w ∈ W_idx, ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card) =
            nW * 50 + (∑ w ∈ W_idx, (rdeg M A (vmap w) + (used c A (vmap w)).card)) +
            b * (∑ w ∈ W_idx, if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) := by
          rw [mul_sum, ← sum_add_distrib]
          have hcongr : ∑ w ∈ W_idx,
              ((50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) +
                b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) -
                a * ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card) +
               a * ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card) =
              ∑ w ∈ W_idx, (50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) +
                b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0)) := by
            refine sum_congr rfl fun w hw => Nat.sub_add_cancel (by have := hterm w hw; omega)
          rw [hcongr, sum_add_distrib, sum_add_distrib, sum_const, hW_card, smul_eq_mul, ← mul_sum]
        rw [hs.hcyc_out] at hadd_eq
        have hd9W_le : (∑ w ∈ W_idx, if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) ≤ remD9 := by
          have h1 : (∑ w ∈ W_idx, if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) =
              (W_idx.filter fun w => rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10).card := by
            rw [← sum_filter, card_eq_sum_ones]
          rw [h1]
          have hsub : W_idx.filter (fun w => rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10) ⊆ D9_idx ∩ W_idx := by
            intro w hw
            obtain ⟨hwW, h10⟩ := mem_filter.mp hw
            exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, pd_eq_nine_of_rdeg_add_used_ge_ten hM hc hs.hA h10⟩, hwW⟩
          have hdisj : Disjoint (D9_idx ∩ C_idx) (D9_idx ∩ W_idx) := by
            rw [disjoint_left]; intro x h1 h2
            have := (mem_filter.mp (mem_inter.mp h1).2).2; have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
          have hun : (D9_idx ∩ C_idx) ∪ (D9_idx ∩ W_idx) ⊆ D9_idx := union_subset inter_subset_left inter_subset_left
          have hle_tot := (card_le_card hun).trans hD9_le5
          rw [card_union_of_disjoint hdisj] at hle_tot
          have := card_le_card hsub
          omega
        have hb_mul : b * (∑ w ∈ W_idx, if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) ≤ b * remD9 :=
          Nat.mul_le_mul_left b hd9W_le
        omega
      simp only [decide_eq_false_iff_not, not_lt]; exact hle.trans hsum_le
    | succ rem ih =>
      intro lhs prev hrem hprev hle
      unfold checkDualDC.goDual
      set wv := 11 - rem
      have hwv12 : wv < 12 := by omega
      by_cases hwm : wv < m
      · rw [if_pos hwm]
        refine ih lhs prev (by omega) hprev ?_
        have hflt : W_idx.filter (fun w => w.val < 12 - rem) = W_idx.filter (fun w => w.val < 12 - (rem + 1)) := by
          ext w; simp only [W_idx, mem_filter, mem_univ, true_and]; omega
        rw [hflt]; exact hle
      · rw [if_neg hwm]
        have hw_ge : m ≤ wv := by omega
        have hreal := (computeW_real_T hs ⟨wv, hwv12⟩ hw_ge).2.2 a b
        set wp := getWParams s cMask wv
        have hstep_sum : ∀ bw,
            bw ≤ 50 + (rdeg M A (vmap ⟨wv, hwv12⟩) + (used c A (vmap ⟨wv, hwv12⟩)).card) +
              b * (if rdeg M A (vmap ⟨wv, hwv12⟩) + (used c A (vmap ⟨wv, hwv12⟩)).card ≥ 10 then 1 else 0) -
              a * ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap ⟨wv, hwv12⟩, vmap k} : B) ∈ remaining M A).card →
            lhs + bw ≤ ∑ w ∈ W_idx.filter (fun w => w.val < 12 - rem),
              (50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) +
               b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) -
               a * ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card) := by
          intro bw hbw
          have hsp : W_idx.filter (fun w => w.val < 12 - rem) =
              insert ⟨wv, hwv12⟩ (W_idx.filter (fun w => w.val < 12 - (rem + 1))) := by
            ext w; simp only [W_idx, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
          rw [hsp, sum_insert (by simp; omega)]; omega
        cases prev with
        | none =>
          dsimp only
          have h1 : (computeDualWP cc wp a b).1 = true := hreal.1
          simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih (lhs + (computeDualWP cc wp a b).2) (some (wp, (computeDualWP cc wp a b).2)) (by omega)
            (fun pwp pbw heq => by cases heq; exact Prod.ext h1 rfl) (hstep_sum _ hreal.2)
        | some p =>
          rcases p with ⟨pwp, pbw⟩
          dsimp only
          by_cases heq : (wp == pwp) = true
          · rw [if_pos heq]
            have hwp_eq : wp = pwp := WParams.eq_of_beq heq
            have hcomp : computeDualWP cc wp a b = (true, pbw) := hwp_eq ▸ hprev pwp pbw rfl
            have h2 := hreal.2; rw [hcomp] at h2
            exact ih (lhs + pbw) (some (pwp, pbw)) (by omega) hprev (hstep_sum pbw h2)
          · rw [if_neg heq]
            have h1 : (computeDualWP cc wp a b).1 = true := hreal.1
            simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ih (lhs + (computeDualWP cc wp a b).2) (some (wp, (computeDualWP cc wp a b).2)) (by omega)
              (fun pwp' pbw' heq' => by cases heq'; exact Prod.ext h1 rfl) (hstep_sum _ hreal.2)
  have h0 := hgo 12 0 none (le_refl 12) (fun _ _ h => nomatch h) (Nat.zero_le _)
  rw [h0] at hdead; exact Bool.noConfusion hdead


-- ============================================================
-- Section 4b: State transition helpers & runStep_sound
-- ============================================================

lemma getAEdge_mem {es : List (Nat × Nat × Nat)} {k : Nat} {e : Nat × Nat × Nat}
    (h : getAEdge es k = some e) : e ∈ es := by
  unfold getAEdge at h
  cases hd : es.drop k with
  | nil => rw [hd] at h; dsimp only at h; exact nomatch h
  | cons x xs =>
    rw [hd] at h
    have hx : x = e := Option.some.inj h
    subst hx
    exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)

lemma popc7_or_bit {m j : Nat} (hm : m < 128) (hj : j < 7) (h0 : m.testBit j = false) :
    popc7 (m ||| (1 <<< j)) = popc7 m + 1 := by
  have hall : ∀ (x : Fin 128) (k : Fin 7), x.val.testBit k.val = false →
      popc7 (x.val ||| (1 <<< k.val)) = popc7 x.val + 1 := by
    decide +kernel
  exact hall ⟨m, hm⟩ ⟨j, hj⟩ h0

lemma Sound.setRdLo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {a : Fin 12} {val : Nat}
    (hval : val ≤ rdeg M A (vmap a)) :
    Sound hL hM hc m hm vmap cmap A (setRdLo s a.val val) := by
  unfold setRdLo; dsimp only
  split_ifs with hgt
  · have hval8 : val < 8 := by have := hs.hr5 (vmap a); omega
    have hand7 : val &&& 7 = val := by
      have : ∀ x : Fin 8, x.val &&& 7 = x.val := by decide
      exact this ⟨val, hval8⟩
    refine { hs with
      hrdLo := fun v => by
        rw [get3_set3 a.isLt v.isLt]
        split_ifs with hva
        · rw [hand7, show v = a from Fin.ext hva]; exact hval
        · exact hs.hrdLo v }
  · exact hs

lemma Sound.setRdHi_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {a : Fin 12} {val : Nat}
    (hval : rdeg M A (vmap a) ≤ val) :
    Sound hL hM hc m hm vmap cmap A (setRdHi s a.val val) := by
  unfold setRdHi; dsimp only
  split_ifs with hlt
  · have hval8 : val < 8 := lt_trans hlt (get3_lt s.rdHi a.val)
    have hand7 : val &&& 7 = val := by
      have : ∀ x : Fin 8, x.val &&& 7 = x.val := by decide
      exact this ⟨val, hval8⟩
    refine { hs with
      hrdHi := fun v => by
        rw [get3_set3 a.isLt v.isLt]
        split_ifs with hva
        · rw [hand7, show v = a from Fin.ext hva]; exact hval
        · exact hs.hrdHi v }
  · exact hs

lemma Sound.orRYes_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {a b : Fin 12}
    (he : ({vmap a, vmap b} : B) ∈ remaining M A) :
    Sound hL hM hc m hm vmap cmap A { s with rYes := or12 s.rYes a.val b.val } := by
  refine { hs with
    hrYes := fun u v huv => by
      rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      · exact hs.hrYes u v h1
      · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a
          rw [show u = a from Fin.ext h1, show v = b from Fin.ext h2]; exact he
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b
          rw [show u = b from Fin.ext h1, show v = a from Fin.ext h2, Finset.pair_comm]; exact he
    hrYes_sym := fun u v => by
      rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt, testBit_or12 a.isLt b.isLt v.isLt u.isLt, hs.hrYes_sym u v]
      have h1 : (decide (u.val = a.val ∧ v.val = b.val) || decide (u.val = b.val ∧ v.val = a.val)) =
          (decide (v.val = a.val ∧ u.val = b.val) || decide (v.val = b.val ∧ u.val = a.val)) := by
        rw [Bool.or_comm]; congr 1 <;> simp only [decide_eq_decide] <;> exact and_comm
      rw [h1] }

lemma Sound.orRNo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {a b : Fin 12}
    (he : ({vmap a, vmap b} : B) ∉ remaining M A) :
    Sound hL hM hc m hm vmap cmap A { s with rNo := or12 s.rNo a.val b.val } := by
  refine { hs with
    hrNo := fun u v huv => by
      rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      · exact hs.hrNo u v h1
      · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a
          rw [show u = a from Fin.ext h1, show v = b from Fin.ext h2]; exact he
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b
          rw [show u = b from Fin.ext h1, show v = a from Fin.ext h2, Finset.pair_comm]; exact he
    hrNo_sym := fun u v => by
      rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt, testBit_or12 a.isLt b.isLt v.isLt u.isLt, hs.hrNo_sym u v]
      have h1 : (decide (u.val = a.val ∧ v.val = b.val) || decide (u.val = b.val ∧ v.val = a.val)) =
          (decide (v.val = a.val ∧ u.val = b.val) || decide (v.val = b.val ∧ u.val = a.val)) := by
        rw [Bool.or_comm]; congr 1 <;> simp only [decide_eq_decide] <;> exact and_comm
      rw [h1]
    hrNo_diag := fun v => by
      rw [testBit_or12 a.isLt b.isLt v.isLt v.isLt, hs.hrNo_diag v, Bool.true_or] }

lemma Sound.orUYes_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 7, bits.testBit j.val = true → cmap j ∈ used c A (vmap a)) :
    Sound hL hM hc m hm vmap cmap A { s with uYes := or7 s.uYes a.val bits } := by
  refine { hs with
    huYes := fun v j hvj => by
      rw [testBit_or7 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      · rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        · exact hs.huYes v j h1
        · rw [show v = a from Fin.ext hva]; exact hbits j h2
      · exact hs.huYes v j hvj }

lemma Sound.orUNo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 7, bits.testBit j.val = true → cmap j ∉ used c A (vmap a)) :
    Sound hL hM hc m hm vmap cmap A { s with uNo := or7 s.uNo a.val bits } := by
  refine { hs with
    huNo := fun v j hvj => by
      rw [testBit_or7 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      · rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        · exact hs.huNo v j h1
        · rw [show v = a from Fin.ext hva]; exact hbits j h2
      · exact hs.huNo v j hvj }

lemma Sound.no_c3_of_rYes {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {a b d : Fin 12}
    (ha5 : rdeg M A (vmap a) = 5) (hb5 : rdeg M A (vmap b) = 5) (hd5 : rdeg M A (vmap d) = 5)
    (hab : ({vmap a, vmap b} : B) ∈ remaining M A)
    (had : ({vmap a, vmap d} : B) ∈ remaining M A)
    (hbd : ({vmap b, vmap d} : B) ∈ remaining M A) : False := by
  have hne_ab : a ≠ b := fun h => mem_pair_ne (mem_sdiff.mp hab).1 (congrArg vmap h)
  have hne_ad : a ≠ d := fun h => mem_pair_ne (mem_sdiff.mp had).1 (congrArg vmap h)
  have hne_bd : b ≠ d := fun h => mem_pair_ne (mem_sdiff.mp hbd).1 (congrArg vmap h)
  let g : Fin 3 → V := ![vmap a, vmap b, vmap d]
  refine hs.hno3 g ⟨by omega, ?_, ?_, ?_⟩
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp [g] at hxy ⊢
    · exact (hne_ab hxy).elim
    · exact (hne_ad hxy).elim
    · exact (hne_ab hxy.symm).elim
    · exact (hne_bd hxy).elim
    · exact (hne_ad hxy.symm).elim
    · exact (hne_bd hxy.symm).elim
  · intro x; fin_cases x
    · exact ha5
    · exact hb5
    · exact hd5
  · intro x y; fin_cases x <;> fin_cases y <;> dsimp only [g]
    · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
    · exact ⟨fun _ => by decide, fun _ => hab⟩
    · exact ⟨fun _ => by decide, fun _ => had⟩
    · exact ⟨fun _ => by decide, fun _ => Finset.pair_comm (vmap b) (vmap a) ▸ hab⟩
    · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
    · exact ⟨fun _ => by decide, fun _ => hbd⟩
    · exact ⟨fun _ => by decide, fun _ => Finset.pair_comm (vmap d) (vmap a) ▸ had⟩
    · exact ⟨fun _ => by decide, fun _ => Finset.pair_comm (vmap d) (vmap b) ▸ hbd⟩
    · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩

lemma Sound.addAEdge_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc m hm vmap cmap A s) {a b : Fin 12} {j : Fin 7}
    (hAab : (({vmap a, vmap b} : B), cmap j) ∈ A) {ns : State}
    (hadd : addAEdge s a.val b.val j.val = some ns) :
    Sound hL hM hc m hm vmap cmap A ns := by
  unfold addAEdge at hadd
  dsimp only at hadd
  split_ifs at hadd with hbad
  have hns : ns = { s with
      rNo := or12 s.rNo a.val b.val
      aNbr := or12 s.aNbr a.val b.val
      aMask := or7 (or7 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)
      uYes := or7 (or7 s.uYes a.val (1 <<< j.val)) b.val (1 <<< j.val)
      acCnt := set3 (set3 s.acCnt a.val (get3 s.acCnt a.val + 1)) b.val (get3 s.acCnt b.val + 1)
      aEdges := s.aEdges ++ [(a.val, b.val, j.val)] } := (Option.some.inj hadd).symm
  rw [hns]
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_not] at hbad
  obtain ⟨⟨⟨⟨⟨⟨⟨hab_ne, _⟩, _⟩, hama0⟩, hamb0⟩, _⟩, _⟩, _⟩ := hbad
  have hab : a ≠ b := fun h => hab_ne (congrArg Fin.val h)
  have hama_f : (get7 s.aMask a.val).testBit j.val = false := by
    have := bne_zero_and_shiftLeft (get7 s.aMask a.val) j.val
    rw [hama0, bne_self_eq_false] at this; exact this.symm
  have hamb_f : (get7 s.aMask b.val).testBit j.val = false := by
    have := bne_zero_and_shiftLeft (get7 s.aMask b.val) j.val
    rw [hamb0, bne_self_eq_false] at this; exact this.symm
  have hnot_rem : ({vmap a, vmap b} : B) ∉ remaining M A :=
    fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨_, hAab, rfl⟩)
  have hpc_a : cmap j ∈ pc A (vmap a) := mem_pc.mpr ⟨_, hAab, by simp, rfl⟩
  have hpc_b : cmap j ∈ pc A (vmap b) := mem_pc.mpr ⟨_, hAab, by simp, rfl⟩
  have hand7 : ∀ x : Nat, x < 8 → x &&& 7 = x := fun x hx => by
    have : ∀ y : Fin 8, y.val &&& 7 = y.val := by decide
    exact this ⟨x, hx⟩
  have haca_lt7 : get3 s.acCnt a.val < 7 := by
    have h1 := hs.hacCnt_eq a
    have h2 : popc7 (get7 s.aMask a.val ||| (1 <<< j.val)) ≤ 7 := by
      rw [popc7_eq_card (or_lt_128 (get7_lt s.aMask a.val) (by
        rw [Nat.shiftLeft_eq, one_mul]
        exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 6)).trans_lt (by decide)))]
      exact (card_le_univ _).trans_eq (by decide)
    rw [popc7_or_bit (get7_lt s.aMask a.val) j.isLt hama_f] at h2
    omega
  have hacb_lt7 : get3 s.acCnt b.val < 7 := by
    have h1 := hs.hacCnt_eq b
    have h2 : popc7 (get7 s.aMask b.val ||| (1 <<< j.val)) ≤ 7 := by
      rw [popc7_eq_card (or_lt_128 (get7_lt s.aMask b.val) (by
        rw [Nat.shiftLeft_eq, one_mul]
        exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 6)).trans_lt (by decide)))]
      exact (card_le_univ _).trans_eq (by decide)
    rw [popc7_or_bit (get7_lt s.aMask b.val) j.isLt hamb_f] at h2
    omega
  have hs_rn := hs.orRNo_sound hnot_rem
  have hs_uy1 := hs.orUYes_sound (a := a) (bits := 1 <<< j.val) (fun k hk => by
    rw [testBit_one_shiftLeft] at hk; rw [show k = j from Fin.ext (of_decide_eq_true hk).symm]
    exact mem_union_right _ hpc_a)
  have hs_uy2 := hs_uy1.orUYes_sound (a := b) (bits := 1 <<< j.val) (fun k hk => by
    rw [testBit_one_shiftLeft] at hk; rw [show k = j from Fin.ext (of_decide_eq_true hk).symm]
    exact mem_union_right _ hpc_b)
  refine { hs with
    hrNo := hs_rn.hrNo
    hrNo_sym := hs_rn.hrNo_sym
    hrNo_diag := hs_rn.hrNo_diag
    huYes := hs_uy2.huYes
    haMask := fun v k hvk => by
      rw [testBit_or7 b.isLt v.isLt k.isLt] at hvk
      split_ifs at hvk with hvb
      · rw [testBit_or7 a.isLt v.isLt k.isLt, if_neg (fun h => hab (Fin.ext (h.symm.trans hvb)))] at hvk
        rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
        · exact hs.haMask v k h1
        · rw [testBit_one_shiftLeft] at h2
          rw [show v = b from Fin.ext hvb, show k = j from Fin.ext (of_decide_eq_true h2).symm]; exact hpc_b
      · rw [testBit_or7 a.isLt v.isLt k.isLt] at hvk
        split_ifs at hvk with hva
        · rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
          · exact hs.haMask v k h1
          · rw [testBit_one_shiftLeft] at h2
            rw [show v = a from Fin.ext hva, show k = j from Fin.ext (of_decide_eq_true h2).symm]; exact hpc_a
        · exact hs.haMask v k hvk
    haMask_edge := fun v k hvk => by
      have hgrow : ∀ (u : Fin 12) (l : Fin 7), (get7 s.aMask u.val).testBit l.val = true →
          (get7 (or7 (or7 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)) u.val).testBit l.val = true := by
        intro u l hul
        rw [testBit_or7 b.isLt u.isLt l.isLt]
        split_ifs
        · rw [testBit_or7 a.isLt u.isLt l.isLt]; split_ifs <;> simp [hul]
        · rw [testBit_or7 a.isLt u.isLt l.isLt]; split_ifs <;> simp [hul]
      rw [testBit_or7 b.isLt v.isLt k.isLt] at hvk
      split_ifs at hvk with hvb
      · have hve : v = b := Fin.ext hvb; subst hve
        rw [testBit_or7 a.isLt v.isLt k.isLt, if_neg (fun h => hab_ne h.symm)] at hvk
        rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
        · obtain ⟨u, huk, huA⟩ := hs.haMask_edge v k h1; exact ⟨u, hgrow u k huk, huA⟩
        · rw [testBit_one_shiftLeft] at h2
          have hke : k = j := Fin.ext (of_decide_eq_true h2).symm; subst hke
          refine ⟨a, ?_, Finset.pair_comm (vmap v) (vmap a) ▸ hAab⟩
          rw [testBit_or7 v.isLt a.isLt k.isLt, if_neg hab_ne, testBit_or7 a.isLt a.isLt k.isLt, if_pos rfl,
              testBit_one_shiftLeft]
          simp
      · rw [testBit_or7 a.isLt v.isLt k.isLt] at hvk
        split_ifs at hvk with hva
        · have hve : v = a := Fin.ext hva; subst hve
          rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
          · obtain ⟨u, huk, huA⟩ := hs.haMask_edge v k h1; exact ⟨u, hgrow u k huk, huA⟩
          · rw [testBit_one_shiftLeft] at h2
            have hke : k = j := Fin.ext (of_decide_eq_true h2).symm; subst hke
            refine ⟨b, ?_, hAab⟩
            rw [testBit_or7 b.isLt b.isLt k.isLt, if_pos rfl, testBit_one_shiftLeft]
            simp
        · obtain ⟨u, huk, huA⟩ := hs.haMask_edge v k hvk; exact ⟨u, hgrow u k huk, huA⟩
    haNbr := fun u v huv => by
      rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      · exact hs.haNbr u v h1
      · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a
          rw [show u = a from Fin.ext h1, show v = b from Fin.ext h2]; exact mem_image.mpr ⟨_, hAab, rfl⟩
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b
          rw [show u = b from Fin.ext h1, show v = a from Fin.ext h2, Finset.pair_comm]; exact mem_image.mpr ⟨_, hAab, rfl⟩
    haNbr_aMask := fun u v huv => by
      rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      · obtain ⟨k, hkm, hkA⟩ := hs.haNbr_aMask u v h1
        refine ⟨k, ?_, hkA⟩
        rw [testBit_or7 b.isLt u.isLt k.isLt]
        split_ifs
        · rw [testBit_or7 a.isLt u.isLt k.isLt]; split_ifs <;> simp [hkm]
        · rw [testBit_or7 a.isLt u.isLt k.isLt]; split_ifs <;> simp [hkm]
      · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a
          have hua : u = a := Fin.ext h1; have hvb : v = b := Fin.ext h2
          rw [hua, hvb]
          refine ⟨j, ?_, hAab⟩
          rw [testBit_or7 b.isLt a.isLt j.isLt, if_neg hab_ne, testBit_or7 a.isLt a.isLt j.isLt, if_pos rfl,
              testBit_one_shiftLeft]
          simp
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b
          have hub : u = b := Fin.ext h1; have hva : v = a := Fin.ext h2
          rw [hub, hva]
          refine ⟨j, ?_, Finset.pair_comm (vmap b) (vmap a) ▸ hAab⟩
          rw [testBit_or7 b.isLt b.isLt j.isLt, if_pos rfl, testBit_one_shiftLeft]
          simp
    haNbr_sym := fun u v => by
      rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt, testBit_or12 a.isLt b.isLt v.isLt u.isLt, hs.haNbr_sym u v]
      have h1 : (decide (u.val = a.val ∧ v.val = b.val) || decide (u.val = b.val ∧ v.val = a.val)) =
          (decide (v.val = a.val ∧ u.val = b.val) || decide (v.val = b.val ∧ u.val = a.val)) := by
        rw [Bool.or_comm]; congr 1 <;> simp only [decide_eq_decide] <;> exact and_comm
      rw [h1]
    hacCnt_eq := fun v => by
      rw [get3_set3 b.isLt v.isLt]
      split_ifs with hvb
      · have hv_eq : v = b := Fin.ext hvb; subst hv_eq
        rw [hand7 (get3 s.acCnt v.val + 1) (by omega), hs.hacCnt_eq v]
        have hmask_eq : get7 (or7 (or7 s.aMask a.val (1 <<< j.val)) v.val (1 <<< j.val)) v.val =
            get7 s.aMask v.val ||| (1 <<< j.val) := by
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 7
          · rw [testBit_or7 v.isLt v.isLt hk, if_pos rfl, testBit_or7 a.isLt v.isLt hk,
                if_neg (fun h => hab_ne h.symm), Nat.testBit_or]
          · have hk7 : 7 ≤ k := Nat.not_lt.mp hk
            have h1 : (get7 (or7 (or7 s.aMask a.val (1 <<< j.val)) v.val (1 <<< j.val)) v.val).testBit k = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 _ _ < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) hk7))
            have h2 : (get7 s.aMask v.val ||| (1 <<< j.val)).testBit k = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.aMask v.val ||| (1 <<< j.val) < 2 ^ 7 from
                or_lt_128 (get7_lt _ _) (by
                  rw [Nat.shiftLeft_eq, one_mul]
                  exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 6)).trans_lt (by decide)))
                (Nat.pow_le_pow_right (by omega) hk7))
            rw [h1, h2]
        rw [hmask_eq, popc7_or_bit (get7_lt s.aMask v.val) j.isLt hamb_f]
      · rw [get3_set3 a.isLt v.isLt]
        split_ifs with hva
        · have hv_eq : v = a := Fin.ext hva; subst hv_eq
          rw [hand7 (get3 s.acCnt v.val + 1) (by omega), hs.hacCnt_eq v]
          have hmask_eq : get7 (or7 (or7 s.aMask v.val (1 <<< j.val)) b.val (1 <<< j.val)) v.val =
              get7 s.aMask v.val ||| (1 <<< j.val) := by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 7
            · rw [testBit_or7 b.isLt v.isLt hk, if_neg hvb, testBit_or7 v.isLt v.isLt hk, if_pos rfl, Nat.testBit_or]
            · have hk7 : 7 ≤ k := Nat.not_lt.mp hk
              have h1 : (get7 (or7 (or7 s.aMask v.val (1 <<< j.val)) b.val (1 <<< j.val)) v.val).testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 _ _ < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) hk7))
              have h2 : (get7 s.aMask v.val ||| (1 <<< j.val)).testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.aMask v.val ||| (1 <<< j.val) < 2 ^ 7 from
                  or_lt_128 (get7_lt _ _) (by
                    rw [Nat.shiftLeft_eq, one_mul]
                    exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 6)).trans_lt (by decide)))
                  (Nat.pow_le_pow_right (by omega) hk7))
              rw [h1, h2]
          rw [hmask_eq, popc7_or_bit (get7_lt s.aMask v.val) j.isLt hama_f]
        · have hmask_eq : get7 (or7 (or7 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)) v.val =
              get7 s.aMask v.val := by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 7
            · rw [testBit_or7 b.isLt v.isLt hk, if_neg hvb, testBit_or7 a.isLt v.isLt hk, if_neg hva]
            · have hk7 : 7 ≤ k := Nat.not_lt.mp hk
              have h1 : (get7 (or7 (or7 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)) v.val).testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 _ _ < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) hk7))
              have h2 : (get7 s.aMask v.val).testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 _ _ < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) hk7))
              rw [h1, h2]
          rw [hmask_eq, hs.hacCnt_eq v]
    haEdges := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨hu, hv, hc', hmem, hnb⟩ := hs.haEdges e h1
        refine ⟨hu, hv, hc', hmem, ?_⟩
        rw [testBit_or12 a.isLt b.isLt hu hv, hnb, Bool.true_or]
      · rcases List.mem_singleton.mp h2 with rfl
        refine ⟨a.isLt, b.isLt, j.isLt, hAab, ?_⟩
        rw [testBit_or12 a.isLt b.isLt a.isLt b.isLt]; simp }

lemma hasDupW_true_exists {s : State} {seenW w : Nat} (h : hasDupW s seenW w = true) :
    ∃ w2, s.m ≤ w2 ∧ w2 < w ∧ seenW.testBit w2 = true ∧ sameW s w2 w = true := by
  unfold hasDupW at h
  split_ifs at h with hlt
  have hgo : ∀ rem ≤ w, hasDupW.go s seenW w rem = true →
      ∃ w2, s.m ≤ w2 ∧ w2 < w ∧ seenW.testBit w2 = true ∧ sameW s w2 w = true := by
    intro rem
    induction rem with
    | zero => intro _ hb; exact Bool.noConfusion hb
    | succ rem ih =>
      intro hle hb
      unfold hasDupW.go at hb; dsimp only at hb
      split_ifs at hb with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [bne_zero_and_shiftLeft] at hc
        exact ⟨w - 1 - rem, hc.1.1, by omega, hc.1.2, hc.2⟩
      · exact ih (by omega) hb
  exact hgo w (le_refl w) h

lemma setRNoSameW_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {cur : State}
    (hcur : Sound hL hM hc m hm vmap cmap A cur)
    {af wcf : Fin 12} (hwc_nea : wcf ≠ af)
    (hno_step : ∀ vmap' : Fin 12 ≃ V, Sound hL hM hc m hm vmap' cmap A cur →
      ({vmap' af, vmap' wcf} : B) ∉ remaining M A) :
    Sound hL hM hc m hm vmap cmap A (setRNoSameW cur af.val wcf.val) := by
  unfold setRNoSameW
  dsimp only
  have hbase := hcur.orRNo_sound (a := af) (b := wcf) (hno_step vmap hcur)
  split_ifs with hwm
  · exact hbase
  · have hgo : ∀ (k rn : Nat), k ≤ 12 →
        Sound hL hM hc m hm vmap cmap A { cur with rNo := rn } →
        Sound hL hM hc m hm vmap cmap A { cur with rNo := setRNoSameW.go cur af.val wcf.val k rn } := by
      intro k
      induction k with
      | zero => intro rn _ hrn; exact hrn
      | succ k ihk =>
        intro rn hk hrn
        unfold setRNoSameW.go
        split_ifs with hsame
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsame
          let uf : Fin 12 := ⟨k, by omega⟩
          have hnot_u : ({vmap af, vmap uf} : B) ∉ remaining M A := by
            intro hru
            have hu_nea : uf ≠ af := fun h => mem_pair_ne (mem_sdiff.mp hru).1 (congrArg vmap h.symm)
            have hsw := hcur.swap_sameW (a := wcf) (b := uf) hsame.2
            have hfix_a : Equiv.swap wcf uf af = af := Equiv.swap_apply_of_ne_of_ne hwc_nea.symm hu_nea.symm
            have hru' : ({((Equiv.swap wcf uf).trans vmap) af, ((Equiv.swap wcf uf).trans vmap) wcf} : B) ∈ remaining M A := by
              change ({vmap (Equiv.swap wcf uf af), vmap (Equiv.swap wcf uf wcf)} : B) ∈ remaining M A
              rw [hfix_a, Equiv.swap_apply_left]; exact hru
            exact hno_step _ hsw hru'
          exact ihk _ (by omega) (hrn.orRNo_sound (a := af) (b := uf) hnot_u)
        · exact ihk rn (by omega) hrn
    exact hgo 12 (or12 cur.rNo af.val wcf.val) (le_refl 12) hbase

lemma setRNoSameW_rno_mono (cur : State) {a wc : Nat} (ha : a < 12) (hwc : wc < 12) (w : Fin 12)
    (hw : (get12 cur.rNo a).testBit w.val = true) :
    (get12 (setRNoSameW cur a wc).rNo a).testBit w.val = true := by
  unfold setRNoSameW; dsimp only
  have h0 : (get12 (or12 cur.rNo a wc) a).testBit w.val = true := by
    rw [testBit_or12 ha hwc ha w.isLt, hw, Bool.true_or]
  split_ifs
  · exact h0
  · have hgo : ∀ (k rn : Nat), k ≤ 12 → (get12 rn a).testBit w.val = true →
        (get12 (setRNoSameW.go cur a wc k rn) a).testBit w.val = true := by
      intro k; induction k with
      | zero => intro rn _ h; exact h
      | succ k ihk =>
        intro rn hk h; unfold setRNoSameW.go; split_ifs
        · exact ihk _ (by omega) (by rw [testBit_or12 ha (by omega) ha w.isLt, h, Bool.true_or])
        · exact ihk rn (by omega) h
    exact hgo 12 _ (le_refl 12) h0

lemma setRNoSameW_wc (cur : State) {a wc : Nat} (ha : a < 12) (hwc : wc < 12) :
    (get12 (setRNoSameW cur a wc).rNo a).testBit wc = true := by
  unfold setRNoSameW; dsimp only
  have h0 : (get12 (or12 cur.rNo a wc) a).testBit wc = true := by
    rw [testBit_or12 ha hwc ha hwc]; simp
  split_ifs
  · exact h0
  · have hgo : ∀ (k rn : Nat), k ≤ 12 → (get12 rn a).testBit wc = true →
        (get12 (setRNoSameW.go cur a wc k rn) a).testBit wc = true := by
      intro k; induction k with
      | zero => intro rn _ h; exact h
      | succ k ihk =>
        intro rn hk h; unfold setRNoSameW.go; split_ifs
        · exact ihk _ (by omega) (by rw [testBit_or12 ha (by omega) ha hwc, h, Bool.true_or])
        · exact ihk rn (by omega) h
    exact hgo 12 _ (le_refl 12) h0

set_option maxHeartbeats 2400000 in
lemma runStep_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6} :
    ∀ (fuel : Nat) (vmap : Fin 12 ≃ V) (cmap : Fin 7 ≃ I) (A : Assign) (s : State)
      (toks rest : List Nat),
      Sound hL hM hc m hm vmap cmap A s →
      runStep fuel s toks = some rest → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hrun; simp [runStep] at hrun
  | succ fuel ih =>
    intro vmap cmap A s toks rest hs hrun
    cases toks with
    | nil => simp [runStep] at hrun
    | cons tok tl =>
      unfold runStep at hrun
      dsimp only at hrun
      split at hrun
      · -- 0: OP_DEAD_V
        set a := (tok >>> 5) &&& 15
        by_cases ha12 : a ≥ 12
        · rw [if_pos ha12] at hrun; exact nomatch hrun
        rw [if_neg ha12] at hrun
        have ha : a < 12 := by omega
        let af : Fin 12 := ⟨a, ha⟩
        split_ifs at hrun with hdead
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hdead
        rcases hdead with (((((h1 | h2) | h3) | h4) | h5) | h6)
        · obtain ⟨j, hj⟩ : ∃ j < 12, (get12 s.rYes a &&& get12 s.rNo a).testBit j = true := by
            by_contra! hall
            apply h1; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
            by_cases hj : j < 12
            · exact Bool.eq_false_iff.mpr (hall j hj)
            · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get12 s.rYes a &&& get12 s.rNo a < 2 ^ 12 from and_lt_4096 (get12_lt s.rNo a))
                (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
          rw [Nat.testBit_and, Bool.and_eq_true] at hj
          exact hs.hrNo af ⟨j, hj.1⟩ hj.2.2 (hs.hrYes af ⟨j, hj.1⟩ hj.2.1)
        · obtain ⟨j, hj⟩ : ∃ j < 7, (get7 s.uYes a &&& get7 s.uNo a).testBit j = true := by
            by_contra! hall
            apply h2; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
            by_cases hj : j < 7
            · exact Bool.eq_false_iff.mpr (hall j hj)
            · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.uYes a &&& get7 s.uNo a < 2 ^ 7 from and_lt_128 (get7_lt s.uNo a))
                (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
          rw [Nat.testBit_and, Bool.and_eq_true] at hj
          exact hs.huNo af ⟨j, hj.1⟩ hj.2.2 (hs.huYes af ⟨j, hj.1⟩ hj.2.1)
        · obtain ⟨j, hj⟩ : ∃ j < 7, (get7 s.aMask a &&& get7 s.uNo a).testBit j = true := by
            by_contra! hall
            apply h3; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
            by_cases hj : j < 7
            · exact Bool.eq_false_iff.mpr (hall j hj)
            · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.aMask a &&& get7 s.uNo a < 2 ^ 7 from and_lt_128 (get7_lt s.uNo a))
                (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
          rw [Nat.testBit_and, Bool.and_eq_true] at hj
          exact hs.huNo af ⟨j, hj.1⟩ hj.2.2 (mem_union_right _ (hs.haMask af ⟨j, hj.1⟩ hj.2.1))
        · obtain ⟨j, hj⟩ : ∃ j < 12, (get12 s.aNbr a &&& get12 s.rYes a).testBit j = true := by
            by_contra! hall
            apply h4; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
            by_cases hj : j < 12
            · exact Bool.eq_false_iff.mpr (hall j hj)
            · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get12 s.aNbr a &&& get12 s.rYes a < 2 ^ 12 from and_lt_4096 (get12_lt s.rYes a))
                (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
          rw [Nat.testBit_and, Bool.and_eq_true] at hj
          exact (mem_sdiff.mp (hs.hrYes af ⟨j, hj.1⟩ hj.2.2)).2 (hs.haNbr af ⟨j, hj.1⟩ hj.2.1)
        · have hlo1 := hs.hrdLo af
          have hlo2 := hs.ry_le_rdeg af
          have hhi1 := hs.hrdHi af
          have hhi2 := hs.hr5 (vmap af)
          have hhi3 := hs.rdeg_le_twelve_sub_rn af
          have hhi4 := hs.sumCap_bound af
          have huy := hs.uy_le_used af
          have hsp := residual_split hs.hA (vmap af)
          have hpm := hs.pdMax_bound af
          have hac := hs.hacCnt af
          change get3 s.rdLo a ≤ _ at hlo1
          change popc12 (get12 s.rYes a) ≤ _ at hlo2
          change _ ≤ get3 s.rdHi a at hhi1
          change _ ≤ 12 - popc12 (get12 s.rNo a) at hhi3
          change _ ≤ sumCap s a at hhi4
          change popc7 (get7 s.uYes a) ≤ _ at huy
          change _ ≤ pdMax s a at hpm
          change get3 s.acCnt a ≤ _ at hac
          omega
        · have hlo1 := hs.hrdLo af
          have hlo2 := hs.ry_le_rdeg af
          have huy := hs.uy_le_used af
          have hun := hs.used_le_seven_sub_un af
          have hsc := hs.sumCap_bound af
          change get3 s.rdLo a ≤ _ at hlo1
          change popc12 (get12 s.rYes a) ≤ _ at hlo2
          change popc7 (get7 s.uYes a) ≤ _ at huy
          change _ ≤ 7 - popc7 (get7 s.uNo a) at hun
          change _ ≤ sumCap s a at hsc
          omega
      · -- 1: OP_DEAD_SUM
        split_ifs at hrun with hgt
        rw [sumRdUy_eq] at hgt
        have hle : ∑ v : Fin 12, (get3 s.rdLo v.val + popc7 (get7 s.uYes v.val)) ≤
            ∑ v : Fin 12, (rdeg M A (vmap v) + (used c A (vmap v)).card) :=
          sum_le_sum fun v _ => add_le_add (hs.hrdLo v) (hs.uy_le_used v)
        have h1 : (∑ v : Fin 12, rdeg M A (vmap v)) = ∑ x : V, rdeg M A x := Equiv.sum_comp vmap (rdeg M A)
        have h2 : (∑ v : Fin 12, (used c A (vmap v)).card) = ∑ x : V, (used c A x).card :=
          Equiv.sum_comp vmap (fun x => (used c A x).card)
        have h3 : (∑ v : Fin 12, (rdeg M A (vmap v) + (used c A (vmap v)).card)) =
            (∑ v : Fin 12, rdeg M A (vmap v)) + (∑ v : Fin 12, (used c A (vmap v)).card) := sum_add_distrib
        have h100 := sum_rdeg_add_used_le_100 hL hM hc hs.hA
        omega
      · -- 2: OP_DEAD_D9
        split_ifs at hrun with hgt
        rw [popc12_eq_card (mkMustD9_lt s)] at hgt
        have hsub : (univ.filter fun v : Fin 12 => (mkMustD9 s).testBit v.val = true).image vmap ⊆
            univ.filter fun x : V => pd M x = 9 := by
          intro x hx; obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
          have htb := (mem_filter.mp hv).2
          rw [testBit_mkMustD9 s v.val v.isLt, decide_eq_true_eq] at htb
          have hlo := hs.hrdLo v; have huy := hs.uy_le_used v
          exact mem_filter.mpr ⟨mem_univ _, pd_eq_nine_of_rdeg_add_used_ge_ten hM hc hs.hA (by omega)⟩
        have hle := (card_le_card hsub).trans (card_D9_le_five hL hM)
        rw [card_image_of_injective _ vmap.injective] at hle
        omega
      · -- 3: OP_DEAD_C3
        set a := (tok >>> 5) &&& 15
        set b := (tok >>> 9) &&& 15
        set d := (tok >>> 13) &&& 15
        by_cases hge : (decide (a ≥ 12) || decide (b ≥ 12) || decide (d ≥ 12)) = true
        · rw [if_pos hge] at hrun; exact nomatch hrun
        rw [if_neg hge] at hrun
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hge
        let af : Fin 12 := ⟨a, hge.1.1⟩
        let bf : Fin 12 := ⟨b, hge.1.2⟩
        let df : Fin 12 := ⟨d, hge.2⟩
        split_ifs at hrun with hc3
        simp only [Bool.and_eq_true, beq_iff_eq, bne_zero_and_shiftLeft] at hc3
        obtain ⟨⟨⟨⟨⟨ha5, hb5⟩, hd5⟩, hab⟩, had⟩, hbd⟩ := hc3
        exact hs.no_c3_of_rYes (le_antisymm (hs.hr5 _) (ha5 ▸ hs.hrdLo af))
          (le_antisymm (hs.hr5 _) (hb5 ▸ hs.hrdLo bf))
          (le_antisymm (hs.hr5 _) (hd5 ▸ hs.hrdLo df))
          (hs.hrYes af bf hab) (hs.hrYes af df had) (hs.hrYes bf df hbd)
      · -- 4: OP_DEAD_PAIR
        set a := (tok >>> 5) &&& 15
        set b := (tok >>> 9) &&& 15
        by_cases hge : (decide (a ≥ 12) || decide (b ≥ 12)) = true
        · rw [if_pos hge] at hrun; exact nomatch hrun
        rw [if_neg hge] at hrun
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hge
        let af : Fin 12 := ⟨a, hge.1⟩
        let bf : Fin 12 := ⟨b, hge.2⟩
        split_ifs at hrun with hp
        simp only [Bool.and_eq_true, bne_zero_and_shiftLeft, decide_eq_true_eq] at hp
        have hpair := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin (hs.hrYes af bf hp.1)
          (hs.sumCap_bound af) (hs.sumCap_bound bf)
        have hov := hs.inter_uYes_le af bf
        have hla := hs.hrdLo af; have hlb := hs.hrdLo bf
        dsimp only [af, bf] at hpair hov hla hlb
        omega
      · -- 5: OP_DEAD_DC
        split_ifs at hrun with hdead
        exact checkDualDC_sound hs hdead
      · -- 6: OP_V_UPD
        set a := (tok >>> 5) &&& 15
        by_cases ha12 : a ≥ 12
        · rw [if_pos ha12] at hrun; exact nomatch hrun
        rw [if_neg ha12] at hrun
        let af : Fin 12 := ⟨a, by omega⟩
        have hs1 := hs.setRdLo_sound (a := af) (hs.ry_le_rdeg af)
        have hrh_ge : rdeg M A (vmap af) ≤ min (get3 (setRdLo s a (popc12 (get12 s.rYes a))).rdHi a)
            (min 5 (min (12 - popc12 (get12 s.rNo a)) (min (sumCap s a - popc7 (get7 s.uYes a))
              (pdMax s a - get3 (setRdLo s a (popc12 (get12 s.rYes a))).acCnt a)))) := by
          have h1 := hs1.hrdHi af; have h2 := hs.hr5 (vmap af); have h3 := hs.rdeg_le_twelve_sub_rn af
          have h4 := hs.sumCap_bound af; have h5 := hs.uy_le_used af
          have h6 := residual_split hs.hA (vmap af); have h7 := hs.pdMax_bound af; have h8 := hs1.hacCnt af
          dsimp only [af] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
          omega
        have hs2 := hs1.setRdHi_sound (a := af) hrh_ge
        set s1 := setRdLo s a (popc12 (get12 s.rYes a))
        set s2 := setRdHi s1 a (min (get3 s1.rdHi a) (min 5 (min (12 - popc12 (get12 s.rNo a))
          (min (sumCap s a - popc7 (get7 s.uYes a)) (pdMax s a - get3 s1.acCnt a)))))
        have hs2_uy : s2.uYes = s.uYes := by
          dsimp only [s2, s1, setRdHi, setRdLo]; split_ifs <;> rfl
        have hs2_un : s2.uNo = s.uNo := by
          dsimp only [s2, s1, setRdHi, setRdLo]; split_ifs <;> rfl
        have hs2_ry : s2.rYes = s.rYes := by
          dsimp only [s2, s1, setRdHi, setRdLo]; split_ifs <;> rfl
        have hs2_rn : s2.rNo = s.rNo := by
          dsimp only [s2, s1, setRdHi, setRdLo]; split_ifs <;> rfl
        have hs2_cap : s2.cap8 = s.cap8 := by
          dsimp only [s2, s1, setRdHi, setRdLo]; split_ifs <;> rfl
        have hs3 : Sound hL hM hc m hm vmap cmap A
            (if (popc7 (get7 s.uYes a) == min (7 - popc7 (get7 s.uNo a)) (sumCap s a - get3 s2.rdLo a)) = true
             then { s2 with uNo := or7 s2.uNo a (0x7f - get7 s2.uYes a) } else s2) := by
          split_ifs with heq
          · have heq' : popc7 (get7 s.uYes a) = min (7 - popc7 (get7 s.uNo a)) (sumCap s a - get3 s2.rdLo a) :=
              beq_iff_eq.mp heq
            refine hs2.orUNo_sound (a := af) fun j hj => ?_
            rw [testBit_compl7 (get7_lt s2.uYes a) j.isLt, Bool.not_eq_true'] at hj
            have hcard : (used c A (vmap af)).card = popc7 (get7 s2.uYes a) := by
              have hlo := hs2.uy_le_used af; have hun := hs2.used_le_seven_sub_un af
              have hsc := hs2.sumCap_bound af; have hrl := hs2.hrdLo af
              have hsc_eq : sumCap s2 a = sumCap s a := by unfold sumCap; rw [hs2_cap]
              dsimp only [af] at hlo hun hsc hrl ⊢
              rw [hs2_uy] at hlo ⊢; rw [hs2_un] at hun; rw [hsc_eq] at hsc; omega
            have heq_set : (univ.filter fun k : Fin 7 => (get7 s2.uYes a).testBit k.val = true).image cmap =
                used c A (vmap af) := by
              refine eq_of_subset_of_card_le (fun col hcol => by
                obtain ⟨k, hk, rfl⟩ := mem_image.mp hcol; exact hs2.huYes af k (mem_filter.mp hk).2) ?_
              rw [card_image_of_injective _ cmap.injective, ← popc7_eq_card (get7_lt s2.uYes a), hcard]
            intro hmem; rw [← heq_set] at hmem
            obtain ⟨k, hk, hkj⟩ := mem_image.mp hmem
            have := cmap.injective hkj; subst this
            rw [(mem_filter.mp hk).2] at hj; exact Bool.noConfusion hj
          · exact hs2
        set s3 := if (popc7 (get7 s.uYes a) == min (7 - popc7 (get7 s.uNo a)) (sumCap s a - get3 s2.rdLo a)) = true
          then { s2 with uNo := or7 s2.uNo a (0x7f - get7 s2.uYes a) } else s2
        have hs3_ry : s3.rYes = s.rYes := by dsimp only [s3]; split_ifs <;> exact hs2_ry
        have hs3_rn : s3.rNo = s.rNo := by dsimp only [s3]; split_ifs <;> exact hs2_rn
        have hs4 : Sound hL hM hc m hm vmap cmap A
            (if (get3 s3.rdLo a == 12 - popc12 (get12 s.rNo a)) = true
             then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3) := by
          split_ifs with heq
          · have heq' : get3 s3.rdLo a = 12 - popc12 (get12 s3.rNo a) := by
              rw [hs3_rn]; exact beq_iff_eq.mp heq
            have hnb_eq : ∀ w : Fin 12, (0xfff - get12 s3.rNo a).testBit w.val = true →
                ({vmap af, vmap w} : B) ∈ remaining M A := by
              intro w hw
              rw [testBit_compl12 (get12_lt s3.rNo a) w.isLt, Bool.not_eq_true'] at hw
              have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
              let S_no := (univ.filter fun u : Fin 12 => (get12 s3.rNo a).testBit u.val = true).image vmap
              have hdisj : Disjoint (nb (remaining M A) (vmap af)) S_no := by
                rw [disjoint_left]; intro x hxn hxno
                obtain ⟨u, hu, rfl⟩ := mem_image.mp hxno
                exact hs3.hrNo af u (mem_filter.mp hu).2 (mem_nb.mp hxn)
              have hcard_nb : (nb (remaining M A) (vmap af)).card = 12 - popc12 (get12 s3.rNo a) := by
                rw [nb_card hrem2]; change rdeg M A (vmap af) = _
                have h1 := hs3.hrdLo af; have h2 := hs3.rdeg_le_twelve_sub_rn af
                dsimp only [af] at h1 h2 ⊢; omega
              have hcard_un : (nb (remaining M A) (vmap af) ∪ S_no).card = 12 := by
                rw [card_union_of_disjoint hdisj, hcard_nb, card_image_of_injective _ vmap.injective,
                    ← popc12_eq_card (get12_lt s3.rNo a)]
                have hpop12 : popc12 (get12 s3.rNo a) ≤ 12 := by
                  rw [popc12_eq_card (get12_lt s3.rNo a)]; exact (card_le_univ _).trans_eq (by decide)
                omega
              have huniv : nb (remaining M A) (vmap af) ∪ S_no = univ :=
                eq_univ_of_card _ (hcard_un.trans (by decide))
              have hmem : vmap w ∈ nb (remaining M A) (vmap af) ∪ S_no := huniv ▸ mem_univ _
              rcases mem_union.mp hmem with h1 | h2
              · exact mem_nb.mp h1
              · obtain ⟨u, hu, huw⟩ := mem_image.mp h2
                have := vmap.injective huw; subst this
                rw [(mem_filter.mp hu).2] at hw; exact Bool.noConfusion hw
            refine { hs3 with
              hrYes := fun u v huv => by
                rw [testBit_orMaskRYes af.isLt u.isLt v.isLt] at huv
                rcases Bool.or_eq_true_iff.mp huv with h1 | h2
                · exact hs3.hrYes u v h1
                · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
                  · obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h2a
                    rw [show u = af from Fin.ext (of_decide_eq_true h1)]; exact hnb_eq v h2
                  · obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h2b
                    rw [show v = af from Fin.ext (of_decide_eq_true h1), Finset.pair_comm]; exact hnb_eq u h2
              hrYes_sym := fun u v => by
                rw [testBit_orMaskRYes af.isLt u.isLt v.isLt, testBit_orMaskRYes af.isLt v.isLt u.isLt,
                    hs3.hrYes_sym u v, Bool.or_comm ((decide (u.val = a) && _))] }
          · exact hs3
        set s4 := if (get3 s3.rdLo a == 12 - popc12 (get12 s.rNo a)) = true
          then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3
        have hs5 : Sound hL hM hc m hm vmap cmap A
            (if (popc12 (get12 s.rYes a) == get3 s4.rdHi a) = true
             then { s4 with rNo := orMaskRYes s4.rNo a (0xfff - get12 s4.rYes a) } else s4) := by
          split_ifs with heq
          · have heq' : popc12 (get12 s4.rYes a) = get3 s4.rdHi a := by
              have h1 := beq_iff_eq.mp heq
              have h2 := hs4.ry_le_rdeg af; have h3 := hs4.hrdHi af
              have h4 : popc12 (get12 s.rYes a) ≤ popc12 (get12 s4.rYes a) := by
                dsimp only [s4]; split_ifs
                · rw [popc12_eq_card (get12_lt s.rYes a), popc12_eq_card (get12_lt _ a)]
                  refine card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, ?_⟩
                  rw [testBit_orMaskRYes af.isLt af.isLt w.isLt, hs3_ry, (mem_filter.mp hw).2, Bool.true_or]
                · rw [hs3_ry]
              dsimp only [af] at h2 h3
              omega
            have hnot_nb : ∀ w : Fin 12, (0xfff - get12 s4.rYes a).testBit w.val = true →
                ({vmap af, vmap w} : B) ∉ remaining M A := by
              intro w hw
              rw [testBit_compl12 (get12_lt s4.rYes a) w.isLt, Bool.not_eq_true'] at hw
              have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
              have hcard : (nb (remaining M A) (vmap af)).card = popc12 (get12 s4.rYes a) := by
                rw [nb_card hrem2]; change rdeg M A (vmap af) = _
                have h1 := hs4.ry_le_rdeg af; have h2 := hs4.hrdHi af
                dsimp only [af] at h1 h2 ⊢; omega
              have hset : (univ.filter fun u : Fin 12 => (get12 s4.rYes a).testBit u.val = true).image vmap =
                  nb (remaining M A) (vmap af) := by
                refine eq_of_subset_of_card_le (fun x hx => by
                  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact mem_nb.mpr (hs4.hrYes af u (mem_filter.mp hu).2)) ?_
                rw [card_image_of_injective _ vmap.injective, ← popc12_eq_card (get12_lt s4.rYes a), hcard]
              intro hmem
              have hmem' : vmap w ∈ nb (remaining M A) (vmap af) := mem_nb.mpr hmem
              rw [← hset] at hmem'
              obtain ⟨u, hu, huw⟩ := mem_image.mp hmem'
              have := vmap.injective huw; subst this
              rw [(mem_filter.mp hu).2] at hw; exact Bool.noConfusion hw
            refine { hs4 with
              hrNo := fun u v huv => by
                rw [testBit_orMaskRYes af.isLt u.isLt v.isLt] at huv
                rcases Bool.or_eq_true_iff.mp huv with h1 | h2
                · exact hs4.hrNo u v h1
                · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
                  · obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h2a
                    rw [show u = af from Fin.ext (of_decide_eq_true h1)]; exact hnot_nb v h2
                  · obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h2b
                    rw [show v = af from Fin.ext (of_decide_eq_true h1), Finset.pair_comm]; exact hnot_nb u h2
              hrNo_sym := fun u v => by
                rw [testBit_orMaskRYes af.isLt u.isLt v.isLt, testBit_orMaskRYes af.isLt v.isLt u.isLt,
                    hs4.hrNo_sym u v, Bool.or_comm ((decide (u.val = a) && _))]
              hrNo_diag := fun v => by
                rw [testBit_orMaskRYes af.isLt v.isLt v.isLt, hs4.hrNo_diag v, Bool.true_or] }
          · exact hs4
        exact ih vmap cmap A _ tl rest hs5 hrun
      · -- 7: OP_CAP8
        set m9 := mkMustD9 s
        by_cases hne5 : popc12 m9 ≠ 5
        · rw [if_pos (by simp [hne5])] at hrun; exact nomatch hrun
        rw [if_neg (by simp [hne5])] at hrun
        have hm9_5 : popc12 m9 = 5 := Classical.not_not.mp hne5
        have hsub : (univ.filter fun v : Fin 12 => m9.testBit v.val = true).image vmap ⊆
            univ.filter fun x : V => pd M x = 9 := by
          intro x hx; obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
          have htb := (mem_filter.mp hv).2
          rw [testBit_mkMustD9 s v.val v.isLt, decide_eq_true_eq] at htb
          have hlo := hs.hrdLo v; have huy := hs.uy_le_used v
          exact mem_filter.mpr ⟨mem_univ _, pd_eq_nine_of_rdeg_add_used_ge_ten hM hc hs.hA (by omega)⟩
        have heq_D9 : (univ.filter fun v : Fin 12 => m9.testBit v.val = true).image vmap =
            univ.filter fun x : V => pd M x = 9 := by
          refine eq_of_subset_of_card_le hsub ?_
          rw [card_image_of_injective _ vmap.injective, ← popc12_eq_card (mkMustD9_lt s), hm9_5]
          exact card_D9_le_five hL hM
        have hs' : Sound hL hM hc m hm vmap cmap A { s with cap8 := s.cap8 ||| (0xfff - m9) } :=
          { hs with
            hcap8 := fun v hv => by
              rw [Nat.testBit_or, Bool.or_eq_true] at hv
              rcases hv with h1 | h2
              · exact hs.hcap8 v h1
              · rw [testBit_compl12 (mkMustD9_lt s) v.isLt, Bool.not_eq_true'] at h2
                have hle9 := pd_le_nine hM (vmap v)
                by_contra! hgt
                have hpd9 : pd M (vmap v) = 9 := by omega
                have hmem : vmap v ∈ (univ.filter fun x : V => pd M x = 9) := mem_filter.mpr ⟨mem_univ _, hpd9⟩
                rw [← heq_D9] at hmem
                obtain ⟨u, hu, huv⟩ := mem_image.mp hmem
                have := vmap.injective huv; subst this
                rw [(mem_filter.mp hu).2] at h2; exact Bool.noConfusion h2 }
        exact ih vmap cmap A _ tl rest hs' hrun
      · -- 8: OP_C3_HI
        set a := (tok >>> 5) &&& 15
        set b := (tok >>> 9) &&& 15
        set d := (tok >>> 13) &&& 15
        by_cases hge : (decide (a ≥ 12) || decide (b ≥ 12) || decide (d ≥ 12)) = true
        · rw [if_pos hge] at hrun; exact nomatch hrun
        rw [if_neg hge] at hrun
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hge
        let af : Fin 12 := ⟨a, hge.1.1⟩
        let bf : Fin 12 := ⟨b, hge.1.2⟩
        let df : Fin 12 := ⟨d, hge.2⟩
        split_ifs at hrun with hc3
        simp only [Bool.and_eq_true, beq_iff_eq, bne_zero_and_shiftLeft] at hc3
        obtain ⟨⟨⟨⟨ha5, hb5⟩, hab⟩, had⟩, hbd⟩ := hc3
        have hd4 : rdeg M A (vmap df) ≤ 4 := by
          by_contra! hgt
          exact hs.no_c3_of_rYes (le_antisymm (hs.hr5 _) (ha5 ▸ hs.hrdLo af))
            (le_antisymm (hs.hr5 _) (hb5 ▸ hs.hrdLo bf))
            (le_antisymm (hs.hr5 _) hgt)
            (hs.hrYes af bf hab) (hs.hrYes af df had) (hs.hrYes bf df hbd)
        exact ih vmap cmap A _ tl rest (hs.setRdHi_sound hd4) hrun
      · -- 9: OP_C3_NO
        set a := (tok >>> 5) &&& 15
        set b := (tok >>> 9) &&& 15
        set d := (tok >>> 13) &&& 15
        by_cases hge : (decide (a ≥ 12) || decide (b ≥ 12) || decide (d ≥ 12)) = true
        · rw [if_pos hge] at hrun; exact nomatch hrun
        rw [if_neg hge] at hrun
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hge
        let af : Fin 12 := ⟨a, hge.1.1⟩
        let bf : Fin 12 := ⟨b, hge.1.2⟩
        let df : Fin 12 := ⟨d, hge.2⟩
        split_ifs at hrun with hc3
        simp only [Bool.and_eq_true, beq_iff_eq, bne_zero_and_shiftLeft] at hc3
        obtain ⟨⟨⟨⟨ha5, hb5⟩, hd5⟩, hab⟩, had⟩ := hc3
        have hnot : ({vmap bf, vmap df} : B) ∉ remaining M A := fun hbd =>
          hs.no_c3_of_rYes (le_antisymm (hs.hr5 _) (ha5 ▸ hs.hrdLo af))
            (le_antisymm (hs.hr5 _) (hb5 ▸ hs.hrdLo bf))
            (le_antisymm (hs.hr5 _) (hd5 ▸ hs.hrdLo df))
            (hs.hrYes af bf hab) (hs.hrYes af df had) hbd
        exact ih vmap cmap A _ tl rest (hs.orRNo_sound hnot) hrun
      · -- 10: OP_PAIR_Y
        set a := (tok >>> 5) &&& 15
        set b := (tok >>> 9) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (b ≥ 12) || ((get12 s.rYes a &&& (1 <<< b)) == 0)) = true
        · rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le] at hbad
        let af : Fin 12 := ⟨a, hbad.1.1⟩
        let bf : Fin 12 := ⟨b, hbad.1.2⟩
        have hab_tb : (get12 s.rYes a).testBit b = true := by
          rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr hbad.2
        have hrab := hs.hrYes af bf hab_tb
        have hna := no_add hs.hA hs.hmin hrab
        have hs1a := hs.orUYes_sound (a := af) (bits := get7 s.uNo b) fun j hj =>
          (mem_union.mp (hna ▸ mem_univ (cmap j))).resolve_right (hs.huNo bf j hj)
        have hs1 := hs1a.orUYes_sound (a := bf) (bits := get7 s.uNo a) fun j hj =>
          (mem_union.mp (hna ▸ mem_univ (cmap j))).resolve_left (hs.huNo af j hj)
        have hpair := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin hrab (hs.sumCap_bound af) (hs.sumCap_bound bf)
        have hov := hs.inter_uYes_le af bf
        have hla := hs.hrdLo af; have hlb := hs.hrdLo bf
        dsimp only [af, bf] at hpair hov hla hlb
        have hs2 : Sound hL hM hc m hm vmap cmap A
            (if sumCap s a + sumCap s b - 7 ≥ popc7 (get7 s.uYes a &&& get7 s.uYes b) + get3 s.rdLo b
             then setRdHi { s with uYes := or7 (or7 s.uYes a (get7 s.uNo b)) b (get7 s.uNo a) } a
               (sumCap s a + sumCap s b - 7 - popc7 (get7 s.uYes a &&& get7 s.uYes b) - get3 s.rdLo b)
             else { s with uYes := or7 (or7 s.uYes a (get7 s.uNo b)) b (get7 s.uNo a) }) := by
          split_ifs with hge
          · exact hs1.setRdHi_sound (a := af) (by dsimp only [af]; omega)
          · exact hs1
        set s2 := if sumCap s a + sumCap s b - 7 ≥ popc7 (get7 s.uYes a &&& get7 s.uYes b) + get3 s.rdLo b
          then setRdHi { s with uYes := or7 (or7 s.uYes a (get7 s.uNo b)) b (get7 s.uNo a) } a
            (sumCap s a + sumCap s b - 7 - popc7 (get7 s.uYes a &&& get7 s.uYes b) - get3 s.rdLo b)
          else { s with uYes := or7 (or7 s.uYes a (get7 s.uNo b)) b (get7 s.uNo a) }
        have hs3 : Sound hL hM hc m hm vmap cmap A
            (if sumCap s a + sumCap s b - 7 ≥ popc7 (get7 s.uYes a &&& get7 s.uYes b) + get3 s2.rdLo a
             then setRdHi s2 b (sumCap s a + sumCap s b - 7 - popc7 (get7 s.uYes a &&& get7 s.uYes b) - get3 s2.rdLo a)
             else s2) := by
          split_ifs with hge
          · have hla2 := hs2.hrdLo af
            dsimp only [af] at hla2
            exact hs2.setRdHi_sound (a := bf) (by dsimp only [bf]; omega)
          · exact hs2
        exact ih vmap cmap A _ tl rest hs3 hrun
      · -- 11: OP_PAIR_N
        set a := (tok >>> 5) &&& 15
        set b := (tok >>> 9) &&& 15
        by_cases hge : (decide (a ≥ 12) || decide (b ≥ 12)) = true
        · rw [if_pos hge] at hrun; exact nomatch hrun
        rw [if_neg hge] at hrun
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hge
        let af : Fin 12 := ⟨a, hge.1⟩
        let bf : Fin 12 := ⟨b, hge.2⟩
        split_ifs at hrun with hcond
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
        have hnot : ({vmap af, vmap bf} : B) ∉ remaining M A := by
          intro hrab
          rcases hcond with hdisj | hov_gt
          · obtain ⟨j, hj⟩ : ∃ j < 7, (get7 s.uNo a &&& get7 s.uNo b).testBit j = true := by
              by_contra! hall
              apply hdisj; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
              by_cases hj : j < 7
              · exact Bool.eq_false_iff.mpr (hall j hj)
              · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.uNo a &&& get7 s.uNo b < 2 ^ 7 from and_lt_128 (get7_lt s.uNo b))
                  (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
            rw [Nat.testBit_and, Bool.and_eq_true] at hj
            have hna := no_add hs.hA hs.hmin hrab
            rcases mem_union.mp (hna ▸ mem_univ (cmap ⟨j, hj.1⟩)) with h1 | h2
            · exact hs.huNo af ⟨j, hj.1⟩ hj.2.1 h1
            · exact hs.huNo bf ⟨j, hj.1⟩ hj.2.2 h2
          · have hpair := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin hrab (hs.sumCap_bound af) (hs.sumCap_bound bf)
            have hov := hs.inter_uYes_le af bf
            have hla := hs.hrdLo af; have hlb := hs.hrdLo bf
            dsimp only [af, bf] at hpair hov hla hlb
            omega
        exact ih vmap cmap A _ tl rest (hs.orRNo_sound hnot) hrun
      · -- 12: OP_A_TRIG
        set k := (tok >>> 5) &&& 31
        set dir := (tok >>> 10) &&& 1
        set u := (tok >>> 11) &&& 15
        by_cases hu12 : u ≥ 12
        · rw [if_pos hu12] at hrun; exact nomatch hrun
        rw [if_neg hu12] at hrun
        cases hget : getAEdge s.aEdges k with
        | none => rw [hget] at hrun; exact nomatch hrun
        | some edge =>
          rcases edge with ⟨eu, ev, col⟩
          rw [hget] at hrun; dsimp only at hrun
          obtain ⟨heu, hev, hcol, hmemA, _⟩ := hs.haEdges _ (getAEdge_mem hget)
          set v := if dir == 0 then eu else ev
          set w := if dir == 0 then ev else eu
          have hv12 : v < 12 := by dsimp only [v]; split_ifs <;> assumption
          have hw12 : w < 12 := by dsimp only [w]; split_ifs <;> assumption
          let vf : Fin 12 := ⟨v, hv12⟩
          let wf : Fin 12 := ⟨w, hw12⟩
          let uf : Fin 12 := ⟨u, by omega⟩
          let cf : Fin 7 := ⟨col, hcol⟩
          have hp : (({vmap vf, vmap wf} : B), cmap cf) ∈ A := by
            by_cases hd0 : (dir == 0) = true
            · simpa [vf, wf, v, w, hd0, cf] using hmemA
            · have hd0f := Bool.eq_false_iff.mpr hd0
              rw [Finset.pair_comm]; simpa [vf, wf, v, w, hd0f, cf] using hmemA
          by_cases hbad : ((u == v) || (u == w) || ((get12 s.rYes v &&& (1 <<< u)) == 0) || ((get7 s.uNo u &&& (1 <<< col)) == 0)) = true
          · rw [if_pos hbad] at hrun; exact nomatch hrun
          rw [if_neg hbad] at hrun
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
          have hvu_tb : (get12 s.rYes v).testBit u = true := by
            rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr hbad.1.2
          have hcu_tb : (get7 s.uNo u).testBit col = true := by
            rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr hbad.2
          have hvuR : ({vmap uf, vmap vf} : B) ∈ remaining M A := Finset.pair_comm (vmap uf) (vmap vf) ▸ hs.hrYes vf uf hvu_tb
          have hcuN : cmap cf ∉ used c A (vmap uf) := hs.huNo uf cf hcu_tb
          have huniv := recolor_used_univ hs.hA hs.hmin hvuR hp hcuN
          have hrge := (swap_rdeg_ge hs.hA hs.hmin hvuR hp hcuN).2
          have hs1a := hs.orUYes_sound (a := wf) (bits := get7 s.uNo v) fun j hj =>
            (mem_union.mp (huniv ▸ mem_univ (cmap j))).resolve_left (hs.huNo vf j hj)
          have hs1 := hs1a.orUYes_sound (a := vf) (bits := get7 s.uNo w) fun j hj =>
            (mem_union.mp (huniv ▸ mem_univ (cmap j))).resolve_right (hs.huNo wf j hj)
          have hs2 : Sound hL hM hc m hm vmap cmap A
              (if get3 s.rdLo u > 0
               then setRdLo { s with uYes := or7 (or7 s.uYes w (get7 s.uNo v)) v (get7 s.uNo w) } w (get3 s.rdLo u - 1)
               else { s with uYes := or7 (or7 s.uYes w (get7 s.uNo v)) v (get7 s.uNo w) }) := by
            by_cases hpos : get3 s.rdLo u > 0
            · rw [if_pos hpos]
              have hlu := hs.hrdLo uf; dsimp only [uf, wf] at hlu hrge
              exact hs1.setRdLo_sound (a := wf) (by dsimp only [wf]; omega)
            · rw [if_neg hpos]; exact hs1
          exact ih vmap cmap A _ tl rest hs2 hrun
      · -- 13: OP_L3
        set k := (tok >>> 5) &&& 31
        set dir := (tok >>> 10) &&& 1
        set u := (tok >>> 11) &&& 15
        set z := (tok >>> 15) &&& 15
        by_cases hge : (decide (u ≥ 12) || decide (z ≥ 12)) = true
        · rw [if_pos hge] at hrun; exact nomatch hrun
        rw [if_neg hge] at hrun
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hge
        cases hget : getAEdge s.aEdges k with
        | none => rw [hget] at hrun; exact nomatch hrun
        | some edge =>
          rcases edge with ⟨eu, ev, col⟩
          rw [hget] at hrun; dsimp only at hrun
          obtain ⟨heu, hev, hcol, hmemA, _⟩ := hs.haEdges _ (getAEdge_mem hget)
          set v := if dir == 0 then eu else ev
          set w := if dir == 0 then ev else eu
          have hv12 : v < 12 := by dsimp only [v]; split_ifs <;> assumption
          have hw12 : w < 12 := by dsimp only [w]; split_ifs <;> assumption
          let vf : Fin 12 := ⟨v, hv12⟩
          let wf : Fin 12 := ⟨w, hw12⟩
          let uf : Fin 12 := ⟨u, hge.1⟩
          let zf : Fin 12 := ⟨z, hge.2⟩
          let cf : Fin 7 := ⟨col, hcol⟩
          have hp : (({vmap vf, vmap wf} : B), cmap cf) ∈ A := by
            by_cases hd0 : (dir == 0) = true
            · simpa [vf, wf, v, w, hd0, cf] using hmemA
            · have hd0f := Bool.eq_false_iff.mpr hd0
              rw [Finset.pair_comm]; simpa [vf, wf, v, w, hd0f, cf] using hmemA
          by_cases hbad : ((u == v) || (u == w) || (z == u) || (z == v) || (z == w) ||
              ((get12 s.rYes v &&& (1 <<< u)) == 0) || ((get7 s.uNo u &&& (1 <<< col)) == 0)) = true
          · rw [if_pos hbad] at hrun; exact nomatch hrun
          rw [if_neg hbad] at hrun
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
          have hzu_ne : vmap zf ≠ vmap uf := fun h => hbad.1.1.1.1.2 (congrArg Fin.val (vmap.injective h))
          have hvu_tb : (get12 s.rYes v).testBit u = true := by
            rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr hbad.1.2
          have hcu_tb : (get7 s.uNo u).testBit col = true := by
            rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr hbad.2
          have hvuR := hs.hrYes vf uf hvu_tb
          have hcuN := hs.huNo uf cf hcu_tb
          have hs1 : Sound hL hM hc m hm vmap cmap A
              (if (get12 s.rYes w &&& (1 <<< z)) != 0 then { s with uYes := or7 s.uYes z (1 <<< col) } else s) := by
            by_cases hwz : ((get12 s.rYes w &&& (1 <<< z)) != 0) = true
            · rw [if_pos hwz]
              rw [bne_zero_and_shiftLeft] at hwz
              have hcz := no_two_add_after_drop hs.hA hs.hmin hp hvuR hcuN (hs.hrYes wf zf hwz) hzu_ne
              exact hs.orUYes_sound (a := zf) (bits := 1 <<< col) fun j hj => by
                rw [testBit_one_shiftLeft] at hj; rw [show j = cf from Fin.ext (of_decide_eq_true hj).symm]; exact hcz
            · rw [if_neg hwz]; exact hs
          set s1 := if (get12 s.rYes w &&& (1 <<< z)) != 0 then { s with uYes := or7 s.uYes z (1 <<< col) } else s
          have hs2 : Sound hL hM hc m hm vmap cmap A
              (if (get7 s1.uNo z &&& (1 <<< col)) != 0 then { s1 with rNo := or12 s1.rNo w z } else s1) := by
            by_cases hcz : ((get7 s1.uNo z &&& (1 <<< col)) != 0) = true
            · rw [if_pos hcz]
              rw [bne_zero_and_shiftLeft] at hcz
              have hnot : ({vmap wf, vmap zf} : B) ∉ remaining M A := fun hwz =>
                hs1.huNo zf cf hcz (no_two_add_after_drop hs.hA hs.hmin hp hvuR hcuN hwz hzu_ne)
              change Sound hL hM hc m hm vmap cmap A { s1 with rNo := or12 s1.rNo wf.val zf.val }
              exact hs1.orRNo_sound (a := wf) (b := zf) hnot
            · rw [if_neg hcz]; exact hs1
          exact ih vmap cmap A _ tl rest hs2 hrun
      · -- 16: OP_BRANCH_A
        set a := (tok >>> 5) &&& 15
        set cMask := (tok >>> 9) &&& 127
        by_cases ha12 : a ≥ 12
        · rw [if_pos ha12] at hrun; exact nomatch hrun
        rw [if_neg ha12] at hrun
        let af : Fin 12 := ⟨a, by omega⟩
        set uy := popc7 (get7 s.uYes a)
        set need := 2 * uy + get3 s.rdLo a
        by_cases hle : need ≤ 11 + get3 s.acCnt a
        · rw [if_pos hle] at hrun; exact nomatch hrun
        rw [if_neg hle] at hrun
        set remN := need - 11 - get3 s.acCnt a
        set avail := 0x7f - (get7 s.uNo a ||| get7 s.aMask a)
        by_cases hrem : popc7 (avail &&& (0x7f - cMask)) ≥ remN
        · rw [if_pos hrem] at hrun; exact nomatch hrun
        rw [if_neg hrem] at hrun
        -- Find a real color j in pc A (vmap af) \ aMask[a] that lies in cMask &&& avail!
        have hac_ge : get3 s.acCnt a + remN ≤ ac A (vmap af) := by
          have h1 := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap af)
          have h2 := hs.uy_le_used af; have h3 := hs.hrdLo af
          dsimp only [af] at h1 h2 h3 ⊢; omega
        let S_pc : Finset (Fin 7) := univ.filter fun j => cmap j ∈ pc A (vmap af)
        let S_am : Finset (Fin 7) := univ.filter fun j => (get7 s.aMask a).testBit j.val = true
        have hS_am_sub : S_am ⊆ S_pc := fun j hj => mem_filter.mpr ⟨mem_univ _, hs.haMask af j (mem_filter.mp hj).2⟩
        have hS_pc_card : S_pc.card = ac A (vmap af) := by
          have hbij : S_pc.card = (pc A (vmap af)).card := by
            refine card_bij (fun j _ => cmap j) (fun j hj => (mem_filter.mp hj).2) (fun _ _ _ _ h => cmap.injective h)
              (fun col hcol => ⟨cmap.symm col, mem_filter.mpr ⟨mem_univ _, by simpa using hcol⟩, cmap.apply_symm_apply col⟩)
          have hpc_card : (pc A (vmap af)).card = ac A (vmap af) := by
            unfold pc; exact card_image_of_injOn fun x hx y hy he => by
              by_contra hn; exact disjoint_left.mp ((hs.hA.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hn).2 he)
                (mem_filter.mp hx).2 (mem_filter.mp hy).2
          omega
        have hS_am_card : S_am.card = get3 s.acCnt a := by
          rw [hs.hacCnt_eq af, popc7_eq_card (get7_lt s.aMask a)]
        have hdiff_card : remN ≤ (S_pc \ S_am).card := by
          rw [card_sdiff_of_subset hS_am_sub]; omega
        have hcMask_lt : cMask < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        have hdiff_in_avail : ∀ j ∈ S_pc \ S_am, avail.testBit j.val = true := by
          intro j hj
          obtain ⟨hjp, hja⟩ := mem_sdiff.mp hj
          have hpcj : cmap j ∈ pc A (vmap af) := (mem_filter.mp hjp).2
          have hamf : (get7 s.aMask a).testBit j.val = false :=
            Bool.eq_false_iff.mpr fun h => hja (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hunf : (get7 s.uNo a).testBit j.val = false :=
            Bool.eq_false_iff.mpr fun h => hs.huNo af j h (mem_union_right _ hpcj)
          rw [testBit_compl7 (or_lt_128 (get7_lt s.uNo a) (get7_lt s.aMask a)) j.isLt, Nat.testBit_or]
          simp [hunf, hamf]
        obtain ⟨j0, hj0_mem, hj0_cm⟩ : ∃ j0 ∈ S_pc \ S_am, cMask.testBit j0.val = true := by
          by_contra! hall
          have hsub : S_pc \ S_am ⊆ univ.filter fun j : Fin 7 => (avail &&& (0x7f - cMask)).testBit j.val = true := by
            intro j hj
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rw [Nat.testBit_and, hdiff_in_avail j hj, testBit_compl7 hcMask_lt j.isLt]
            simp [Bool.eq_false_iff.mpr (hall j hj)]
          have hle1 := card_le_card hsub
          rw [← popc7_eq_card (and_lt_128 (sub_lt_128 cMask))] at hle1
          omega
        have hj0_pc : cmap j0 ∈ pc A (vmap af) := (mem_filter.mp (mem_sdiff.mp hj0_mem).1).2
        have hj0_avail : avail.testBit j0.val = true := hdiff_in_avail j0 hj0_mem
        have hj0_not_am : (get7 s.aMask a).testBit j0.val = false :=
          Bool.eq_false_iff.mpr fun h => (mem_sdiff.mp hj0_mem).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        -- Find the other endpoint w0 of the A-edge incident to vmap af with color cmap j0!
        obtain ⟨p0, hp0A, haf_p0, hp0_col⟩ := mem_pc.mp hj0_pc
        have hp0_card : p0.1.card = 2 := pair2 (hs.hA.1 p0 hp0A).1
        obtain ⟨y0, hy0_ne, hp0_eq⟩ := ends hp0_card haf_p0
        let w0 : Fin 12 := vmap.symm y0
        have hw0_eq : vmap w0 = y0 := vmap.apply_symm_apply y0
        have hA0 : (({vmap af, vmap w0} : B), cmap j0) ∈ A := by
          have : p0 = ({vmap af, vmap w0}, cmap j0) := Prod.ext (hp0_eq.trans (by rw [hw0_eq])) hp0_col
          exact this ▸ hp0A
        -- Prove runBranchAC + runBranchAW hits (j0, w0) (or a sameW twin of w0)!
        have hAW : ∀ (remW seenW : Nat) (ts0 ts1 : List Nat), remW ≤ 12 →
            (∀ u : Fin 12, seenW.testBit u.val = true →
              u ≠ af ∧ (∀ vmap' : Fin 12 ≃ V, Sound hL hM hc m hm vmap' cmap A s →
                (({vmap' af, vmap' u} : B), cmap j0) ∈ A → False)) →
            runBranchAW (fun t ts => runStep fuel t ts) s a j0.val remW seenW ts0 = some ts1 →
            ∀ vmap' : Fin 12 ≃ V, Sound hL hM hc m hm vmap' cmap A s →
              ∀ w : Fin 12, 12 - remW ≤ w.val →
                (({vmap' af, vmap' w} : B), cmap j0) ∈ A → False := by
          intro remW
          induction remW with
          | zero => intro _ _ _ _ _ _ _ _ w hw _; have := w.isLt; omega
          | succ remW ihW =>
            intro seenW ts0 ts1 hremW hseen hrunW vmap' hs' w hw hAw
            unfold runBranchAW at hrunW; dsimp only at hrunW
            set wc := 11 - remW
            have hwc12 : wc < 12 := by omega
            let wcf : Fin 12 := ⟨wc, hwc12⟩
            -- First check whether w = wcf or w > wcf!
            have hskip_ok : ∀ (vmap'' : Fin 12 ≃ V) (hs'' : Sound hL hM hc m hm vmap'' cmap A s) (w' : Fin 12),
                (({vmap'' af, vmap'' w'} : B), cmap j0) ∈ A →
                ((w'.val == a) || ((get12 s.rYes a &&& (1 <<< w'.val)) != 0) ||
                 ((get12 s.aNbr a &&& (1 <<< w'.val)) != 0) ||
                 ((get7 s.aMask w'.val &&& (1 <<< j0.val)) != 0) ||
                 ((get7 s.uNo w'.val &&& (1 <<< j0.val)) != 0)) = false := by
              intro vmap'' hs'' w' hAw'
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
              have hne_aw : w'.val ≠ a := fun h =>
                mem_pair_ne (hs''.hA.1 _ hAw').1 (congrArg vmap'' (Fin.ext h.symm))
              have hry0 : (get12 s.rYes a &&& (1 <<< w'.val)) = 0 := by
                by_contra hnz
                have htb : (get12 s.rYes a).testBit w'.val = true := by rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr hnz
                exact (mem_sdiff.mp (hs''.hrYes af w' htb)).2 (mem_image.mpr ⟨_, hAw', rfl⟩)
              have han0 : (get12 s.aNbr a &&& (1 <<< w'.val)) = 0 := by
                by_contra hnz
                have htb : (get12 s.aNbr a).testBit w'.val = true := by rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr hnz
                obtain ⟨j', hj'm, hj'A⟩ := hs''.haNbr_aMask af w' htb
                have hjeq : j' = j0 := by
                  by_contra hne
                  have hpne : (({vmap'' af, vmap'' w'} : B), cmap j') ≠ (({vmap'' af, vmap'' w'} : B), cmap j0) :=
                    fun h => hne (cmap.injective (congrArg Prod.snd h))
                  exact (hs''.hA.2 _ hj'A _ hAw' hpne).1 rfl
                subst hjeq; rw [hj'm] at hj0_not_am; exact Bool.noConfusion hj0_not_am
              have ham0 : (get7 s.aMask w'.val &&& (1 <<< j0.val)) = 0 := by
                by_contra hnz
                have htb : (get7 s.aMask w'.val).testBit j0.val = true := by rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr hnz
                obtain ⟨u, hum, huA⟩ := hs''.haMask_edge w' j0 htb
                by_cases hqe : (({vmap'' w', vmap'' u} : B), cmap j0) = (({vmap'' af, vmap'' w'} : B), cmap j0)
                · have hpeq : ({vmap'' w', vmap'' u} : B) = {vmap'' af, vmap'' w'} := congrArg Prod.fst hqe
                  have hu_in : vmap'' u ∈ ({vmap'' af, vmap'' w'} : B) := hpeq ▸ (by simp)
                  have huw_ne : u ≠ w' := fun h => mem_pair_ne (hs''.hA.1 _ huA).1 (congrArg vmap'' h.symm)
                  have hua : u = af := by
                    rcases (show u = af ∨ u = w' by simpa using hu_in) with h | h
                    · exact h
                    · exact (huw_ne h).elim
                  subst hua; rw [hum] at hj0_not_am; exact Bool.noConfusion hj0_not_am
                · exact disjoint_left.mp ((hs''.hA.2 _ huA _ hAw' hqe).2 rfl)
                    (by simp : vmap'' w' ∈ ({vmap'' w', vmap'' u} : B)) (by simp)
              have hun0 : (get7 s.uNo w'.val &&& (1 <<< j0.val)) = 0 := by
                by_contra hnz
                have htb : (get7 s.uNo w'.val).testBit j0.val = true := by rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr hnz
                exact hs''.huNo w' j0 htb (mem_union_right _ (mem_pc.mpr ⟨_, hAw', by simp, rfl⟩))
              exact ⟨⟨⟨⟨hne_aw, hry0⟩, han0⟩, ham0⟩, hun0⟩
            by_cases hskip : ((wc == a) || ((get12 s.rYes a &&& (1 <<< wc)) != 0) ||
                ((get12 s.aNbr a &&& (1 <<< wc)) != 0) ||
                ((get7 s.aMask wc &&& (1 <<< j0.val)) != 0) ||
                ((get7 s.uNo wc &&& (1 <<< j0.val)) != 0)) = true
            · rw [if_pos hskip] at hrunW
              have hne_w : w ≠ wcf := fun h => by
                subst h; have hf := hskip_ok vmap' hs' wcf hAw
                rw [hf] at hskip; exact Bool.noConfusion hskip
              exact ihW seenW ts0 ts1 (by omega) hseen hrunW vmap' hs' w (by have : w.val ≠ wc := fun h => hne_w (Fin.ext h); omega) hAw
            · rw [if_neg hskip] at hrunW
              by_cases hdup : hasDupW s seenW wc = true
              · rw [if_pos hdup] at hrunW
                by_cases hw_eq : w = wcf
                · subst hw_eq
                  obtain ⟨w2, hw2m, hw2lt, hseen2, hsame2⟩ := hasDupW_true_exists hdup
                  have hw2_12 : w2 < 12 := by omega
                  let w2f : Fin 12 := ⟨w2, hw2_12⟩
                  obtain ⟨hw2_nea, hcontra2⟩ := hseen w2f hseen2
                  have hwa_ne : wcf ≠ af := fun h => mem_pair_ne (hs'.hA.1 _ hAw).1 (congrArg vmap' h.symm)
                  have hs_sw := hs'.swap_sameW (a := w2f) (b := wcf) hsame2
                  have hfix_a : Equiv.swap w2f wcf af = af := Equiv.swap_apply_of_ne_of_ne hw2_nea.symm hwa_ne.symm
                  have hAw2 : (({((Equiv.swap w2f wcf).trans vmap') af, ((Equiv.swap w2f wcf).trans vmap') w2f} : B), cmap j0) ∈ A := by
                    change (({vmap' (Equiv.swap w2f wcf af), vmap' (Equiv.swap w2f wcf w2f)} : B), cmap j0) ∈ A
                    rw [hfix_a, Equiv.swap_apply_left]; exact hAw
                  exact hcontra2 _ hs_sw hAw2
                · exact ihW seenW ts0 ts1 (by omega) hseen hrunW vmap' hs' w (by have : w.val ≠ wc := fun h => hw_eq (Fin.ext h); omega) hAw
              · rw [if_neg hdup] at hrunW
                cases hadd : addAEdge s a wc j0.val with
                | none => rw [hadd] at hrunW; exact nomatch hrunW
                | some ns =>
                  rw [hadd] at hrunW; dsimp only at hrunW
                  cases hst : runStep fuel ns ts0 with
                  | none => rw [hst] at hrunW; exact nomatch hrunW
                  | some ts' =>
                    rw [hst] at hrunW; dsimp only at hrunW
                    have hwc_contra : ∀ vmap'' : Fin 12 ≃ V, Sound hL hM hc m hm vmap'' cmap A s →
                        (({vmap'' af, vmap'' wcf} : B), cmap j0) ∈ A → False := fun vmap'' hs'' hAwc =>
                      ih vmap'' cmap A ns ts0 ts' (hs''.addAEdge_sound hAwc hadd) hst
                    by_cases hw_eq : w = wcf
                    · subst hw_eq; exact hwc_contra vmap' hs' hAw
                    · refine ihW (seenW ||| (1 <<< wc)) ts' ts1 (by omega) ?_ hrunW vmap' hs' w
                        (by have : w.val ≠ wc := fun h => hw_eq (Fin.ext h); omega) hAw
                      intro u hu
                      rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hu
                      rcases hu with h1 | h2
                      · exact hseen u h1
                      · have hueq : u = wcf := Fin.ext h2.symm; subst hueq
                        have hnea : wcf ≠ af := fun h => by
                          apply hskip; simp [show wc = a from congrArg Fin.val h]
                        exact ⟨hnea, hwc_contra⟩
        have hAC : ∀ (remC : Nat) (ts0 ts1 : List Nat), remC ≤ 7 →
            runBranchAC (fun t ts => runStep fuel t ts) s a cMask avail remC ts0 = some ts1 →
            7 - remC ≤ j0.val → False := by
          intro remC
          induction remC with
          | zero => intro _ _ _ _ hj0; have := j0.isLt; omega
          | succ remC ihC =>
            intro ts0 ts1 hremC hrunC hj0
            unfold runBranchAC at hrunC; dsimp only at hrunC
            set cc0 := 6 - remC
            by_cases hbit : (((cMask &&& avail) &&& (1 <<< cc0)) != 0) = true
            · rw [if_pos hbit] at hrunC
              cases hres : runBranchAW (fun t ts => runStep fuel t ts) s a cc0 12 0 ts0 with
              | none => rw [hres] at hrunC; exact nomatch hrunC
              | some ts' =>
                rw [hres] at hrunC
                by_cases hjeq : j0.val = cc0
                · rw [← hjeq] at hres
                  exact hAW 12 0 ts0 ts' (le_refl 12) (fun u hu => by rw [Nat.zero_testBit] at hu; exact Bool.noConfusion hu)
                    hres vmap hs w0 (Nat.zero_le _) hA0
                · exact ihC ts' ts1 (by omega) hrunC (by omega)
            · rw [if_neg hbit] at hrunC
              have hne : j0.val ≠ cc0 := fun h => by
                apply hbit; rw [← h, bne_zero_and_shiftLeft, Nat.testBit_and, hj0_cm, hj0_avail]; rfl
              exact ihC ts0 ts1 (by omega) hrunC (by omega)
        exact hAC 7 tl rest (le_refl 7) hrun (Nat.zero_le _)
      · -- 17: OP_BRANCH_E
        set a := (tok >>> 5) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (popc12 (get12 s.rYes a) ≥ get3 s.rdLo a)) = true
        · rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        let af : Fin 12 := ⟨a, hbad.1⟩
        have hlt_rdeg : popc12 (get12 s.rYes a) < rdeg M A (vmap af) :=
          lt_of_lt_of_le hbad.2 (hs.hrdLo af)
        have hBE : ∀ (remW : Nat) (cur : State) (ts0 ts1 : List Nat), remW ≤ 12 →
            Sound hL hM hc m hm vmap cmap A cur →
            cur.rYes = s.rYes →
            (∀ w : Fin 12, w.val < 12 - remW →
              ((get12 cur.rYes a ||| get12 cur.rNo a).testBit w.val = true)) →
            runBranchE (fun t ts => runStep fuel t ts) a remW cur ts0 = some ts1 → False := by
          intro remW
          induction remW with
          | zero =>
            intro cur ts0 ts1 _ hcur hry_eq hall _
            -- Every w has rYes[a][w] or rNo[a][w] = true, so popc12(rYes[a]) >= rdeg(af), contradiction!
            have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
            have hsub : nb (remaining M A) (vmap af) ⊆
                (univ.filter fun w : Fin 12 => (get12 cur.rYes a).testBit w.val = true).image vmap := by
              intro x hx
              let w : Fin 12 := vmap.symm x
              have hwx : vmap w = x := vmap.apply_symm_apply x
              have hrw : ({vmap af, vmap w} : B) ∈ remaining M A := hwx.symm ▸ mem_nb.mp hx
              have h1 := hall w (by have := w.isLt; omega)
              rw [Nat.testBit_or, Bool.or_eq_true] at h1
              rcases h1 with hy | hn
              · exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hy⟩, hwx⟩
              · exact (hcur.hrNo af w hn hrw).elim
            have hle := card_le_card hsub
            rw [nb_card hrem2, card_image_of_injective _ vmap.injective,
                ← popc12_eq_card (get12_lt cur.rYes a), hry_eq] at hle
            change rdeg M A (vmap af) ≤ _ at hle
            omega
          | succ remW ihE =>
            intro cur ts0 ts1 hremW hcur hry_eq hall hrunE
            unfold runBranchE at hrunE; dsimp only at hrunE
            set wc := 11 - remW
            have hwc12 : wc < 12 := by omega
            let wcf : Fin 12 := ⟨wc, hwc12⟩
            by_cases hdec : (((get12 cur.rYes a ||| get12 cur.rNo a) &&& (1 <<< wc)) != 0) = true
            · rw [if_pos hdec] at hrunE
              rw [bne_zero_and_shiftLeft] at hdec
              refine ihE cur ts0 ts1 (by omega) hcur hry_eq (fun w hw => ?_) hrunE
              by_cases hwc_eq : w.val = wc
              · rw [hwc_eq]; exact hdec
              · exact hall w (by omega)
            · rw [if_neg hdec] at hrunE
              cases hst : runStep fuel { cur with rYes := or12 cur.rYes a wc } ts0 with
              | none => rw [hst] at hrunE; exact nomatch hrunE
              | some ts' =>
                rw [hst] at hrunE
                have hno_step : ∀ vmap' : Fin 12 ≃ V, Sound hL hM hc m hm vmap' cmap A cur →
                    ({vmap' af, vmap' wcf} : B) ∉ remaining M A := fun vmap' hs' hrem =>
                  ih vmap' cmap A _ ts0 ts' (hs'.orRYes_sound hrem) hst
                have hnot_w : ({vmap af, vmap wcf} : B) ∉ remaining M A := hno_step vmap hcur
                have hwc_nea : wcf ≠ af := by
                  intro heq
                  apply hdec
                  rw [bne_zero_and_shiftLeft, Nat.testBit_or, show wc = a from congrArg Fin.val heq,
                      hcur.hrNo_diag af, Bool.or_true]
                have hnext_sound : Sound hL hM hc m hm vmap cmap A (setRNoSameW cur a wc) :=
                  setRNoSameW_sound hcur hwc_nea hno_step
                have hnext_ry : (setRNoSameW cur a wc).rYes = s.rYes := by
                  unfold setRNoSameW; dsimp only; split_ifs <;> exact hry_eq
                have hnext_rno_mono : ∀ (w : Fin 12),
                    (get12 cur.rNo a).testBit w.val = true → (get12 (setRNoSameW cur a wc).rNo a).testBit w.val = true :=
                  fun w hw => setRNoSameW_rno_mono cur af.isLt hwc12 w hw
                have hnext_wc : (get12 (setRNoSameW cur a wc).rNo a).testBit wc = true :=
                  setRNoSameW_wc cur af.isLt hwc12
                refine ihE (setRNoSameW cur a wc) ts' ts1 (by omega) hnext_sound hnext_ry (fun w hw => ?_) hrunE
                rw [Nat.testBit_or, Bool.or_eq_true]
                by_cases hwc_eq : w.val = wc
                · right; rw [hwc_eq]; exact hnext_wc
                · have h1 := hall w (by omega)
                  rw [Nat.testBit_or, Bool.or_eq_true] at h1
                  rcases h1 with hy | hn
                  · left; rw [hnext_ry, ← hry_eq]; exact hy
                  · right; exact hnext_rno_mono w hn
        exact hBE 12 s tl rest (le_refl 12) hs rfl (fun w hw => by omega) hrun
      · -- 18: OP_TV_UPD
        set v := (tok >>> 5) &&& 15
        by_cases hv12 : v ≥ 12
        · rw [if_pos hv12] at hrun; exact nomatch hrun
        rw [if_neg hv12] at hrun
        cases htv : tvExtract s v with
        | none => rw [htv] at hrun; exact nomatch hrun
        | some t =>
          rcases t with ⟨x, y, cMask⟩
          rw [htv] at hrun; dsimp only at hrun
          obtain ⟨hx12, hy12, j, hcM, hnotR, _, hux, huy, _, _⟩ := tvExtract_sound hs (v := ⟨v, by omega⟩) htv
          have hs1 := hs.orRNo_sound (a := ⟨x, hx12⟩) (b := ⟨y, hy12⟩) hnotR
          have hs2 := hs1.orUYes_sound (a := ⟨x, hx12⟩) (bits := cMask) fun k hk => by
            rw [hcM, testBit_one_shiftLeft] at hk; rw [show k = j from Fin.ext (of_decide_eq_true hk).symm]; exact hux
          have hs3 := hs2.orUYes_sound (a := ⟨y, hy12⟩) (bits := cMask) fun k hk => by
            rw [hcM, testBit_one_shiftLeft] at hk; rw [show k = j from Fin.ext (of_decide_eq_true hk).symm]; exact huy
          exact ih vmap cmap A _ tl rest hs3 hrun
      · -- 19: OP_DEAD_TV
        set v := (tok >>> 5) &&& 15
        by_cases hv12 : v ≥ 12
        · rw [if_pos hv12] at hrun; exact nomatch hrun
        rw [if_neg hv12] at hrun
        cases htv : tvExtract s v with
        | none => rw [htv] at hrun; exact nomatch hrun
        | some t =>
          rcases t with ⟨x, y, cMask⟩
          rw [htv] at hrun; dsimp only at hrun
          obtain ⟨hx12, hy12, j, hcM, hnotR, hnotA, hux, huy, hnpx, hnpy⟩ := tvExtract_sound hs (v := ⟨v, by omega⟩) htv
          split_ifs at hrun with hdead
          rw [hcM] at hdead
          simp only [Bool.or_eq_true, bne_zero_and_shiftLeft] at hdead
          rcases hdead with (((((h1 | h2) | h3) | h4) | h5) | h6)
          · exact hnotR (hs.hrYes ⟨x, hx12⟩ ⟨y, hy12⟩ h1)
          · exact hnotA (hs.haNbr ⟨x, hx12⟩ ⟨y, hy12⟩ h2)
          · exact hnpx (hs.haMask ⟨x, hx12⟩ j h3)
          · exact hnpy (hs.haMask ⟨y, hy12⟩ j h4)
          · exact hs.huNo ⟨x, hx12⟩ j h5 hux
          · exact hs.huNo ⟨y, hy12⟩ j h6 huy
      · -- unused opcodes
        exact nomatch hrun

lemma checkStream_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State} {ps : PackedStream}
    (hs : Sound hL hM hc m hm vmap cmap A s) (hchk : checkStream s ps = true) : False := by
  unfold checkStream at hchk
  dsimp only at hchk
  cases hrun : runStep (unpackStream ps.1 ps.2).length s (unpackStream ps.1 ps.2) with
  | none => rw [hrun] at hchk; exact Bool.noConfusion hchk
  | some r => exact runStep_sound _ vmap cmap A s _ r hs hrun

lemma checkOrbits_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {m : Nat} {hm : m = 5 ∨ m = 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign}
    {orbs : List (Nat × Nat)} {certs : List PackedStream}
    (hchk : checkOrbits m orbs certs = true)
    {sig rot : Nat} (hmem : (sig, rot) ∈ orbs)
    (hs : Sound hL hM hc m hm vmap cmap A (mkBase m sig rot)) : False := by
  unfold checkOrbits at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  obtain ⟨hlen, hall⟩ := hchk
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  have hiz : i < (orbs.zip certs).length := by simp [← hlen]; exact hi
  have hmemz : (orbs.zip certs)[i] ∈ orbs.zip certs := List.getElem_mem hiz
  have hstep := hall _ hmemz
  rw [List.getElem_zip, heq] at hstep
  exact checkStream_sound hs hstep

-- ============================================================
-- Section 5: Orbit coverage, mkBase soundness, and no_c5 / no_c6
-- ============================================================

lemma SigTree.mem_of_has {t : SigTree} {x : Nat} (h : t.has x = true) : x ∈ t.toList := by
  induction t with
  | leaf => simp [SigTree.has] at h
  | node v l r ihl ihr =>
    unfold SigTree.has at h
    simp only [SigTree.toList, List.mem_append, List.mem_cons]
    split_ifs at h with h1 h2
    · exact Or.inr (Or.inl (beq_iff_eq.mp h1))
    · exact Or.inl (ihl h)
    · exact Or.inr (Or.inr (ihr h))

private inductive MarkTree where
  | leaf
  | node (v : Nat) (seen : Bool) (l r : MarkTree)

private def markTreeOf : SigTree → MarkTree
  | .leaf => .leaf
  | .node v l r => .node v false (markTreeOf l) (markTreeOf r)

private def markTreeMark (x : Nat) : MarkTree → MarkTree
  | .leaf => .leaf
  | .node v seen l r =>
    if x == v then .node v true l r
    else if x < v then .node v seen (markTreeMark x l) r
    else .node v seen l (markTreeMark x r)

private def markTreeMarkList : MarkTree → List Nat → MarkTree
  | t, [] => t
  | t, x :: xs => markTreeMarkList (markTreeMark x t) xs

private def markTreeAllSeen : MarkTree → Bool
  | .leaf => true
  | .node _ seen l r => seen && markTreeAllSeen l && markTreeAllSeen r

private def markTreeUnseen : MarkTree → List Nat
  | .leaf => []
  | .node v seen l r => markTreeUnseen l ++ (if seen then [] else [v]) ++ markTreeUnseen r

lemma markTreeUnseen_of (t : SigTree) : markTreeUnseen (markTreeOf t) = t.toList := by
  induction t with
  | leaf => rfl
  | node v l r ihl ihr => simp [markTreeOf, markTreeUnseen, SigTree.toList, ihl, ihr]

lemma markTree_not_unseen_of_allSeen {t : MarkTree} {y : Nat}
    (hs : markTreeAllSeen t = true) (hy : y ∈ markTreeUnseen t) : False := by
  induction t with
  | leaf => simp [markTreeUnseen] at hy
  | node v seen l r ihl ihr =>
    simp only [markTreeAllSeen, Bool.and_eq_true] at hs
    simp only [markTreeUnseen, hs.1.1, ↓reduceIte, List.mem_append, List.not_mem_nil, or_false] at hy
    rcases hy with hl | hr
    · exact ihl hs.1.2 hl
    · exact ihr hs.2 hr

lemma markTree_mem_or_unseen_mark {t : MarkTree} {x y : Nat}
    (hin : y ∈ markTreeUnseen t) : y = x ∨ y ∈ markTreeUnseen (markTreeMark x t) := by
  induction t with
  | leaf => simp [markTreeUnseen] at hin
  | node v seen l r ihl ihr =>
    simp only [markTreeUnseen, List.mem_append] at hin
    unfold markTreeMark
    split_ifs with h1 h2
    · rcases hin with (hl | hm) | hr
      · exact Or.inr (by simp [markTreeUnseen, hl])
      · cases seen
        · simp at hm; exact Or.inl (hm.trans (beq_iff_eq.mp h1).symm)
        · simp at hm
      · exact Or.inr (by simp [markTreeUnseen, hr])
    · rcases hin with (hl | hm) | hr
      · rcases ihl hl with rfl | hl'
        · exact Or.inl rfl
        · exact Or.inr (by simp [markTreeUnseen, hl'])
      · exact Or.inr (by simp [markTreeUnseen, hm])
      · exact Or.inr (by simp [markTreeUnseen, hr])
    · rcases hin with (hl | hm) | hr
      · exact Or.inr (by simp [markTreeUnseen, hl])
      · exact Or.inr (by simp [markTreeUnseen, hm])
      · rcases ihr hr with rfl | hr'
        · exact Or.inl rfl
        · exact Or.inr (by simp [markTreeUnseen, hr'])

lemma markTree_mem_of_markList_allSeen {t : MarkTree} {xs : List Nat} {y : Nat}
    (hs : markTreeAllSeen (markTreeMarkList t xs) = true) (hin : y ∈ markTreeUnseen t) :
    y ∈ xs := by
  induction xs generalizing t with
  | nil => exact (markTree_not_unseen_of_allSeen hs hin).elim
  | cons x xs ih =>
    rcases markTree_mem_or_unseen_mark (x := x) hin with rfl | hin'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (ih hs hin')

lemma tree5_marked : markTreeAllSeen (markTreeMarkList (markTreeOf tree5Lit) ((orbits5Lo ++ orbits5Hi).map Prod.fst)) = true := by decide +kernel
lemma tree6_marked : markTreeAllSeen (markTreeMarkList (markTreeOf tree6Lit) (orbits6.map Prod.fst)) = true := by decide +kernel

lemma mem_orbits5_of_has {x : Nat} (h : tree5Lit.has x = true) :
    ∃ rot, (x, rot) ∈ orbits5Lo ∨ (x, rot) ∈ orbits5Hi := by
  have hm : x ∈ markTreeUnseen (markTreeOf tree5Lit) := by rw [markTreeUnseen_of]; exact SigTree.mem_of_has h
  have hm' : x ∈ (orbits5Lo ++ orbits5Hi).map Prod.fst :=
    markTree_mem_of_markList_allSeen tree5_marked hm
  rw [List.mem_map] at hm'
  obtain ⟨⟨s, r⟩, hsr, rfl⟩ := hm'
  rcases List.mem_append.mp hsr with h1 | h2
  · exact ⟨r, Or.inl h1⟩
  · exact ⟨r, Or.inr h2⟩

lemma mem_orbits6_of_has {x : Nat} (h : tree6Lit.has x = true) :
    ∃ rot, (x, rot) ∈ orbits6 := by
  have hm : x ∈ markTreeUnseen (markTreeOf tree6Lit) := by rw [markTreeUnseen_of]; exact SigTree.mem_of_has h
  have hm' : x ∈ orbits6.map Prod.fst :=
    markTree_mem_of_markList_allSeen tree6_marked hm
  rw [List.mem_map] at hm'
  obtain ⟨⟨s, r⟩, hsr, rfl⟩ := hm'
  exact ⟨r, hsr⟩

lemma rot1_6_lt {x : Nat} (hx : x < 64) : rot1_6 x < 64 := by unfold rot1_6; omega
lemma rev_6_lt {x : Nat} (hx : x < 64) : rev_6 x < 64 := by
  have hall : ∀ y : Fin 64, rev_6 y.val < 64 := by decide +kernel
  exact hall ⟨x, hx⟩
lemma rot1_5_lt {x : Nat} (hx : x < 32) : rot1_5 x < 32 := by unfold rot1_5; omega
lemma rev_5_lt {x : Nat} (hx : x < 32) : rev_5 x < 32 := by
  have hall : ∀ y : Fin 32, rev_5 y.val < 32 := by decide +kernel
  exact hall ⟨x, hx⟩

lemma testBit_rot1_6 {x : Nat} (hx : x < 64) (k : Fin 6) :
    (rot1_6 x).testBit k.val = x.testBit ((k.val + 1) % 6) := by
  have hall : ∀ (y : Fin 64) (j : Fin 6), (rot1_6 y.val).testBit j.val = y.val.testBit ((j.val + 1) % 6) := by
    decide +kernel
  exact hall ⟨x, hx⟩ k

lemma testBit_rev_6 {x : Nat} (hx : x < 64) (k : Fin 6) :
    (rev_6 x).testBit k.val = x.testBit (5 - k.val) := by
  have hall : ∀ (y : Fin 64) (j : Fin 6), (rev_6 y.val).testBit j.val = y.val.testBit (5 - j.val) := by
    decide +kernel
  exact hall ⟨x, hx⟩ k

lemma testBit_rot1_5 {x : Nat} (hx : x < 32) (k : Fin 5) :
    (rot1_5 x).testBit k.val = x.testBit ((k.val + 1) % 5) := by
  have hall : ∀ (y : Fin 32) (j : Fin 5), (rot1_5 y.val).testBit j.val = y.val.testBit ((j.val + 1) % 5) := by
    decide +kernel
  exact hall ⟨x, hx⟩ k

lemma testBit_rev_5 {x : Nat} (hx : x < 32) (k : Fin 5) :
    (rev_5 x).testBit k.val = x.testBit (4 - k.val) := by
  have hall : ∀ (y : Fin 32) (j : Fin 5), (rev_5 y.val).testBit j.val = y.val.testBit (4 - j.val) := by
    decide +kernel
  exact hall ⟨x, hx⟩ k

lemma pack7_extract {b0 b1 b2 b3 b4 b5 b6 : Nat}
    (h0 : b0 < 64) (h1 : b1 < 64) (h2 : b2 < 64) (h3 : b3 < 64)
    (h4 : b4 < 64) (h5 : b5 < 64) (h6 : b6 < 64) :
    let p := ((((((b0 * 64 + b1) * 64 + b2) * 64 + b3) * 64 + b4) * 64 + b5) * 64 + b6)
    ((p >>> 36) &&& 0x3f) = b0 ∧ ((p >>> 30) &&& 0x3f) = b1 ∧ ((p >>> 24) &&& 0x3f) = b2 ∧
    ((p >>> 18) &&& 0x3f) = b3 ∧ ((p >>> 12) &&& 0x3f) = b4 ∧ ((p >>> 6) &&& 0x3f) = b5 ∧
    ((p >>> 0) &&& 0x3f) = b6 := by
  intro p
  have hmod : ∀ x : Nat, (x &&& 0x3f) = x % 64 := fun x => by
    change x &&& (2 ^ 6 - 1) = x % 2 ^ 6
    exact Nat.and_two_pow_sub_one_eq_mod x 6
  simp only [hmod, Nat.shiftRight_eq_div_pow, p]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma sort7Pack_exists_perm (g : Fin 7 → Nat) (hg : ∀ i : Fin 7, g i < 64) :
    ∃ σ : Fin 7 ≃ Fin 7, ∀ c : Fin 7,
      ((sort7Pack (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) >>> (6 * (6 - c.val))) &&& 0x3f) = g (σ c) := by
  -- Helper to apply cswap on a pair of indices while tracking Equiv
  let applySwap (f : Fin 7 → Nat) (i j : Fin 7) : Fin 7 ≃ Fin 7 :=
    if f i ≤ f j then Equiv.refl _ else Equiv.swap i j
  have happ : ∀ (f : Fin 7 → Nat) (i j : Fin 7),
      (∀ k, k ≠ i → k ≠ j → f (applySwap f i j k) = f k) ∧
      (f (applySwap f i j i), f (applySwap f i j j)) = cswap (f i) (f j) := by
    intro f i j; dsimp only [applySwap, cswap]; split_ifs with h
    · exact ⟨fun _ _ _ => rfl, rfl⟩
    · exact ⟨fun k h1 h2 => by rw [Equiv.swap_apply_of_ne_of_ne h1 h2],
        by simp [Equiv.swap_apply_left, Equiv.swap_apply_right]⟩
  let τ1 := applySwap g 0 1; let g1 := g ∘ τ1
  let τ2 := applySwap g1 2 3; let g2 := g1 ∘ τ2
  let τ3 := applySwap g2 4 5; let g3 := g2 ∘ τ3
  let τ4 := applySwap g3 0 2; let g4 := g3 ∘ τ4
  let τ5 := applySwap g4 1 3; let g5 := g4 ∘ τ5
  let τ6 := applySwap g5 4 6; let g6 := g5 ∘ τ6
  let τ7 := applySwap g6 1 2; let g7 := g6 ∘ τ7
  let τ8 := applySwap g7 5 6; let g8 := g7 ∘ τ8
  let τ9 := applySwap g8 0 4; let g9 := g8 ∘ τ9
  let τ10 := applySwap g9 1 5; let g10 := g9 ∘ τ10
  let τ11 := applySwap g10 2 6; let g11 := g10 ∘ τ11
  let τ12 := applySwap g11 2 4; let g12 := g11 ∘ τ12
  let τ13 := applySwap g12 3 5; let g13 := g12 ∘ τ13
  let τ14 := applySwap g13 3 4; let g14 := g13 ∘ τ14
  let τ15 := applySwap g14 1 2; let g15 := g14 ∘ τ15
  let τ16 := applySwap g15 3 4; let g16 := g15 ∘ τ16
  let τ17 := applySwap g16 5 6; let g17 := g16 ∘ τ17
  let τ18 := applySwap g17 2 3; let g18 := g17 ∘ τ18
  let τ19 := applySwap g18 4 5; let g19 := g18 ∘ τ19
  let σ : Fin 7 ≃ Fin 7 :=
    τ19.trans (τ18.trans (τ17.trans (τ16.trans (τ15.trans (τ14.trans (τ13.trans (τ12.trans (τ11.trans
    (τ10.trans (τ9.trans (τ8.trans (τ7.trans (τ6.trans (τ5.trans (τ4.trans (τ3.trans (τ2.trans τ1)))))))))))))))))
  have hσ_eq : ∀ c : Fin 7, g (σ c) = g19 c := fun _ => rfl
  -- Prove the 7-tuple equality step by step!
  have ht1 : (g1 0, g1 1) = cswap (g 0) (g 1) := (happ g 0 1).2
  have h1_2 : g1 2 = g 2 := (happ g 0 1).1 2 (by decide) (by decide)
  have h1_3 : g1 3 = g 3 := (happ g 0 1).1 3 (by decide) (by decide)
  have h1_4 : g1 4 = g 4 := (happ g 0 1).1 4 (by decide) (by decide)
  have h1_5 : g1 5 = g 5 := (happ g 0 1).1 5 (by decide) (by decide)
  have h1_6 : g1 6 = g 6 := (happ g 0 1).1 6 (by decide) (by decide)
  -- Directly verify by rewriting each cswap in order!
  have hpack_eq :
      let (a0, a1) := cswap (g 0) (g 1); let (a2, a3) := cswap (g 2) (g 3); let (a4, a5) := cswap (g 4) (g 5)
      let (a0, a2) := cswap a0 a2; let (a1, a3) := cswap a1 a3; let (a4, a6) := cswap a4 (g 6)
      let (a1, a2) := cswap a1 a2; let (a5, a6) := cswap a5 a6
      let (a0, a4) := cswap a0 a4; let (a1, a5) := cswap a1 a5; let (a2, a6) := cswap a2 a6
      let (a2, a4) := cswap a2 a4; let (a3, a5) := cswap a3 a5
      let (a3, a4) := cswap a3 a4
      let (a1, a2) := cswap a1 a2; let (a3, a4) := cswap a3 a4; let (a5, a6) := cswap a5 a6
      let (a2, a3) := cswap a2 a3; let (a4, a5) := cswap a4 a5
      (a0, a1, a2, a3, a4, a5, a6) = (g19 0, g19 1, g19 2, g19 3, g19 4, g19 5, g19 6) := by
    have h1 : (g1 0, g1 1) = cswap (g 0) (g 1) := (happ g 0 1).2
    have h2 : (g2 2, g2 3) = cswap (g 2) (g 3) := by rw [← h1_2, ← h1_3]; exact (happ g1 2 3).2
    have h2_0 : g2 0 = g1 0 := (happ g1 2 3).1 0 (by decide) (by decide)
    have h2_1 : g2 1 = g1 1 := (happ g1 2 3).1 1 (by decide) (by decide)
    have h2_4 : g2 4 = g 4 := ((happ g1 2 3).1 4 (by decide) (by decide)).trans h1_4
    have h2_5 : g2 5 = g 5 := ((happ g1 2 3).1 5 (by decide) (by decide)).trans h1_5
    have h2_6 : g2 6 = g 6 := ((happ g1 2 3).1 6 (by decide) (by decide)).trans h1_6
    have h3 : (g3 4, g3 5) = cswap (g 4) (g 5) := by rw [← h2_4, ← h2_5]; exact (happ g2 4 5).2
    have h3_0 : g3 0 = g1 0 := ((happ g2 4 5).1 0 (by decide) (by decide)).trans h2_0
    have h3_1 : g3 1 = g1 1 := ((happ g2 4 5).1 1 (by decide) (by decide)).trans h2_1
    have h3_2 : g3 2 = g2 2 := (happ g2 4 5).1 2 (by decide) (by decide)
    have h3_3 : g3 3 = g2 3 := (happ g2 4 5).1 3 (by decide) (by decide)
    have h3_6 : g3 6 = g 6 := ((happ g2 4 5).1 6 (by decide) (by decide)).trans h2_6
    have h4 : (g4 0, g4 2) = cswap (g3 0) (g3 2) := (happ g3 0 2).2
    have h4_1 : g4 1 = g3 1 := (happ g3 0 2).1 1 (by decide) (by decide)
    have h4_3 : g4 3 = g3 3 := (happ g3 0 2).1 3 (by decide) (by decide)
    have h4_4 : g4 4 = g3 4 := (happ g3 0 2).1 4 (by decide) (by decide)
    have h4_5 : g4 5 = g3 5 := (happ g3 0 2).1 5 (by decide) (by decide)
    have h4_6 : g4 6 = g3 6 := (happ g3 0 2).1 6 (by decide) (by decide)
    have h5 : (g5 1, g5 3) = cswap (g4 1) (g4 3) := (happ g4 1 3).2
    have h5_0 : g5 0 = g4 0 := (happ g4 1 3).1 0 (by decide) (by decide)
    have h5_2 : g5 2 = g4 2 := (happ g4 1 3).1 2 (by decide) (by decide)
    have h5_4 : g5 4 = g4 4 := (happ g4 1 3).1 4 (by decide) (by decide)
    have h5_5 : g5 5 = g4 5 := (happ g4 1 3).1 5 (by decide) (by decide)
    have h5_6 : g5 6 = g4 6 := (happ g4 1 3).1 6 (by decide) (by decide)
    have h6 : (g6 4, g6 6) = cswap (g5 4) (g5 6) := (happ g5 4 6).2
    have h6_0 : g6 0 = g5 0 := (happ g5 4 6).1 0 (by decide) (by decide)
    have h6_1 : g6 1 = g5 1 := (happ g5 4 6).1 1 (by decide) (by decide)
    have h6_2 : g6 2 = g5 2 := (happ g5 4 6).1 2 (by decide) (by decide)
    have h6_3 : g6 3 = g5 3 := (happ g5 4 6).1 3 (by decide) (by decide)
    have h6_5 : g6 5 = g5 5 := (happ g5 4 6).1 5 (by decide) (by decide)
    have h7 : (g7 1, g7 2) = cswap (g6 1) (g6 2) := (happ g6 1 2).2
    have h7_0 : g7 0 = g6 0 := (happ g6 1 2).1 0 (by decide) (by decide)
    have h7_3 : g7 3 = g6 3 := (happ g6 1 2).1 3 (by decide) (by decide)
    have h7_4 : g7 4 = g6 4 := (happ g6 1 2).1 4 (by decide) (by decide)
    have h7_5 : g7 5 = g6 5 := (happ g6 1 2).1 5 (by decide) (by decide)
    have h7_6 : g7 6 = g6 6 := (happ g6 1 2).1 6 (by decide) (by decide)
    have h8 : (g8 5, g8 6) = cswap (g7 5) (g7 6) := (happ g7 5 6).2
    have h8_0 : g8 0 = g7 0 := (happ g7 5 6).1 0 (by decide) (by decide)
    have h8_1 : g8 1 = g7 1 := (happ g7 5 6).1 1 (by decide) (by decide)
    have h8_2 : g8 2 = g7 2 := (happ g7 5 6).1 2 (by decide) (by decide)
    have h8_3 : g8 3 = g7 3 := (happ g7 5 6).1 3 (by decide) (by decide)
    have h8_4 : g8 4 = g7 4 := (happ g7 5 6).1 4 (by decide) (by decide)
    have h9 : (g9 0, g9 4) = cswap (g8 0) (g8 4) := (happ g8 0 4).2
    have h9_1 : g9 1 = g8 1 := (happ g8 0 4).1 1 (by decide) (by decide)
    have h9_2 : g9 2 = g8 2 := (happ g8 0 4).1 2 (by decide) (by decide)
    have h9_3 : g9 3 = g8 3 := (happ g8 0 4).1 3 (by decide) (by decide)
    have h9_5 : g9 5 = g8 5 := (happ g8 0 4).1 5 (by decide) (by decide)
    have h9_6 : g9 6 = g8 6 := (happ g8 0 4).1 6 (by decide) (by decide)
    have h10 : (g10 1, g10 5) = cswap (g9 1) (g9 5) := (happ g9 1 5).2
    have h10_0 : g10 0 = g9 0 := (happ g9 1 5).1 0 (by decide) (by decide)
    have h10_2 : g10 2 = g9 2 := (happ g9 1 5).1 2 (by decide) (by decide)
    have h10_3 : g10 3 = g9 3 := (happ g9 1 5).1 3 (by decide) (by decide)
    have h10_4 : g10 4 = g9 4 := (happ g9 1 5).1 4 (by decide) (by decide)
    have h10_6 : g10 6 = g9 6 := (happ g9 1 5).1 6 (by decide) (by decide)
    have h11 : (g11 2, g11 6) = cswap (g10 2) (g10 6) := (happ g10 2 6).2
    have h11_0 : g11 0 = g10 0 := (happ g10 2 6).1 0 (by decide) (by decide)
    have h11_1 : g11 1 = g10 1 := (happ g10 2 6).1 1 (by decide) (by decide)
    have h11_3 : g11 3 = g10 3 := (happ g10 2 6).1 3 (by decide) (by decide)
    have h11_4 : g11 4 = g10 4 := (happ g10 2 6).1 4 (by decide) (by decide)
    have h11_5 : g11 5 = g10 5 := (happ g10 2 6).1 5 (by decide) (by decide)
    have h12 : (g12 2, g12 4) = cswap (g11 2) (g11 4) := (happ g11 2 4).2
    have h12_0 : g12 0 = g11 0 := (happ g11 2 4).1 0 (by decide) (by decide)
    have h12_1 : g12 1 = g11 1 := (happ g11 2 4).1 1 (by decide) (by decide)
    have h12_3 : g12 3 = g11 3 := (happ g11 2 4).1 3 (by decide) (by decide)
    have h12_5 : g12 5 = g11 5 := (happ g11 2 4).1 5 (by decide) (by decide)
    have h12_6 : g12 6 = g11 6 := (happ g11 2 4).1 6 (by decide) (by decide)
    have h13 : (g13 3, g13 5) = cswap (g12 3) (g12 5) := (happ g12 3 5).2
    have h13_0 : g13 0 = g12 0 := (happ g12 3 5).1 0 (by decide) (by decide)
    have h13_1 : g13 1 = g12 1 := (happ g12 3 5).1 1 (by decide) (by decide)
    have h13_2 : g13 2 = g12 2 := (happ g12 3 5).1 2 (by decide) (by decide)
    have h13_4 : g13 4 = g12 4 := (happ g12 3 5).1 4 (by decide) (by decide)
    have h13_6 : g13 6 = g12 6 := (happ g12 3 5).1 6 (by decide) (by decide)
    have h14 : (g14 3, g14 4) = cswap (g13 3) (g13 4) := (happ g13 3 4).2
    have h14_0 : g14 0 = g13 0 := (happ g13 3 4).1 0 (by decide) (by decide)
    have h14_1 : g14 1 = g13 1 := (happ g13 3 4).1 1 (by decide) (by decide)
    have h14_2 : g14 2 = g13 2 := (happ g13 3 4).1 2 (by decide) (by decide)
    have h14_5 : g14 5 = g13 5 := (happ g13 3 4).1 5 (by decide) (by decide)
    have h14_6 : g14 6 = g13 6 := (happ g13 3 4).1 6 (by decide) (by decide)
    have h15 : (g15 1, g15 2) = cswap (g14 1) (g14 2) := (happ g14 1 2).2
    have h15_0 : g15 0 = g14 0 := (happ g14 1 2).1 0 (by decide) (by decide)
    have h15_3 : g15 3 = g14 3 := (happ g14 1 2).1 3 (by decide) (by decide)
    have h15_4 : g15 4 = g14 4 := (happ g14 1 2).1 4 (by decide) (by decide)
    have h15_5 : g15 5 = g14 5 := (happ g14 1 2).1 5 (by decide) (by decide)
    have h15_6 : g15 6 = g14 6 := (happ g14 1 2).1 6 (by decide) (by decide)
    have h16 : (g16 3, g16 4) = cswap (g15 3) (g15 4) := (happ g15 3 4).2
    have h16_0 : g16 0 = g15 0 := (happ g15 3 4).1 0 (by decide) (by decide)
    have h16_1 : g16 1 = g15 1 := (happ g15 3 4).1 1 (by decide) (by decide)
    have h16_2 : g16 2 = g15 2 := (happ g15 3 4).1 2 (by decide) (by decide)
    have h16_5 : g16 5 = g15 5 := (happ g15 3 4).1 5 (by decide) (by decide)
    have h16_6 : g16 6 = g15 6 := (happ g15 3 4).1 6 (by decide) (by decide)
    have h17 : (g17 5, g17 6) = cswap (g16 5) (g16 6) := (happ g16 5 6).2
    have h17_0 : g17 0 = g16 0 := (happ g16 5 6).1 0 (by decide) (by decide)
    have h17_1 : g17 1 = g16 1 := (happ g16 5 6).1 1 (by decide) (by decide)
    have h17_2 : g17 2 = g16 2 := (happ g16 5 6).1 2 (by decide) (by decide)
    have h17_3 : g17 3 = g16 3 := (happ g16 5 6).1 3 (by decide) (by decide)
    have h17_4 : g17 4 = g16 4 := (happ g16 5 6).1 4 (by decide) (by decide)
    have h18 : (g18 2, g18 3) = cswap (g17 2) (g17 3) := (happ g17 2 3).2
    have h18_0 : g18 0 = g17 0 := (happ g17 2 3).1 0 (by decide) (by decide)
    have h18_1 : g18 1 = g17 1 := (happ g17 2 3).1 1 (by decide) (by decide)
    have h18_4 : g18 4 = g17 4 := (happ g17 2 3).1 4 (by decide) (by decide)
    have h18_5 : g18 5 = g17 5 := (happ g17 2 3).1 5 (by decide) (by decide)
    have h18_6 : g18 6 = g17 6 := (happ g17 2 3).1 6 (by decide) (by decide)
    have h19 : (g19 4, g19 5) = cswap (g18 4) (g18 5) := (happ g18 4 5).2
    have h19_0 : g19 0 = g18 0 := (happ g18 4 5).1 0 (by decide) (by decide)
    have h19_1 : g19 1 = g18 1 := (happ g18 4 5).1 1 (by decide) (by decide)
    have h19_2 : g19 2 = g18 2 := (happ g18 4 5).1 2 (by decide) (by decide)
    have h19_3 : g19 3 = g18 3 := (happ g18 4 5).1 3 (by decide) (by decide)
    have h19_6 : g19 6 = g18 6 := (happ g18 4 5).1 6 (by decide) (by decide)
    dsimp only
    rw [← h1, ← h2, ← h3]
    dsimp only
    rw [← h3_0, ← h3_2, ← h4]
    dsimp only
    rw [← h3_1, ← h3_3, ← h4_1, ← h4_3, ← h5]
    dsimp only
    rw [← h3_6, ← h4_4, ← h4_6, ← h5_4, ← h5_6, ← h6]
    dsimp only
    rw [← h5_2, ← h6_1, ← h6_2, ← h7]
    dsimp only
    rw [← h4_5, ← h5_5, ← h6_5, ← h7_5, ← h7_6, ← h8]
    dsimp only
    rw [← h5_0, ← h6_0, ← h7_0, ← h8_0, ← h7_4, ← h8_4, ← h9]
    dsimp only
    rw [← h8_1, ← h9_1, ← h9_5, ← h10]
    dsimp only
    rw [← h8_2, ← h9_2, ← h10_2, ← h9_6, ← h10_6, ← h11]
    dsimp only
    rw [← h10_4, ← h11_4, ← h12]
    dsimp only
    rw [← h6_3, ← h7_3, ← h8_3, ← h9_3, ← h10_3, ← h11_3, ← h12_3, ← h11_5, ← h12_5, ← h13]
    dsimp only
    rw [← h13_4, ← h14]
    dsimp only
    rw [← h11_1, ← h12_1, ← h13_1, ← h14_1, ← h13_2, ← h14_2, ← h15]
    dsimp only
    rw [← h15_3, ← h15_4, ← h16]
    dsimp only
    rw [← h14_5, ← h15_5, ← h16_5, ← h12_6, ← h13_6, ← h14_6, ← h15_6, ← h16_6, ← h17]
    dsimp only
    rw [← h16_2, ← h17_2, ← h17_3, ← h18]
    dsimp only
    rw [← h17_4, ← h18_4, ← h18_5, ← h19]
    dsimp only
    rw [h19_0, h18_0, h17_0, h16_0, h15_0, h14_0, h13_0, h12_0, h11_0, h10_0,
        h19_1, h18_1, h17_1, h16_1, h19_2, h19_3, h19_6, h18_6]
  have hval : ((((((g19 0 * 64 + g19 1) * 64 + g19 2) * 64 + g19 3) * 64 + g19 4) * 64 + g19 5) * 64 + g19 6) =
      sort7Pack (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) := by
    have hpack := congrArg (fun t : Nat × Nat × Nat × Nat × Nat × Nat × Nat =>
      ((((((t.1 * 64 + t.2.1) * 64 + t.2.2.1) * 64 + t.2.2.2.1) * 64 + t.2.2.2.2.1) * 64 + t.2.2.2.2.2.1) * 64 + t.2.2.2.2.2.2)) hpack_eq
    exact hpack.symm
  refine ⟨σ, fun c => ?_⟩
  rw [← hval, hσ_eq c]
  have hext := pack7_extract (hg (σ 0)) (hg (σ 1)) (hg (σ 2)) (hg (σ 3)) (hg (σ 4)) (hg (σ 5)) (hg (σ 6))
  fin_cases c
  · exact hext.1
  · exact hext.2.1
  · exact hext.2.2.1
  · exact hext.2.2.2.1
  · exact hext.2.2.2.2.1
  · exact hext.2.2.2.2.2.1
  · exact hext.2.2.2.2.2.2

-- Cycle rotation and reversal preserve IsChordlessCycle!
lemma isChordlessCycle_rot {M : S} {A : Assign} {m : Nat} (hm : 3 ≤ m) {f : Fin m → V}
    (hC : IsChordlessCycle M A m f) (r : Nat) :
    IsChordlessCycle M A m (fun k => f ⟨(k.val + r) % m, Nat.mod_lt _ (by omega)⟩) := by
  refine ⟨hC.1, ?_, fun k => hC.2.2.1 _, fun i j => ?_⟩
  · intro a b hab
    have h := congrArg Fin.val (hC.2.1 hab)
    dsimp only at h
    have ha := a.isLt; have hb := b.isLt
    have hmod : (a.val + r) % m = (b.val + r) % m := h
    have hmod_cancel : ∀ x : Nat, ((x + r) % m + (m - r % m)) % m = x % m := fun x => by
      have hdiv := Nat.div_add_mod r m
      have hrm := Nat.mod_lt r (by omega : 0 < m)
      rw [Nat.mod_add_mod, show x + r + (m - r % m) = x + (r / m + 1) * m by
        rw [Nat.add_mul, one_mul, Nat.mul_comm (r / m) m]; omega, Nat.add_mul_mod_self_right]
    have heq : a.val % m = b.val % m := by
      have := congrArg (fun x => (x + (m - r % m)) % m) hmod
      rw [hmod_cancel a.val, hmod_cancel b.val] at this; exact this
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
    exact Fin.ext heq
  · rw [hC.2.2.2]
    have hmod_cancel : ∀ x : Nat, ((x + r) % m + (m - r % m)) % m = x % m := fun x => by
      have hdiv := Nat.div_add_mod r m
      have hrm := Nat.mod_lt r (by omega : 0 < m)
      rw [Nat.mod_add_mod, show x + r + (m - r % m) = x + (r / m + 1) * m by
        rw [Nat.add_mul, one_mul, Nat.mul_comm (r / m) m]; omega, Nat.add_mul_mod_self_right]
    have hshift : ∀ a b : Fin m, (((a.val + r) % m + 1) % m = (b.val + r) % m) ↔ ((a.val + 1) % m = b.val) := by
      intro a b
      rw [Nat.mod_add_mod, show a.val + r + 1 = (a.val + 1) + r by omega]
      constructor
      · intro h
        have := congrArg (fun x => (x + (m - r % m)) % m) h
        rw [hmod_cancel (a.val + 1), hmod_cancel b.val, Nat.mod_eq_of_lt b.isLt] at this; exact this
      · intro h
        rw [← h, Nat.mod_add_mod]
    dsimp only
    rw [hshift i j, hshift j i]

lemma isChordlessCycle_rev {M : S} {A : Assign} {m : Nat} (hm : 3 ≤ m) {f : Fin m → V}
    (hC : IsChordlessCycle M A m f) :
    IsChordlessCycle M A m (fun k => f ⟨m - 1 - k.val, by omega⟩) := by
  refine ⟨hC.1, ?_, fun k => hC.2.2.1 _, fun i j => ?_⟩
  · intro a b hab
    have h := congrArg Fin.val (hC.2.1 hab)
    dsimp only at h
    have ha := a.isLt; have hb := b.isLt
    exact Fin.ext (by omega)
  · rw [hC.2.2.2]
    dsimp only
    have hstep : ∀ a b : Fin m, ((m - 1 - a.val + 1) % m = m - 1 - b.val) ↔ ((b.val + 1) % m = a.val) := by
      intro a b
      have ha := a.isLt; have hb := b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb_last : b.val + 1 = m
      · simp [ha0, hb_last, show (m - 1 + 1) % m = 0 by rw [show m - 1 + 1 = m by omega, Nat.mod_self]]
      · rw [ha0, show m - 1 - 0 + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : m - 1 - a.val + 1 < m), hb_last, Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : m - 1 - a.val + 1 < m), Nat.mod_eq_of_lt (by omega : b.val + 1 < m)]
        omega
    rw [hstep i j, hstep j i, or_comm]

-- Soundness of mkBase!
lemma sigToU_testBit (packedSig rot k m j : Nat) (hj : j < 7) :
    (sigToU packedSig rot k m).testBit j =
    ((((packedSig >>> (6 * (6 - j))) &&& 0x3f) &&& (1 <<< ((k + rot) % m))) == 0) := by
  unfold sigToU
  dsimp only
  set src := (k + rot) % m
  have hgo : ∀ (n acc : Nat),
      (sigToU.go packedSig src n acc).testBit j =
      (acc.testBit j || (decide (j < n) && ((((packedSig >>> (6 * (6 - j))) &&& 0x3f) &&& (1 <<< src)) == 0))) := by
    intro n
    induction n with
    | zero => intro acc; simp [sigToU.go]
    | succ n ih =>
      intro acc
      unfold sigToU.go
      rw [ih]
      by_cases hj_eq : j = n
      · subst hj_eq
        split_ifs with h0
        · rw [Nat.testBit_or, testBit_one_shiftLeft]; simp [h0]
        · simp [h0]
      · have hlt_iff : (j < n + 1) ↔ (j < n) := by omega
        split_ifs with h0
        · rw [Nat.testBit_or, testBit_one_shiftLeft]; simp [Ne.symm hj_eq, hlt_iff]
        · simp [hlt_iff]
  rw [hgo 7 0, Nat.zero_testBit, Bool.false_or, decide_eq_true hj, Bool.true_and]

lemma sigToU_lt (packedSig rot k m : Nat) : sigToU packedSig rot k m < 128 := by
  unfold sigToU; dsimp only
  have hgo : ∀ (n acc : Nat), n ≤ 7 → acc < 128 → sigToU.go packedSig ((k + rot) % m) n acc < 128 := by
    intro n
    induction n with
    | zero => intro acc _ h; exact h
    | succ n ih =>
      intro acc hn hacc; unfold sigToU.go; apply ih _ (by omega)
      split_ifs
      · refine or_lt_128 hacc ?_
        rw [Nat.shiftLeft_eq, one_mul]
        exact (Nat.pow_le_pow_right (by omega) (by omega : n ≤ 6)).trans_lt (by decide)
      · exact hacc
  exact hgo 7 0 (le_refl 7) (by omega)

set_option maxHeartbeats 600000 in
lemma mkBase_sound {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hr5 : ∀ x, rdeg M A x ≤ 5)
    (hno3 : ∀ g : Fin 3 → V, ¬ IsChordlessCycle M A 3 g)
    {m : Nat} (hm : m = 5 ∨ m = 6) {f : Fin m → V} (hC : IsChordlessCycle M A m f)
    (cmap : Fin 7 ≃ I) {sig rot : Nat}
    (hsig : ∀ (k : Fin m) (j : Fin 7),
      (((sig >>> (6 * (6 - j.val))) &&& 0x3f).testBit k.val) = decide (cmap j ∉ used c A (f k))) :
    ∃ vmap : Fin 12 ≃ V, Sound hL hM hc m hm vmap cmap A (mkBase m sig rot) := by
  -- Rotate f by rot!
  let f' : Fin m → V := fun k => f ⟨(k.val + rot) % m, Nat.mod_lt _ (by omega)⟩
  have hC' : IsChordlessCycle M A m f' := isChordlessCycle_rot (by omega) hC rot
  let Cset : Finset V := univ.image f'
  let Wset : Finset V := univ \ Cset
  have hC_card : Cset.card = m := by rw [card_image_of_injective _ hC'.2.1, card_univ, Fintype.card_fin]
  have hW_card : Wset.card = 12 - m := by
    have := card_sdiff_of_subset (subset_univ Cset)
    have h12 : (univ : Finset V).card = 12 := by simp
    change Wset.card = _ at this; omega
  -- Find the 3 W-neighbors of f' 0!
  let N0 : Finset V := nb (remaining M A) (f' ⟨0, by omega⟩) ∩ Wset
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hN0_card : N0.card = 3 := by
    have htot : (nb (remaining M A) (f' ⟨0, by omega⟩)).card = 5 := by
      rw [nb_card hrem2, ← rdeg, hC'.2.2.1 ⟨0, by omega⟩]
    have hdisj : Disjoint (nb (remaining M A) (f' ⟨0, by omega⟩) ∩ Cset) N0 := by
      rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hun : (nb (remaining M A) (f' ⟨0, by omega⟩) ∩ Cset) ∪ N0 = nb (remaining M A) (f' ⟨0, by omega⟩) := by
      ext x; simp [N0, Wset]; tauto
    have hadd := card_union_of_disjoint hdisj
    rw [hun, htot, rem_deg_in_cycle hC' ⟨0, by omega⟩] at hadd; omega
  let Wrest : Finset V := Wset \ N0
  have hN0_sub : N0 ⊆ Wset := inter_subset_right
  have hWrest_card : Wrest.card = 12 - (m + 3) := by
    have := card_sdiff_of_subset hN0_sub; change Wrest.card = _ at this; omega
  let eN0 : Fin 3 ≃ N0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hN0_card])).symm
  let eWr : Fin (12 - (m + 3)) ≃ Wrest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWrest_card])).symm
  -- Build vmap : Fin 12 ≃ V!
  let vmapFun : Fin 12 → V := fun i =>
    if hi : i.val < m then f' ⟨i.val, hi⟩
    else if hi2 : i.val < m + 3 then (eN0 ⟨i.val - m, by omega⟩).1
    else (eWr ⟨i.val - (m + 3), by omega⟩).1
  have hvmap_inj : Function.Injective vmapFun := by
    intro a b hab
    dsimp only [vmapFun] at hab
    by_cases ha1 : a.val < m <;> by_cases hb1 : b.val < m
    · rw [dif_pos ha1, dif_pos hb1] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (hC'.2.1 hab))
    · rw [dif_pos ha1, dif_neg hb1] at hab
      have h1 : f' ⟨a.val, ha1⟩ ∈ Cset := mem_image.mpr ⟨_, mem_univ _, rfl⟩
      by_cases hb2 : b.val < m + 3
      · rw [dif_pos hb2] at hab
        have h2 : (eN0 ⟨b.val - m, by omega⟩).1 ∈ Wset := hN0_sub (eN0 _).2
        rw [← hab] at h2; exact ((mem_sdiff.mp h2).2 h1).elim
      · rw [dif_neg hb2] at hab
        have h2 : (eWr ⟨b.val - (m + 3), by omega⟩).1 ∈ Wset := (mem_sdiff.mp (eWr _).2).1
        rw [← hab] at h2; exact ((mem_sdiff.mp h2).2 h1).elim
    · rw [dif_neg ha1, dif_pos hb1] at hab
      have h1 : f' ⟨b.val, hb1⟩ ∈ Cset := mem_image.mpr ⟨_, mem_univ _, rfl⟩
      by_cases ha2 : a.val < m + 3
      · rw [dif_pos ha2] at hab
        have h2 : (eN0 ⟨a.val - m, by omega⟩).1 ∈ Wset := hN0_sub (eN0 _).2
        rw [hab] at h2; exact ((mem_sdiff.mp h2).2 h1).elim
      · rw [dif_neg ha2] at hab
        have h2 : (eWr ⟨a.val - (m + 3), by omega⟩).1 ∈ Wset := (mem_sdiff.mp (eWr _).2).1
        rw [hab] at h2; exact ((mem_sdiff.mp h2).2 h1).elim
    · rw [dif_neg ha1, dif_neg hb1] at hab
      by_cases ha2 : a.val < m + 3 <;> by_cases hb2 : b.val < m + 3
      · rw [dif_pos ha2, dif_pos hb2] at hab
        have := congrArg Fin.val (eN0.injective (Subtype.ext hab))
        dsimp only at this; exact Fin.ext (by omega)
      · rw [dif_pos ha2, dif_neg hb2] at hab
        have h1 : (eN0 ⟨a.val - m, by omega⟩).1 ∈ N0 := (eN0 _).2
        have h2 : (eWr ⟨b.val - (m + 3), by omega⟩).1 ∉ N0 := (mem_sdiff.mp (eWr _).2).2
        exact (h2 (hab ▸ h1)).elim
      · rw [dif_neg ha2, dif_pos hb2] at hab
        have h1 : (eN0 ⟨b.val - m, by omega⟩).1 ∈ N0 := (eN0 _).2
        have h2 : (eWr ⟨a.val - (m + 3), by omega⟩).1 ∉ N0 := (mem_sdiff.mp (eWr _).2).2
        exact (h2 (hab.symm ▸ h1)).elim
      · rw [dif_neg ha2, dif_neg hb2] at hab
        have := congrArg Fin.val (eWr.injective (Subtype.ext hab))
        dsimp only at this; exact Fin.ext (by omega)
  let vmap : Fin 12 ≃ V := Equiv.ofBijective vmapFun (Finite.injective_iff_bijective.mp hvmap_inj)
  have hvmap_C : ∀ (k : Fin 12) (hk : k.val < m), vmap k = f' ⟨k.val, hk⟩ := fun k hk => by
    change vmapFun k = _; simp only [vmapFun, hk, ↓reduceDIte]
  have hvmap_N0 : ∀ (k : Fin 12), m ≤ k.val → k.val < m + 3 → vmap k ∈ N0 := fun k h1 h2 => by
    change vmapFun k ∈ N0; simp only [vmapFun, Nat.not_lt.mpr h1, h2, ↓reduceDIte]; exact (eN0 _).2
  have hvmap_W : ∀ (w : Fin 12), m ≤ w.val → vmap w ∈ Wset := fun w hw => by
    change vmapFun w ∈ Wset; simp only [vmapFun, Nat.not_lt.mpr hw, ↓reduceDIte]
    split_ifs
    · exact hN0_sub (eN0 _).2
    · exact (mem_sdiff.mp (eWr _).2).1
  -- Characterize mkBase components!
  have hdiag : ∀ (n acc : Nat) (u v : Fin 12), n ≤ 12 →
      (get12 (mkBase.diag n acc) u.val).testBit v.val =
      ((get12 acc u.val).testBit v.val || decide (u.val < n ∧ u.val = v.val)) := by
    intro n
    induction n with
    | zero => intro acc u v _; simp [mkBase.diag]
    | succ n ih =>
      intro acc u v hn
      unfold mkBase.diag; rw [ih _ u v (by omega)]
      have htb : (get12 (acc ||| (1 <<< (n * 12 + n))) u.val).testBit v.val =
          ((get12 acc u.val).testBit v.val || decide (u.val = n ∧ v.val = n)) := by
        rw [testBit_get12, if_pos v.isLt, Nat.testBit_or, testBit_one_shiftLeft, testBit_get12, if_pos v.isLt]
        congr 1; simp only [decide_eq_decide]
        have hu := u.isLt; have hv := v.isLt; omega
      rw [htb, Bool.or_assoc]; congr 1
      by_cases h1 : u.val = n <;> by_cases h2 : v.val = n <;> by_cases h3 : u.val < n <;>
        by_cases h4 : u.val = v.val <;> simp [h1, h2, h3, h4] <;> omega
  have hcyc_go : ∀ (ni ry rn : Nat) (u v : Fin 12), ni ≤ m →
      (get12 (mkBase.cycEdges m ni ry rn).1 u.val).testBit v.val =
      ((get12 ry u.val).testBit v.val ||
        decide (u.val < m ∧ v.val < m ∧ (u.val < ni ∨ v.val < ni) ∧
          ((u.val + 1) % m = v.val ∨ (v.val + 1) % m = u.val))) ∧
      (get12 (mkBase.cycEdges m ni ry rn).2 u.val).testBit v.val =
      ((get12 rn u.val).testBit v.val ||
        decide (u.val < m ∧ v.val < m ∧ u.val ≠ v.val ∧ (u.val < ni ∨ v.val < ni) ∧
          ¬ ((u.val + 1) % m = v.val ∨ (v.val + 1) % m = u.val))) := by
    intro ni
    induction ni with
    | zero => intro ry rn u v _; simp [mkBase.cycEdges]
    | succ ni ih =>
      intro ry rn u v hni
      unfold mkBase.cycEdges
      dsimp only
      have hinner : ∀ (nj ry' rn' : Nat), nj ≤ m →
          (get12 (mkBase.cycEdges.inner m ni nj ry' rn').1 u.val).testBit v.val =
          ((get12 ry' u.val).testBit v.val ||
            decide (u.val < m ∧ v.val < m ∧
              ((u.val = ni ∧ ni < v.val ∧ v.val < nj) ∨ (v.val = ni ∧ ni < u.val ∧ u.val < nj)) ∧
              ((u.val + 1) % m = v.val ∨ (v.val + 1) % m = u.val))) ∧
          (get12 (mkBase.cycEdges.inner m ni nj ry' rn').2 u.val).testBit v.val =
          ((get12 rn' u.val).testBit v.val ||
            decide (u.val < m ∧ v.val < m ∧
              ((u.val = ni ∧ ni < v.val ∧ v.val < nj) ∨ (v.val = ni ∧ ni < u.val ∧ u.val < nj)) ∧
              ¬ ((u.val + 1) % m = v.val ∨ (v.val + 1) % m = u.val))) := by
        intro nj
        induction nj with
        | zero => intro ry' rn' _; simp [mkBase.cycEdges.inner]
        | succ nj ihj =>
          intro ry' rn' hnj
          unfold mkBase.cycEdges.inner
          by_cases hle : nj ≤ ni
          · rw [if_pos hle]
            obtain ⟨h1, h2⟩ := ihj ry' rn' (by omega)
            refine ⟨?_, ?_⟩
            · rw [h1]; congr 1; simp only [decide_eq_decide]; constructor <;> omega
            · rw [h2]; congr 1; simp only [decide_eq_decide]; constructor <;> omega
          · rw [if_neg hle]
            have hni12 : ni < 12 := by omega
            have hnj12 : nj < 12 := by omega
            by_cases hadj : ((ni + 1) % m == nj || (nj + 1) % m == ni) = true
            · rw [if_pos hadj]
              have hadj' : (ni + 1) % m = nj ∨ (nj + 1) % m = ni := by simpa [Bool.or_eq_true, beq_iff_eq] using hadj
              obtain ⟨h1, h2⟩ := ihj (or12 ry' ni nj) rn' (by omega)
              refine ⟨?_, ?_⟩
              · rw [h1, testBit_or12 hni12 hnj12 u.isLt v.isLt, Bool.or_assoc]; congr 1
                rw [← Bool.decide_or, ← Bool.decide_or]; simp only [decide_eq_decide]
                constructor
                · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hu, hv, hor, ha⟩)
                  · exact ⟨by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, hadj'⟩
                  · exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega, by omega⟩, hadj'.symm⟩
                  · exact ⟨hu, hv, by rcases hor with h | h <;> [exact Or.inl ⟨h.1, h.2.1, by omega⟩; exact Or.inr ⟨h.1, h.2.1, by omega⟩], ha⟩
                · rintro ⟨hu, hv, (⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩), ha⟩
                  · by_cases hvj : v.val = nj
                    · exact Or.inl (Or.inl ⟨rfl, hvj⟩)
                    · exact Or.inr ⟨hu, hv, Or.inl ⟨rfl, h1', by omega⟩, ha⟩
                  · by_cases huj : u.val = nj
                    · exact Or.inl (Or.inr ⟨huj, rfl⟩)
                    · exact Or.inr ⟨hu, hv, Or.inr ⟨rfl, h1', by omega⟩, ha⟩
              · rw [h2]; congr 1; simp only [decide_eq_decide]
                constructor
                · rintro ⟨hu, hv, hor, hna⟩
                  exact ⟨hu, hv, by rcases hor with h | h <;> [exact Or.inl ⟨h.1, h.2.1, by omega⟩; exact Or.inr ⟨h.1, h.2.1, by omega⟩], hna⟩
                · rintro ⟨hu, hv, (⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩), hna⟩
                  · have hvne : v.val ≠ nj := fun h => hna (h ▸ hadj')
                    exact ⟨hu, hv, Or.inl ⟨rfl, h1', by omega⟩, hna⟩
                  · have hune : u.val ≠ nj := fun h => hna (h ▸ hadj'.symm)
                    exact ⟨hu, hv, Or.inr ⟨rfl, h1', by omega⟩, hna⟩
            · rw [if_neg hadj]
              have hna' : ¬ ((ni + 1) % m = nj ∨ (nj + 1) % m = ni) := by simpa [Bool.or_eq_true, beq_iff_eq] using hadj
              obtain ⟨h1, h2⟩ := ihj ry' (or12 rn' ni nj) (by omega)
              refine ⟨?_, ?_⟩
              · rw [h1]; congr 1; simp only [decide_eq_decide]
                constructor
                · rintro ⟨hu, hv, hor, ha⟩
                  exact ⟨hu, hv, by rcases hor with h | h <;> [exact Or.inl ⟨h.1, h.2.1, by omega⟩; exact Or.inr ⟨h.1, h.2.1, by omega⟩], ha⟩
                · rintro ⟨hu, hv, (⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩), ha⟩
                  · have hvne : v.val ≠ nj := fun h => hna' (h ▸ ha)
                    exact ⟨hu, hv, Or.inl ⟨rfl, h1', by omega⟩, ha⟩
                  · have hune : u.val ≠ nj := fun h => hna' (h ▸ ha.symm)
                    exact ⟨hu, hv, Or.inr ⟨rfl, h1', by omega⟩, ha⟩
              · rw [h2, testBit_or12 hni12 hnj12 u.isLt v.isLt, Bool.or_assoc]; congr 1
                rw [← Bool.decide_or, ← Bool.decide_or]; simp only [decide_eq_decide]
                constructor
                · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hu, hv, hor, hna⟩)
                  · exact ⟨by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, hna'⟩
                  · exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega, by omega⟩, fun h => hna' h.symm⟩
                  · exact ⟨hu, hv, by rcases hor with h | h <;> [exact Or.inl ⟨h.1, h.2.1, by omega⟩; exact Or.inr ⟨h.1, h.2.1, by omega⟩], hna⟩
                · rintro ⟨hu, hv, (⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩), hna⟩
                  · by_cases hvj : v.val = nj
                    · exact Or.inl (Or.inl ⟨rfl, hvj⟩)
                    · exact Or.inr ⟨hu, hv, Or.inl ⟨rfl, h1', by omega⟩, hna⟩
                  · by_cases huj : u.val = nj
                    · exact Or.inl (Or.inr ⟨huj, rfl⟩)
                    · exact Or.inr ⟨hu, hv, Or.inr ⟨rfl, h1', by omega⟩, hna⟩
      obtain ⟨h1, h2⟩ := ih (mkBase.cycEdges.inner m ni m ry rn).1 (mkBase.cycEdges.inner m ni m ry rn).2 u v (by omega)
      obtain ⟨hi1, hi2⟩ := hinner m ry rn (le_refl m)
      refine ⟨?_, ?_⟩
      · rw [h1, hi1, Bool.or_assoc]; congr 1; rw [← Bool.decide_or]; simp only [decide_eq_decide]
        constructor
        · rintro (⟨hu, hv, hor, ha⟩ | ⟨hu, hv, hor, ha⟩) <;> refine ⟨hu, hv, ?_, ha⟩ <;> omega
        · rintro ⟨hu, hv, hor, ha⟩
          by_cases hlt : u.val < ni ∨ v.val < ni
          · exact Or.inr ⟨hu, hv, hlt, ha⟩
          · have hne : u.val ≠ v.val := by intro heq; rw [heq] at ha; rcases hm with rfl | rfl <;> omega
            left; refine ⟨hu, hv, ?_, ha⟩; omega
      · rw [h2, hi2, Bool.or_assoc]; congr 1; rw [← Bool.decide_or]; simp only [decide_eq_decide]
        constructor
        · rintro (⟨hu, hv, hor, hna⟩ | ⟨hu, hv, hne, hor, hna⟩) <;> refine ⟨hu, hv, ?_, ?_, hna⟩ <;> omega
        · rintro ⟨hu, hv, hne, hor, hna⟩
          by_cases hlt : u.val < ni ∨ v.val < ni
          · exact Or.inr ⟨hu, hv, hne, hlt, hna⟩
          · left; refine ⟨hu, hv, ?_, hna⟩; omega
  have hsetUs : ∀ (n uy un rl : Nat), n ≤ m →
      (∀ (v : Fin 12) (j : Fin 7),
        (get7 (mkBase.setUs m sig rot n uy un rl).1 v.val).testBit j.val =
          ((get7 uy v.val).testBit j.val || (decide (v.val < n) && (sigToU sig rot v.val m).testBit j.val))) ∧
      (∀ (v : Fin 12) (j : Fin 7),
        (get7 (mkBase.setUs m sig rot n uy un rl).2.1 v.val).testBit j.val =
          ((get7 un v.val).testBit j.val || (decide (v.val < n) && !(sigToU sig rot v.val m).testBit j.val))) ∧
      (∀ v : Fin 12,
        get3 (mkBase.setUs m sig rot n uy un rl).2.2 v.val =
          if v.val < n then 5 else get3 rl v.val) := by
    intro n
    induction n with
    | zero => intro uy un rl _; exact ⟨fun _ _ => by simp [mkBase.setUs], fun _ _ => by simp [mkBase.setUs], fun _ => by simp [mkBase.setUs]⟩
    | succ n ih =>
      intro uy un rl hn
      unfold mkBase.setUs; dsimp only
      obtain ⟨h1, h2, h3⟩ := ih (or7 uy n (sigToU sig rot n m)) (or7 un n (0x7f - sigToU sig rot n m)) (set3 rl n 5) (by omega)
      have hn12 : n < 12 := by omega
      refine ⟨fun v j => ?_, fun v j => ?_, fun v => ?_⟩
      · rw [h1 v j, testBit_or7 hn12 v.isLt j.isLt]
        by_cases hvn : v.val = n
        · rw [hvn]; simp
        · have : (v.val < n + 1) ↔ (v.val < n) := by omega
          simp [hvn, this]
      · rw [h2 v j, testBit_or7 hn12 v.isLt j.isLt]
        by_cases hvn : v.val = n
        · rw [hvn]; simp [testBit_compl7 (sigToU_lt sig rot n m) j.isLt]
        · have : (v.val < n + 1) ↔ (v.val < n) := by omega
          simp [hvn, this]
      · rw [h3 v, get3_set3 hn12 v.isLt]
        by_cases hvn : v.val = n
        · rw [hvn]; simp
        · by_cases hlt : v.val < n
          · simp [hlt, show v.val < n + 1 by omega]
          · simp [hvn, hlt, show ¬(v.val < n + 1) by omega]
  have hall5 : ∀ (n acc : Nat) (v : Fin 12), n ≤ 12 →
      get3 (mkBase.all5 n acc) v.val = if v.val < n then 5 else get3 acc v.val := by
    intro n
    induction n with
    | zero => intro acc v _; simp [mkBase.all5]
    | succ n ih =>
      intro acc v hn; unfold mkBase.all5; rw [ih _ v (by omega), get3_set3 (by omega) v.isLt]
      by_cases hvn : v.val = n
      · rw [hvn]; simp
      · by_cases hlt : v.val < n
        · simp [hlt, show v.val < n + 1 by omega]
        · simp [hvn, hlt, show ¬(v.val < n + 1) by omega]
  -- Assemble Sound!
  refine ⟨vmap, ?_⟩
  have hcyc_full := hcyc_go m 0 (mkBase.diag 12 0)
  have hsu := hsetUs m 0 0 0 (le_refl m)
  have hmk_rYes : (mkBase m sig rot).rYes =
      or12 (or12 (or12 (mkBase.cycEdges m m 0 (mkBase.diag 12 0)).1 0 m) 0 (m + 1)) 0 (m + 2) := rfl
  have hmk_rNo : (mkBase m sig rot).rNo = (mkBase.cycEdges m m 0 (mkBase.diag 12 0)).2 := rfl
  have hmk_uYes : (mkBase m sig rot).uYes = (mkBase.setUs m sig rot m 0 0 0).1 := rfl
  have hmk_uNo : (mkBase m sig rot).uNo = (mkBase.setUs m sig rot m 0 0 0).2.1 := rfl
  have hmk_rdLo : (mkBase m sig rot).rdLo = (mkBase.setUs m sig rot m 0 0 0).2.2 := rfl
  have hmk_rdHi : (mkBase m sig rot).rdHi = mkBase.all5 12 0 := rfl
  refine
    { hA := hA
      hmin := hmin
      hr5 := hr5
      hno3 := hno3
      hs_m := rfl
      hrYes := fun u v huv => by
        rw [hmk_rYes, testBit_or12 (by omega) (by omega) u.isLt v.isLt,
            testBit_or12 (by omega) (by omega) u.isLt v.isLt,
            testBit_or12 (by omega) (by omega) u.isLt v.isLt,
            (hcyc_full u v (le_refl m)).1] at huv
        simp only [get12, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at huv
        rcases huv with (((⟨hu, hv, _, hadj⟩ | (⟨hu0, hvm⟩ | ⟨hum, hv0⟩)) | (⟨hu0, hvm⟩ | ⟨hum, hv0⟩)) | (⟨hu0, hvm⟩ | ⟨hum, hv0⟩))
        · rw [hvmap_C u hu, hvmap_C v hv]
          exact (hC'.2.2.2 ⟨u.val, hu⟩ ⟨v.val, hv⟩).mpr hadj
        · rw [hvmap_C u (by omega)]; have hN := hvmap_N0 v (by omega) (by omega)
          have h0 : (⟨u.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hu0
          rw [h0]; exact mem_nb.mp (mem_inter.mp hN).1
        · rw [hvmap_C v (by omega)]; have hN := hvmap_N0 u (by omega) (by omega)
          have h0 : (⟨v.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hv0
          rw [h0, Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hN).1
        · rw [hvmap_C u (by omega)]; have hN := hvmap_N0 v (by omega) (by omega)
          have h0 : (⟨u.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hu0
          rw [h0]; exact mem_nb.mp (mem_inter.mp hN).1
        · rw [hvmap_C v (by omega)]; have hN := hvmap_N0 u (by omega) (by omega)
          have h0 : (⟨v.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hv0
          rw [h0, Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hN).1
        · rw [hvmap_C u (by omega)]; have hN := hvmap_N0 v (by omega) (by omega)
          have h0 : (⟨u.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hu0
          rw [h0]; exact mem_nb.mp (mem_inter.mp hN).1
        · rw [hvmap_C v (by omega)]; have hN := hvmap_N0 u (by omega) (by omega)
          have h0 : (⟨v.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hv0
          rw [h0, Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hN).1
      hrNo := fun u v huv => by
        rw [hmk_rNo, (hcyc_full u v (le_refl m)).2, hdiag 12 0 u v (le_refl 12)] at huv
        simp only [get12, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at huv
        rcases huv with ⟨_, heq⟩ | ⟨hu, hv, _, _, hna⟩
        · have : u = v := Fin.ext heq; subst this
          exact fun h => mem_pair_ne (mem_sdiff.mp h).1 rfl
        · rw [hvmap_C u hu, hvmap_C v hv]
          intro hr; exact hna ((hC'.2.2.2 ⟨u.val, hu⟩ ⟨v.val, hv⟩).mp hr)
      hrYes_sym := fun u v => by
        rw [hmk_rYes, testBit_or12 (by omega) (by omega) u.isLt v.isLt, testBit_or12 (by omega) (by omega) v.isLt u.isLt,
            testBit_or12 (by omega) (by omega) u.isLt v.isLt, testBit_or12 (by omega) (by omega) v.isLt u.isLt,
            testBit_or12 (by omega) (by omega) u.isLt v.isLt, testBit_or12 (by omega) (by omega) v.isLt u.isLt,
            (hcyc_full u v (le_refl m)).1, (hcyc_full v u (le_refl m)).1]
        have hswap : ∀ a b : Nat,
            (decide (u.val = a ∧ v.val = b) || decide (u.val = b ∧ v.val = a)) =
            (decide (v.val = a ∧ u.val = b) || decide (v.val = b ∧ u.val = a)) := fun a b => by
          rw [Bool.or_comm]; congr 1 <;> simp only [decide_eq_decide] <;> exact and_comm
        have hcycsym : decide (u.val < m ∧ v.val < m ∧ (u.val < m ∨ v.val < m) ∧
              ((u.val + 1) % m = v.val ∨ (v.val + 1) % m = u.val)) =
            decide (v.val < m ∧ u.val < m ∧ (v.val < m ∨ u.val < m) ∧
              ((v.val + 1) % m = u.val ∨ (u.val + 1) % m = v.val)) := by
          simp only [decide_eq_decide]
          exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, h4.symm⟩,
                 fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, h4.symm⟩⟩
        simp only [get12, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or, hcycsym, hswap]
      hrNo_sym := fun u v => by
        rw [hmk_rNo, (hcyc_full u v (le_refl m)).2, (hcyc_full v u (le_refl m)).2,
            hdiag 12 0 u v (le_refl 12), hdiag 12 0 v u (le_refl 12)]
        have h1 : decide (u.val < 12 ∧ u.val = v.val) = decide (v.val < 12 ∧ v.val = u.val) := by
          simp only [decide_eq_decide]; exact ⟨fun ⟨_, h⟩ => ⟨v.isLt, h.symm⟩, fun ⟨_, h⟩ => ⟨u.isLt, h.symm⟩⟩
        have h2 : decide (u.val < m ∧ v.val < m ∧ u.val ≠ v.val ∧ (u.val < m ∨ v.val < m) ∧
              ¬((u.val + 1) % m = v.val ∨ (v.val + 1) % m = u.val)) =
            decide (v.val < m ∧ u.val < m ∧ v.val ≠ u.val ∧ (v.val < m ∨ u.val < m) ∧
              ¬((v.val + 1) % m = u.val ∨ (u.val + 1) % m = v.val)) := by
          simp only [decide_eq_decide]
          exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h3.symm, h4.symm, fun h => h5 h.symm⟩,
                 fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h3.symm, h4.symm, fun h => h5 h.symm⟩⟩
        simp only [get12, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or, h1, h2]
      hrNo_diag := fun v => by
        rw [hmk_rNo, (hcyc_full v v (le_refl m)).2, hdiag 12 0 v v (le_refl 12)]
        simp [v.isLt]
      huYes := fun v j hvj => by
        rw [hmk_uYes, hsu.1 v j] at hvj
        simp only [get7, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or,
          Bool.and_eq_true, decide_eq_true_eq] at hvj
        obtain ⟨hvm, htb⟩ := hvj
        rw [sigToU_testBit sig rot v.val m j.val j.isLt, beq_iff_eq] at htb
        have htb0 : (((sig >>> (6 * (6 - j.val))) &&& 0x3f).testBit ((v.val + rot) % m)) = false := by
          rw [← bne_zero_and_shiftLeft, htb]; rfl
        have hs0 := hsig ⟨(v.val + rot) % m, Nat.mod_lt _ (by omega)⟩ j
        rw [htb0] at hs0
        rw [hvmap_C v hvm]
        exact Classical.not_not.mp (of_decide_eq_false hs0.symm)
      huNo := fun v j hvj => by
        rw [hmk_uNo, hsu.2.1 v j] at hvj
        simp only [get7, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or,
          Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hvj
        obtain ⟨hvm, htb⟩ := hvj
        rw [sigToU_testBit sig rot v.val m j.val j.isLt, beq_eq_false_iff_ne] at htb
        have htb1 : (((sig >>> (6 * (6 - j.val))) &&& 0x3f).testBit ((v.val + rot) % m)) = true := by
          rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr htb
        have hs0 := hsig ⟨(v.val + rot) % m, Nat.mod_lt _ (by omega)⟩ j
        rw [htb1] at hs0
        rw [hvmap_C v hvm]
        exact of_decide_eq_true hs0.symm
      hrdLo := fun v => by
        rw [hmk_rdLo, hsu.2.2 v]
        split_ifs with hvm
        · rw [hvmap_C v hvm, hC'.2.2.1 ⟨v.val, hvm⟩]
        · simp [get3]
      hrdHi := fun v => by
        rw [hmk_rdHi, hall5 12 0 v (le_refl 12), if_pos v.isLt]; exact hr5 (vmap v)
      haMask := fun _ _ h => by simp [mkBase, get7] at h
      haMask_edge := fun _ _ h => by simp [mkBase, get7] at h
      haNbr := fun _ _ h => by simp [mkBase, get12] at h
      haNbr_aMask := fun _ _ h => by simp [mkBase, get12] at h
      haNbr_sym := fun _ _ => by simp [mkBase, get12]
      hacCnt_eq := fun _ => by simp [mkBase, get3, get7, popc7]
      hcap8 := fun _ h => by simp [mkBase] at h
      haEdges := fun _ h => nomatch h
      hcyc_edge := fun k hk => by
        have hk1 : (k.val + 1) % m < m := Nat.mod_lt _ (by omega)
        rw [hvmap_C k hk, hvmap_C ⟨(k.val + 1) % m, by omega⟩ hk1]
        exact (hC'.2.2.2 ⟨k.val, hk⟩ ⟨(k.val + 1) % m, hk1⟩).mpr (Or.inl rfl)
      hcyc_rdeg := fun k hk => by
        rw [hvmap_C k hk]; exact hC'.2.2.1 ⟨k.val, hk⟩
      hcyc_out := by
        have hco := cycle_out_edges_eq hC'
        have hbij : ∑ w ∈ (univ : Finset (Fin 12)).filter (fun w => m ≤ w.val),
              ((univ : Finset (Fin 12)).filter fun k => k.val < m ∧ ({vmap w, vmap k} : B) ∈ remaining M A).card =
            ∑ w ∈ Wset, (nb (remaining M A) w ∩ Cset).card := by
          refine sum_bij (fun w _ => vmap w) (fun w hw => hvmap_W w (mem_filter.mp hw).2)
            (fun _ _ _ _ h => vmap.injective h) ?_ ?_
          · intro x hx
            refine ⟨vmap.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩, vmap.apply_symm_apply x⟩
            by_contra! hlt
            have h1 : vmap (vmap.symm x) = f' ⟨(vmap.symm x).val, hlt⟩ := hvmap_C _ hlt
            rw [vmap.apply_symm_apply] at h1
            exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨_, mem_univ _, h1.symm⟩)
          · intro w _
            refine card_bij (fun k _ => vmap k) ?_ (fun _ _ _ _ h => vmap.injective h) ?_
            · intro k hk
              obtain ⟨hkm, hr⟩ := (mem_filter.mp hk).2
              exact mem_inter.mpr ⟨mem_nb.mpr hr, by rw [hvmap_C k hkm]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩
            · intro y hy
              obtain ⟨hynb, hyC⟩ := mem_inter.mp hy
              obtain ⟨k, _, rfl⟩ := mem_image.mp hyC
              refine ⟨⟨k.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, k.isLt, ?_⟩, hvmap_C ⟨k.val, by omega⟩ k.isLt⟩
              rw [hvmap_C ⟨k.val, by omega⟩ k.isLt]; exact mem_nb.mp hynb
        exact hbij.trans hco }

-- Helper: goTails6 extracts every element-and-tail!
lemma goTails6_mem {f : Ind6 → List Ind6 → Bool} :
    ∀ (L : List Ind6), goTails6 f L = true →
      ∀ (i : Nat) (hi : i < L.length), f L[i] (L.drop (i + 1)) = true := by
  intro L
  induction L with
  | nil => intro _ i hi; simp at hi
  | cons x xs ih =>
    intro h i hi
    unfold goTails6 at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by simpa using hi)

-- Soundness of cov5Aux!
lemma cov5Aux_sound (tree : SigTree) :
    ∀ (rem : Nat) (L : List Ind6) (chosen : List Nat) (d0 d1 d2 d3 d4 : Nat),
      cov5Aux tree rem L chosen d0 d1 d2 d3 d4 = true →
      (∀ i j, i ≤ j → (hi : i < L.length) → (hj : j < L.length) → L[j].p ≤ L[i].p) →
      (∀ x ∈ L, x.b0 ≤ 1 ∧ x.b1 ≤ 1 ∧ x.b2 ≤ 1 ∧ x.b3 ≤ 1 ∧ x.b4 ≤ 1 ∧ x.b0 + x.b1 + x.b2 + x.b3 + x.b4 = x.p) →
      ∀ (pick : List Ind6) (hlen : pick.length = rem),
        (∃ (idx : Fin rem → Fin L.length),
          (∀ a b : Fin rem, a.val ≤ b.val → (idx a).val ≤ (idx b).val) ∧
          ∀ k : Fin rem, pick[k.val]'(by omega) = L[(idx k).val]'(idx k).isLt) →
        (2 ≤ d0 + (pick.map Ind6.b0).sum ∧ d0 + (pick.map Ind6.b0).sum ≤ 5 ∧
         2 ≤ d1 + (pick.map Ind6.b1).sum ∧ d1 + (pick.map Ind6.b1).sum ≤ 5 ∧
         2 ≤ d2 + (pick.map Ind6.b2).sum ∧ d2 + (pick.map Ind6.b2).sum ≤ 5 ∧
         2 ≤ d3 + (pick.map Ind6.b3).sum ∧ d3 + (pick.map Ind6.b3).sum ≤ 5 ∧
         2 ≤ d4 + (pick.map Ind6.b4).sum ∧ d4 + (pick.map Ind6.b4).sum ≤ 5) →
        ∀ z0 z1 z2 z3 z4 z5 z6,
          pick.reverse.map Ind6.mask ++ chosen = [z0, z1, z2, z3, z4, z5, z6] →
          hasAnyDm5 tree z0 z1 z2 z3 z4 z5 z6 = true := by
  intro rem
  induction rem with
  | zero =>
    intro L chosen d0 d1 d2 d3 d4 hcov _ _ pick hlen _ hdeg z0 z1 z2 z3 z4 z5 z6 hch
    cases pick with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hch
      subst hch
      simp only [List.map_nil, List.sum_nil, add_zero] at hdeg
      unfold cov5Aux at hcov
      have hcond : (decide (2 ≤ d0) && decide (d0 ≤ 5) && decide (2 ≤ d1) && decide (d1 ≤ 5) &&
          decide (2 ≤ d2) && decide (d2 ≤ 5) && decide (2 ≤ d3) && decide (d3 ≤ 5) &&
          decide (2 ≤ d4) && decide (d4 ≤ 5)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdeg.1, hdeg.2.1⟩, hdeg.2.2.1⟩, hdeg.2.2.2.1⟩, hdeg.2.2.2.2.1⟩, hdeg.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.2⟩
      rw [if_pos hcond] at hcov
      exact hcov
  | succ rem ih =>
    intro L chosen d0 d1 d2 d3 d4 hcov hmono hwf pick hlen ⟨idx, hidx_pw, hidx_get⟩ hdeg z0 z1 z2 z3 z4 z5 z6 hch
    cases L with
    | nil => exact Fin.elim0 (idx ⟨0, Nat.zero_lt_succ rem⟩)
    | cons x0 rest0 =>
      cases pick with
      | nil => simp at hlen
      | cons p ps =>
        set i0 := (idx ⟨0, Nat.zero_lt_succ rem⟩).val
        have hi0_lt : i0 < (x0 :: rest0).length := (idx ⟨0, Nat.zero_lt_succ rem⟩).isLt
        have hp_eq : p = (x0 :: rest0)[i0]'hi0_lt := hidx_get ⟨0, Nat.zero_lt_succ rem⟩
        have hpick_le1 : ∀ q ∈ p :: ps, q.b0 ≤ 1 ∧ q.b1 ≤ 1 ∧ q.b2 ≤ 1 ∧ q.b3 ≤ 1 ∧ q.b4 ≤ 1 ∧
            q.b0 + q.b1 + q.b2 + q.b3 + q.b4 ≤ x0.p := by
          intro q hq
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
          have hkr : k < rem + 1 := by omega
          have hget := hidx_get ⟨k, hkr⟩
          rw [hget]
          have hkl := (idx ⟨k, hkr⟩).isLt
          have hwq := hwf _ (List.getElem_mem hkl)
          have hpm : ((x0 :: rest0)[(idx ⟨k, hkr⟩).val]'hkl).p ≤ x0.p :=
            hmono 0 (idx ⟨k, hkr⟩).val (Nat.zero_le _) (by simp) hkl
          omega
        have hsum_le : ∀ (ls : List Ind6),
            (∀ q ∈ ls, q.b0 ≤ 1 ∧ q.b1 ≤ 1 ∧ q.b2 ≤ 1 ∧ q.b3 ≤ 1 ∧ q.b4 ≤ 1 ∧ q.b0 + q.b1 + q.b2 + q.b3 + q.b4 ≤ x0.p) →
            (ls.map Ind6.b0).sum ≤ ls.length ∧ (ls.map Ind6.b1).sum ≤ ls.length ∧
            (ls.map Ind6.b2).sum ≤ ls.length ∧ (ls.map Ind6.b3).sum ≤ ls.length ∧
            (ls.map Ind6.b4).sum ≤ ls.length ∧
            (ls.map Ind6.b0).sum + (ls.map Ind6.b1).sum + (ls.map Ind6.b2).sum + (ls.map Ind6.b3).sum + (ls.map Ind6.b4).sum ≤ x0.p * ls.length := by
          intro ls
          induction ls with
          | nil => intro _; simp
          | cons a as ihl =>
            intro ha
            have h1 := ha a List.mem_cons_self
            have h2 := ihl (fun q hq => ha q (List.mem_cons_of_mem _ hq))
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
            nlinarith
        have hsl := hsum_le (p :: ps) hpick_le1
        rw [hlen] at hsl
        have hnot_prune : (decide (d0 > 5) || decide (d1 > 5) || decide (d2 > 5) || decide (d3 > 5) || decide (d4 > 5) ||
            decide (d0 + rem + 1 < 2) || decide (d1 + rem + 1 < 2) || decide (d2 + rem + 1 < 2) ||
            decide (d3 + rem + 1 < 2) || decide (d4 + rem + 1 < 2) ||
            decide ((2 - d0) + (2 - d1) + (2 - d2) + (2 - d3) + (2 - d4) > x0.p * (rem + 1))) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
            by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        unfold cov5Aux at hcov
        rw [if_neg (by rw [hnot_prune]; exact Bool.false_ne_true)] at hcov
        have hstep := goTails6_mem (x0 :: rest0) hcov i0 hi0_lt
        rw [← List.drop_eq_getElem_cons hi0_lt] at hstep
        have hstep' : cov5Aux tree rem ((x0 :: rest0).drop i0) (p.mask :: chosen)
            (d0 + p.b0) (d1 + p.b1) (d2 + p.b2) (d3 + p.b3) (d4 + p.b4) = true := by
          rw [hp_eq]; exact hstep
        refine ih ((x0 :: rest0).drop i0) (p.mask :: chosen) (d0 + p.b0) (d1 + p.b1) (d2 + p.b2) (d3 + p.b3) (d4 + p.b4)
          hstep' ?_ ?_ ps (by simpa using hlen) ?_ ?_ z0 z1 z2 z3 z4 z5 z6 ?_
        · intro a b hab ha hb
          simp only [List.getElem_drop]
          exact hmono (i0 + a) (i0 + b) (by omega) (by rw [List.length_drop] at ha; omega) (by rw [List.length_drop] at hb; omega)
        · intro x hx
          exact hwf x (List.mem_of_mem_drop hx)
        · refine ⟨fun k => ⟨(idx ⟨k.val + 1, by omega⟩).val - i0, by
              have hge : i0 ≤ (idx ⟨k.val + 1, by omega⟩).val :=
                hidx_pw ⟨0, Nat.zero_lt_succ rem⟩ ⟨k.val + 1, by omega⟩ (Nat.zero_le _)
              have hlt := (idx ⟨k.val + 1, by omega⟩).isLt
              rw [List.length_drop]; omega⟩, ?_, ?_⟩
          · intro a b hab
            have h1 := hidx_pw ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (Nat.add_le_add_right hab 1)
            dsimp only; omega
          · intro k
            have hge : i0 ≤ (idx ⟨k.val + 1, by omega⟩).val :=
              hidx_pw ⟨0, Nat.zero_lt_succ rem⟩ ⟨k.val + 1, by omega⟩ (Nat.zero_le _)
            have hk := hidx_get ⟨k.val + 1, by omega⟩
            simp only [List.getElem_cons_succ] at hk
            rw [hk]
            simp only [List.getElem_drop]
            congr 1; omega
        · simp only [List.map_cons, List.sum_cons] at hdeg
          omega
        · simpa [List.reverse_cons, List.append_assoc] using hch

-- Soundness of cov6Aux!
lemma cov6Aux_sound (tree : SigTree) :
    ∀ (rem : Nat) (L : List Ind6) (chosen : List Nat) (d0 d1 d2 d3 d4 d5 : Nat),
      cov6Aux tree rem L chosen d0 d1 d2 d3 d4 d5 = true →
      (∀ i j, i ≤ j → (hi : i < L.length) → (hj : j < L.length) → L[j].p ≤ L[i].p) →
      (∀ x ∈ L, x.b0 ≤ 1 ∧ x.b1 ≤ 1 ∧ x.b2 ≤ 1 ∧ x.b3 ≤ 1 ∧ x.b4 ≤ 1 ∧ x.b5 ≤ 1 ∧
        x.b0 + x.b1 + x.b2 + x.b3 + x.b4 + x.b5 = x.p) →
      ∀ (pick : List Ind6) (hlen : pick.length = rem),
        (∃ (idx : Fin rem → Fin L.length),
          (∀ a b : Fin rem, a.val ≤ b.val → (idx a).val ≤ (idx b).val) ∧
          ∀ k : Fin rem, pick[k.val]'(by omega) = L[(idx k).val]'(idx k).isLt) →
        (2 ≤ d0 + (pick.map Ind6.b0).sum ∧ d0 + (pick.map Ind6.b0).sum ≤ 5 ∧
         2 ≤ d1 + (pick.map Ind6.b1).sum ∧ d1 + (pick.map Ind6.b1).sum ≤ 5 ∧
         2 ≤ d2 + (pick.map Ind6.b2).sum ∧ d2 + (pick.map Ind6.b2).sum ≤ 5 ∧
         2 ≤ d3 + (pick.map Ind6.b3).sum ∧ d3 + (pick.map Ind6.b3).sum ≤ 5 ∧
         2 ≤ d4 + (pick.map Ind6.b4).sum ∧ d4 + (pick.map Ind6.b4).sum ≤ 5 ∧
         2 ≤ d5 + (pick.map Ind6.b5).sum ∧ d5 + (pick.map Ind6.b5).sum ≤ 5 ∧
         (if d0 + (pick.map Ind6.b0).sum == 2 then 1 else 0) +
         (if d1 + (pick.map Ind6.b1).sum == 2 then 1 else 0) +
         (if d2 + (pick.map Ind6.b2).sum == 2 then 1 else 0) +
         (if d3 + (pick.map Ind6.b3).sum == 2 then 1 else 0) +
         (if d4 + (pick.map Ind6.b4).sum == 2 then 1 else 0) +
         (if d5 + (pick.map Ind6.b5).sum == 2 then 1 else 0) ≤ 5) →
        ∀ z0 z1 z2 z3 z4 z5 z6,
          pick.reverse.map Ind6.mask ++ chosen = [z0, z1, z2, z3, z4, z5, z6] →
          hasAnyDm6 tree z0 z1 z2 z3 z4 z5 z6 = true := by
  intro rem
  induction rem with
  | zero =>
    intro L chosen d0 d1 d2 d3 d4 d5 hcov _ _ pick hlen _ hdeg z0 z1 z2 z3 z4 z5 z6 hch
    cases pick with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hch
      subst hch
      simp only [List.map_nil, List.sum_nil, add_zero] at hdeg
      unfold cov6Aux at hcov
      have hcond : (decide (2 ≤ d0) && decide (d0 ≤ 5) && decide (2 ≤ d1) && decide (d1 ≤ 5) &&
          decide (2 ≤ d2) && decide (d2 ≤ 5) && decide (2 ≤ d3) && decide (d3 ≤ 5) &&
          decide (2 ≤ d4) && decide (d4 ≤ 5) && decide (2 ≤ d5) && decide (d5 ≤ 5) &&
          decide ((if d0 == 2 then 1 else 0) + (if d1 == 2 then 1 else 0) + (if d2 == 2 then 1 else 0) +
            (if d3 == 2 then 1 else 0) + (if d4 == 2 then 1 else 0) + (if d5 == 2 then 1 else 0) ≤ 5)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdeg.1, hdeg.2.1⟩, hdeg.2.2.1⟩, hdeg.2.2.2.1⟩, hdeg.2.2.2.2.1⟩, hdeg.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.2.2.2.2⟩
      rw [if_pos hcond] at hcov
      exact hcov
  | succ rem ih =>
    intro L chosen d0 d1 d2 d3 d4 d5 hcov hmono hwf pick hlen ⟨idx, hidx_pw, hidx_get⟩ hdeg z0 z1 z2 z3 z4 z5 z6 hch
    cases L with
    | nil => exact Fin.elim0 (idx ⟨0, Nat.zero_lt_succ rem⟩)
    | cons x0 rest0 =>
      cases pick with
      | nil => simp at hlen
      | cons p ps =>
        set i0 := (idx ⟨0, Nat.zero_lt_succ rem⟩).val
        have hi0_lt : i0 < (x0 :: rest0).length := (idx ⟨0, Nat.zero_lt_succ rem⟩).isLt
        have hp_eq : p = (x0 :: rest0)[i0]'hi0_lt := hidx_get ⟨0, Nat.zero_lt_succ rem⟩
        have hpick_le1 : ∀ q ∈ p :: ps, q.b0 ≤ 1 ∧ q.b1 ≤ 1 ∧ q.b2 ≤ 1 ∧ q.b3 ≤ 1 ∧ q.b4 ≤ 1 ∧ q.b5 ≤ 1 ∧
            q.b0 + q.b1 + q.b2 + q.b3 + q.b4 + q.b5 ≤ x0.p := by
          intro q hq
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
          have hkr : k < rem + 1 := by omega
          have hget := hidx_get ⟨k, hkr⟩
          rw [hget]
          have hkl := (idx ⟨k, hkr⟩).isLt
          have hwq := hwf _ (List.getElem_mem hkl)
          have hpm : ((x0 :: rest0)[(idx ⟨k, hkr⟩).val]'hkl).p ≤ x0.p :=
            hmono 0 (idx ⟨k, hkr⟩).val (Nat.zero_le _) (by simp) hkl
          omega
        have hsum_le : ∀ (ls : List Ind6),
            (∀ q ∈ ls, q.b0 ≤ 1 ∧ q.b1 ≤ 1 ∧ q.b2 ≤ 1 ∧ q.b3 ≤ 1 ∧ q.b4 ≤ 1 ∧ q.b5 ≤ 1 ∧
              q.b0 + q.b1 + q.b2 + q.b3 + q.b4 + q.b5 ≤ x0.p) →
            (ls.map Ind6.b0).sum ≤ ls.length ∧ (ls.map Ind6.b1).sum ≤ ls.length ∧
            (ls.map Ind6.b2).sum ≤ ls.length ∧ (ls.map Ind6.b3).sum ≤ ls.length ∧
            (ls.map Ind6.b4).sum ≤ ls.length ∧ (ls.map Ind6.b5).sum ≤ ls.length ∧
            (ls.map Ind6.b0).sum + (ls.map Ind6.b1).sum + (ls.map Ind6.b2).sum + (ls.map Ind6.b3).sum + (ls.map Ind6.b4).sum + (ls.map Ind6.b5).sum ≤ x0.p * ls.length := by
          intro ls
          induction ls with
          | nil => intro _; simp
          | cons a as ihl =>
            intro ha
            have h1 := ha a List.mem_cons_self
            have h2 := ihl (fun q hq => ha q (List.mem_cons_of_mem _ hq))
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
            nlinarith
        have hsl := hsum_le (p :: ps) hpick_le1
        rw [hlen] at hsl
        have hnot_prune : (decide (d0 > 5) || decide (d1 > 5) || decide (d2 > 5) || decide (d3 > 5) || decide (d4 > 5) || decide (d5 > 5) ||
            decide (d0 + rem + 1 < 2) || decide (d1 + rem + 1 < 2) || decide (d2 + rem + 1 < 2) ||
            decide (d3 + rem + 1 < 2) || decide (d4 + rem + 1 < 2) || decide (d5 + rem + 1 < 2) ||
            decide ((2 - d0) + (2 - d1) + (2 - d2) + (2 - d3) + (2 - d4) + (2 - d5) > x0.p * (rem + 1))) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
            by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        unfold cov6Aux at hcov
        rw [if_neg (by rw [hnot_prune]; exact Bool.false_ne_true)] at hcov
        have hstep := goTails6_mem (x0 :: rest0) hcov i0 hi0_lt
        rw [← List.drop_eq_getElem_cons hi0_lt] at hstep
        have hstep' : cov6Aux tree rem ((x0 :: rest0).drop i0) (p.mask :: chosen)
            (d0 + p.b0) (d1 + p.b1) (d2 + p.b2) (d3 + p.b3) (d4 + p.b4) (d5 + p.b5) = true := by
          rw [hp_eq]; exact hstep
        refine ih ((x0 :: rest0).drop i0) (p.mask :: chosen) (d0 + p.b0) (d1 + p.b1) (d2 + p.b2) (d3 + p.b3) (d4 + p.b4) (d5 + p.b5)
          hstep' ?_ ?_ ps (by simpa using hlen) ?_ ?_ z0 z1 z2 z3 z4 z5 z6 ?_
        · intro a b hab ha hb
          simp only [List.getElem_drop]
          exact hmono (i0 + a) (i0 + b) (by omega) (by rw [List.length_drop] at ha; omega) (by rw [List.length_drop] at hb; omega)
        · intro x hx
          exact hwf x (List.mem_of_mem_drop hx)
        · refine ⟨fun k => ⟨(idx ⟨k.val + 1, by omega⟩).val - i0, by
              have hge : i0 ≤ (idx ⟨k.val + 1, by omega⟩).val :=
                hidx_pw ⟨0, Nat.zero_lt_succ rem⟩ ⟨k.val + 1, by omega⟩ (Nat.zero_le _)
              have hlt := (idx ⟨k.val + 1, by omega⟩).isLt
              rw [List.length_drop]; omega⟩, ?_, ?_⟩
          · intro a b hab
            have h1 := hidx_pw ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (Nat.add_le_add_right hab 1)
            dsimp only; omega
          · intro k
            have hge : i0 ≤ (idx ⟨k.val + 1, by omega⟩).val :=
              hidx_pw ⟨0, Nat.zero_lt_succ rem⟩ ⟨k.val + 1, by omega⟩ (Nat.zero_le _)
            have hk := hidx_get ⟨k.val + 1, by omega⟩
            simp only [List.getElem_cons_succ] at hk
            rw [hk]
            simp only [List.getElem_drop]
            congr 1; omega
        · simp only [List.map_cons, List.sum_cons] at hdeg
          simpa only [add_assoc] using hdeg
        · simpa [List.reverse_cons, List.append_assoc] using hch

-- Helper: sort 7 Fin L.length indices!
lemma exists_sorted_idx {α : Type*} (L : List α) (g : Fin 7 → α)
    (hmem : ∀ j : Fin 7, ∃ idx : Fin L.length, g j = L[idx.val]'idx.isLt) :
    ∃ (σ : Fin 7 ≃ Fin 7) (idx : Fin 7 → Fin L.length),
      (∀ a b : Fin 7, a.val ≤ b.val → (idx a).val ≤ (idx b).val) ∧
      ∀ k : Fin 7, g (σ ⟨6 - k.val, by omega⟩) = L[(idx k).val]'(idx k).isLt := by
  let idxOf : Fin 7 → Fin L.length := fun j => Classical.choose (hmem j)
  have hidxOf : ∀ j : Fin 7, g j = L[(idxOf j).val]'(idxOf j).isLt :=
    fun j => Classical.choose_spec (hmem j)
  let sorted : List (Fin 7) := (List.finRange 7).mergeSort (fun a b => decide ((idxOf a).val ≤ (idxOf b).val))
  have hperm : sorted.Perm (List.finRange 7) := List.mergeSort_perm _ _
  have hlen : sorted.length = 7 := by rw [hperm.length_eq, List.length_finRange]
  have hnod : sorted.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange 7)
  have hpw : sorted.Pairwise (fun a b => (idxOf a).val ≤ (idxOf b).val) := by
    have h := List.pairwise_mergeSort (le := fun a b : Fin 7 => decide ((idxOf a).val ≤ (idxOf b).val))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by by_cases h : (idxOf a).val ≤ (idxOf b).val <;> simp [h]; omega)
      (List.finRange 7)
    exact h.imp fun h => of_decide_eq_true h
  let fσ : Fin 7 → Fin 7 := fun k => sorted[6 - k.val]'(by omega)
  have hfσ_inj : Function.Injective fσ := by
    intro a b hab
    have h1 := (List.Nodup.getElem_inj_iff hnod).mp hab
    have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  let σ : Fin 7 ≃ Fin 7 := Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj)
  refine ⟨σ, fun k => idxOf (sorted[k.val]'(by omega)), ?_, ?_⟩
  · intro a b hab
    by_cases heq : a.val = b.val
    · have : a = b := Fin.ext heq; subst this; exact le_refl _
    · exact List.pairwise_iff_getElem.mp hpw a.val b.val (by omega) (by omega) (by omega)
  · intro k
    have h1 : σ ⟨6 - k.val, by omega⟩ = sorted[k.val]'(by omega) := by
      change sorted[6 - (6 - k.val)]'(_) = _; congr 1; omega
    rw [h1]; exact hidxOf _

-- Helper: from hasAnyRot tree rot1_m, produce a rotated cycle + color perm hitting tree!
lemma hasAnyRot_extract {M : S} {A : Assign} {c : Paint M 7}
    {m : Nat} (hm : m = 5 ∨ m = 6) {f : Fin m → V} (hC : IsChordlessCycle M A m f)
    (cmap : Fin 7 ≃ I) (tree : SigTree) (rotFn : Nat → Nat)
    (hrot_lt : ∀ x < 2 ^ m, rotFn x < 2 ^ m)
    (hrot_tb : ∀ x < 2 ^ m, ∀ k : Fin m, (rotFn x).testBit k.val = x.testBit ((k.val + 1) % m)) :
    ∀ (r : Nat) (f0 : Fin m → V),
      IsChordlessCycle M A m f0 →
      ∀ (z : Fin 7 → Nat),
        (∀ j : Fin 7, z j < 2 ^ m) →
        (∀ (k : Fin m) (j : Fin 7), (z j).testBit k.val = decide (cmap j ∉ used c A (f0 k))) →
        hasAnyRot tree rotFn r (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) = true →
        ∃ (f' : Fin m → V) (cmap' : Fin 7 ≃ I) (sig : Nat),
          IsChordlessCycle M A m f' ∧ tree.has sig = true ∧
          ∀ (k : Fin m) (j : Fin 7),
            (((sig >>> (6 * (6 - j.val))) &&& 0x3f).testBit k.val) = decide (cmap' j ∉ used c A (f' k)) := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ h; simp [hasAnyRot] at h
  | succ r ih =>
    intro f0 hC0 z hz_lt hz_tb hhas
    unfold hasAnyRot at hhas
    rcases Bool.or_eq_true_iff.mp hhas with hhit | hnext
    · obtain ⟨σ, hσ⟩ := sort7Pack_exists_perm z (fun j => lt_of_lt_of_le (hz_lt j) (by rcases hm with rfl | rfl <;> decide))
      refine ⟨f0, σ.trans cmap, sort7Pack (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6), hC0, hhit, fun k j => ?_⟩
      rw [hσ j]; exact hz_tb k (σ j)
    · let f1 : Fin m → V := fun k => f0 ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      refine ih f1 (isChordlessCycle_rot (by omega) hC0 1) (fun j => rotFn (z j))
        (fun j => hrot_lt (z j) (hz_lt j)) (fun k j => ?_) hnext
      rw [hrot_tb (z j) (hz_lt j) k]; exact hz_tb ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩ j

-- Independent set masks on C_5 and C_6!
private lemma indep5I_complete_all : ∀ y : Fin 32,
    (∀ k : Fin 5, ¬ (y.val.testBit k.val = true ∧ y.val.testBit ((k.val + 1) % 5) = true)) →
    ∃ idx : Fin indep5I.length, indep5I[idx.val].mask = y.val ∧
      indep5I[idx.val].b0 = (if y.val.testBit 0 then 1 else 0) ∧
      indep5I[idx.val].b1 = (if y.val.testBit 1 then 1 else 0) ∧
      indep5I[idx.val].b2 = (if y.val.testBit 2 then 1 else 0) ∧
      indep5I[idx.val].b3 = (if y.val.testBit 3 then 1 else 0) ∧
      indep5I[idx.val].b4 = (if y.val.testBit 4 then 1 else 0) := by
  decide +kernel

lemma indep5I_complete {x : Nat} (hx : x < 32)
    (hind : ∀ k : Fin 5, ¬ (x.testBit k.val = true ∧ x.testBit ((k.val + 1) % 5) = true)) :
    ∃ idx : Fin indep5I.length, indep5I[idx.val].mask = x ∧
      indep5I[idx.val].b0 = (if x.testBit 0 then 1 else 0) ∧
      indep5I[idx.val].b1 = (if x.testBit 1 then 1 else 0) ∧
      indep5I[idx.val].b2 = (if x.testBit 2 then 1 else 0) ∧
      indep5I[idx.val].b3 = (if x.testBit 3 then 1 else 0) ∧
      indep5I[idx.val].b4 = (if x.testBit 4 then 1 else 0) :=
  indep5I_complete_all ⟨x, hx⟩ hind

private lemma indep6I_complete_all : ∀ y : Fin 64,
    (∀ k : Fin 6, ¬ (y.val.testBit k.val = true ∧ y.val.testBit ((k.val + 1) % 6) = true)) →
    ∃ idx : Fin indep6I.length, indep6I[idx.val].mask = y.val ∧
      indep6I[idx.val].b0 = (if y.val.testBit 0 then 1 else 0) ∧
      indep6I[idx.val].b1 = (if y.val.testBit 1 then 1 else 0) ∧
      indep6I[idx.val].b2 = (if y.val.testBit 2 then 1 else 0) ∧
      indep6I[idx.val].b3 = (if y.val.testBit 3 then 1 else 0) ∧
      indep6I[idx.val].b4 = (if y.val.testBit 4 then 1 else 0) ∧
      indep6I[idx.val].b5 = (if y.val.testBit 5 then 1 else 0) := by
  decide +kernel

lemma indep6I_complete {x : Nat} (hx : x < 64)
    (hind : ∀ k : Fin 6, ¬ (x.testBit k.val = true ∧ x.testBit ((k.val + 1) % 6) = true)) :
    ∃ idx : Fin indep6I.length, indep6I[idx.val].mask = x ∧
      indep6I[idx.val].b0 = (if x.testBit 0 then 1 else 0) ∧
      indep6I[idx.val].b1 = (if x.testBit 1 then 1 else 0) ∧
      indep6I[idx.val].b2 = (if x.testBit 2 then 1 else 0) ∧
      indep6I[idx.val].b3 = (if x.testBit 3 then 1 else 0) ∧
      indep6I[idx.val].b4 = (if x.testBit 4 then 1 else 0) ∧
      indep6I[idx.val].b5 = (if x.testBit 5 then 1 else 0) :=
  indep6I_complete_all ⟨x, hx⟩ hind

lemma indep5I_mono : ∀ i j, i ≤ j → (hi : i < indep5I.length) → (hj : j < indep5I.length) → indep5I[j].p ≤ indep5I[i].p := by
  have h : ∀ i j : Fin indep5I.length, i.val ≤ j.val → indep5I[j.val].p ≤ indep5I[i.val].p := by decide +kernel
  intro i j hij hi hj; exact h ⟨i, hi⟩ ⟨j, hj⟩ hij

lemma indep5I_wf : ∀ x ∈ indep5I, x.b0 ≤ 1 ∧ x.b1 ≤ 1 ∧ x.b2 ≤ 1 ∧ x.b3 ≤ 1 ∧ x.b4 ≤ 1 ∧ x.b0 + x.b1 + x.b2 + x.b3 + x.b4 = x.p := by
  decide +kernel

lemma indep6I_mono : ∀ i j, i ≤ j → (hi : i < indep6I.length) → (hj : j < indep6I.length) → indep6I[j].p ≤ indep6I[i].p := by
  have h : ∀ i j : Fin indep6I.length, i.val ≤ j.val → indep6I[j.val].p ≤ indep6I[i.val].p := by decide +kernel
  intro i j hij hi hj; exact h ⟨i, hi⟩ ⟨j, hj⟩ hij

lemma indep6I_wf : ∀ x ∈ indep6I, x.b0 ≤ 1 ∧ x.b1 ≤ 1 ∧ x.b2 ≤ 1 ∧ x.b3 ≤ 1 ∧ x.b4 ≤ 1 ∧ x.b5 ≤ 1 ∧
    x.b0 + x.b1 + x.b2 + x.b3 + x.b4 + x.b5 = x.p := by
  decide +kernel

-- Helper: free-color mask of color j on a chordless m-cycle
lemma freeMask_props {L M : S} (hM : QuadCore L M) {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {m : Nat} (hm : m = 5 ∨ m = 6) {f : Fin m → V} (hC : IsChordlessCycle M A m f) :
    let z : Fin 7 → Nat := fun j => ∑ k : Fin m, if j ∉ used c A (f k) then 2 ^ k.val else 0
    (∀ j : Fin 7, z j < 2 ^ m) ∧
    (∀ (k : Fin m) (j : Fin 7), (z j).testBit k.val = decide (j ∉ used c A (f k))) ∧
    (∀ (j : Fin 7) (k : Fin m), ¬ ((z j).testBit k.val = true ∧ (z j).testBit ((k.val + 1) % m) = true)) ∧
    (∀ k : Fin m, 2 ≤ (∑ j : Fin 7, if (z j).testBit k.val then 1 else 0) ∧
      (∑ j : Fin 7, if (z j).testBit k.val then 1 else 0) ≤ 5) := by
  intro z
  have htb : ∀ (k : Fin m) (j : Fin 7), (z j).testBit k.val = decide (j ∉ used c A (f k)) := by
    intro k j
    have hsum_eq : z j = ∑ i ∈ (univ : Finset (Fin m)).filter (fun i => j ∉ used c A (f i)), 2 ^ i.val := by
      dsimp only [z]; rw [sum_filter]
    rw [hsum_eq]
    have hgen : ∀ (X : Finset (Fin m)) (t : Nat), (∑ i ∈ X, 2 ^ i.val).testBit t = decide (∃ i ∈ X, i.val = t) := by
      intro X
      induction X using Finset.induction with
      | empty => intro t; simp
      | @insert a X ha ih =>
        intro t
        have hdisj : (∑ i ∈ X, 2 ^ i.val).testBit a.val = false := by
          rw [ih, decide_eq_false_iff_not]; rintro ⟨i, hiX, hia⟩; exact ha (Fin.ext hia ▸ hiX)
        have hadd_or : 2 ^ a.val + ∑ i ∈ X, 2 ^ i.val = 2 ^ a.val ||| ∑ i ∈ X, 2 ^ i.val := by
          set Sx := ∑ i ∈ X, 2 ^ i.val
          have hor_tb : (2 ^ a.val ||| Sx).testBit a.val = true := by rw [Nat.testBit_or, Nat.testBit_two_pow]; simp
          have hsub_eq : (2 ^ a.val ||| Sx) - 2 ^ a.val = Sx := by
            apply Nat.eq_of_testBit_eq; intro x
            rw [testBit_sub_two_pow hor_tb x, Nat.testBit_or, Nat.testBit_two_pow]
            by_cases hx : x = a.val
            · subst hx; simp [hdisj]
            · simp [hx, Ne.symm hx]
          have hle_or : 2 ^ a.val ≤ 2 ^ a.val ||| Sx := by
            by_contra! hlt; have := Nat.testBit_lt_two_pow hlt; rw [this] at hor_tb; exact Bool.noConfusion hor_tb
          omega
        rw [sum_insert ha, hadd_or, Nat.testBit_or, Nat.testBit_two_pow, ih]
        by_cases hat : a.val = t
        · subst hat; simp
        · simp [hat]
    rw [hgen]; simp only [decide_eq_decide]
    constructor
    · rintro ⟨i, hi, hik⟩; have : i = k := Fin.ext hik; subst this; exact (mem_filter.mp hi).2
    · intro h; exact ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have hlt : ∀ j : Fin 7, z j < 2 ^ m := by
    intro j
    have hsum_le : z j ≤ ∑ k : Fin m, 2 ^ k.val :=
      sum_le_sum fun k _ => by
        by_cases h : j ∉ used c A (f k)
        · rw [if_pos h]
        · rw [if_neg h]; exact Nat.zero_le _
    have hgeom : ∑ k : Fin m, 2 ^ k.val = 2 ^ m - 1 := by rcases hm with rfl | rfl <;> decide
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
    omega
  have hind : ∀ (j : Fin 7) (k : Fin m), ¬ ((z j).testBit k.val = true ∧ (z j).testBit ((k.val + 1) % m) = true) := by
    intro j k ⟨h1, h2⟩
    have hk1 : (k.val + 1) % m < m := Nat.mod_lt _ (by omega)
    rw [htb k j, decide_eq_true_eq] at h1
    have h2' := htb ⟨(k.val + 1) % m, hk1⟩ j
    dsimp only at h2'; rw [h2'] at h2; rw [decide_eq_true_eq] at h2
    have hed : ({f k, f ⟨(k.val + 1) % m, hk1⟩} : B) ∈ remaining M A := (hC.2.2.2 k ⟨(k.val + 1) % m, hk1⟩).mpr (Or.inl rfl)
    have hna := no_add hA hmin hed
    rcases mem_union.mp (hna ▸ mem_univ j) with hu | hu
    · exact h1 hu
    · exact h2 hu
  have hdeg : ∀ k : Fin m, 2 ≤ (∑ j : Fin 7, if (z j).testBit k.val then 1 else 0) ∧
      (∑ j : Fin 7, if (z j).testBit k.val then 1 else 0) ≤ 5 := by
    intro k
    have heq : (∑ j : Fin 7, if (z j).testBit k.val then 1 else 0) = 7 - (used c A (f k)).card := by
      have h1 : (∑ j : Fin 7, if (z j).testBit k.val then 1 else 0) = (univ \ used c A (f k)).card := by
        rw [← sum_filter, card_eq_sum_ones]
        congr 1; ext j; simp [htb k j]
      rw [h1, card_sdiff_of_subset (subset_univ _)]
      have : (univ : Finset I).card = 7 := by decide
      omega
    rw [heq]
    have hle10 := rdeg_add_used_le_ten hM hc hA (f k)
    have hr5 := hC.2.2.1 k
    have hge2 : 2 ≤ (used c A (f k)).card := by
      -- Since rdeg = 5 and adjacent edge has |used u ∪ used v| = 7 and |used v| ≤ 5!
      have hk1 : (k.val + 1) % m < m := Nat.mod_lt _ (by omega)
      have hed : ({f k, f ⟨(k.val + 1) % m, hk1⟩} : B) ∈ remaining M A := (hC.2.2.2 k ⟨(k.val + 1) % m, hk1⟩).mpr (Or.inl rfl)
      have hna := no_add hA hmin hed
      have h7 : (used c A (f k) ∪ used c A (f ⟨(k.val + 1) % m, hk1⟩)).card = 7 := by rw [hna]; decide
      have hle10' := rdeg_add_used_le_ten hM hc hA (f ⟨(k.val + 1) % m, hk1⟩)
      have hr5' := hC.2.2.1 ⟨(k.val + 1) % m, hk1⟩
      have hu := card_union_le (used c A (f k)) (used c A (f ⟨(k.val + 1) % m, hk1⟩))
      omega
    omega
  exact ⟨hlt, htb, hind, hdeg⟩

-- Main theorem: no C_5 from certs5Lo & certs5Hi!
lemma no_c5_of_certs {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hr5 : ∀ x, rdeg M A x ≤ 5)
    (hno3 : ∀ g : Fin 3 → V, ¬ IsChordlessCycle M A 3 g)
    {certs5Lo certs5Hi : List PackedStream}
    (h5Lo : checkOrbits 5 orbits5Lo certs5Lo = true)
    (h5Hi : checkOrbits 5 orbits5Hi certs5Hi = true)
    (hcov5 : cov5Aux tree5Lit 7 indep5I [] 0 0 0 0 0 = true)
    {f : Fin 5 → V} (hC : IsChordlessCycle M A 5 f) : False := by
  obtain ⟨hz_lt, hz_tb, hz_ind, hz_deg⟩ := freeMask_props hM hc hA hmin (Or.inl rfl) hC
  let z : Fin 7 → Nat := fun j => ∑ k : Fin 5, if j ∉ used c A (f k) then 2 ^ k.val else 0
  have hmemI : ∀ j : Fin 7, ∃ idx : Fin indep5I.length,
      indep5I[idx.val].mask = z j ∧
      indep5I[idx.val].b0 = (if (z j).testBit 0 then 1 else 0) ∧
      indep5I[idx.val].b1 = (if (z j).testBit 1 then 1 else 0) ∧
      indep5I[idx.val].b2 = (if (z j).testBit 2 then 1 else 0) ∧
      indep5I[idx.val].b3 = (if (z j).testBit 3 then 1 else 0) ∧
      indep5I[idx.val].b4 = (if (z j).testBit 4 then 1 else 0) :=
    fun j => indep5I_complete (hz_lt j) (hz_ind j)
  let gI : Fin 7 → Ind6 := fun j => indep5I[(Classical.choose (hmemI j)).val]'(Classical.choose (hmemI j)).isLt
  have hgI : ∀ j : Fin 7, (gI j).mask = z j ∧
      (gI j).b0 = (if (z j).testBit 0 then 1 else 0) ∧
      (gI j).b1 = (if (z j).testBit 1 then 1 else 0) ∧
      (gI j).b2 = (if (z j).testBit 2 then 1 else 0) ∧
      (gI j).b3 = (if (z j).testBit 3 then 1 else 0) ∧
      (gI j).b4 = (if (z j).testBit 4 then 1 else 0) :=
    fun j => Classical.choose_spec (hmemI j)
  obtain ⟨σ, idx, hidx_pw, hidx_get⟩ := exists_sorted_idx indep5I gI
    (fun j => ⟨Classical.choose (hmemI j), rfl⟩)
  let pick : List Ind6 := [gI (σ 6), gI (σ 5), gI (σ 4), gI (σ 3), gI (σ 2), gI (σ 1), gI (σ 0)]
  have hsum_b : ∀ (bf : Ind6 → Nat) (k : Fin 5),
      (∀ j : Fin 7, bf (gI j) = if (z j).testBit k.val then 1 else 0) →
      (pick.map bf).sum = ∑ j : Fin 7, if (z j).testBit k.val then 1 else 0 := by
    intro bf k hbf
    have h1 : (pick.map bf).sum = ∑ i : Fin 7, bf (gI (σ i)) := by
      simp only [pick, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_seven]; omega
    rw [h1, Equiv.sum_comp σ (fun j => bf (gI j))]
    exact sum_congr rfl fun j _ => hbf j
  have hdm5 : hasAnyDm5 tree5Lit (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3)) (z (σ 4)) (z (σ 5)) (z (σ 6)) = true := by
    refine cov5Aux_sound tree5Lit 7 indep5I [] 0 0 0 0 0 hcov5 indep5I_mono indep5I_wf pick rfl
      ⟨idx, hidx_pw, fun k => ?_⟩ ?_ _ _ _ _ _ _ _ ?_
    · have hpk : pick[k.val]'(by simp [pick]) = gI (σ ⟨6 - k.val, by omega⟩) := by
        fin_cases k <;> rfl
      rw [hpk]; exact hidx_get k
    · rw [zero_add, zero_add, zero_add, zero_add, zero_add,
        hsum_b Ind6.b0 0 (fun j => (hgI j).2.1),
        hsum_b Ind6.b1 1 (fun j => (hgI j).2.2.1),
        hsum_b Ind6.b2 2 (fun j => (hgI j).2.2.2.1),
        hsum_b Ind6.b3 3 (fun j => (hgI j).2.2.2.2.1),
        hsum_b Ind6.b4 4 (fun j => (hgI j).2.2.2.2.2)]
      exact ⟨(hz_deg 0).1, (hz_deg 0).2, (hz_deg 1).1, (hz_deg 1).2, (hz_deg 2).1, (hz_deg 2).2,
        (hz_deg 3).1, (hz_deg 3).2, (hz_deg 4).1, (hz_deg 4).2⟩
    · simp only [pick, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil,
        List.map_cons, List.map_nil, List.cons_append]
      simp only [(hgI _).1]
  unfold hasAnyDm5 at hdm5
  have hhit : ∃ (f' : Fin 5 → V) (cmap' : Fin 7 ≃ I) (sig : Nat),
      IsChordlessCycle M A 5 f' ∧ tree5Lit.has sig = true ∧
      ∀ (k : Fin 5) (j : Fin 7),
        (((sig >>> (6 * (6 - j.val))) &&& 0x3f).testBit k.val) = decide (cmap' j ∉ used c A (f' k)) := by
    rcases Bool.or_eq_true_iff.mp hdm5 with h1 | h2
    · exact hasAnyRot_extract (Or.inl rfl) hC σ tree5Lit rot1_5 (fun x hx => rot1_5_lt hx)
        (fun x hx k => testBit_rot1_5 hx k) 5 f hC (fun j => z (σ j))
        (fun j => hz_lt (σ j)) (fun k j => hz_tb k (σ j)) h1
    · let frev : Fin 5 → V := fun k => f ⟨4 - k.val, by omega⟩
      exact hasAnyRot_extract (Or.inl rfl) hC σ tree5Lit rot1_5 (fun x hx => rot1_5_lt hx)
        (fun x hx k => testBit_rot1_5 hx k) 5 frev (isChordlessCycle_rev (by omega) hC)
        (fun j => rev_5 (z (σ j))) (fun j => rev_5_lt (hz_lt (σ j)))
        (fun k j => by rw [testBit_rev_5 (hz_lt (σ j)) k]; exact hz_tb ⟨4 - k.val, by omega⟩ (σ j)) h2
  obtain ⟨f', cmap', sig, hC', hhas, hsig⟩ := hhit
  obtain ⟨rot, hmem | hmem⟩ := mem_orbits5_of_has hhas
  · obtain ⟨vmap, hs⟩ := mkBase_sound hL hM hc hA hmin hr5 hno3 (Or.inl rfl) hC' cmap' hsig
    exact checkOrbits_sound h5Lo hmem hs
  · obtain ⟨vmap, hs⟩ := mkBase_sound hL hM hc hA hmin hr5 hno3 (Or.inl rfl) hC' cmap' hsig
    exact checkOrbits_sound h5Hi hmem hs

private lemma hrot_orb3 : ∀ x : Fin 64, x.val = 42 ∨ x.val = 21 → ∃ r < 6, (rot1_6^[r]) x.val = 42 := by decide +kernel
private lemma hrot_orb5 : ∀ x : Fin 64, x.val = 5 ∨ x.val = 10 ∨ x.val = 20 ∨ x.val = 40 ∨ x.val = 17 ∨ x.val = 34 →
    ∃ r < 6, (rot1_6^[r]) x.val = 5 := by decide +kernel
private lemma hrot_orb9 : ∀ x : Fin 64, x.val = 9 ∨ x.val = 18 ∨ x.val = 36 →
    ∃ r < 6, (rot1_6^[r]) x.val = 9 := by decide +kernel
private lemma hrot_pres : ∀ (r : Fin 6) (x : Fin 64),
    ((rot1_6^[r.val]) x.val = 42 ∨ (rot1_6^[r.val]) x.val = 21 ↔ x.val = 42 ∨ x.val = 21) ∧
    ((rot1_6^[r.val]) x.val = 5 ∨ (rot1_6^[r.val]) x.val = 10 ∨ (rot1_6^[r.val]) x.val = 20 ∨
     (rot1_6^[r.val]) x.val = 40 ∨ (rot1_6^[r.val]) x.val = 17 ∨ (rot1_6^[r.val]) x.val = 34 ↔
     x.val = 5 ∨ x.val = 10 ∨ x.val = 20 ∨ x.val = 40 ∨ x.val = 17 ∨ x.val = 34) := by decide +kernel
private lemma hclass_c6 : ∀ x : Fin 64,
    (∀ k : Fin 6, ¬ (x.val.testBit k.val = true ∧ x.val.testBit ((k.val + 1) % 6) = true)) →
    2 ≤ popc7 x.val →
    (x.val = 42 ∨ x.val = 21) ∨
    (x.val = 5 ∨ x.val = 10 ∨ x.val = 20 ∨ x.val = 40 ∨ x.val = 17 ∨ x.val = 34) ∨
    (x.val = 9 ∨ x.val = 18 ∨ x.val = 36) := by decide +kernel

-- Helper: C_6 orbit reduction to one of the 3 root masks (42, 5, 9)!
lemma c6_rotate_to_root (z : Fin 7 → Nat) (hz_lt : ∀ j, z j < 64)
    (hz_ind : ∀ j (k : Fin 6), ¬ ((z j).testBit k.val = true ∧ (z j).testBit ((k.val + 1) % 6) = true))
    (hsum12 : 12 ≤ ∑ j : Fin 7, popc7 (z j)) :
    ∃ (r : Nat) (j0 : Fin 7),
      let z' : Fin 7 → Nat := fun j => (rot1_6^[r]) (z j)
      (z' j0 = 42) ∨
      (z' j0 = 5 ∧ ∀ j, z' j ≠ 42 ∧ z' j ≠ 21) ∨
      (z' j0 = 9 ∧ ∀ j, z' j ≠ 42 ∧ z' j ≠ 21 ∧ z' j ≠ 5 ∧ z' j ≠ 10 ∧ z' j ≠ 20 ∧ z' j ≠ 40 ∧ z' j ≠ 17 ∧ z' j ≠ 34) := by
  by_cases h3 : ∃ j : Fin 7, z j = 42 ∨ z j = 21
  · obtain ⟨j0, hj0⟩ := h3
    obtain ⟨r, _, hr⟩ := hrot_orb3 ⟨z j0, hz_lt j0⟩ hj0
    exact ⟨r, j0, Or.inl hr⟩
  push Not at h3
  by_cases h5 : ∃ j : Fin 7, z j = 5 ∨ z j = 10 ∨ z j = 20 ∨ z j = 40 ∨ z j = 17 ∨ z j = 34
  · obtain ⟨j0, hj0⟩ := h5
    obtain ⟨r, hr6, hr⟩ := hrot_orb5 ⟨z j0, hz_lt j0⟩ hj0
    refine ⟨r, j0, Or.inr (Or.inl ⟨hr, fun j => ?_⟩)⟩
    have hpr := (hrot_pres ⟨r, hr6⟩ ⟨z j, hz_lt j⟩).1
    have hno := h3 j
    constructor <;> intro heq <;> [exact hno.1 (hpr.mp (Or.inl heq) |>.resolve_right hno.2); exact hno.1 (hpr.mp (Or.inr heq) |>.resolve_right hno.2)]
  push Not at h5
  -- Some j0 must have popc7 (z j0) >= 2 since sum >= 12 > 7!
  obtain ⟨j0, hj0_ge2⟩ : ∃ j0 : Fin 7, 2 ≤ popc7 (z j0) := by
    by_contra! hall
    have hle : ∑ j : Fin 7, popc7 (z j) ≤ ∑ _ : Fin 7, 1 := sum_le_sum fun j _ => by have := hall j; omega
    have h7 : (∑ _ : Fin 7, (1 : Nat)) = 7 := by decide
    omega
  have hj0_9 : z j0 = 9 ∨ z j0 = 18 ∨ z j0 = 36 := by
    rcases hclass_c6 ⟨z j0, hz_lt j0⟩ (hz_ind j0) hj0_ge2 with h | h | h
    · exact ((h3 j0).1 (h.resolve_right (h3 j0).2)).elim
    · rcases h with h | h | h | h | h | h <;> simp [h5 j0] at h
    · exact h
  obtain ⟨r, hr6, hr⟩ := hrot_orb9 ⟨z j0, hz_lt j0⟩ hj0_9
  refine ⟨r, j0, Or.inr (Or.inr ⟨hr, fun j => ?_⟩)⟩
  have hpr1 := (hrot_pres ⟨r, hr6⟩ ⟨z j, hz_lt j⟩).1
  have hpr2 := (hrot_pres ⟨r, hr6⟩ ⟨z j, hz_lt j⟩).2
  have hno3 := h3 j; have hno5 := h5 j
  refine ⟨fun h => (hno3.1 ((hpr1.mp (Or.inl h)).resolve_right hno3.2)),
    fun h => (hno3.1 ((hpr1.mp (Or.inr h)).resolve_right hno3.2)),
    fun h => by rcases hpr2.mp (Or.inl h) with h | h | h | h | h | h <;> simp [hno5] at h,
    fun h => by rcases hpr2.mp (Or.inr (Or.inl h)) with h | h | h | h | h | h <;> simp [hno5] at h,
    fun h => by rcases hpr2.mp (Or.inr (Or.inr (Or.inl h))) with h | h | h | h | h | h <;> simp [hno5] at h,
    fun h => by rcases hpr2.mp (Or.inr (Or.inr (Or.inr (Or.inl h)))) with h | h | h | h | h | h <;> simp [hno5] at h,
    fun h => by rcases hpr2.mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) with h | h | h | h | h | h <;> simp [hno5] at h,
    fun h => by rcases hpr2.mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) with h | h | h | h | h | h <;> simp [hno5] at h⟩

-- Helper: sort 6 remaining Fin 7 elements into Fin L.length indices!
lemma exists_sorted_idx6 {α : Type*} (L : List α) (g : Fin 7 → α) (j0 : Fin 7)
    (hmem : ∀ j : Fin 7, j ≠ j0 → ∃ idx : Fin L.length, g j = L[idx.val]'idx.isLt) :
    ∃ (σ : Fin 7 ≃ Fin 7) (idx : Fin 6 → Fin L.length),
      σ 6 = j0 ∧ (∀ a b : Fin 6, a.val ≤ b.val → (idx a).val ≤ (idx b).val) ∧
      ∀ k : Fin 6, g (σ ⟨5 - k.val, by omega⟩) = L[(idx k).val]'(idx k).isLt := by
  let rest : List (Fin 7) := (List.finRange 7).filter (· ≠ j0)
  have hrest_nod : rest.Nodup := (List.nodup_finRange 7).filter _
  have hrest_mem : ∀ x : Fin 7, x ∈ rest ↔ x ≠ j0 := by intro x; simp [rest]
  have hrest_len : rest.length = 6 := by
    have hcard : rest.toFinset.card = 6 := by
      have heq : rest.toFinset = univ.erase j0 := by ext x; simp [hrest_mem]
      rw [heq, card_erase_of_mem (mem_univ _)]; decide
    rw [List.toFinset_card_of_nodup hrest_nod] at hcard; exact hcard
  have hLpos : 0 < L.length := by
    have hne : (if j0 = 0 then (1 : Fin 7) else 0) ≠ j0 := by
      split_ifs with h
      · subst h; decide
      · exact Ne.symm h
    exact (Classical.choose (hmem _ hne)).pos
  let idxOf : Fin 7 → Fin L.length := fun j => if h : j ≠ j0 then Classical.choose (hmem j h) else ⟨0, hLpos⟩
  have hidxOf : ∀ j : Fin 7, (h : j ≠ j0) → g j = L[(idxOf j).val]'(idxOf j).isLt := by
    intro j hj; simp only [idxOf, dif_pos hj]; exact Classical.choose_spec (hmem j hj)
  let sorted : List (Fin 7) := rest.mergeSort (fun a b => decide ((idxOf a).val ≤ (idxOf b).val))
  have hperm : sorted.Perm rest := List.mergeSort_perm _ _
  have hlen : sorted.length = 6 := by rw [hperm.length_eq, hrest_len]
  have hnod : sorted.Nodup := hperm.nodup_iff.mpr hrest_nod
  have hpw : sorted.Pairwise (fun a b => (idxOf a).val ≤ (idxOf b).val) := by
    have h := List.pairwise_mergeSort (le := fun a b : Fin 7 => decide ((idxOf a).val ≤ (idxOf b).val))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by by_cases h : (idxOf a).val ≤ (idxOf b).val <;> simp [h]; omega)
      rest
    exact h.imp fun h => of_decide_eq_true h
  have hne_j0 : ∀ x ∈ sorted, x ≠ j0 := fun x hx => (hrest_mem x).mp (hperm.subset hx)
  let fσ : Fin 7 → Fin 7 := fun k => if hk : k.val < 6 then sorted[5 - k.val]'(by omega) else j0
  have hfσ_inj : Function.Injective fσ := by
    intro a b hab
    dsimp only [fσ] at hab
    split_ifs at hab with ha hb hb
    · have h1 := (List.Nodup.getElem_inj_iff hnod).mp hab
      exact Fin.ext (by omega)
    · exact (hne_j0 _ (List.getElem_mem _) hab).elim
    · exact (hne_j0 _ (List.getElem_mem _) hab.symm).elim
    · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  let σ : Fin 7 ≃ Fin 7 := Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj)
  refine ⟨σ, fun k => idxOf (sorted[k.val]'(by omega)), by change fσ 6 = j0; simp [fσ], ?_, ?_⟩
  · intro a b hab
    by_cases heq : a.val = b.val
    · have : a = b := Fin.ext heq; subst this; exact le_refl _
    · exact List.pairwise_iff_getElem.mp hpw a.val b.val (by omega) (by omega) (by omega)
  · intro k
    have hne := hne_j0 (sorted[k.val]'(by omega)) (List.getElem_mem _)
    have h1 : σ ⟨5 - k.val, by omega⟩ = sorted[k.val]'(by omega) := by
      change fσ ⟨5 - k.val, by omega⟩ = _; simp only [fσ, show 5 - k.val < 6 by omega, ↓reduceDIte]; congr 1; omega
    rw [h1]; exact hidxOf _ hne

private lemma indep6I_lt2 : ∀ q : Fin indep6I.length, q.val < 2 →
    indep6I[q.val].mask = 42 ∨ indep6I[q.val].mask = 21 := by decide +kernel

private lemma indep6I_lt8 : ∀ q : Fin indep6I.length, q.val < 8 →
    indep6I[q.val].mask = 42 ∨ indep6I[q.val].mask = 21 ∨
    indep6I[q.val].mask = 5 ∨ indep6I[q.val].mask = 10 ∨ indep6I[q.val].mask = 20 ∨
    indep6I[q.val].mask = 40 ∨ indep6I[q.val].mask = 17 ∨ indep6I[q.val].mask = 34 := by decide +kernel

-- Main theorem: no C_6 from certs6!
set_option maxHeartbeats 800000 in
lemma no_c6_of_certs {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hr5 : ∀ x, rdeg M A x ≤ 5)
    (hno3 : ∀ g : Fin 3 → V, ¬ IsChordlessCycle M A 3 g)
    {certs6 : List PackedStream}
    (h6 : checkOrbits 6 orbits6 certs6 = true)
    (hcov6_r9 : cov6Aux tree6Lit 6 (indep6I.drop 8) [9] 1 0 0 1 0 0 = true)
    (hcov6_r5 : cov6Aux tree6Lit 6 (indep6I.drop 2) [5] 1 0 1 0 0 0 = true)
    (hcov6_r42 : cov6Aux tree6Lit 6 indep6I [42] 0 1 0 1 0 1 = true)
    {f : Fin 6 → V} (hC : IsChordlessCycle M A 6 f) : False := by
  obtain ⟨hz0_lt, hz0_tb, hz0_ind, hz0_deg⟩ := freeMask_props hM hc hA hmin (Or.inr rfl) hC
  let z0 : Fin 7 → Nat := fun j => ∑ k : Fin 6, if j ∉ used c A (f k) then 2 ^ k.val else 0
  have hsum12 : 12 ≤ ∑ j : Fin 7, popc7 (z0 j) := by
    have heq : ∀ j : Fin 7, popc7 (z0 j) = ∑ k : Fin 6, if (z0 j).testBit k.val then 1 else 0 := by
      intro j
      rw [popc7_eq_card (lt_trans (hz0_lt j) (by decide)), ← sum_filter, card_eq_sum_ones]
      refine sum_bij (fun (i : Fin 7) _ => (⟨i.val, by
        have hi := (mem_filter.mp ‹_›).2
        by_contra! h6
        have hf : (z0 j).testBit i.val = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hz0_lt j) (Nat.pow_le_pow_right (by omega) h6))
        rw [hf] at hi; exact Bool.noConfusion hi⟩ : Fin 6)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k hk; exact ⟨⟨k.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩, Fin.ext rfl⟩
    rw [sum_congr rfl fun j _ => heq j, sum_comm]
    calc 12 = ∑ _ : Fin 6, (2 : Nat) := by decide
      _ ≤ ∑ k : Fin 6, ∑ j : Fin 7, if (z0 j).testBit k.val then 1 else 0 := sum_le_sum fun k _ => (hz0_deg k).1
  obtain ⟨r, j0, hroot⟩ := c6_rotate_to_root z0 hz0_lt hz0_ind hsum12
  -- Rotate f by r!
  let fr : Fin 6 → V := fun k => f ⟨(k.val + r) % 6, Nat.mod_lt _ (by omega)⟩
  have hCr : IsChordlessCycle M A 6 fr := isChordlessCycle_rot (by omega) hC r
  obtain ⟨hz_lt, hz_tb, hz_ind, hz_deg⟩ := freeMask_props hM hc hA hmin (Or.inr rfl) hCr
  let z : Fin 7 → Nat := fun j => ∑ k : Fin 6, if j ∉ used c A (fr k) then 2 ^ k.val else 0
  have hz_eq_rot : ∀ j : Fin 7, z j = (rot1_6^[r]) (z0 j) := by
    intro j
    have hiter : ∀ (t : Nat) (x : Nat), x < 64 → (rot1_6^[t]) x < 64 ∧
        ∀ k : Fin 6, ((rot1_6^[t]) x).testBit k.val = x.testBit ((k.val + t) % 6) := by
      intro t
      induction t with
      | zero => intro x hx; exact ⟨hx, fun k => by simp [Nat.mod_eq_of_lt k.isLt]⟩
      | succ t iht =>
        intro x hx
        rw [Function.iterate_succ_apply']
        obtain ⟨hlt, htb⟩ := iht x hx
        refine ⟨rot1_6_lt hlt, fun k => ?_⟩
        rw [testBit_rot1_6 hlt k, htb ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩]
        dsimp only; rw [Nat.mod_add_mod, show k.val + 1 + t = k.val + (t + 1) by omega]
    obtain ⟨hlt', htb'⟩ := hiter r (z0 j) (hz0_lt j)
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 6
    · rw [hz_tb ⟨k, hk⟩ j, htb' ⟨k, hk⟩, hz0_tb ⟨(k + r) % 6, Nat.mod_lt _ (by omega)⟩ j]
    · have hk6 : 6 ≤ k := Nat.not_lt.mp hk
      have h1 : (z j).testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hz_lt j) (Nat.pow_le_pow_right (by omega) hk6))
      have h2 : ((rot1_6^[r]) (z0 j)).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show (rot1_6^[r]) (z0 j) < 2 ^ 6 from hlt') (Nat.pow_le_pow_right (by omega) hk6))
      rw [h1, h2]
  -- At most 5 cycle vertices have d_k = 2 (since d_k = 2 <=> |used| = 5 <=> pd = 9, and |D_9| <= 5)!
  have hd2_le5 :
      (if (∑ j : Fin 7, if (z j).testBit 0 then 1 else 0) == 2 then 1 else 0) +
      (if (∑ j : Fin 7, if (z j).testBit 1 then 1 else 0) == 2 then 1 else 0) +
      (if (∑ j : Fin 7, if (z j).testBit 2 then 1 else 0) == 2 then 1 else 0) +
      (if (∑ j : Fin 7, if (z j).testBit 3 then 1 else 0) == 2 then 1 else 0) +
      (if (∑ j : Fin 7, if (z j).testBit 4 then 1 else 0) == 2 then 1 else 0) +
      (if (∑ j : Fin 7, if (z j).testBit 5 then 1 else 0) == 2 then 1 else 0) ≤ 5 := by
    let S2 := (univ : Finset (Fin 6)).filter fun k => (∑ j : Fin 7, if (z j).testBit k.val then 1 else 0) = 2
    have hsum_eq : (if (∑ j : Fin 7, if (z j).testBit 0 then 1 else 0) == 2 then 1 else 0) +
        (if (∑ j : Fin 7, if (z j).testBit 1 then 1 else 0) == 2 then 1 else 0) +
        (if (∑ j : Fin 7, if (z j).testBit 2 then 1 else 0) == 2 then 1 else 0) +
        (if (∑ j : Fin 7, if (z j).testBit 3 then 1 else 0) == 2 then 1 else 0) +
        (if (∑ j : Fin 7, if (z j).testBit 4 then 1 else 0) == 2 then 1 else 0) +
        (if (∑ j : Fin 7, if (z j).testBit 5 then 1 else 0) == 2 then 1 else 0) = S2.card := by
      have h1 : S2.card = ∑ k : Fin 6, if (∑ j : Fin 7, if (z j).testBit k.val then 1 else 0) == 2 then 1 else 0 := by
        rw [← sum_filter, card_eq_sum_ones]
        exact sum_congr (by ext k; simp [S2]) (fun _ _ => rfl)
      rw [h1, Fin.sum_univ_six]; rfl
    rw [hsum_eq]
    have hsub : S2.image fr ⊆ univ.filter fun x : V => pd M x = 9 := by
      intro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have h2 := (mem_filter.mp hk).2
      have hcard_free : (univ \ used c A (fr k)).card = 2 := by
        have h1 : (∑ j : Fin 7, if (z j).testBit k.val then 1 else 0) = (univ \ used c A (fr k)).card := by
          rw [← sum_filter, card_eq_sum_ones]
          exact sum_congr (by ext j; have htb' : (z j).testBit k.val = decide (j ∉ used c A (fr k)) := hz_tb k j; simp [htb']) (fun _ _ => rfl)
        omega
      have hu5 : (used c A (fr k)).card = 5 := by
        have h1 := card_sdiff_of_subset (subset_univ (used c A (fr k)))
        have h7 : (univ : Finset I).card = 7 := by decide
        omega
      have hrk5 := hCr.2.2.1 k
      exact mem_filter.mpr ⟨mem_univ _, pd_eq_nine_of_rdeg_add_used_ge_ten hM hc hA (by omega)⟩
    calc S2.card = (S2.image fr).card := (card_image_of_injective _ hCr.2.1).symm
      _ ≤ (univ.filter fun x : V => pd M x = 9).card := card_le_card hsub
      _ ≤ 5 := card_D9_le_five hL hM
  -- Map each z j into indep6I!
  have hmemI : ∀ j : Fin 7, ∃ idx : Fin indep6I.length,
      indep6I[idx.val].mask = z j ∧
      indep6I[idx.val].b0 = (if (z j).testBit 0 then 1 else 0) ∧
      indep6I[idx.val].b1 = (if (z j).testBit 1 then 1 else 0) ∧
      indep6I[idx.val].b2 = (if (z j).testBit 2 then 1 else 0) ∧
      indep6I[idx.val].b3 = (if (z j).testBit 3 then 1 else 0) ∧
      indep6I[idx.val].b4 = (if (z j).testBit 4 then 1 else 0) ∧
      indep6I[idx.val].b5 = (if (z j).testBit 5 then 1 else 0) :=
    fun j => indep6I_complete (hz_lt j) (hz_ind j)
  let gI : Fin 7 → Ind6 := fun j => indep6I[(Classical.choose (hmemI j)).val]'(Classical.choose (hmemI j)).isLt
  have hgI : ∀ j : Fin 7, (gI j).mask = z j ∧
      (gI j).b0 = (if (z j).testBit 0 then 1 else 0) ∧
      (gI j).b1 = (if (z j).testBit 1 then 1 else 0) ∧
      (gI j).b2 = (if (z j).testBit 2 then 1 else 0) ∧
      (gI j).b3 = (if (z j).testBit 3 then 1 else 0) ∧
      (gI j).b4 = (if (z j).testBit 4 then 1 else 0) ∧
      (gI j).b5 = (if (z j).testBit 5 then 1 else 0) :=
    fun j => Classical.choose_spec (hmemI j)
  -- Dispatch the 3 root cases to get hasAnyDm6 = true!
  have hdm6_of_root : ∀ (L : List Ind6) (rootMask r0 r1 r2 r3 r4 r5 : Nat),
      cov6Aux tree6Lit 6 L [rootMask] r0 r1 r2 r3 r4 r5 = true →
      (∀ i j, i ≤ j → (hi : i < L.length) → (hj : j < L.length) → L[j].p ≤ L[i].p) →
      (∀ x ∈ L, x.b0 ≤ 1 ∧ x.b1 ≤ 1 ∧ x.b2 ≤ 1 ∧ x.b3 ≤ 1 ∧ x.b4 ≤ 1 ∧ x.b5 ≤ 1 ∧
        x.b0 + x.b1 + x.b2 + x.b3 + x.b4 + x.b5 = x.p) →
      z j0 = rootMask →
      (r0 = if (z j0).testBit 0 then 1 else 0) → (r1 = if (z j0).testBit 1 then 1 else 0) →
      (r2 = if (z j0).testBit 2 then 1 else 0) → (r3 = if (z j0).testBit 3 then 1 else 0) →
      (r4 = if (z j0).testBit 4 then 1 else 0) → (r5 = if (z j0).testBit 5 then 1 else 0) →
      (∀ j : Fin 7, j ≠ j0 → ∃ idx : Fin L.length, gI j = L[idx.val]'idx.isLt) →
      ∃ σ : Fin 7 ≃ Fin 7, hasAnyDm6 tree6Lit (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3)) (z (σ 4)) (z (σ 5)) (z (σ 6)) = true := by
    intro L rootMask r0 r1 r2 r3 r4 r5 hcov hmono hwf hz0 hr0 hr1 hr2 hr3 hr4 hr5 hmemL
    obtain ⟨σ, idx, hσ6, hidx_pw, hidx_get⟩ := exists_sorted_idx6 L gI j0 hmemL
    let pick : List Ind6 := [gI (σ 5), gI (σ 4), gI (σ 3), gI (σ 2), gI (σ 1), gI (σ 0)]
    have hsum_b : ∀ (bf : Ind6 → Nat) (rk : Nat) (k : Fin 6),
        rk = (if (z j0).testBit k.val then 1 else 0) →
        (∀ j : Fin 7, bf (gI j) = if (z j).testBit k.val then 1 else 0) →
        rk + (pick.map bf).sum = ∑ j : Fin 7, if (z j).testBit k.val then 1 else 0 := by
      intro bf rk k hrk hbf
      have h1 : rk + (pick.map bf).sum = ∑ i : Fin 7, bf (gI (σ i)) := by
        simp only [pick, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_seven]
        have h6' : bf (gI (σ 6)) = rk := by rw [hσ6, hbf j0, hrk]
        omega
      rw [h1, Equiv.sum_comp σ (fun j => bf (gI j))]
      exact sum_congr rfl fun j _ => hbf j
    refine ⟨σ, cov6Aux_sound tree6Lit 6 L [rootMask] r0 r1 r2 r3 r4 r5 hcov hmono hwf pick rfl
      ⟨idx, hidx_pw, fun k => ?_⟩ ?_ _ _ _ _ _ _ _ ?_⟩
    · have hpk : pick[k.val]'(by simp [pick]) = gI (σ ⟨5 - k.val, by omega⟩) := by
        fin_cases k <;> rfl
      rw [hpk]; exact hidx_get k
    · rw [hsum_b Ind6.b0 r0 0 hr0 (fun j => (hgI j).2.1),
          hsum_b Ind6.b1 r1 1 hr1 (fun j => (hgI j).2.2.1),
          hsum_b Ind6.b2 r2 2 hr2 (fun j => (hgI j).2.2.2.1),
          hsum_b Ind6.b3 r3 3 hr3 (fun j => (hgI j).2.2.2.2.1),
          hsum_b Ind6.b4 r4 4 hr4 (fun j => (hgI j).2.2.2.2.2.1),
          hsum_b Ind6.b5 r5 5 hr5 (fun j => (hgI j).2.2.2.2.2.2)]
      exact ⟨(hz_deg 0).1, (hz_deg 0).2, (hz_deg 1).1, (hz_deg 1).2, (hz_deg 2).1, (hz_deg 2).2,
        (hz_deg 3).1, (hz_deg 3).2, (hz_deg 4).1, (hz_deg 4).2, (hz_deg 5).1, (hz_deg 5).2, hd2_le5⟩
    · simp only [pick, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.map_cons, List.map_nil, List.cons_append]
      simp only [(hgI _).1, ← hz0, ← hσ6]
  have hdm6 : ∃ σ : Fin 7 ≃ Fin 7,
      hasAnyDm6 tree6Lit (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3)) (z (σ 4)) (z (σ 5)) (z (σ 6)) = true := by
    rcases hroot with h42 | ⟨h5, hno3⟩ | ⟨h9, hno35⟩
    · have hz42 : z j0 = 42 := (hz_eq_rot j0).trans h42
      refine hdm6_of_root indep6I 42 0 1 0 1 0 1 hcov6_r42 indep6I_mono indep6I_wf hz42
        (by rw [hz42]; decide) (by rw [hz42]; decide) (by rw [hz42]; decide)
        (by rw [hz42]; decide) (by rw [hz42]; decide) (by rw [hz42]; decide)
        (fun j _ => ⟨Classical.choose (hmemI j), rfl⟩)
    · have hz5 : z j0 = 5 := (hz_eq_rot j0).trans h5
      refine hdm6_of_root (indep6I.drop 2) 5 1 0 1 0 0 0 hcov6_r5
        (fun i j hij hi hb => by simp only [List.getElem_drop]; exact indep6I_mono (2 + i) (2 + j) (by omega) (by simp at hi; omega) (by simp at hb; omega))
        (fun x hx => indep6I_wf x (List.mem_of_mem_drop hx)) hz5
        (by rw [hz5]; decide) (by rw [hz5]; decide) (by rw [hz5]; decide)
        (by rw [hz5]; decide) (by rw [hz5]; decide) (by rw [hz5]; decide) fun j _ => ?_
      have hidx := (Classical.choose (hmemI j)).isLt
      have hm := (Classical.choose_spec (hmemI j)).1
      have hge2 : 2 ≤ (Classical.choose (hmemI j)).val := by
        by_contra! hlt
        have hno := hno3 j; dsimp only at hno; rw [← hz_eq_rot j] at hno
        rcases indep6I_lt2 (Classical.choose (hmemI j)) hlt with h1 | h2
        · exact hno.1 (hm.symm.trans h1)
        · exact hno.2 (hm.symm.trans h2)
      refine ⟨⟨(Classical.choose (hmemI j)).val - 2, by simp; omega⟩, ?_⟩
      have heq : 2 + ((Classical.choose (hmemI j)).val - 2) = (Classical.choose (hmemI j)).val := by omega
      simp only [gI, List.getElem_drop, heq]
    · have hz9 : z j0 = 9 := (hz_eq_rot j0).trans h9
      refine hdm6_of_root (indep6I.drop 8) 9 1 0 0 1 0 0 hcov6_r9
        (fun i j hij hi hb => by simp only [List.getElem_drop]; exact indep6I_mono (8 + i) (8 + j) (by omega) (by simp at hi; omega) (by simp at hb; omega))
        (fun x hx => indep6I_wf x (List.mem_of_mem_drop hx)) hz9
        (by rw [hz9]; decide) (by rw [hz9]; decide) (by rw [hz9]; decide)
        (by rw [hz9]; decide) (by rw [hz9]; decide) (by rw [hz9]; decide) fun j _ => ?_
      have hidx := (Classical.choose (hmemI j)).isLt
      have hm := (Classical.choose_spec (hmemI j)).1
      have hge8 : 8 ≤ (Classical.choose (hmemI j)).val := by
        by_contra! hlt
        have hno := hno35 j; dsimp only at hno; rw [← hz_eq_rot j] at hno
        rcases indep6I_lt8 (Classical.choose (hmemI j)) hlt with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
        · exact hno.1 (hm.symm.trans h1)
        · exact hno.2.1 (hm.symm.trans h1)
        · exact hno.2.2.1 (hm.symm.trans h1)
        · exact hno.2.2.2.1 (hm.symm.trans h1)
        · exact hno.2.2.2.2.1 (hm.symm.trans h1)
        · exact hno.2.2.2.2.2.1 (hm.symm.trans h1)
        · exact hno.2.2.2.2.2.2.1 (hm.symm.trans h1)
        · exact hno.2.2.2.2.2.2.2 (hm.symm.trans h1)
      refine ⟨⟨(Classical.choose (hmemI j)).val - 8, by simp; omega⟩, ?_⟩
      have heq : 8 + ((Classical.choose (hmemI j)).val - 8) = (Classical.choose (hmemI j)).val := by omega
      simp only [gI, List.getElem_drop, heq]
  obtain ⟨σ, hdm6'⟩ := hdm6
  unfold hasAnyDm6 at hdm6'
  have hhit : ∃ (f' : Fin 6 → V) (cmap' : Fin 7 ≃ I) (sig : Nat),
      IsChordlessCycle M A 6 f' ∧ tree6Lit.has sig = true ∧
      ∀ (k : Fin 6) (j : Fin 7),
        (((sig >>> (6 * (6 - j.val))) &&& 0x3f).testBit k.val) = decide (cmap' j ∉ used c A (f' k)) := by
    rcases Bool.or_eq_true_iff.mp hdm6' with h1 | h2
    · exact hasAnyRot_extract (Or.inr rfl) hCr σ tree6Lit rot1_6 (fun x hx => rot1_6_lt hx)
        (fun x hx k => testBit_rot1_6 hx k) 6 fr hCr (fun j => z (σ j))
        (fun j => hz_lt (σ j)) (fun k j => hz_tb k (σ j)) h1
    · let frev : Fin 6 → V := fun k => fr ⟨5 - k.val, by omega⟩
      exact hasAnyRot_extract (Or.inr rfl) hCr σ tree6Lit rot1_6 (fun x hx => rot1_6_lt hx)
        (fun x hx k => testBit_rot1_6 hx k) 6 frev (isChordlessCycle_rev (by omega) hCr)
        (fun j => rev_6 (z (σ j))) (fun j => rev_6_lt (hz_lt (σ j)))
        (fun k j => by rw [testBit_rev_6 (hz_lt (σ j)) k]; exact hz_tb ⟨5 - k.val, by omega⟩ (σ j)) h2
  obtain ⟨f', cmap', sig, hC', hhas, hsig⟩ := hhit
  obtain ⟨rot, hmem⟩ := mem_orbits6_of_has hhas
  obtain ⟨vmap, hs⟩ := mkBase_sound hL hM hc hA hmin hr5 hno3 (Or.inr rfl) hC' cmap' hsig
  exact checkOrbits_sound h6 hmem hs

-- Coverage verification by decide +kernel!
private lemma cov6Aux_step (tree : SigTree) (rem : Nat) (x0 : Ind6) (rest0 : List Ind6)
    (chosen : List Nat) (d0 d1 d2 d3 d4 d5 : Nat)
    (h : goTails6 (fun x rest => cov6Aux tree rem (x :: rest) (x.mask :: chosen)
      (d0 + x.b0) (d1 + x.b1) (d2 + x.b2) (d3 + x.b3) (d4 + x.b4) (d5 + x.b5)) (x0 :: rest0) = true) :
    cov6Aux tree (rem + 1) (x0 :: rest0) chosen d0 d1 d2 d3 d4 d5 = true := by
  unfold cov6Aux
  split_ifs
  · rfl
  · exact h

private lemma goTails6_cons (f : Ind6 → List Ind6 → Bool) (x : Ind6) (xs : List Ind6)
    (h1 : f x xs = true) (h2 : goTails6 f xs = true) :
    goTails6 f (x :: xs) = true := by
  simp [goTails6, h1, h2]

lemma cov5_ok : cov5Aux tree5Lit 7 indep5I [] 0 0 0 0 0 = true := by decide +kernel
lemma cov6_r9 : cov6Aux tree6Lit 6 (indep6I.drop 8) [9] 1 0 0 1 0 0 = true := by decide +kernel
lemma cov6_r5 : cov6Aux tree6Lit 6 (indep6I.drop 2) [5] 1 0 1 0 0 0 = true := by decide +kernel

private lemma cov6_r42_00 : cov6Aux tree6Lit 4 indep6I [42, 42, 42] 0 3 0 3 0 3 = true := by decide +kernel
private lemma cov6_r42_011 : cov6Aux tree6Lit 3 (indep6I.drop 1) [21, 21, 42, 42] 2 2 2 2 2 2 = true := by decide +kernel
private lemma cov6_r42_012 : cov6Aux tree6Lit 3 (indep6I.drop 2) [5, 21, 42, 42] 2 2 2 2 1 2 = true := by decide +kernel
private lemma cov6_r42_013 : cov6Aux tree6Lit 3 (indep6I.drop 3) [10, 21, 42, 42] 1 3 1 3 1 2 = true := by decide +kernel
private lemma cov6_r42_014 : cov6Aux tree6Lit 3 (indep6I.drop 4) [20, 21, 42, 42] 1 2 2 2 2 2 = true := by decide +kernel
private lemma cov6_r42_01r :
    goTails6 (fun x rest => cov6Aux tree6Lit 3 (x :: rest) (x.mask :: [21, 42, 42])
      (1 + x.b0) (2 + x.b1) (1 + x.b2) (2 + x.b3) (1 + x.b4) (2 + x.b5)) (indep6I.drop 5) = true := by decide +kernel
private lemma cov6_r42_01 : cov6Aux tree6Lit 4 (indep6I.drop 1) [21, 42, 42] 1 2 1 2 1 2 = true := by
  have heq : indep6I.drop 1 = mkI6 21 3 :: mkI6 5 2 :: mkI6 10 2 :: mkI6 20 2 :: indep6I.drop 5 := rfl
  rw [heq]
  exact cov6Aux_step _ _ _ _ _ _ _ _ _ _ _ (goTails6_cons _ _ _ cov6_r42_011
    (goTails6_cons _ _ _ cov6_r42_012 (goTails6_cons _ _ _ cov6_r42_013
      (goTails6_cons _ _ _ cov6_r42_014 cov6_r42_01r))))
private lemma cov6_r42_0r :
    goTails6 (fun x rest => cov6Aux tree6Lit 4 (x :: rest) (x.mask :: [42, 42])
      (0 + x.b0) (2 + x.b1) (0 + x.b2) (2 + x.b3) (0 + x.b4) (2 + x.b5)) (indep6I.drop 2) = true := by decide +kernel
private lemma cov6_r42_0 : cov6Aux tree6Lit 5 indep6I [42, 42] 0 2 0 2 0 2 = true := by
  have heq : indep6I = mkI6 42 3 :: mkI6 21 3 :: indep6I.drop 2 := rfl
  rw [heq]
  exact cov6Aux_step _ _ _ _ _ _ _ _ _ _ _ (goTails6_cons _ _ _ cov6_r42_00
    (goTails6_cons _ _ _ cov6_r42_01 cov6_r42_0r))

private lemma cov6_r42_111 : cov6Aux tree6Lit 3 (indep6I.drop 1) [21, 21, 21, 42] 3 1 3 1 3 1 = true := by decide +kernel
private lemma cov6_r42_112 : cov6Aux tree6Lit 3 (indep6I.drop 2) [5, 21, 21, 42] 3 1 3 1 2 1 = true := by decide +kernel
private lemma cov6_r42_11r :
    goTails6 (fun x rest => cov6Aux tree6Lit 3 (x :: rest) (x.mask :: [21, 21, 42])
      (2 + x.b0) (1 + x.b1) (2 + x.b2) (1 + x.b3) (2 + x.b4) (1 + x.b5)) (indep6I.drop 3) = true := by decide +kernel
private lemma cov6_r42_11 : cov6Aux tree6Lit 4 (indep6I.drop 1) [21, 21, 42] 2 1 2 1 2 1 = true := by
  have heq : indep6I.drop 1 = mkI6 21 3 :: mkI6 5 2 :: indep6I.drop 3 := rfl
  rw [heq]
  exact cov6Aux_step _ _ _ _ _ _ _ _ _ _ _ (goTails6_cons _ _ _ cov6_r42_111
    (goTails6_cons _ _ _ cov6_r42_112 cov6_r42_11r))
private lemma cov6_r42_12 : cov6Aux tree6Lit 4 (indep6I.drop 2) [5, 21, 42] 2 1 2 1 1 1 = true := by decide +kernel
private lemma cov6_r42_13 : cov6Aux tree6Lit 4 (indep6I.drop 3) [10, 21, 42] 1 2 1 2 1 1 = true := by decide +kernel
private lemma cov6_r42_1r :
    goTails6 (fun x rest => cov6Aux tree6Lit 4 (x :: rest) (x.mask :: [21, 42])
      (1 + x.b0) (1 + x.b1) (1 + x.b2) (1 + x.b3) (1 + x.b4) (1 + x.b5)) (indep6I.drop 4) = true := by decide +kernel
private lemma cov6_r42_1 : cov6Aux tree6Lit 5 (indep6I.drop 1) [21, 42] 1 1 1 1 1 1 = true := by
  have heq : indep6I.drop 1 = mkI6 21 3 :: mkI6 5 2 :: mkI6 10 2 :: indep6I.drop 4 := rfl
  rw [heq]
  exact cov6Aux_step _ _ _ _ _ _ _ _ _ _ _ (goTails6_cons _ _ _ cov6_r42_11
    (goTails6_cons _ _ _ cov6_r42_12 (goTails6_cons _ _ _ cov6_r42_13 cov6_r42_1r)))

private lemma cov6_r42_r :
    goTails6 (fun x rest => cov6Aux tree6Lit 5 (x :: rest) (x.mask :: [42])
      (0 + x.b0) (1 + x.b1) (0 + x.b2) (1 + x.b3) (0 + x.b4) (1 + x.b5)) (indep6I.drop 2) = true := by decide +kernel
lemma cov6_r42 : cov6Aux tree6Lit 6 indep6I [42] 0 1 0 1 0 1 = true := by
  have heq : indep6I = mkI6 42 3 :: mkI6 21 3 :: indep6I.drop 2 := rfl
  rw [heq]
  exact cov6Aux_step _ _ _ _ _ _ _ _ _ _ _ (goTails6_cons _ _ _ cov6_r42_0
    (goTails6_cons _ _ _ cov6_r42_1 cov6_r42_r))

end E19H4Cyc

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
    (∀ v, rdeg M A v ≤ 5) →
    ∀ f : Fin 3 → V, ¬ IsChordlessCycle M A 3 f

def H2 : Prop :=
  ∃ certs6 : List E19CycCert.PackedStream,
    E19CycCert.checkOrbits 6 E19CycCert.orbits6 certs6 = true

def H3 : Prop :=
  ∃ certs5Lo : List E19CycCert.PackedStream,
    E19CycCert.checkOrbits 5 E19CycCert.orbits5Lo certs5Lo = true

def H4 : Prop :=
  ∃ certs5Hi : List E19CycCert.PackedStream,
    E19CycCert.checkOrbits 5 E19CycCert.orbits5Hi certs5Hi = true

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro hno3 ⟨certs6, h6⟩ ⟨certs5Lo, h5Lo⟩ ⟨certs5Hi, h5Hi⟩ L M hL hM h9 hno6 c hc hbal hcsz A hA hmin2 hr5
  have hmin := fun D hD => E19H4Absorb7Pd9.phi_le_of_phi2_le (hmin2 D hD)
  have hnc3 := hno3 L M hL hM h9 hno6 c hc hbal hcsz A hA hmin2 hr5
  exact ⟨fun _ hC => E19H4Cyc.no_c5_of_certs hL hM hc hA hmin hr5 hnc3 h5Lo h5Hi E19H4Cyc.cov5_ok hC,
         fun _ hC => E19H4Cyc.no_c6_of_certs hL hM hc hA hmin hr5 hnc3 h6 E19H4Cyc.cov6_r9 E19H4Cyc.cov6_r5 E19H4Cyc.cov6_r42 hC,
         fun _ hC => E19H4Cyc.no_c7_of_no_c3 hr5 hnc3 hC⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
