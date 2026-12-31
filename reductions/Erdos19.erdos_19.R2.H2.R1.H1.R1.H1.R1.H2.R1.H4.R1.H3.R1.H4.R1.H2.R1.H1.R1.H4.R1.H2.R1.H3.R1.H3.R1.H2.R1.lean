import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
/-! Verified k=6 S_6 chordless cycle certificate kernel and soundness proof for P4.H3.R1.H3.R1.H2.R1. -/
open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Paint Proper Triples Pairs PairDegree td pd Assign Valid remaining rdeg
  tc ai ac pc used nb S6 e6 phi phi2 IsChordlessCycle
  pair2 ends mem_pair_ne mem_nb nb_card mem_tc mem_pc residual_split used_card d_bound_quad pd_le_nine
  no_add pair_comm pd_eq_pairDegree free_disj_of_rem swap_rdeg_ge recolor_used_univ no_two_add_after_drop phi_le_of_phi2_le phi2_swap_65
  rem_deg_in_cycle cycle_out_edges_eq full_partition_of_tight
  sum_pd_add_6m_6q_le_132 sum_ac_eq_two_mul one_le_quad_card sum_rdeg_add_used_le_100 card_D9_le_five
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
namespace E19K6Cert
private def popc6 (x : Nat) : Nat :=
  let a := (x &&& 0x15) + ((x >>> 1) &&& 0x15)
  let b := (a &&& 0x33) + ((a >>> 2) &&& 0x33)
  (b &&& 0x0f) + (b >>> 4)
private def popc12 (x : Nat) : Nat :=
  let a := (x &&& 0x555) + ((x >>> 1) &&& 0x555)
  let b := (a &&& 0x333) + ((a >>> 2) &&& 0x333)
  let c := (b &&& 0x0f0f) + ((b >>> 4) &&& 0x0f0f)
  (c &&& 0x00ff) + (c >>> 8)
private def get12 (m v : Nat) : Nat := (m >>> (v * 12)) &&& 0xfff
private def get6  (m v : Nat) : Nat := (m >>> (v * 6)) &&& 0x3f
private def get3  (m v : Nat) : Nat := (m >>> (v * 3)) &&& 7
private def set3  (m v val : Nat) : Nat :=
  let sh := v * 3
  let cur := (m >>> sh) &&& 7
  (m - (cur <<< sh)) ||| ((val &&& 7) <<< sh)
private def or12 (m u v : Nat) : Nat :=
  m ||| (1 <<< (u * 12 + v)) ||| (1 <<< (v * 12 + u))
private def or6 (m v bits : Nat) : Nat := m ||| ((bits &&& 0x3f) <<< (v * 6))
private def orMaskRYes (rYes : Nat) (v mask : Nat) : Nat :=
  let rec go : Nat -> Nat -> Nat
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
  aNo    : Nat
  aNbr   : Nat
  aForb  : Nat
  acCnt  : Nat
  cap8   : Nat
  aEdges : List (Nat × Nat × Nat)
  deriving DecidableEq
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
  if a < s.m || b < s.m || a == b then false
  else if get3 s.acCnt a != 0 || get3 s.acCnt b != 0 then false
  else if get12 s.aNbr a != 0 || get12 s.aNbr b != 0 then false
  else if get6 s.aMask a != 0 || get6 s.aMask b != 0 then false
  else
    let ab := (1 <<< a) ||| (1 <<< b)
    let mask := 0xfff - ab
    let rya := get12 s.rYes a
    let ryb := get12 s.rYes b
    let rna := get12 s.rNo a
    let rnb := get12 s.rNo b
    let afa := get12 s.aForb a
    let afb := get12 s.aForb b
    (rya &&& mask) == (ryb &&& mask) &&
    (rna &&& mask) == (rnb &&& mask) &&
    (afa &&& mask) == (afb &&& mask) &&
    (((rya >>> a) &&& 1) == ((ryb >>> b) &&& 1)) &&
    (((rna >>> a) &&& 1) == ((rnb >>> b) &&& 1)) &&
    (((afa >>> a) &&& 1) == ((afb >>> b) &&& 1)) &&
    get6 s.uYes a == get6 s.uYes b &&
    get6 s.uNo a == get6 s.uNo b &&
    get6 s.aNo a == get6 s.aNo b &&
    get3 s.rdLo a == get3 s.rdLo b &&
    get3 s.rdHi a == get3 s.rdHi b &&
    (((s.cap8 >>> a) &&& 1) == ((s.cap8 >>> b) &&& 1))
private def sameC (s : State) (c1 c2 : Nat) : Bool :=
  if c1 == c2 || c1 >= 6 || c2 >= 6 then false
  else
    let rec go : Nat -> Bool
      | 0 => true
      | v + 1 =>
        let b1 := 1 <<< c1
        let b2 := 1 <<< c2
        let am := get6 s.aMask v
        if (am &&& b1) != 0 || (am &&& b2) != 0 then false
        else
          let uy := get6 s.uYes v
          let un := get6 s.uNo v
          let an := get6 s.aNo v
          if (((uy >>> c1) &&& 1) != ((uy >>> c2) &&& 1)) ||
             (((un >>> c1) &&& 1) != ((un >>> c2) &&& 1)) ||
             (((an >>> c1) &&& 1) != ((an >>> c2) &&& 1)) then false
          else go v
    go 12
private def mkMustD9 (s : State) : Nat :=
  let rec go : Nat -> Nat -> Nat
    | 0, acc => acc
    | v + 1, acc =>
      let rl := get3 s.rdLo v
      let uy := popc6 (get6 s.uYes v)
      let needA := if 2 * uy + rl > 11 then 2 * uy + rl - 11 else 0
      let acc' := if rl + uy >= 10 || rl + max (get3 s.acCnt v) needA >= 9 then acc ||| (1 <<< v) else acc
      go v acc'
  go 12 0
private def sumRdUy (s : State) : Nat :=
  let rec go : Nat -> Nat -> Nat
    | 0, acc => acc
    | v + 1, acc => go v (acc + get3 s.rdLo v + popc6 (get6 s.uYes v))
  go 12 0
private def getAEdge (es : List (Nat × Nat × Nat)) (k : Nat) : Option (Nat × Nat × Nat) :=
  match es.drop k with
  | e :: _ => some e
  | [] => none
private def ctz12 (mask : Nat) : Nat :=
  let rec go : Nat -> Nat -> Nat
    | 0, _ => 12
    | rem + 1, i => if (mask &&& (1 <<< i)) != 0 then i else go rem (i + 1)
  go 12 0
private def ctz6 (mask : Nat) : Nat :=
  let rec go : Nat -> Nat -> Nat
    | 0, _ => 6
    | rem + 1, i => if (mask &&& (1 <<< i)) != 0 then i else go rem (i + 1)
  go 6 0
private def computeNonA (s : State) (v : Nat) : Nat :=
  let avV := 0x3f - (get6 s.uNo v ||| get6 s.aMask v ||| get6 s.aNo v)
  let anv := get12 s.aNbr v
  let rec go : Nat -> Nat -> Nat
    | 0, acc => acc
    | w + 1, acc =>
      if w == v || (anv &&& (1 <<< w)) != 0 || (acc &&& (1 <<< w)) != 0 then go w acc
      else
        let avW := 0x3f - (get6 s.uNo w ||| get6 s.aMask w ||| get6 s.aNo w)
        if (avV &&& avW) == 0 then go w (acc ||| (1 <<< w))
        else go w acc
  go 12 (get12 s.aForb v)
private def addAEdge (s : State) (a b c : Nat) : Option State :=
  let rya := get12 s.rYes a
  let ana := get12 s.aNbr a
  let afa := get12 s.aForb a
  let bita := get6 s.aMask a ||| get6 s.aNo a ||| get6 s.uNo a
  let bitb := get6 s.aMask b ||| get6 s.aNo b ||| get6 s.uNo b
  let cbit := 1 <<< c
  if a == b || (rya &&& (1 <<< b)) != 0 || (ana &&& (1 <<< b)) != 0 || (afa &&& (1 <<< b)) != 0 ||
     (bita &&& cbit) != 0 || (bitb &&& cbit) != 0 || s.aEdges.length >= 32 then none
  else
    some { s with
      rNo := or12 s.rNo a b
      aNbr := or12 s.aNbr a b
      aMask := or6 (or6 s.aMask a cbit) b cbit
      uYes := or6 (or6 s.uYes a cbit) b cbit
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
  { m := s.m,
     un0 := get6 s.uNo 0, un1 := get6 s.uNo 1, un2 := get6 s.uNo 2,
     un3 := get6 s.uNo 3, un4 := get6 s.uNo 4, un5 := get6 s.uNo 5,
     uy0 := get6 s.uYes 0, uy1 := get6 s.uYes 1, uy2 := get6 s.uYes 2,
     uy3 := get6 s.uYes 3, uy4 := get6 s.uYes 4, uy5 := get6 s.uYes 5,
     sc0 := sumCap s 0, sc1 := sumCap s 1, sc2 := sumCap s 2,
     sc3 := sumCap s 3, sc4 := sumCap s 4, sc5 := sumCap s 5 }
private def CycCache.un (cc : CycCache) : Nat -> Nat
  | 0 => cc.un0 | 1 => cc.un1 | 2 => cc.un2 | 3 => cc.un3 | 4 => cc.un4 | _ => cc.un5
private def CycCache.uy (cc : CycCache) : Nat -> Nat
  | 0 => cc.uy0 | 1 => cc.uy1 | 2 => cc.uy2 | 3 => cc.uy3 | 4 => cc.uy4 | _ => cc.uy5
private def CycCache.sc (cc : CycCache) : Nat -> Nat
  | 0 => cc.sc0 | 1 => cc.sc1 | 2 => cc.sc2 | 3 => cc.sc3 | 4 => cc.sc4 | _ => cc.sc5
private def okPairFast (cc : CycCache) (sw T uNew rdMin : Nat) : Bool :=
  let rec go : Nat -> Bool
    | 0 => true
    | k + 1 =>
      if (T &&& (1 <<< k)) != 0 then
        if popc6 (uNew &&& cc.uy k) + rdMin + 6 > sw + cc.sc k - 6 then false else go k
      else go k
  go cc.m
private def hasCycEdge (m T : Nat) : Bool :=
  if m < 4 then false
  else if m == 4 then (T &&& ((T >>> 1) ||| ((T &&& 1) <<< 3))) != 0
  else if m == 5 then (T &&& ((T >>> 1) ||| ((T &&& 1) <<< 4))) != 0
  else (T &&& ((T >>> 1) ||| ((T &&& 1) <<< 5))) != 0
private def foldValidFast {α : Type*} (cc : CycCache) (free rdLoW rdHiW sCapW uNoW ryW : Nat)
    (step : Nat -> Nat -> Nat -> α -> α) : Nat -> Nat -> Nat -> Nat -> α -> α
  | 0, T, d, uCur, acc =>
    let rdMin := max rdLoW (d + ryW)
    let rdMax := if hasCycEdge cc.m T then min rdHiW 5 else rdHiW
    if rdMin > rdMax then acc
    else
      let uyNew := popc6 uCur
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
        if (uNext &&& uNoW) != 0 || d + 1 + ryW > rdHiW || max rdLoW (d + 1 + ryW) + popc6 uNext > sCapW then acc1
        else foldValidFast cc free rdLoW rdHiW sCapW uNoW ryW step k (T ||| bit) (d + 1) uNext acc1
      else acc1
private def initReqInfo (cc : CycCache) (req uYesW : Nat) : Nat × Nat :=
  let rec go : Nat -> Nat -> Nat -> Nat × Nat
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
  { req := ryw &&& cMask,
     avail := (0xfff - rnw) &&& cMask,
     ryW := popc12 (ryw &&& (0xfff - cMask)),
     rdLoW := get3 s.rdLo w,
     rdHiW := get3 s.rdHi w,
     uYesW := get6 s.uYes w,
     uNoW := get6 s.uNo w,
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
  let rec go : Nat -> Nat -> Nat -> Nat × Nat
    | 0, sumC, d9C => (sumC, d9C)
    | k + 1, sumC, d9C =>
      let c := 6 + popc6 (get6 s.uYes k)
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
      let rec anyEmpty : Nat -> Bool
        | 0 => false
        | rem + 1 =>
          let w := 11 - rem
          if w < m then anyEmpty rem
          else if !(computeMaxDP cc (getWParams s cMask w)).1 then true else anyEmpty rem
      anyEmpty 12
    else if code == 65 then
      let rec goSum : Nat -> Nat -> Option (WParams × Nat) -> Bool
        | 0, tot, _ => tot < 4 * m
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
      let rhs := nW * 50 + (100 - sumC) + b * remD9 - a * (4 * m)
      let rec goDual : Nat -> Nat -> Option (WParams × Nat) -> Bool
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
    let rec go : Nat -> Bool
      | 0 => false
      | rem + 1 =>
        let w2 := w - 1 - rem
        if w2 >= s.m && (seenW &&& (1 <<< w2)) != 0 && sameW s w2 w then true
        else go rem
    go w
private def hasDupC (s : State) (seenC c : Nat) : Bool :=
  let rec go : Nat -> Bool
    | 0 => false
    | rem + 1 =>
      let c2 := c - 1 - rem
      if (seenC &&& (1 <<< c2)) != 0 && sameC s c2 c then true
      else go rem
  go c
private def setRNoSameW (s : State) (a w : Nat) : State :=
  let rn0 := or12 s.rNo a w
  if w < s.m then { s with rNo := rn0 }
  else
    let rec go : Nat -> Nat -> Nat
      | 0, rn => rn
      | u + 1, rn =>
        if u >= s.m && sameW s w u then go u (or12 rn a u)
        else go u rn
    { s with rNo := go 12 rn0 }
private def setANoSameC (s : State) (a c : Nat) : State :=
  let an0 := or6 s.aNo a (1 <<< c)
  let rec go : Nat -> Nat -> Nat
    | 0, an => an
    | c2 + 1, an =>
      if sameC s c c2 then go c2 (or6 an a (1 <<< c2))
      else go c2 an
  { s with aNo := go 6 an0 }
private def vUpdAll (s : State) : State :=
  let rec go : Nat -> State -> State
    | 0, cur => cur
    | rem + 1, cur =>
      let a := 11 - rem
      let ry := popc12 (get12 cur.rYes a)
      let rn := popc12 (get12 cur.rNo a)
      let uy := popc6 (get6 cur.uYes a)
      let un := popc6 (get6 cur.uNo a)
      let tdLo := popc6 (get6 cur.uYes a &&& get6 cur.aNo a)
      let sCap := sumCap cur a
      let pMax := pdMax cur a
      let nLo := max (get3 cur.rdLo a) ry
      let acA := get3 cur.acCnt a
      let nHi := min (get3 cur.rdHi a) (min 6 (min (12 - rn) (min (sCap - uy) (min (pMax - acA) (11 - acA - 2 * tdLo)))))
      let uHi := min (6 - un) (sCap - nLo)
      if nLo > nHi || uy > uHi then cur
      else
        let s1 := setRdHi (setRdLo cur a ry) a nHi
        let s2 := if uy == uHi then { s1 with uNo := or6 s1.uNo a (0x3f - get6 s1.uYes a) } else s1
        let s3 := if get3 s2.rdLo a + get3 s2.acCnt a == 9 then { s2 with aNo := or6 s2.aNo a (0x3f - get6 s2.aMask a) } else s2
        let s4 := if get3 s3.rdLo a == 12 - rn then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3
        let s5 := if ry == get3 s4.rdHi a then { s4 with rNo := orMaskRYes s4.rNo a (0xfff - get12 s4.rYes a) } else s4
        go rem s5
  go 12 s
private def applyL3All (s : State) (u v w col : Nat) : State :=
  let cbit := 1 <<< col
  let rec go : Nat -> State -> State
    | 0, cur => cur
    | rem + 1, cur =>
      let z := 11 - rem
      if z == u || z == v || z == w then go rem cur
      else
        let s1 := if (get12 cur.rYes w &&& (1 <<< z)) != 0 then { cur with uYes := or6 cur.uYes z cbit } else cur
        let s2 := if (get6 s1.uNo z &&& cbit) != 0 then { s1 with rNo := or12 s1.rNo w z } else s1
        go rem s2
  go 12 s
private def applyTightW (s : State) (v a b nonA avV : Nat) : State :=
  let rec go : Nat -> State -> State
    | 0, cur => cur
    | rem + 1, cur =>
      let w := 11 - rem
      if w == v || w == a || w == b then go rem cur
      else if (get12 cur.rYes v &&& (1 <<< w)) != 0 || (get12 cur.aNbr v &&& (1 <<< w)) != 0 then go rem cur
      else if (nonA &&& (1 <<< w)) != 0 then go rem { cur with rYes := or12 cur.rYes v w }
      else if (get12 cur.rNo v &&& (1 <<< w)) != 0 then
        let candC := avV &&& (0x3f - (get6 cur.uNo w ||| get6 cur.aMask w ||| get6 cur.aNo w))
        if popc6 candC == 1 then
          match addAEdge cur v w (ctz6 candC) with
          | some ns => go rem ns
          | none => go rem cur
        else go rem cur
      else go rem cur
  go 12 s
private def checkTightDeadW (s : State) (v a b nonA avV : Nat) : Bool :=
  let rec go : Nat -> Bool
    | 0 => false
    | rem + 1 =>
      let w := 11 - rem
      if w == v || w == a || w == b then go rem
      else if (get12 s.rYes v &&& (1 <<< w)) != 0 || (get12 s.aNbr v &&& (1 <<< w)) != 0 then go rem
      else if (nonA &&& (1 <<< w)) != 0 then
        if (get12 s.rNo v &&& (1 <<< w)) != 0 then true else go rem
      else if (get12 s.rNo v &&& (1 <<< w)) != 0 then
        let candC := avV &&& (0x3f - (get6 s.uNo w ||| get6 s.aMask w ||| get6 s.aNo w))
        if candC == 0 then true else go rem
      else go rem
  go 12
private def mkMust6Can6 (s : State) : Nat × Nat :=
  let rec go : Nat -> Nat -> Nat -> Nat × Nat
    | 0, m6, c6 => (m6, c6)
    | x + 1, m6, c6 =>
      let m6' := if get3 s.rdLo x == 6 then m6 ||| (1 <<< x) else m6
      let c6' := if get3 s.rdHi x == 6 then c6 ||| (1 <<< x) else c6
      go x m6' c6'
  go 12 0 0
private def applyPhi2Upd (s : State) (w cand6w : Nat) : State :=
  let rec go : Nat -> State -> State
    | 0, cur => cur
    | rem + 1, cur =>
      let z := 11 - rem
      if (cand6w &&& (1 <<< z)) != 0 then
        go rem (setRdLo { cur with rYes := or12 cur.rYes w z } z 6)
      else go rem cur
  go 12 s
private def runBranchAW (step : State -> List Nat -> Option (List Nat)) (s : State) (a c : Nat) :
    Nat -> Nat -> List Nat -> Option (List Nat)
  | 0, _, ts => some ts
  | rem + 1, seenW, ts =>
    let w := 11 - rem
    let rya := get12 s.rYes a
    let ana := get12 s.aNbr a
    let afa := get12 s.aForb a
    let bitw := get6 s.aMask w ||| get6 s.aNo w ||| get6 s.uNo w
    let cbit := 1 <<< c
    if w == a || (rya &&& (1 <<< w)) != 0 || (ana &&& (1 <<< w)) != 0 || (afa &&& (1 <<< w)) != 0 ||
       (bitw &&& cbit) != 0 then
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
private def runBranchE (step : State -> List Nat -> Option (List Nat)) (a : Nat) :
    Nat -> State -> List Nat -> Option (List Nat)
  | 0, _, ts => some ts
  | rem + 1, cur, ts =>
    let w := 11 - rem
    if ((get12 cur.rYes a ||| get12 cur.rNo a) &&& (1 <<< w)) != 0 then
      runBranchE step a rem cur ts
    else
      match step { cur with rYes := or12 cur.rYes a w } ts with
      | none => none
      | some ts' => runBranchE step a rem (setRNoSameW cur a w) ts'
private def branchTPrecond (s : State) (v : Nat) : Bool :=
  let ryv := get12 s.rYes v
  let uyv := get6 s.uYes v
  let vbit := 1 <<< v
  get3 s.rdLo v == 6 && popc12 ryv == 6 && popc6 uyv == 4 && get3 s.acCnt v == 0 &&
  (ryv &&& vbit) == 0 && get12 s.aNbr v == 0 && get6 s.aMask v == 0 &&
  popc12 (0xfff - (ryv ||| vbit)) == 5
private def runMatchRemAC (step : State -> List Nat -> Option (List Nat)) (s : State) (v w0 remV remC : Nat)
    (recCall : State -> Nat -> Nat -> List Nat -> Option (List Nat)) : Nat -> Nat -> List Nat -> Option (List Nat)
  | 0, _, ts => some ts
  | rem + 1, seenC, ts =>
    let c := 5 - rem
    if (remC &&& (1 <<< c)) == 0 then runMatchRemAC step s v w0 remV remC recCall rem seenC ts
    else if ((get6 s.aMask w0 ||| get6 s.aNo w0 ||| get6 s.uNo w0) &&& (1 <<< c)) != 0 then
      runMatchRemAC step s v w0 remV remC recCall rem seenC ts
    else if hasDupC s seenC c then runMatchRemAC step s v w0 remV remC recCall rem seenC ts
    else
      match addAEdge s v w0 c with
      | none => runMatchRemAC step s v w0 remV remC recCall rem (seenC ||| (1 <<< c)) ts
      | some ns =>
        match recCall ns (remV - (1 <<< w0)) (remC - (1 <<< c)) ts with
        | none => none
        | some ts' => runMatchRemAC step s v w0 remV remC recCall rem (seenC ||| (1 <<< c)) ts'
private def runMatchRemAW (step : State -> List Nat -> Option (List Nat)) (s : State) (v c remV nextC : Nat)
    (recCall : State -> Nat -> Nat -> List Nat -> Option (List Nat)) : Nat -> Nat -> List Nat -> Option (List Nat)
  | 0, _, ts => some ts
  | rem + 1, seenW, ts =>
    let w := 11 - rem
    if (remV &&& (1 <<< w)) == 0 then runMatchRemAW step s v c remV nextC recCall rem seenW ts
    else if ((get6 s.aMask w ||| get6 s.aNo w ||| get6 s.uNo w) &&& (1 <<< c)) != 0 ||
            (get12 s.aForb v &&& (1 <<< w)) != 0 then
      runMatchRemAW step s v c remV nextC recCall rem seenW ts
    else if hasDupW s seenW w then runMatchRemAW step s v c remV nextC recCall rem seenW ts
    else
      match addAEdge s v w c with
      | none => runMatchRemAW step s v c remV nextC recCall rem (seenW ||| (1 <<< w)) ts
      | some ns =>
        match recCall ns (remV - (1 <<< w)) nextC ts with
        | none => none
        | some ts' => runMatchRemAW step s v c remV nextC recCall rem (seenW ||| (1 <<< w)) ts'
private def runMatchRemA (step : State -> List Nat -> Option (List Nat)) (v : Nat) :
    Nat -> State -> Nat -> Nat -> List Nat -> Option (List Nat)
  | 0, s, _, remC, ts => if remC == 0 then step s ts else none
  | fuel + 1, s, remV, remC, ts =>
    if remC == 0 then step s ts
    else
      let w0 := ctz12 remV
      if w0 < s.m then
        runMatchRemAC step s v w0 remV remC (fun ns rV rC ts' => runMatchRemA step v fuel ns rV rC ts') 6 0 ts
      else
        let c := ctz6 remC
        runMatchRemAW step s v c remV (remC - (1 <<< c)) (fun ns rV rC ts' => runMatchRemA step v fuel ns rV rC ts') 12 0 ts
private def runBranchTY (step : State -> List Nat -> Option (List Nat)) (s : State) (v c x remV remC : Nat) :
    Nat -> Nat -> List Nat -> Option (List Nat)
  | 0, _, ts => some ts
  | rem + 1, seenY, ts =>
    let y := 11 - rem
    if y <= x || (remV &&& (1 <<< y)) == 0 then runBranchTY step s v c x remV remC rem seenY ts
    else if ((get6 s.uNo y ||| get6 s.aMask y) &&& (1 <<< c)) != 0 ||
            ((get12 s.rYes x ||| get12 s.aNbr x) &&& (1 <<< y)) != 0 then
      runBranchTY step s v c x remV remC rem seenY ts
    else if hasDupW s seenY y then runBranchTY step s v c x remV remC rem seenY ts
    else
      let cbit := 1 <<< c
      let ns := { s with
        rNo := or12 (or12 (or12 s.rNo v x) v y) x y
        aForb := or12 (or12 (or12 s.aForb v x) v y) x y
        uYes := or6 (or6 s.uYes x cbit) y cbit
        aNo := or6 (or6 (or6 s.aNo v cbit) x cbit) y cbit }
      match runMatchRemA step v 4 ns (remV - (1 <<< x) - (1 <<< y)) (remC - cbit) ts with
      | none => none
      | some ts' => runBranchTY step s v c x remV remC rem (seenY ||| (1 <<< y)) ts'
private def runBranchTX (step : State -> List Nat -> Option (List Nat)) (s : State) (v c remV remC : Nat) :
    Nat -> Nat -> List Nat -> Option (List Nat)
  | 0, _, ts => some ts
  | rem + 1, seenX, ts =>
    let x := 11 - rem
    if (remV &&& (1 <<< x)) == 0 then runBranchTX step s v c remV remC rem seenX ts
    else if ((get6 s.uNo x ||| get6 s.aMask x) &&& (1 <<< c)) != 0 then
      runBranchTX step s v c remV remC rem seenX ts
    else if hasDupW s seenX x then runBranchTX step s v c remV remC rem seenX ts
    else
      match runBranchTY step s v c x remV remC 12 0 ts with
      | none => none
      | some ts' => runBranchTX step s v c remV remC rem (seenX ||| (1 <<< x)) ts'
private def runBranchTC (step : State -> List Nat -> Option (List Nat)) (s : State) (v remV remC : Nat) :
    Nat -> Nat -> List Nat -> Option (List Nat)
  | 0, _, ts => some ts
  | rem + 1, seenC, ts =>
    let c := 5 - rem
    if (remC &&& (1 <<< c)) == 0 then runBranchTC step s v remV remC rem seenC ts
    else if hasDupC s seenC c then runBranchTC step s v remV remC rem seenC ts
    else
      match runBranchTX step s v c remV remC 12 0 ts with
      | none => none
      | some ts' => runBranchTC step s v remV remC rem (seenC ||| (1 <<< c)) ts'
private def runStep (okLeaf : State -> Bool) (fuel : Nat) (s : State) (toks : List Nat) : Option (List Nat) :=
  match fuel, toks with
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tok :: rest =>
    let op := tok &&& 31
    match op with
    | 0 =>
      let a := (tok >>> 5) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a)
      let rn := popc12 (get12 s.rNo a)
      let uy := popc6 (get6 s.uYes a)
      let un := popc6 (get6 s.uNo a)
      let tdLo := popc6 (get6 s.uYes a &&& get6 s.aNo a)
      let sCap := sumCap s a
      let pMax := pdMax s a
      let acA := get3 s.acCnt a
      let nLo := max (get3 s.rdLo a) ry
      let nHi := min (get3 s.rdHi a) (min 6 (min (12 - rn) (min (sCap - uy) (min (pMax - acA) (11 - acA - 2 * tdLo)))))
      let uHi := min (6 - un) (sCap - nLo)
      let needA := if 2 * uy + nLo > 11 then 2 * uy + nLo - 11 else 0
      let avACnt := popc6 (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a))
      let pdLo := nLo + max acA needA
      if (get12 s.rYes a &&& get12 s.rNo a) != 0 || (get6 s.uYes a &&& get6 s.uNo a) != 0 ||
         (get6 s.aMask a &&& (get6 s.uNo a ||| get6 s.aNo a)) != 0 ||
         (get12 s.aNbr a &&& (get12 s.rYes a ||| get12 s.aForb a)) != 0 ||
         nLo > nHi || uy > uHi || avACnt + acA < needA || pdLo > pMax then some rest else none
    | 1 =>
      if sumRdUy s > 100 then some rest else none
    | 2 =>
      if popc12 (mkMustD9 s) > 5 then some rest else none
    | 3 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      let c := (tok >>> 13) &&& 15
      if s.m < 4 || a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 6 && get3 s.rdLo b == 6 && get3 s.rdLo c == 6 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0 &&
         (get12 s.rYes b &&& (1 <<< c)) != 0 then some rest else none
    | 4 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 then none else
      if (get12 s.rYes a &&& (1 <<< b)) != 0 &&
         popc6 (get6 s.uYes a &&& get6 s.uYes b) + get3 s.rdLo a + get3 s.rdLo b > sumCap s a + sumCap s b - 6
      then some rest else none
    | 5 =>
      let code := (tok >>> 5) &&& 127
      if checkDualDC s code then some rest else none
    | 6 =>
      runStep okLeaf fuel (vUpdAll s) rest
    | 7 =>
      let m9 := mkMustD9 s
      if popc12 m9 != 5 then none
      else runStep okLeaf fuel { s with cap8 := s.cap8 ||| (0xfff - m9) } rest
    | 8 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      let c := (tok >>> 13) &&& 15
      if s.m < 4 || a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 6 && get3 s.rdLo b == 6 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0 &&
         (get12 s.rYes b &&& (1 <<< c)) != 0
      then runStep okLeaf fuel (setRdHi s c 5) rest else none
    | 9 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      let c := (tok >>> 13) &&& 15
      if s.m < 4 || a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 6 && get3 s.rdLo b == 6 && get3 s.rdLo c == 6 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0
      then runStep okLeaf fuel { s with rNo := or12 s.rNo b c } rest else none
    | 10 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 || (get12 s.rYes a &&& (1 <<< b)) == 0 then none else
      let ov := popc6 (get6 s.uYes a &&& get6 s.uYes b)
      let lim := sumCap s a + sumCap s b - 6
      let s1 := { s with uYes := or6 (or6 s.uYes a (get6 s.uNo b)) b (get6 s.uNo a) }
      let s2 := if lim >= ov + get3 s1.rdLo b then setRdHi s1 a (lim - ov - get3 s1.rdLo b) else s1
      let s3 := if lim >= ov + get3 s2.rdLo a then setRdHi s2 b (lim - ov - get3 s2.rdLo a) else s2
      runStep okLeaf fuel s3 rest
    | 11 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 then none else
      let ov := popc6 (get6 s.uYes a &&& get6 s.uYes b)
      let lim := sumCap s a + sumCap s b - 6
      if (get6 s.uNo a &&& get6 s.uNo b) != 0 || ov + get3 s.rdLo a + get3 s.rdLo b > lim then
        runStep okLeaf fuel { s with rNo := or12 s.rNo a b } rest
      else none
    | 12 =>
      let k := (tok >>> 5) &&& 31
      let dir := (tok >>> 10) &&& 1
      let u := (tok >>> 11) &&& 15
      if u >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if u == v || u == w || (get12 s.rYes v &&& (1 <<< u)) == 0 || (get6 s.uNo u &&& (1 <<< col)) == 0 then none
        else
          let s1 := { s with uYes := or6 (or6 s.uYes w (get6 s.uNo v)) v (get6 s.uNo w) }
          let rlu := get3 s1.rdLo u
          let s2 := if rlu > 0 then setRdLo s1 w (rlu - 1) else s1
          let s3 := applyL3All s2 u v w col
          runStep okLeaf fuel s3 rest
    | 16 =>
      let a := (tok >>> 5) &&& 15
      let c := (tok >>> 9) &&& 15
      if a >= 12 || c >= 6 then none else
      if ((get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a) &&& (1 <<< c)) != 0 then none
      else
        match runBranchAW (fun t ts => runStep okLeaf fuel t ts) s a c 12 0 rest with
        | none => none
        | some ts' => runStep okLeaf fuel (setANoSameC s a c) ts'
    | 17 =>
      let a := (tok >>> 5) &&& 15
      if a >= 12 || popc12 (get12 s.rYes a) >= get3 s.rdLo a then none
      else runBranchE (fun t ts => runStep okLeaf fuel t ts) a 12 s rest
    | 18 =>
      let v := (tok >>> 5) &&& 15
      if v >= 12 then none else
      let uy := popc6 (get6 s.uYes v)
      let rl := get3 s.rdLo v
      let needA := if 2 * uy + rl > 11 then 2 * uy + rl - 11 else 0
      if rl + max (get3 s.acCnt v) needA < 9 then none else
      let nonA := computeNonA s v
      let nonPair := (get12 s.rNo v &&& nonA) &&& (0xfff - (1 <<< v))
      if popc12 nonPair != 2 then none else
      let a := ctz12 nonPair
      let b := ctz12 (nonPair - (1 <<< a))
      if a >= 12 || b >= 12 then none else
      let tcV := get6 s.uYes v &&& get6 s.aNo v
      let hasT := rl + uy >= 10 || popc6 tcV >= 1
      let s1 := if hasT then { s with rNo := or12 s.rNo a b, aForb := or12 s.aForb a b } else s
      let s2 := if popc6 tcV == 1 then
        { s1 with uYes := or6 (or6 s1.uYes a tcV) b tcV, aNo := or6 (or6 s1.aNo a tcV) b tcV }
        else s1
      let avV := 0x3f - (get6 s2.uNo v ||| get6 s2.aMask v ||| get6 s2.aNo v)
      let s3 := applyTightW s2 v a b nonA avV
      runStep okLeaf fuel s3 rest
    | 19 =>
      let v := (tok >>> 5) &&& 15
      if v >= 12 then none else
      let uy := popc6 (get6 s.uYes v)
      let rl := get3 s.rdLo v
      let needA := if 2 * uy + rl > 11 then 2 * uy + rl - 11 else 0
      if rl + max (get3 s.acCnt v) needA < 9 then none else
      let nonA := computeNonA s v
      let nonPair := (get12 s.rNo v &&& nonA) &&& (0xfff - (1 <<< v))
      let npCnt := popc12 nonPair
      if npCnt > 2 then some rest
      else if npCnt != 2 then none
      else
        let a := ctz12 nonPair
        let b := ctz12 (nonPair - (1 <<< a))
        if a >= 12 || b >= 12 then none else
        let tcV := get6 s.uYes v &&& get6 s.aNo v
        let avV := 0x3f - (get6 s.uNo v ||| get6 s.aMask v ||| get6 s.aNo v)
        let hasT := rl + uy >= 10 || popc6 tcV >= 1
        if (hasT && ((get12 s.rYes a &&& (1 <<< b)) != 0 || (get12 s.aNbr a &&& (1 <<< b)) != 0)) ||
           (popc6 tcV == 1 && ((get6 s.uNo a &&& tcV) != 0 || (get6 s.aMask a &&& tcV) != 0 ||
                               (get6 s.uNo b &&& tcV) != 0 || (get6 s.aMask b &&& tcV) != 0)) ||
           checkTightDeadW s v a b nonA avV then some rest else none
    | 20 =>
      let k := (tok >>> 5) &&& 31
      let dir := (tok >>> 10) &&& 1
      let u := (tok >>> 11) &&& 15
      if u >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if u == v || u == w || (get12 s.rYes v &&& (1 <<< u)) == 0 || (get6 s.uNo u &&& (1 <<< col)) == 0 then none
        else if get3 s.rdLo u != 6 || get3 s.rdLo v != 6 || get3 s.rdLo w != 5 || get3 s.rdHi w != 5 then none
        else
          let (must6, can6) := mkMust6Can6 s
          let d6uLo := popc12 (get12 s.rYes u &&& must6)
          let cand6w := ((0xfff - get12 s.rNo w) &&& can6) &&& (0xfff - (1 <<< u))
          if popc12 cand6w + 1 < d6uLo then some rest else none
    | 21 =>
      let k := (tok >>> 5) &&& 31
      let dir := (tok >>> 10) &&& 1
      let u := (tok >>> 11) &&& 15
      if u >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if u == v || u == w || (get12 s.rYes v &&& (1 <<< u)) == 0 || (get6 s.uNo u &&& (1 <<< col)) == 0 then none
        else if get3 s.rdLo u != 6 || get3 s.rdLo v != 6 || get3 s.rdLo w != 5 || get3 s.rdHi w != 5 then none
        else
          let (must6, can6) := mkMust6Can6 s
          let d6uLo := popc12 (get12 s.rYes u &&& must6)
          let cand6w := ((0xfff - get12 s.rNo w) &&& can6) &&& (0xfff - (1 <<< u))
          if popc12 cand6w + 1 != d6uLo then none
          else runStep okLeaf fuel (applyPhi2Upd s w cand6w) rest
    | 22 =>
      let a := (tok >>> 5) &&& 15
      if a >= 12 || get3 s.rdLo a >= 6 || get3 s.rdHi a < 6 then none
      else
        match runStep okLeaf fuel (setRdLo s a 6) rest with
        | none => none
        | some ts' => runStep okLeaf fuel (setRdHi s a 5) ts'
    | 23 =>
      let v := (tok >>> 5) &&& 15
      if v >= 12 || !branchTPrecond s v then none
      else
        let remV := 0xfff - (get12 s.rYes v ||| (1 <<< v))
        let remC := get6 s.uYes v
        runBranchTC (fun t ts => runStep okLeaf fuel t ts) s v remV remC 6 0 rest
    | 24 => if okLeaf s then some rest else none
    | _ => none
private def unpackChunk : Nat -> Nat -> List Nat -> List Nat
  | 0, _, acc => acc
  | k + 1, w, acc => (w &&& 0xfffff) :: unpackChunk k (w >>> 20) acc
private def unpackStream : Nat -> List Nat -> List Nat
  | 0, _ => []
  | _, [] => []
  | rem, w :: ws =>
    let k := min 32 rem
    unpackChunk k w (unpackStream (rem - k) ws)
private def sigToU (packedSig rot k m : Nat) : Nat :=
  let src := (k + rot) % m
  let rec go : Nat -> Nat -> Nat
    | 0, acc => acc
    | c + 1, acc =>
      let zc := (packedSig >>> (6 * (5 - c))) &&& 0x3f
      let acc' := if (zc &&& (1 <<< src)) == 0 then acc ||| (1 <<< c) else acc
      go c acc'
  go 6 0
private def mkBase (m packedSig rot : Nat) : State :=
  let rec diag : Nat -> Nat -> Nat
    | 0, acc => acc
    | i + 1, acc => diag i (acc ||| (1 <<< (i * 12 + i)))
  let rec cycEdges : Nat -> Nat -> Nat -> Nat × Nat
    | 0, ry, rn => (ry, rn)
    | i + 1, ry, rn =>
      let rec inner : Nat -> Nat -> Nat -> Nat × Nat
        | 0, ry', rn' => (ry', rn')
        | j + 1, ry', rn' =>
          if j <= i then inner j ry' rn'
          else if (i + 1) % m == j || (j + 1) % m == i then inner j (or12 ry' i j) rn'
          else inner j ry' (or12 rn' i j)
      let (ry1, rn1) := inner m ry rn
      cycEdges i ry1 rn1
  let (ry0, rn0) := cycEdges m 0 (diag 12 0)
  let ry1 := or12 (or12 (or12 (or12 ry0 0 m) 0 (m + 1)) 0 (m + 2)) 0 (m + 3)
  let rec setUs : Nat -> Nat -> Nat -> Nat -> Nat × Nat × Nat
    | 0, uy, un, rl => (uy, un, rl)
    | k + 1, uy, un, rl =>
      let uk := sigToU packedSig rot k m
      setUs k (or6 uy k uk) (or6 un k (0x3f - uk)) (set3 rl k 6)
  let (uy0, un0, rl0) := setUs m 0 0 0
  let rec all6 : Nat -> Nat -> Nat
    | 0, acc => acc
    | i + 1, acc => all6 i (set3 acc i 6)
  { m := m, rYes := ry1, rNo := rn0, uYes := uy0, uNo := un0,
     rdLo := rl0, rdHi := all6 12 0, aMask := 0, aNo := 0, aNbr := 0, aForb := 0,
     acCnt := 0, cap8 := 0, aEdges := [] }
private abbrev PackedStream := Nat × List Nat
private def checkStream (s : State) (ps : PackedStream) : Bool :=
  let ts := unpackStream ps.1 ps.2
  match runStep (fun _ => false) ts.length s ts with
  | some [] => true
  | _ => false
private def checkOrbits (m : Nat) (orbs : List (Nat × Nat)) (certs : List PackedStream) : Bool :=
  orbs.length == certs.length &&
  (orbs.zip certs).all fun ((sig, rot), ps) => checkStream (mkBase m sig rot) ps
private def checkStates (sts : List State) (certs : List PackedStream) : Bool :=
  sts.length == certs.length &&
  (sts.zip certs).all fun (st, ps) => checkStream st ps
private inductive SigTree
  | leaf
  | node (val : Nat) (l r : SigTree)
private def SigTree.has (x : Nat) : SigTree -> Bool
  | .leaf => false
  | .node v l r =>
    if x == v then true
    else if x < v then l.has x
    else r.has x
private def SigTree.toList : SigTree -> List Nat
  | .leaf => []
  | .node v l r => l.toList ++ v :: r.toList
private def rot1_3 (x : Nat) : Nat := x / 2 + (x % 2) * 4
private def rev_3 (x : Nat) : Nat := (x % 2) * 4 + (x / 2 % 2) * 2 + (x / 4 % 2)
private def rot1_4 (x : Nat) : Nat := x / 2 + (x % 2) * 8
private def rev_4 (x : Nat) : Nat := (x % 2) * 8 + (x / 2 % 2) * 4 + (x / 4 % 2) * 2 + (x / 8 % 2)
private def rot1_5 (x : Nat) : Nat := x / 2 + (x % 2) * 16
private def rev_5 (x : Nat) : Nat := (x % 2) * 16 + (x / 2 % 2) * 8 + (x / 4 % 2) * 4 + (x / 8 % 2) * 2 + (x / 16 % 2)
private def rot1_6 (x : Nat) : Nat := x / 2 + (x % 2) * 32
private def rev_6 (x : Nat) : Nat := (x % 2) * 32 + (x / 2 % 2) * 16 + (x / 4 % 2) * 8 + (x / 8 % 2) * 4 + (x / 16 % 2) * 2 + (x / 32 % 2)
private def cswap (a b : Nat) : Nat × Nat := if a <= b then (a, b) else (b, a)
private def sort6Pack (a0 a1 a2 a3 a4 a5 : Nat) : Nat :=
  let (a0, a1) := cswap a0 a1; let (a2, a3) := cswap a2 a3; let (a4, a5) := cswap a4 a5
  let (a0, a2) := cswap a0 a2; let (a1, a3) := cswap a1 a3
  let (a0, a4) := cswap a0 a4; let (a2, a4) := cswap a2 a4
  let (a1, a5) := cswap a1 a5; let (a3, a5) := cswap a3 a5
  let (a1, a2) := cswap a1 a2; let (a3, a4) := cswap a3 a4
  let (a2, a3) := cswap a2 a3
  (((((a0 * 64 + a1) * 64 + a2) * 64 + a3) * 64 + a4) * 64 + a5)
private def hasAnyRot (tree : SigTree) (f : Nat -> Nat) : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _, _, _, _ => false
  | r + 1, a0, a1, a2, a3, a4, a5 =>
    tree.has (sort6Pack a0 a1 a2 a3 a4 a5) ||
    hasAnyRot tree f r (f a0) (f a1) (f a2) (f a3) (f a4) (f a5)
private def hasAnyDm3 (tree : SigTree) (z0 z1 z2 z3 z4 z5 : Nat) : Bool :=
  hasAnyRot tree rot1_3 3 z0 z1 z2 z3 z4 z5 ||
  hasAnyRot tree rot1_3 3 (rev_3 z0) (rev_3 z1) (rev_3 z2) (rev_3 z3) (rev_3 z4) (rev_3 z5)
private def hasAnyDm4 (tree : SigTree) (z0 z1 z2 z3 z4 z5 : Nat) : Bool :=
  hasAnyRot tree rot1_4 4 z0 z1 z2 z3 z4 z5 ||
  hasAnyRot tree rot1_4 4 (rev_4 z0) (rev_4 z1) (rev_4 z2) (rev_4 z3) (rev_4 z4) (rev_4 z5)
private def hasAnyDm5 (tree : SigTree) (z0 z1 z2 z3 z4 z5 : Nat) : Bool :=
  hasAnyRot tree rot1_5 5 z0 z1 z2 z3 z4 z5 ||
  hasAnyRot tree rot1_5 5 (rev_5 z0) (rev_5 z1) (rev_5 z2) (rev_5 z3) (rev_5 z4) (rev_5 z5)
private def hasAnyDm6 (tree : SigTree) (z0 z1 z2 z3 z4 z5 : Nat) : Bool :=
  hasAnyRot tree rot1_6 6 z0 z1 z2 z3 z4 z5 ||
  hasAnyRot tree rot1_6 6 (rev_6 z0) (rev_6 z1) (rev_6 z2) (rev_6 z3) (rev_6 z4) (rev_6 z5)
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
private def goTails6 (f : Ind6 -> List Ind6 -> Bool) : List Ind6 -> Bool
  | [] => true
  | x :: rest => f x rest && goTails6 f rest
private def cov3Aux (tree : SigTree) : Nat -> List Ind6 -> List Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, [z0, z1, z2, z3, z4, z5], d0, d1, d2 =>
    if 2 <= d0 && d0 <= 5 && 2 <= d1 && d1 <= 5 && 2 <= d2 && d2 <= 5
    then hasAnyDm3 tree z0 z1 z2 z3 z4 z5 else true
  | 0, _, _, _, _, _ => true
  | _, [], _, _, _, _ => true
  | rem + 1, x0 :: rest0, chosen, d0, d1, d2 =>
    if d0 > 5 || d1 > 5 || d2 > 5 || d0 + rem + 1 < 2 || d1 + rem + 1 < 2 || d2 + rem + 1 < 2 then true
    else goTails6 (fun x rest => cov3Aux tree rem (x :: rest) (x.mask :: chosen) (d0 + x.b0) (d1 + x.b1) (d2 + x.b2)) (x0 :: rest0)
private def cov4Aux (tree : SigTree) : Nat -> List Ind6 -> List Nat -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, [z0, z1, z2, z3, z4, z5], d0, d1, d2, d3 =>
    if 2 <= d0 && d0 <= 5 && 2 <= d1 && d1 <= 5 && 2 <= d2 && d2 <= 5 && 2 <= d3 && d3 <= 5
    then hasAnyDm4 tree z0 z1 z2 z3 z4 z5 else true
  | 0, _, _, _, _, _, _ => true
  | _, [], _, _, _, _, _ => true
  | rem + 1, x0 :: rest0, chosen, d0, d1, d2, d3 =>
    if d0 > 5 || d1 > 5 || d2 > 5 || d3 > 5 ||
       d0 + rem + 1 < 2 || d1 + rem + 1 < 2 || d2 + rem + 1 < 2 || d3 + rem + 1 < 2 then true
    else goTails6 (fun x rest => cov4Aux tree rem (x :: rest) (x.mask :: chosen) (d0 + x.b0) (d1 + x.b1) (d2 + x.b2) (d3 + x.b3)) (x0 :: rest0)
private def cov5Aux (tree : SigTree) : Nat -> List Ind6 -> List Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, [z0, z1, z2, z3, z4, z5], d0, d1, d2, d3, d4 =>
    if 2 <= d0 && d0 <= 5 && 2 <= d1 && d1 <= 5 && 2 <= d2 && d2 <= 5 && 2 <= d3 && d3 <= 5 && 2 <= d4 && d4 <= 5
    then hasAnyDm5 tree z0 z1 z2 z3 z4 z5 else true
  | 0, _, _, _, _, _, _, _ => true
  | _, [], _, _, _, _, _, _ => true
  | rem + 1, x0 :: rest0, chosen, d0, d1, d2, d3, d4 =>
    if d0 > 5 || d1 > 5 || d2 > 5 || d3 > 5 || d4 > 5 ||
       d0 + rem + 1 < 2 || d1 + rem + 1 < 2 || d2 + rem + 1 < 2 || d3 + rem + 1 < 2 || d4 + rem + 1 < 2 ||
       (2 - d0) + (2 - d1) + (2 - d2) + (2 - d3) + (2 - d4) > x0.p * (rem + 1) then true
    else goTails6 (fun x rest => cov5Aux tree rem (x :: rest) (x.mask :: chosen) (d0 + x.b0) (d1 + x.b1) (d2 + x.b2) (d3 + x.b3) (d4 + x.b4)) (x0 :: rest0)
private def cov6Aux (tree : SigTree) : Nat -> List Ind6 -> List Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, [z0, z1, z2, z3, z4, z5], d0, d1, d2, d3, d4, d5 =>
    if 2 <= d0 && d0 <= 5 && 2 <= d1 && d1 <= 5 && 2 <= d2 && d2 <= 5 &&
       2 <= d3 && d3 <= 5 && 2 <= d4 && d4 <= 5 && 2 <= d5 && d5 <= 5
    then hasAnyDm6 tree z0 z1 z2 z3 z4 z5 else true
  | 0, _, _, _, _, _, _, _, _ => true
  | _, [], _, _, _, _, _, _, _ => true
  | rem + 1, x0 :: rest0, chosen, d0, d1, d2, d3, d4, d5 =>
    if d0 > 5 || d1 > 5 || d2 > 5 || d3 > 5 || d4 > 5 || d5 > 5 ||
       d0 + rem + 1 < 2 || d1 + rem + 1 < 2 || d2 + rem + 1 < 2 ||
       d3 + rem + 1 < 2 || d4 + rem + 1 < 2 || d5 + rem + 1 < 2 ||
       (2 - d0) + (2 - d1) + (2 - d2) + (2 - d3) + (2 - d4) + (2 - d5) > x0.p * (rem + 1) then true
    else goTails6 (fun x rest => cov6Aux tree rem (x :: rest) (x.mask :: chosen)
      (d0 + x.b0) (d1 + x.b1) (d2 + x.b2) (d3 + x.b3) (d4 + x.b4) (d5 + x.b5)) (x0 :: rest0)
private def indep3I : List Ind6 := [mkI6 1 1, mkI6 2 1, mkI6 4 1, mkI6 0 0]
private def indep4I : List Ind6 := [mkI6 5 2, mkI6 10 2, mkI6 1 1, mkI6 2 1, mkI6 4 1, mkI6 8 1, mkI6 0 0]
private def indep5I : List Ind6 := [
  mkI6 5 2, mkI6 10 2, mkI6 20 2, mkI6 9 2, mkI6 18 2,
  mkI6 1 1, mkI6 2 1, mkI6 4 1, mkI6 8 1, mkI6 16 1, mkI6 0 0]
private def indep6I : List Ind6 := [
  mkI6 42 3, mkI6 21 3, mkI6 5 2, mkI6 10 2, mkI6 20 2, mkI6 40 2, mkI6 17 2, mkI6 34 2,
  mkI6 9 2, mkI6 18 2, mkI6 36 2, mkI6 1 1, mkI6 2 1, mkI6 4 1, mkI6 8 1, mkI6 16 1, mkI6 32 1, mkI6 0 0]
private def orbits3 : List (Nat × Nat) := [(0x41082104,0)]
private def orbits4Lo : List (Nat × Nat) := [(0x14514528a,1),(0x4514528a,3),(0x4114528a,0),(0x14514a28a,0),(0x4514a28a,2),(0x4214528a,1),(0x4414528a,1),(0x4110528a,3),(0x4414a28a,0),(0x4210528a,2),(0x4110428a,0),(0x4210520a,2),(0x514528a,1),(0x114528a,0),(0x110528a,1)]
private def orbit4HiSig : Nat := 0x14528a
private def orbits5 : List (Nat × Nat) := [(0x145249492,1),(0x14524a492,0),(0x14524a494,0),(0x4524a494,0),(0x4528a494,0),(0x4528a514,0),(0x4128a514,0),(0x4224a514,0),(0x4424a494,0),(0x524a494,0)]
private def orbits6 : List (Nat × Nat) := [(0x555555aaa,0),(0x155555aaa,0),(0x145555aaa,0),(0x255555aaa,0),(0x149555aaa,0),(0x249555aaa,0),(0x151555aaa,0),(0x145455aaa,0),(0x149455aaa,0),(0x145451aaa,0),(0x55555aaa,0),(0x45555aaa,0),(0x49555aaa,0),(0x45455aaa,0),(0x41555aaa,0),(0x55556aaaa,0),(0x15556aaaa,0),(0x15156aaaa,0),(0x5556aaaa,0),(0x14a555aaa,0),(0x155568aaa,0),(0x14a455aaa,0),(0x4a555aaa,0),(0x152555aaa,0),(0x145495aaa,0),(0x252555aaa,0),(0x149495aaa,0),(0x149515aaa,0),(0x145452aaa,0),(0x52555aaa,0),(0x45495aaa,0),(0x15256aaaa,0),(0x1495558aa,0),(0x152495aaa,0),(0x145492aaa,0),(0x1494558aa,0),(0x495558aa,0),(0x14a515aaa,0),(0x55562aaa,0),(0x14a4558aa,0),(0x4a5558aa,0),(0x1494958aa,0),(0x42555aaa,0),(0x151515aaa,0),(0x145454aaa,0),(0x149454aaa,0),(0x54555aaa,0),(0x45515aaa,0),(0x49515aaa,0),(0x45454aaa,0),(0x41515aaa,0),(0x15152aaaa,0),(0x5456aaaa,0),(0x14a454aaa,0),(0x4a515aaa,0),(0x149494aaa,0),(0x52515aaa,0),(0x45494aaa,0),(0x152555a2a,0),(0x1495158aa,0),(0x152495a2a,0),(0x1494548aa,0),(0x495158aa,0),(0x54562aaa,0),(0x14a455a2a,0),(0x14a4548aa,0),(0x4a5158aa,0),(0x149495a2a,0),(0x1494948aa,0),(0x145492a2a,0),(0x145495a2a,0),(0x145452a2a,0),(0x4a55592a,0),(0x4a555a2a,0),(0x4a5558a8,0),(0x42515aaa,0),(0x45495a2a,0),(0x54515aaa,0),(0x45514aaa,0),(0x49514aaa,0),(0x41514aaa,0),(0x495148aa,0),(0x145492a28,0),(0x25255592a,0),(0x14949592a,0),(0x24949592a,0),(0x14945292a,0),(0x4949592a,0),(0x52564aaa,0),(0x4a49592a,0),(0x14949292a,0),(0x4a51592a,0),(0x45494a2a,0),(0x4949492a,0),(0x1494948a8,0),(0x149492928,0),(0x4a495928,0),(0x249492924,0),(0x44555aaa,0),(0x44455aaa,0),(0x44495aaa,0),(0x44454aaa,0),(0x4a515a2a,0),(0x14a4548a8,0),(0x4a5158a8,0),(0x42515a2a,0),(0x44495a2a,0),(0x48555aaa,0),(0x48515aaa,0),(0x485158aa,0),(0x4849592a,0),(0x44415aaa,0),(0x15555aaa,0),(0x5555aaa,0),(0x9555aaa,0),(0x5455aaa,0),(0x1555aaa,0),(0x5495aaa,0),(0x5454aaa,0),(0x1515aaa,0),(0x5495a2a,0),(0x949592a,0),(0x555aaa,0)]
private abbrev STn := SigTree.node
private abbrev STl := SigTree.leaf
private def tree3Lit : SigTree := (STn 0x41082104 STl STl)
private def tree4Lit : SigTree := (STn 0x4210528a (STn 0x4110428a (STn 0x114528a (STn 0x110528a (STn 0x14528a STl STl) STl) (STn 0x514528a STl STl)) (STn 0x4114528a (STn 0x4110528a STl STl) (STn 0x4210520a STl STl))) (STn 0x4514528a (STn 0x4414528a (STn 0x4214528a STl STl) (STn 0x4414a28a STl STl)) (STn 0x14514528a (STn 0x4514a28a STl STl) (STn 0x14514a28a STl STl))))
private def tree5Lit : SigTree := (STn 0x4528a494 (STn 0x4224a514 (STn 0x4128a514 (STn 0x524a494 STl STl) STl) (STn 0x4524a494 (STn 0x4424a494 STl STl) STl)) (STn 0x14524a492 (STn 0x145249492 (STn 0x4528a514 STl STl) STl) (STn 0x14524a494 STl STl)))
private def tree6Lit : SigTree := (STn 0x54562aaa (STn 0x45515aaa (STn 0x42515aaa (STn 0x5555aaa (STn 0x5454aaa (STn 0x1515aaa (STn 0x555aaa STl STl) (STn 0x1555aaa STl STl)) (STn 0x5495a2a (STn 0x5455aaa STl STl) (STn 0x5495aaa STl STl))) (STn 0x41514aaa (STn 0x9555aaa (STn 0x949592a STl STl) (STn 0x15555aaa STl STl)) (STn 0x41555aaa (STn 0x41515aaa STl STl) (STn 0x42515a2a STl STl)))) (STn 0x45454aaa (STn 0x44455aaa (STn 0x44415aaa (STn 0x42555aaa STl STl) (STn 0x44454aaa STl STl)) (STn 0x44495aaa (STn 0x44495a2a STl STl) (STn 0x44555aaa STl STl))) (STn 0x45495a2a (STn 0x45494a2a (STn 0x45455aaa STl STl) (STn 0x45494aaa STl STl)) (STn 0x45514aaa (STn 0x45495aaa STl STl) STl)))) (STn 0x4a5158a8 (STn 0x495148aa (STn 0x48515aaa (STn 0x4849592a (STn 0x45555aaa STl STl) (STn 0x485158aa STl STl)) (STn 0x4949492a (STn 0x48555aaa STl STl) (STn 0x4949592a STl STl))) (STn 0x495558aa (STn 0x495158aa (STn 0x49514aaa STl STl) (STn 0x49515aaa STl STl)) (STn 0x4a495928 (STn 0x49555aaa STl STl) (STn 0x4a49592a STl STl)))) (STn 0x4a555a2a (STn 0x4a515aaa (STn 0x4a51592a (STn 0x4a5158aa STl STl) (STn 0x4a515a2a STl STl)) (STn 0x4a5558aa (STn 0x4a5558a8 STl STl) (STn 0x4a55592a STl STl))) (STn 0x52564aaa (STn 0x52515aaa (STn 0x4a555aaa STl STl) (STn 0x52555aaa STl STl)) (STn 0x54555aaa (STn 0x54515aaa STl STl) STl))))) (STn 0x149515aaa (STn 0x14945292a (STn 0x145454aaa (STn 0x5556aaaa (STn 0x55555aaa (STn 0x5456aaaa STl STl) (STn 0x55562aaa STl STl)) (STn 0x145452a2a (STn 0x145451aaa STl STl) (STn 0x145452aaa STl STl))) (STn 0x145492aaa (STn 0x145492a28 (STn 0x145455aaa STl STl) (STn 0x145492a2a STl STl)) (STn 0x145495aaa (STn 0x145495a2a STl STl) (STn 0x145555aaa STl STl)))) (STn 0x1494948aa (STn 0x149455aaa (STn 0x149454aaa (STn 0x1494548aa STl STl) (STn 0x1494558aa STl STl)) (STn 0x14949292a (STn 0x149492928 STl STl) (STn 0x1494948a8 STl STl))) (STn 0x149495a2a (STn 0x1494958aa (STn 0x149494aaa STl STl) (STn 0x14949592a STl STl)) (STn 0x1495158aa (STn 0x149495aaa STl STl) STl)))) (STn 0x152495aaa (STn 0x14a455aaa (STn 0x14a4548aa (STn 0x149555aaa (STn 0x1495558aa STl STl) (STn 0x14a4548a8 STl STl)) (STn 0x14a4558aa (STn 0x14a454aaa STl STl) (STn 0x14a455a2a STl STl))) (STn 0x15152aaaa (STn 0x14a555aaa (STn 0x14a515aaa STl STl) (STn 0x151515aaa STl STl)) (STn 0x15156aaaa (STn 0x151555aaa STl STl) (STn 0x152495a2a STl STl)))) (STn 0x24949592a (STn 0x155555aaa (STn 0x152555aaa (STn 0x152555a2a STl STl) (STn 0x15256aaaa STl STl)) (STn 0x15556aaaa (STn 0x155568aaa STl STl) (STn 0x249492924 STl STl))) (STn 0x255555aaa (STn 0x25255592a (STn 0x249555aaa STl STl) (STn 0x252555aaa STl STl)) (STn 0x55556aaaa (STn 0x555555aaa STl STl) STl))))))
private def c4HiSplitScript : List Nat := [23,24,24,24,24,6,2058,2570,3082,3594,2124,6220,369,369,6,2124,369,24,24,24,24,24,6,2124,369,6,2124,369,24,24,24,24,24,24,24,24]
private def c4HiLeaves : List State := [⟨4,0x100100100100500a0050fa,0x80140120110508004002001000a10500af05,0x8100810000003f33f3,0xc0cc0c,0xdb6,0xdb6db6db6,0x810080000000000032,0x1000000001001,0x1001001000000000000000000000000e00,0x5000000000000000101000104,0x248000003,0,[(0,9,1),(0,10,4),(0,11,5)]⟩,⟨4,0x100100100100500a0050fa,0x80140130130108004002001000a00500af05,0x8100410000003f33f3,0xc0cc0c,0xdb6,0xdb6db6db6,0x810000000000002032,0x41000000000001,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,1),(0,10,4),(0,11,5)]⟩,⟨4,0x100100100100500a0050fa,0x80140130130108004002001000a00500af05,0x8020410000003f33f3,0xc0cc0c,0xdb6,0xdb6db6db6,0x802000000000010032,0x41000000000001,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,4),(0,10,1),(0,11,5)]⟩,⟨4,0x100100100100500a0050fa,0x80140120110508004002001000a10500af05,0x8020500000003f33f3,0xc0cc0c,0xdb6,0xdb6db6db6,0x802040000000000023,0x10000000010010,0x1001001000000000000000000000000e00,0x5000000000000000101000104,0x248000003,0,[(0,9,0),(0,10,1),(0,11,5)]⟩,⟨4,0x3400000000000100180180100580a0050fa,0x80b40130130108004002001080a00580af05,0xb0241030c32c3f33f3,0xc0cc0c,0xa0024adb6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x11400000080000100100180100580a0050fa,0x8eb40130130188084082001080a00580af05,0xb0241030c32c3f33f3,0xc0cc0c,0xa0024adb6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x41480000000000100100180100580a0050fa,0xbeb401b01b0188084082001080a00580af05,0xb0241030c32c3f33f3,0xc0cc0c,0xa0024adb6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x10400000080000100100100100580a0050fa,0x8fb40130130188084082081080a00580af05,0xb0241030c30c3f33f3,0xc0cc0c,0xa00249db6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x40480000000000100100100100580a0050fa,0xbfb401b01b0188084082081080a00580af05,0xb0241030c30c3f33f3,0xc0cc0c,0xa00249db6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x7000000000000180180180100500a0050fa,0x80f40130130108004002001080a80580af05,0xb0241030cb2c3f33f3,0xc0cc0c,0xa00252db6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x13000000080000100180180100500a0050fa,0x8cf40130130188084002001080a80580af05,0xb0241030cb2c3f33f3,0xc0cc0c,0xa00252db6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x43080000000000100180180100500a0050fa,0xbcf401b01b0188084002001080a80580af05,0xb0241030cb2c3f33f3,0xc0cc0c,0xa00252db6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x11000000080000100100180100500a0050fa,0x8ef40130130188084082001080a80580af05,0xb0241030c32c3f33f3,0xc0cc0c,0xa0024adb6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x41080000000000100100180100500a0050fa,0xbef401b01b0188084082001080a80580af05,0xb0241030c32c3f33f3,0xc0cc0c,0xa0024adb6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x10000000080000100100100100500a0050fa,0x8ff40130130188084082081080a80580af05,0xb0241030c30c3f33f3,0xc0cc0c,0xa00249db6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x40080000000000100100100100500a0050fa,0xbff401b01b0188084082081080a80580af05,0xb0241030c30c3f33f3,0xc0cc0c,0xa00249db6,0xdb6db6db6,0x802000000000001023,0x41000000000001c,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,0),(0,10,1),(0,11,5)]⟩,⟨4,0x100100100100500a0050fa,0x80140130130108004002001000a00500af05,0x814100000003f33f3,0xc0cc0c,0xdb6,0xdb6db6db6,0x81000000000020023,0x410000000000010,0x1001000000000000000000000001000c04,0x101201000000000000000000000300,0x240000043,0,[(0,2,5),(0,10,0),(0,11,1)]⟩
]
private lemma c4HiSplit_check :
    runStep (fun st => c4HiLeaves.any (. == st)) 200 (mkBase 4 orbit4HiSig 0) c4HiSplitScript = some [] := by decide +kernel
private lemma cov3_ok : cov3Aux tree3Lit 6 indep3I [] 0 0 0 = true := by decide +kernel
private lemma cov4_ok : cov4Aux tree4Lit 6 indep4I [] 0 0 0 0 = true := by decide +kernel
private lemma cov5_ok : cov5Aux tree5Lit 6 indep5I [] 0 0 0 0 0 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma cov6_ok : cov6Aux tree6Lit 6 indep6I [] 0 0 0 0 0 0 = true := by decide +kernel
end E19K6Cert
namespace E19K6Proof
open Finset E19QuadTight E19K6 E19K6Cert
open scoped Classical
private lemma tbsp {m k : Nat} (hk : m.testBit k = true) (j : Nat) : (m - 2 ^ k).testBit j = if j = k then false else m.testBit j := by
  have hle : 2 ^ k ≤ m := by
    by_contra! hlt
    have hf : m.testBit k = false := Nat.testBit_lt_two_pow hlt; rw [hf] at hk; exact Bool.noConfusion hk
  have hadd : (m - 2 ^ k) + 2 ^ k = m := Nat.sub_add_cancel hle
  have hdiv_eq : ∀ n, (m - 2 ^ k) / 2 ^ n = m / 2 ^ n - if n ≤ k then 2 ^ (k - n) else 0 := by
    intro n
    split_ifs with hnk
    . have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by rw [← Nat.pow_add, Nat.add_sub_of_le hnk]
      have h1 : m = (m - 2 ^ k) + 2 ^ n * 2 ^ (k - n) := by rw [← hpow, hadd]
      have h2 : m / 2 ^ n = (m - 2 ^ k) / 2 ^ n + 2 ^ (k - n) := by
        conv_lhs => rw [h1]
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2))]
      exact Nat.eq_sub_of_add_eq h2.symm
    . have hlt : k < n := by omega
      have hmod_ge : 2 ^ k ≤ m % 2 ^ n := by
        by_contra! hmlt
        have h1 : (m % 2 ^ n).testBit k = true := by rw [Nat.testBit_mod_two_pow, decide_eq_true hlt]; exact hk
        have hf : (m % 2 ^ n).testBit k = false := Nat.testBit_lt_two_pow hmlt; rw [hf] at h1; exact Bool.noConfusion h1
      have hq : m - 2 ^ k = (m % 2 ^ n - 2 ^ k) + 2 ^ n * (m / 2 ^ n) := by have hm := Nat.mod_add_div m (2 ^ n); omega
      rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)), Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt m (Nat.pow_pos (by omega : 0 < 2)))), zero_add, Nat.sub_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq j]
  by_cases hjk : j = k
  . subst hjk; rw [if_pos (le_refl j), if_pos rfl, Nat.sub_self, Nat.pow_zero]
    have h1 : m / 2 ^ j % 2 = 1 := of_decide_eq_true (by simpa [Nat.testBit_eq_decide_div_mod_eq] using hk)
    simp only [decide_eq_false_iff_not]; omega
  . rw [if_neg hjk]
    by_cases hle' : j ≤ k
    . rw [if_pos hle']
      have hlt : j < k := by omega
      have heven : 2 ∣ 2 ^ (k - j) := by
        have : k - j = (k - j - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      obtain ⟨t, ht⟩ := heven
      have hge : 2 ^ (k - j) ≤ m / 2 ^ j := by
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le hle']
        rw [hpow] at hle
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < 2))).mpr (by rw [mul_comm]; exact hle)
      rw [Nat.testBit_eq_decide_div_mod_eq]; rw [ht] at hge ⊢; have hsub := Nat.sub_add_cancel hge
      have hm : (m / 2 ^ j - 2 * t) % 2 = m / 2 ^ j % 2 := by omega
      rw [hm]
    . rw [if_neg hle', Nat.sub_zero, ← Nat.testBit_eq_decide_div_mod_eq]
private lemma tb1s (k j : Nat) : (1 <<< k).testBit j = decide (k = j) := by rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma bzs (m k : Nat) : ((m &&& (1 <<< k)) != 0) = m.testBit k := by
  rw [Nat.shiftLeft_eq, one_mul]
  by_cases h : m.testBit k = true
  . rw [h]; simp only [bne_iff_ne, ne_eq]; intro hz; have := congrArg (fun n => n.testBit k) hz; rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, h] at this; simp at this
  . have hf : m.testBit k = false := Bool.eq_false_iff.mpr h; rw [hf]; simp only [bne_eq_false_iff_eq]; apply Nat.eq_of_testBit_eq; intro x
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkx : k = x
    . subst hkx; simp [hf]
    . simp [hkx]
private lemma testBit_clrBit (m k j : Nat) : (if (m &&& (1 <<< k)) != 0 then m - (1 <<< k) else m).testBit j =
    if j = k then false else m.testBit j := by
  rw [bzs]
  by_cases h : m.testBit k = true
  . simp only [h, ↓reduceIte, Nat.shiftLeft_eq, one_mul]; exact tbsp h j
  . have hf : m.testBit k = false := Bool.eq_false_iff.mpr h; simp only [hf, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hjk
    . subst hjk; exact hf
    . rfl
private lemma g12l (m v : Nat) : get12 m v < 4096 := by
  unfold get12
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
private lemma g6l (m v : Nat) : get6 m v < 64 := by
  unfold get6
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
private lemma g3l (m v : Nat) : get3 m v < 8 := by
  unfold get3
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
private lemma testBit_get12 (m v j : Nat) : (get12 m v).testBit j = if j < 12 then m.testBit (v * 12 + j) else false := by
  unfold get12; rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (0xfff : Nat).testBit j = decide (j < 12) := by change (2 ^ 12 - 1 : Nat).testBit j = decide (j < 12); rw [Nat.testBit_two_pow_sub_one]
  rw [hmask]
  split_ifs with h <;> simp [h]
private lemma testBit_get6 (m v j : Nat) : (get6 m v).testBit j = if j < 6 then m.testBit (v * 6 + j) else false := by
  unfold get6; rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (0x3f : Nat).testBit j = decide (j < 6) := by change (2 ^ 6 - 1 : Nat).testBit j = decide (j < 6); rw [Nat.testBit_two_pow_sub_one]
  rw [hmask]
  split_ifs with h <;> simp [h]
private lemma testBit_get3 (m v j : Nat) : (get3 m v).testBit j = if j < 3 then m.testBit (v * 3 + j) else false := by
  unfold get3; rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (7 : Nat).testBit j = decide (j < 3) := by change (2 ^ 3 - 1 : Nat).testBit j = decide (j < 3); rw [Nat.testBit_two_pow_sub_one]
  rw [hmask]
  split_ifs with h <;> simp [h]
private lemma tb12 {m a b u v : Nat} (_ha : a < 12) (hb : b < 12) (_hu : u < 12) (hv : v < 12) : (get12 (or12 m a b) u).testBit v = ((get12 m u).testBit v || (decide (u = a /\ v = b) || decide (u = b /\ v = a))) := by
  rw [testBit_get12, testBit_get12, if_pos hv, if_pos hv]; unfold or12; rw [Nat.testBit_or, Nat.testBit_or, tb1s, tb1s]
  have h1 : (a * 12 + b = u * 12 + v) ↔ (u = a /\ v = b) := by omega
  have h2 : (b * 12 + a = u * 12 + v) ↔ (u = b /\ v = a) := by omega
  simp only [h1, h2, Bool.or_assoc]
private lemma tb6 {m a bits u j : Nat} (_ha : a < 12) (_hu : u < 12) (hj : j < 6) : (get6 (or6 m a bits) u).testBit j =
    if u = a then ((get6 m u).testBit j || bits.testBit j) else (get6 m u).testBit j := by
  rw [testBit_get6, testBit_get6, if_pos hj, if_pos hj]; unfold or6; rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hua : u = a
  . subst hua
    rw [if_pos rfl, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left, Nat.testBit_and]
    have h7 : (0x3f : Nat).testBit j = true := by change (2 ^ 6 - 1 : Nat).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
    rw [h7, Bool.and_true]
  . rw [if_neg hua]
    by_cases hge : a * 6 ≤ u * 6 + j
    . have hout : ¬ (u * 6 + j - a * 6 < 6) := by omega
      rw [decide_eq_true hge, Bool.true_and, Nat.testBit_and]
      have h7 : (0x3f : Nat).testBit (u * 6 + j - a * 6) = false := by change (2 ^ 6 - 1 : Nat).testBit _ = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hout
      rw [h7, Bool.and_false, Bool.or_false]
    . simp [hge]
private lemma get3_set3 {m a val v : Nat} (_ha : a < 12) (_hv : v < 12) : get3 (set3 m a val) v = if v = a then val &&& 7 else get3 m v := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 3
  . rw [testBit_get3, if_pos hj]; unfold set3
    have hsub_eq : ∀ k, (m - (((m >>> (a * 3)) &&& 7) <<< (a * 3))).testBit k =
        if a * 3 ≤ k /\ k < a * 3 + 3 then false else m.testBit k := by
      intro k; let sh := a * 3; let cur := (m >>> sh) &&& 7
      have hsh_eq : cur <<< sh = (m / 2 ^ sh % 8) * 2 ^ sh := by simp only [cur, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; change ((m / 2 ^ sh) &&& (2 ^ 3 - 1)) * 2 ^ sh = _; rw [Nat.and_two_pow_sub_one_eq_mod]
      have hdecomp : m - (cur <<< sh) = m % 2 ^ sh + (m / 2 ^ (sh + 3)) * 2 ^ (sh + 3) := by
        rw [hsh_eq]; have h1 := Nat.mod_add_div m (2 ^ sh); have h2 := Nat.mod_add_div (m / 2 ^ sh) 8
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
      . have hnot : ¬ (sh ≤ k /\ k < sh + 3) := by omega
        rw [if_neg hnot, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ (sh + 3) = 2 ^ k * 2 ^ (sh + 3 - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hrw : (m / 2 ^ (sh + 3)) * 2 ^ (sh + 3) = 2 ^ k * (2 ^ (sh + 3 - k) * (m / 2 ^ (sh + 3))) := by have := congrArg ((m / 2 ^ (sh + 3)) * ·) hpow; linarith
        rw [hrw, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2))]
        have heven : 2 ∣ 2 ^ (sh + 3 - k) := by
          have : sh + 3 - k = (sh + 2 - k) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        obtain ⟨t, ht⟩ := heven
        have h1 : (m % 2 ^ sh) / 2 ^ k % 2 = m / 2 ^ k % 2 := by
          have htb : (m % 2 ^ sh).testBit k = (decide (k < sh) && m.testBit k) := Nat.testBit_mod_two_pow m sh k; rw [decide_eq_true hk1, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at htb
          by_cases hodd : m / 2 ^ k % 2 = 1
          . rw [decide_eq_true hodd] at htb; rw [hodd]; exact of_decide_eq_true htb
          . rw [decide_eq_false hodd] at htb; have hf := of_decide_eq_false htb; omega
        rw [ht, mul_assoc]; have hm : (m % 2 ^ sh / 2 ^ k + 2 * (t * (m / 2 ^ (sh + 3)))) % 2 = m / 2 ^ k % 2 := by omega
        rw [hm]
      . by_cases hk2 : k < sh + 3
        . rw [if_pos ⟨by omega, hk2⟩, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ (sh + 3) = 2 ^ k * 2 ^ (sh + 3 - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          have hrw : (m / 2 ^ (sh + 3)) * 2 ^ (sh + 3) = 2 ^ k * (2 ^ (sh + 3 - k) * (m / 2 ^ (sh + 3))) := by have := congrArg ((m / 2 ^ (sh + 3)) * ·) hpow; linarith
          rw [hrw, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)), Nat.div_eq_of_lt (lt_of_lt_of_le hlt_low (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : sh ≤ k))), zero_add]
          have heven : 2 ∣ 2 ^ (sh + 3 - k) := by
            have : sh + 3 - k = (sh + 2 - k) + 1 := by omega
            rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
          obtain ⟨t, ht⟩ := heven; rw [ht, mul_assoc]; simp only [decide_eq_false_iff_not]; omega
        . have hnot : ¬ (sh ≤ k /\ k < sh + 3) := by omega
          rw [if_neg hnot, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ k = 2 ^ (sh + 3) * 2 ^ (k - (sh + 3)) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          have hlow_lt : m % 2 ^ sh < 2 ^ (sh + 3) :=
            lt_of_lt_of_le hlt_low (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : sh ≤ sh + 3))
          rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm (m / 2 ^ (sh + 3)), Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)), Nat.div_eq_of_lt hlow_lt, zero_add, Nat.div_div_eq_div_mul]
    rw [Nat.testBit_or, hsub_eq, Nat.testBit_shiftLeft]
    by_cases hva : v = a
    . subst hva
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩, Bool.false_or]
      have hge : v * 3 ≤ v * 3 + j := by omega
      have hsub : v * 3 + j - v * 3 = j := by omega
      rw [decide_eq_true hge, Bool.true_and, hsub]
    . rw [if_neg hva, if_neg (by omega), testBit_get3, if_pos hj]
      by_cases hge : a * 3 ≤ v * 3 + j
      . have hgt3 : ¬ (v * 3 + j - a * 3 < 3) := by omega
        rw [Nat.testBit_and]
        have h3 : (7 : Nat).testBit (v * 3 + j - a * 3) = false := by change (2 ^ 3 - 1 : Nat).testBit _ = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hgt3
        rw [h3, Bool.and_false, Bool.and_false, Bool.or_false]
      . simp [hge]
  . rw [testBit_get3, if_neg hj]
    split_ifs
    . rw [Nat.testBit_and]
      have h3 : (7 : Nat).testBit j = false := by change (2 ^ 3 - 1 : Nat).testBit _ = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hj
      rw [h3, Bool.and_false]
    . rw [testBit_get3, if_neg hj]
private lemma p6c {m : Nat} (hm : m < 64) : E19K6Cert.popc6 m = ((univ : Finset (Fin 6)).filter fun j => m.testBit j.val = true).card := by
  have hall : ∀ x : Fin 64, E19K6Cert.popc6 x.val =
      ((univ : Finset (Fin 6)).filter fun j => x.val.testBit j.val = true).card := by
    decide +kernel
  exact hall ⟨m, hm⟩
private lemma popc12_split {m : Nat} (hm : m < 4096) : E19K6Cert.popc12 m = E19K6Cert.popc6 (m % 64) + E19K6Cert.popc6 (m / 64) := by
  have h1 : ∀ a : Fin 64, ∀ b : Fin 64, E19K6Cert.popc12 (a.val + 64 * b.val) = E19K6Cert.popc6 a.val + E19K6Cert.popc6 b.val := by decide +kernel
  have hq : m % 64 + 64 * (m / 64) = m := Nat.mod_add_div m 64
  have ha : m % 64 < 64 := Nat.mod_lt m (by omega)
  have hb : m / 64 < 64 := by omega
  have h := h1 ⟨m % 64, ha⟩ ⟨m / 64, hb⟩; dsimp only at h; rwa [hq] at h
private lemma p12c {m : Nat} (hm : m < 4096) : E19K6Cert.popc12 m = ((univ : Finset (Fin 12)).filter fun j => m.testBit j.val = true).card := by
  rw [popc12_split hm, p6c (by omega), p6c (by omega)]
  let S0 := (univ : Finset (Fin 12)).filter fun j => j.val < 6 /\ m.testBit j.val = true
  let S1 := (univ : Finset (Fin 12)).filter fun j => 6 ≤ j.val /\ m.testBit j.val = true
  have hdisj : Disjoint S0 S1 := by rw [disjoint_left]; intro j hj0 hj1; have h1 := (mem_filter.mp hj0).2.1; have h2 := (mem_filter.mp hj1).2.1; omega
  have hun : S0 ∪ S1 = (univ : Finset (Fin 12)).filter fun j => m.testBit j.val = true := by ext j; simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]; by_cases h : j.val < 6 <;> simp [h, show 6 ≤ j.val ↔ ¬(j.val < 6) by omega]
  rw [← hun, card_union_of_disjoint hdisj]
  congr 1
  . refine card_bij (fun (j : Fin 6) _ => (⟨j.val, by have := j.isLt; omega⟩ : Fin 12)) ?_ ?_ ?_
    . intro j hj; have htb := (mem_filter.mp hj).2
      have hlt6 : j.val < 6 := by
        by_contra! hge
        have hf : (m % 64).testBit j.val = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt m (by omega)) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
        rw [hf] at htb; exact Bool.noConfusion htb
      have htb2 : m.testBit j.val = true := by change (m % 2 ^ 6).testBit j.val = true at htb; rw [Nat.testBit_mod_two_pow, decide_eq_true hlt6, Bool.true_and] at htb; exact htb
      exact mem_filter.mpr ⟨mem_univ _, by dsimp only; exact hlt6, by dsimp only; exact htb2⟩
    . intro a _ b _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    . intro j hj; obtain ⟨hlt6, htb⟩ := (mem_filter.mp hj).2
      refine ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext rfl⟩
      change (m % 2 ^ 6).testBit j.val = true; rw [Nat.testBit_mod_two_pow, decide_eq_true hlt6, Bool.true_and]; exact htb
  . refine card_bij (fun j _ => (⟨j.val % 6 + 6, by omega⟩ : Fin 12)) ?_ ?_ ?_
    . intro j hj; have htb := (mem_filter.mp hj).2
      have hlt6 : j.val < 6 := by
        by_contra! hge
        have hf : (m / 64).testBit j.val = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show m / 64 < 64 by omega) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
        rw [hf] at htb; exact Bool.noConfusion htb
      have htb2 : m.testBit (j.val + 6) = true := by change (m / 2 ^ 6).testBit j.val = true at htb; rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm] at htb; exact htb
      refine mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩
      simpa [Nat.mod_eq_of_lt hlt6] using htb2
    . intro a ha b hb h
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
      have hv := congrArg Fin.val h; dsimp only at hv; rw [Nat.mod_eq_of_lt ha6, Nat.mod_eq_of_lt hb6] at hv
      exact Fin.ext (by omega)
    . intro j hj; obtain ⟨hge6, htb⟩ := (mem_filter.mp hj).2; have hj12 := j.isLt
      refine ⟨⟨j.val - 6, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
      change (m / 2 ^ 6).testBit (j.val - 6) = true
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 6 + (j.val - 6) = j.val by omega]
      exact htb
private lemma tbc12 {m j : Nat} (hm : m < 4096) (hj : j < 12) : (0xfff - m).testBit j = !m.testBit j := by
  have hall6 : ∀ a : Fin 64, ∀ k : Fin 6, (63 - a.val).testBit k.val = !a.val.testBit k.val := by decide +kernel
  have hdecomp : 0xfff - m = (63 - m % 64) + 64 * (63 - m / 64) := by omega
  have hlo : 63 - m % 64 < 64 := by omega
  by_cases hj6 : j < 6
  . have h1 : (0xfff - m) % 2 ^ 6 = 63 - m % 64 := by
      rw [hdecomp]; change ((63 - m % 64) + 2 ^ 6 * (63 - m / 64)) % 2 ^ 6 = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have h2 : (0xfff - m).testBit j = (63 - m % 64).testBit j := by have := Nat.testBit_mod_two_pow (0xfff - m) 6 j; rw [decide_eq_true hj6, Bool.true_and, h1] at this; exact this.symm
    have h3 : m.testBit j = (m % 64).testBit j := by have := Nat.testBit_mod_two_pow m 6 j; rw [decide_eq_true hj6, Bool.true_and] at this; exact this.symm
    rw [h2, h3]
    exact hall6 ⟨m % 64, Nat.mod_lt m (by omega)⟩ ⟨j, hj6⟩
  . have h1 : (0xfff - m) / 2 ^ 6 = 63 - m / 64 := by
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
private lemma tbc6 {m j : Nat} (hm : m < 64) (hj : j < 6) : (0x3f - m).testBit j = !m.testBit j := by
  have hall : ∀ x : Fin 64, ∀ k : Fin 6, (0x3f - x.val).testBit k.val = !x.val.testBit k.val := by decide +kernel
  exact hall ⟨m, hm⟩ ⟨j, hj⟩
private lemma sl4k (m : Nat) : 0xfff - m < 4096 := by omega
private lemma sl64 (m : Nat) : 0x3f - m < 64 := by omega
private lemma al4k {a b : Nat} (hb : b < 4096) : (a &&& b) < 4096 :=
  lt_of_le_of_lt Nat.and_le_right hb
private lemma al64 {a b : Nat} (hb : b < 64) : (a &&& b) < 64 :=
  lt_of_le_of_lt Nat.and_le_right hb
private lemma ol4k {a b : Nat} (ha : a < 4096) (hb : b < 4096) : (a ||| b) < 4096 :=
  Nat.or_lt_two_pow (n := 12) ha hb
private lemma ol64 {a b : Nat} (ha : a < 64) (hb : b < 64) : (a ||| b) < 64 :=
  Nat.or_lt_two_pow (n := 6) ha hb
private lemma testBit_orMaskRYes {rYes v mask u w : Nat} (hv : v < 12) (hu : u < 12) (hw : w < 12) : (get12 (orMaskRYes rYes v mask) u).testBit w = ((get12 rYes u).testBit w || ((decide (u = v) && mask.testBit w) || (decide (w = v) && mask.testBit u))) := by
  unfold orMaskRYes
  suffices h : ∀ (n : Nat) (_hn : n ≤ 12) (acc : Nat), (get12 (orMaskRYes.go v mask n acc) u).testBit w =
      ((get12 acc u).testBit w || ((decide (u = v) && decide (w < n) && mask.testBit w) || (decide (w = v) && decide (u < n) && mask.testBit u))) by
    have h12 := h 12 (le_refl 12) rYes; simp only [hu, hw, decide_true, Bool.and_true] at h12; exact h12
  intro n
  induction n with
  | zero => intro _ acc; simp [orMaskRYes.go]
  | succ n ih =>
    intro hn acc; unfold orMaskRYes.go
    rw [ih (by omega), bzs]
    have hlw : decide (w < n + 1) = (decide (w < n) || decide (w = n)) := by by_cases h1 : w < n <;> by_cases h2 : w = n <;> simp [h1, h2] <;> omega
    have hlu : decide (u < n + 1) = (decide (u < n) || decide (u = n)) := by by_cases h1 : u < n <;> by_cases h2 : u = n <;> simp [h1, h2] <;> omega
    by_cases hm : mask.testBit n = true
    . simp only [hm, ↓reduceIte, tb12 hv (show n < 12 by omega) hu hw]
      have hmw : (decide (w < n + 1) && mask.testBit w) = (decide (w < n) && mask.testBit w || decide (w = n)) := by
        by_cases h1 : w = n
        . subst h1; simp [hm]
        . have : (w < n + 1) ↔ (w < n) := by omega
          simp [this, h1]
      have hmu : (decide (u < n + 1) && mask.testBit u) = (decide (u < n) && mask.testBit u || decide (u = n)) := by
        by_cases h1 : u = n
        . subst h1; simp [hm]
        . have : (u < n + 1) ↔ (u < n) := by omega
          simp [this, h1]
      have hd1 : decide (u = v /\ w = n) = (decide (u = v) && decide (w = n)) := by simp
      have hd2 : decide (u = n /\ w = v) = (decide (w = v) && decide (u = n)) := by by_cases a : u = n <;> by_cases b : w = v <;> simp [a, b]
      simp only [Bool.and_assoc, hmw, hmu, hd1, hd2]
      cases (get12 acc u).testBit w <;> cases decide (u = v) <;> cases decide (w = v) <;>
        cases (decide (w < n) && mask.testBit w) <;> cases (decide (u < n) && mask.testBit u) <;>
        cases decide (w = n) <;> cases decide (u = n) <;> rfl
    . have hmf : mask.testBit n = false := Bool.eq_false_iff.mpr hm; simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      have hlw' : (decide (w < n) && mask.testBit w) = (decide (w < n + 1) && mask.testBit w) := by
        by_cases hwn : w = n
        . subst hwn; simp [hmf]
        . have : (w < n) ↔ (w < n + 1) := by omega
          simp [this]
      have hlu' : (decide (u < n) && mask.testBit u) = (decide (u < n + 1) && mask.testBit u) := by
        by_cases hun : u = n
        . subst hun; simp [hmf]
        . have : (u < n) ↔ (u < n + 1) := by omega
          simp [this]
      simp only [Bool.and_assoc, hlw', hlu']
open Finset E19QuadTight E19K6 E19K6Cert
open scoped Classical
private lemma testBit_sub_of_and_eq_64 {a b : Nat} (ha : a < 64) (hb : b < 64) (h : (a &&& b) = b) (j : Nat) (hj : j < 6) : (a - b).testBit j = (a.testBit j && !b.testBit j) := by
  have hall : ∀ (x y : Fin 64), (x.val &&& y.val) = y.val -> ∀ k : Fin 6, (x.val - y.val).testBit k.val = (x.val.testBit k.val && !y.val.testBit k.val) := by decide +kernel
  exact hall ⟨a, ha⟩ ⟨b, hb⟩ h ⟨j, hj⟩
private lemma popc6_or_bit {m j : Nat} (hm : m < 64) (hj : j < 6) (h0 : m.testBit j = false) : popc6 (m ||| (1 <<< j)) = popc6 m + 1 := by
  have hall : ∀ (x : Fin 64) (k : Fin 6), x.val.testBit k.val = false -> popc6 (x.val ||| (1 <<< k.val)) = popc6 x.val + 1 := by decide +kernel
  exact hall ⟨m, hm⟩ ⟨j, hj⟩ h0
private lemma testBit_mkMustD9 (s : State) (v : Nat) (hv : v < 12) : (mkMustD9 s).testBit v =
      decide (get3 s.rdLo v + popc6 (get6 s.uYes v) ≥ 10 \/ get3 s.rdLo v + max (get3 s.acCnt v) (if 2 * popc6 (get6 s.uYes v) + get3 s.rdLo v > 11 then 2 * popc6 (get6 s.uYes v) + get3 s.rdLo v - 11 else 0) ≥ 9) := by
  have hgo : ∀ (k acc : Nat), (mkMustD9.go s k acc).testBit v =
      (acc.testBit v || decide (v < k /\ (get3 s.rdLo v + popc6 (get6 s.uYes v) ≥ 10 \/ get3 s.rdLo v + max (get3 s.acCnt v) (if 2 * popc6 (get6 s.uYes v) + get3 s.rdLo v > 11 then 2 * popc6 (get6 s.uYes v) + get3 s.rdLo v - 11 else 0) ≥ 9))) := by
    intro k
    induction k with
    | zero => intro acc; simp [mkMustD9.go]
    | succ k ih =>
      intro acc; unfold mkMustD9.go; dsimp only; rw [ih]; set need := if 2 * popc6 (get6 s.uYes k) + get3 s.rdLo k > 11 then 2 * popc6 (get6 s.uYes k) + get3 s.rdLo k - 11 else 0
      by_cases hc : (decide (get3 s.rdLo k + popc6 (get6 s.uYes k) ≥ 10) || decide (get3 s.rdLo k + max (get3 s.acCnt k) need ≥ 9)) = true
      . rw [if_pos hc, Nat.testBit_or, tb1s]; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        by_cases hvk : v = k
        . subst hvk; simp [hc, need]
        . have : (v < k + 1) ↔ (v < k) := by omega
          simp [Ne.symm hvk, this]
      . rw [if_neg hc]; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
        by_cases hvk : v = k
        . subst hvk; simp [hc.1, hc.2, need]
        . have : (v < k + 1) ↔ (v < k) := by omega
          simp [this]
  unfold mkMustD9; rw [hgo 12 0, Nat.zero_testBit, Bool.false_or]; simp [hv]
private lemma mkMustD9_lt (s : State) : mkMustD9 s < 4096 := by
  have hgo : ∀ (k acc : Nat), k ≤ 12 -> acc < 4096 -> mkMustD9.go s k acc < 4096 := by
    intro k
    induction k with
    | zero => intro acc _ h; exact h
    | succ k ih =>
      intro acc hk hacc; unfold mkMustD9.go; dsimp only
      apply ih _ (by omega)
      split_ifs <;> first
        | exact hacc
        | (refine ol4k hacc ?_; rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 11)).trans_lt (by decide))
  exact hgo 12 0 (le_refl 12) (by omega)
private lemma sumRdUy_eq (s : State) : sumRdUy s = ∑ v : Fin 12, (get3 s.rdLo v.val + popc6 (get6 s.uYes v.val)) := by
  have hgo : ∀ (k acc : Nat) (hk : k ≤ 12), sumRdUy.go s k acc = acc + ∑ v ∈ univ.filter (fun v : Fin 12 => v.val < k), (get3 s.rdLo v.val + popc6 (get6 s.uYes v.val)) := by
    intro k
    induction k with
    | zero =>
      intro acc _; unfold sumRdUy.go
      have hemp : univ.filter (fun v : Fin 12 => v.val < 0) = ∅ := by ext x; simp
      rw [hemp, sum_empty, add_zero]
    | succ k ih =>
      intro acc hk; unfold sumRdUy.go
      rw [ih _ (by omega)]
      have hsplit : univ.filter (fun v : Fin 12 => v.val < k + 1) =
          insert ⟨k, hk⟩ (univ.filter (fun v : Fin 12 => v.val < k)) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hnot : (⟨k, hk⟩ : Fin 12) ∉ univ.filter (fun v : Fin 12 => v.val < k) := by simp
      rw [hsplit, sum_insert hnot]; dsimp only; omega
  unfold sumRdUy; rw [hgo 12 0 (le_refl 12), zero_add]
  have hun : univ.filter (fun v : Fin 12 => v.val < 12) = univ := by ext v; simp
  rw [hun]
private lemma ctz12_spec {m : Nat} (hm : m < 4096) (hne : m ≠ 0) : ctz12 m < 12 /\ m.testBit (ctz12 m) = true := by
  have hgo : ∀ (rem i : Nat), rem + i = 12 -> (∃ j, i ≤ j /\ j < 12 /\ m.testBit j = true) -> ctz12.go m rem i < 12 /\ m.testBit (ctz12.go m rem i) = true := by
    intro rem
    induction rem with
    | zero => intro i hi ⟨j, hj1, hj2, _⟩; omega
    | succ rem ih =>
      intro i hi ⟨j, hj1, hj2, hjb⟩; unfold ctz12.go; rw [bzs]
      by_cases hit : m.testBit i = true
      . rw [if_pos hit]; exact ⟨by omega, hit⟩
      . rw [if_neg hit]
        have hne_ij : j ≠ i := fun h => hit (h ▸ hjb)
        exact ih (i + 1) (by omega) ⟨j, by omega, hj2, hjb⟩
  apply hgo 12 0 (by omega)
  by_contra! hall
  apply hne
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.zero_testBit]
  by_cases hj : j < 12
  . exact Bool.eq_false_iff.mpr (hall j (Nat.zero_le j) hj)
  . have h12 : 12 ≤ j := Nat.not_lt.mp hj
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show m < 2 ^ 12 by omega) (Nat.pow_le_pow_right (by omega) h12))
private lemma ctz6_spec {m : Nat} (hm : m < 64) (hne : m ≠ 0) : ctz6 m < 6 /\ m.testBit (ctz6 m) = true := by
  have hall : ∀ x : Fin 64, x.val ≠ 0 -> ctz6 x.val < 6 /\ x.val.testBit (ctz6 x.val) = true := by decide +kernel
  exact hall ⟨m, hm⟩ hne
private lemma hasCycEdge_4_iff {T : Nat} (hT : T < 16) : hasCycEdge 4 T = true ↔ ∃ k : Fin 4, T.testBit k.val = true /\ T.testBit ((k.val + 1) % 4) = true := by
  have hall : ∀ x : Fin 16, (hasCycEdge 4 x.val = true) ↔ ∃ k : Fin 4, x.val.testBit k.val = true /\ x.val.testBit ((k.val + 1) % 4) = true := by decide +kernel
  exact hall ⟨T, hT⟩
private lemma hasCycEdge_5_iff {T : Nat} (hT : T < 32) : hasCycEdge 5 T = true ↔ ∃ k : Fin 5, T.testBit k.val = true /\ T.testBit ((k.val + 1) % 5) = true := by
  have hall : ∀ x : Fin 32, (hasCycEdge 5 x.val = true) ↔ ∃ k : Fin 5, x.val.testBit k.val = true /\ x.val.testBit ((k.val + 1) % 5) = true := by decide +kernel
  exact hall ⟨T, hT⟩
private lemma hasCycEdge_6_iff {T : Nat} (hT : T < 64) : hasCycEdge 6 T = true ↔ ∃ k : Fin 6, T.testBit k.val = true /\ T.testBit ((k.val + 1) % 6) = true := by
  have hall : ∀ x : Fin 64, (hasCycEdge 6 x.val = true) ↔ ∃ k : Fin 6, x.val.testBit k.val = true /\ x.val.testBit ((k.val + 1) % 6) = true := by decide +kernel
  exact hall ⟨T, hT⟩
private lemma rdeg_add_used_le_ten {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A) (v : V) :
    rdeg M A v + (used c A v).card ≤ 10 := by
  have h1 := residual_split hA v; have h2 := used_card hc hA v; have h3 := d_bound_quad hM v; have h4 := pd_le_nine hM v; omega
private lemma rdeg_add_used_le_nine_of_pd_le_eight {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A) {v : V} (hp : pd M v ≤ 8) :
    rdeg M A v + (used c A v).card ≤ 9 := by
  have h1 := residual_split hA v; have h2 := used_card hc hA v; have h3 := d_bound_quad hM v; omega
private lemma pd_eq_nine_of_rdeg_add_used_ge_ten {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A) {v : V}
    (hge : 10 ≤ rdeg M A v + (used c A v).card) : pd M v = 9 := by
  have h1 := pd_le_nine hM v
  by_contra hne
  have := rdeg_add_used_le_nine_of_pd_le_eight hM hc hA (by omega : pd M v ≤ 8)
  omega
private lemma inter_used_add_rdeg_le_cap {L M : S} (_hM : QuadCore L M)
    {c : Paint M 6} (_hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D -> phi M A ≤ phi M D)
    {u v : V} (he : ({u, v} : B) ∈ remaining M A)
    {cu cv : Nat}
    (hcu : rdeg M A u + (used c A u).card ≤ cu)
    (hcv : rdeg M A v + (used c A v).card ≤ cv) :
    (used c A u ∩ used c A v).card + rdeg M A u + rdeg M A v ≤ cu + cv - 6 := by
  have hun : (used c A u ∪ used c A v).card = 6 := by
    have hEq : used c A u ∪ used c A v = univ := by
      apply eq_univ_of_forall; intro j
      by_contra hnj
      rw [mem_union, not_or] at hnj
      exact disjoint_left.mp (free_disj_of_rem hA hmin he)
        (mem_sdiff.mpr ⟨mem_univ j, hnj.1⟩) (mem_sdiff.mpr ⟨mem_univ j, hnj.2⟩)
    rw [hEq, card_univ, Fintype.card_fin]
  have hui := card_union_add_card_inter (used c A u) (used c A v); omega
private lemma ac_ge_of_rdeg_used_pd9 {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A) (v : V) :
    2 * (used c A v).card + rdeg M A v ≤ 11 + ac A v := by
  have h1 := residual_split hA v; have h2 := used_card hc hA v; have h3 := d_bound_quad hM v; omega
private structure Snd {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) (m : Nat) (hm : 3 ≤ m /\ m ≤ 6)
    (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign) (s : State) : Prop where
  hA : Valid c A
  hmin2 : ∀ D, Valid c D -> phi2 M A ≤ phi2 M D
  hr6 : ∀ x, rdeg M A x ≤ 6
  hno3 : 4 ≤ m -> ∀ g : Fin 3 -> V, ¬ IsChordlessCycle M A 3 g
  hs_m : s.m = m
  hrYes : ∀ u v : Fin 12, (get12 s.rYes u.val).testBit v.val = true -> ({vmap u, vmap v} : B) ∈ remaining M A
  hrNo : ∀ u v : Fin 12, (get12 s.rNo u.val).testBit v.val = true -> ({vmap u, vmap v} : B) ∉ remaining M A
  hrYes_sym : ∀ u v : Fin 12, (get12 s.rYes u.val).testBit v.val = (get12 s.rYes v.val).testBit u.val
  hrNo_sym : ∀ u v : Fin 12, (get12 s.rNo u.val).testBit v.val = (get12 s.rNo v.val).testBit u.val
  hrNo_diag : ∀ v : Fin 12, (get12 s.rNo v.val).testBit v.val = true
  huYes : ∀ (v : Fin 12) (j : Fin 6), (get6 s.uYes v.val).testBit j.val = true -> cmap j ∈ used c A (vmap v)
  huNo : ∀ (v : Fin 12) (j : Fin 6), (get6 s.uNo v.val).testBit j.val = true -> cmap j ∉ used c A (vmap v)
  hrdLo : ∀ v : Fin 12, get3 s.rdLo v.val ≤ rdeg M A (vmap v)
  hrdHi : ∀ v : Fin 12, rdeg M A (vmap v) ≤ get3 s.rdHi v.val
  hrdHi_le6 : ∀ v : Fin 12, get3 s.rdHi v.val ≤ 6
  haMask : ∀ (v : Fin 12) (j : Fin 6), (get6 s.aMask v.val).testBit j.val = true -> cmap j ∈ pc A (vmap v)
  haMask_edge : ∀ (v : Fin 12) (j : Fin 6), (get6 s.aMask v.val).testBit j.val = true -> ∃ u : Fin 12, (get6 s.aMask u.val).testBit j.val = true /\ (get12 s.aNbr v.val).testBit u.val = true /\ (({vmap v, vmap u} : B), cmap j) ∈ A
  haNo : ∀ (v : Fin 12) (j : Fin 6), (get6 s.aNo v.val).testBit j.val = true -> cmap j ∉ pc A (vmap v)
  haNbr : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true -> ({vmap u, vmap v} : B) ∈ A.image Prod.fst
  haNbr_aMask : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true -> ∃ j : Fin 6, (get6 s.aMask u.val).testBit j.val = true /\ (({vmap u, vmap v} : B), cmap j) ∈ A
  haNbr_sym : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = (get12 s.aNbr v.val).testBit u.val
  haForb : ∀ u v : Fin 12, (get12 s.aForb u.val).testBit v.val = true -> ({vmap u, vmap v} : B) ∉ A.image Prod.fst
  haForb_sym : ∀ u v : Fin 12, (get12 s.aForb u.val).testBit v.val = (get12 s.aForb v.val).testBit u.val
  hacCnt_eq : ∀ v : Fin 12, get3 s.acCnt v.val = popc6 (get6 s.aMask v.val)
  hcap8 : ∀ v : Fin 12, s.cap8.testBit v.val = true -> pd M (vmap v) ≤ 8
  haEdges : ∀ e ∈ s.aEdges, ∃ hu : e.1 < 12, ∃ hv : e.2.1 < 12, ∃ hc' : e.2.2 < 6, ({vmap ⟨e.1, hu⟩, vmap ⟨e.2.1, hv⟩}, cmap ⟨e.2.2, hc'⟩) ∈ A /\ (get12 s.aNbr e.1).testBit e.2.1 = true /\ (get6 s.aMask e.1).testBit e.2.2 = true /\ (get6 s.aMask e.2.1).testBit e.2.2 = true
  haEdges_nodup : (s.aEdges.map (fun e =>
    if h : e.1 < 12 /\ e.2.1 < 12 /\ e.2.2 < 6 then
      (({vmap ⟨e.1, h.1⟩, vmap ⟨e.2.1, h.2.1⟩} : B), cmap ⟨e.2.2, h.2.2⟩)
    else (∅, cmap 0))).Nodup
  hcyc_edge : ∀ k : Fin 12, k.val < m -> ({vmap k, vmap ⟨(k.val + 1) % m, by have := Nat.mod_lt (k.val + 1) (by omega : 0 < m); omega⟩} : B) ∈ remaining M A
  hcyc_rdeg : ∀ k : Fin 12, k.val < m -> rdeg M A (vmap k) = 6
  hcyc_out : ∑ w ∈ (univ : Finset (Fin 12)).filter (fun w => m ≤ w.val), ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card = 4 * m
private lemma Snd.hmin {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) :
    ∀ D, Valid c D -> phi M A ≤ phi M D :=
  fun D hD => phi_le_of_phi2_le (hs.hmin2 D hD)
private lemma Snd.hacCnt {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (v : Fin 12) :
    get3 s.acCnt v.val ≤ ac A (vmap v) := by
  rw [hs.hacCnt_eq v, p6c (g6l s.aMask v.val)]
  have hpc_card : (pc A (vmap v)).card = ac A (vmap v) := by
    unfold pc
    exact card_image_of_injOn fun a ha b hb he => by
      by_contra hn
      exact disjoint_left.mp ((hs.hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [← hpc_card]
  have hsub : (univ.filter fun j : Fin 6 => (get6 s.aMask v.val).testBit j.val = true).image cmap ⊆
      pc A (vmap v) := by
    intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hs.haMask v j (mem_filter.mp hj).2
  calc _ = ((univ.filter fun j : Fin 6 => (get6 s.aMask v.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (pc A (vmap v)).card := card_le_card hsub
private lemma Snd.sumCap_bound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (v : Fin 12) :
    rdeg M A (vmap v) + (used c A (vmap v)).card ≤ sumCap s v.val := by
  unfold sumCap; rw [bzs]
  split_ifs with h
  . exact rdeg_add_used_le_nine_of_pd_le_eight hM hc hs.hA (hs.hcap8 v h)
  . exact rdeg_add_used_le_ten hM hc hs.hA (vmap v)
private lemma Snd.pdMax_bound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (v : Fin 12) :
    pd M (vmap v) ≤ pdMax s v.val := by
  unfold pdMax; rw [bzs]
  split_ifs with h
  . exact hs.hcap8 v h
  . exact pd_le_nine hM (vmap v)
private lemma Snd.ry_le_rdeg {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (a : Fin 12) :
    popc12 (get12 s.rYes a.val) ≤ rdeg M A (vmap a) := by
  rw [p12c (g12l s.rYes a.val)]
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  rw [rdeg, ← nb_card hrem2]
  have hsub : (univ.filter fun w : Fin 12 => (get12 s.rYes a.val).testBit w.val = true).image vmap ⊆
      nb (remaining M A) (vmap a) := by
    intro y hy; obtain ⟨w, hw, rfl⟩ := mem_image.mp hy; exact mem_nb.mpr (hs.hrYes a w (mem_filter.mp hw).2)
  calc _ = ((univ.filter fun w : Fin 12 => (get12 s.rYes a.val).testBit w.val = true).image vmap).card :=
        (card_image_of_injective _ vmap.injective).symm
    _ ≤ (nb (remaining M A) (vmap a)).card := card_le_card hsub
private lemma Snd.rdeg_le_twelve_sub_rn {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (a : Fin 12) :
    rdeg M A (vmap a) ≤ 12 - popc12 (get12 s.rNo a.val) := by
  rw [p12c (g12l s.rNo a.val)]
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  rw [rdeg, ← nb_card hrem2]
  let S_no : Finset V := (univ.filter fun w : Fin 12 => (get12 s.rNo a.val).testBit w.val = true).image vmap
  have hdisj : Disjoint (nb (remaining M A) (vmap a)) S_no := by rw [disjoint_left]; intro y hy hno; obtain ⟨w, hw, rfl⟩ := mem_image.mp hno; exact hs.hrNo a w (mem_filter.mp hw).2 (mem_nb.mp hy)
  have hcard := card_union_of_disjoint hdisj
  have hle : (nb (remaining M A) (vmap a) ∪ S_no).card ≤ 12 := by
    calc _ ≤ (univ : Finset V).card := card_le_univ _
      _ = 12 := by rw [card_univ, Fintype.card_fin]
  have hSno : S_no.card = (univ.filter fun w : Fin 12 => (get12 s.rNo a.val).testBit w.val = true).card :=
    card_image_of_injective _ vmap.injective
  omega
private lemma Snd.uy_le_used {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (a : Fin 12) :
    popc6 (get6 s.uYes a.val) ≤ (used c A (vmap a)).card := by
  rw [p6c (g6l s.uYes a.val)]
  have hsub : (univ.filter fun j : Fin 6 => (get6 s.uYes a.val).testBit j.val = true).image cmap ⊆
      used c A (vmap a) := by
    intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hs.huYes a j (mem_filter.mp hj).2
  calc _ = ((univ.filter fun j : Fin 6 => (get6 s.uYes a.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (used c A (vmap a)).card := card_le_card hsub
private lemma Snd.used_le_six_sub_un {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (a : Fin 12) :
    (used c A (vmap a)).card ≤ 6 - popc6 (get6 s.uNo a.val) := by
  rw [p6c (g6l s.uNo a.val)]
  let S_no : Finset I := (univ.filter fun j : Fin 6 => (get6 s.uNo a.val).testBit j.val = true).image cmap
  have hdisj : Disjoint (used c A (vmap a)) S_no := by rw [disjoint_left]; intro col hcol hno; obtain ⟨j, hj, rfl⟩ := mem_image.mp hno; exact hs.huNo a j (mem_filter.mp hj).2 hcol
  have hcard := card_union_of_disjoint hdisj
  have hle : (used c A (vmap a) ∪ S_no).card ≤ 6 := by
    calc _ ≤ (univ : Finset I).card := card_le_univ _
      _ = 6 := by rw [card_univ, Fintype.card_fin]
  have hSno : S_no.card = (univ.filter fun j : Fin 6 => (get6 s.uNo a.val).testBit j.val = true).card :=
    card_image_of_injective _ cmap.injective
  omega
private lemma Snd.tdLo_le_td {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (a : Fin 12) :
    popc6 (get6 s.uYes a.val &&& get6 s.aNo a.val) ≤ td M (vmap a) := by
  rw [p6c (al64 (g6l s.aNo a.val))]
  have hsub : (univ.filter fun j : Fin 6 => (get6 s.uYes a.val &&& get6 s.aNo a.val).testBit j.val = true).image cmap ⊆
      tc c (vmap a) := by
    intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; have htb := (mem_filter.mp hj).2; rw [Nat.testBit_and, Bool.and_eq_true] at htb; have hu := hs.huYes a j htb.1; have ha := hs.haNo a j htb.2
    rcases mem_union.mp hu with ht | hp
    . exact ht
    . exact (ha hp).elim
  have htc : (tc c (vmap a)).card = td M (vmap a) := by
    have h1 := used_card hc hs.hA (vmap a)
    have hdisj_tp : Disjoint (tc c (vmap a)) (pc A (vmap a)) := by rw [disjoint_left]; intro j hjt hjp; obtain ⟨T, hTv, hTc⟩ := mem_tc.mp hjt; obtain ⟨p, hpA, hvp, hpj⟩ := mem_pc.mp hjp; exact disjoint_left.mp ((hs.hA.1 p hpA).2 T (hTc.trans hpj.symm)) hTv hvp
    have h2 : (used c A (vmap a)).card = (tc c (vmap a)).card + (pc A (vmap a)).card :=
      card_union_of_disjoint hdisj_tp
    have hpc : (pc A (vmap a)).card = ac A (vmap a) := by
      unfold pc
      exact card_image_of_injOn fun x hx y hy he => by
        by_contra hn
        exact disjoint_left.mp ((hs.hA.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hn).2 he)
          (mem_filter.mp hx).2 (mem_filter.mp hy).2
    omega
  rw [← htc]
  calc _ = ((univ.filter fun j : Fin 6 => (get6 s.uYes a.val &&& get6 s.aNo a.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (tc c (vmap a)).card := card_le_card hsub
private lemma Snd.inter_uYes_le {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (a b : Fin 12) :
    popc6 (get6 s.uYes a.val &&& get6 s.uYes b.val) ≤ (used c A (vmap a) ∩ used c A (vmap b)).card := by
  rw [p6c (al64 (g6l s.uYes b.val))]
  have hsub : (univ.filter fun j : Fin 6 => (get6 s.uYes a.val &&& get6 s.uYes b.val).testBit j.val = true).image cmap ⊆
      used c A (vmap a) ∩ used c A (vmap b) := by
    intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; have htb := (mem_filter.mp hj).2; rw [Nat.testBit_and, Bool.and_eq_true] at htb; exact mem_inter.mpr ⟨hs.huYes a j htb.1, hs.huYes b j htb.2⟩
  calc _ = ((univ.filter fun j : Fin 6 => (get6 s.uYes a.val &&& get6 s.uYes b.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (used c A (vmap a) ∩ used c A (vmap b)).card := card_le_card hsub
private lemma Snd.mustD9_pd9 {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (v : Fin 12)
    (h : (mkMustD9 s).testBit v.val = true) :
    pd M (vmap v) = 9 := by
  rw [testBit_mkMustD9 s v.val v.isLt, decide_eq_true_eq] at h; have hrl := hs.hrdLo v; have huy := hs.uy_le_used v; have hac := hs.hacCnt v; have hna := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap v); have hres := residual_split hs.hA (vmap v); have hle9 := pd_le_nine hM (vmap v)
  rcases h with h10 | h9
  . exact pd_eq_nine_of_rdeg_add_used_ge_ten hM hc hs.hA (by omega)
  . split_ifs at h9 <;> omega
private lemma Snd.swap_sameW {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s)
    {a b : Fin 12} (hsw : sameW s a.val b.val = true) :
    Snd hL hM hc m hm ((Equiv.swap a b).trans vmap) cmap A s := by
  unfold sameW at hsw
  have hab_lt : ¬ (a.val < s.m || b.val < s.m || a.val == b.val) = true := by intro h; rw [if_pos h] at hsw; exact Bool.noConfusion hsw
  rw [if_neg hab_lt] at hsw
  have ham : m ≤ a.val := by have := hs.hs_m; by_contra! h; exact hab_lt (by simp [show a.val < s.m by omega])
  have hbm : m ≤ b.val := by have := hs.hs_m; by_contra! h; exact hab_lt (by simp [show b.val < s.m by omega])
  have hab : a ≠ b := fun h => hab_lt (by simp [h])
  have hac0 : ¬ (get3 s.acCnt a.val != 0 || get3 s.acCnt b.val != 0) = true := by intro h; rw [if_pos h] at hsw; exact Bool.noConfusion hsw
  rw [if_neg hac0] at hsw
  have han0 : ¬ (get12 s.aNbr a.val != 0 || get12 s.aNbr b.val != 0) = true := by intro h; rw [if_pos h] at hsw; exact Bool.noConfusion hsw
  rw [if_neg han0] at hsw
  have ham0 : ¬ (get6 s.aMask a.val != 0 || get6 s.aMask b.val != 0) = true := by intro h; rw [if_pos h] at hsw; exact Bool.noConfusion hsw
  rw [if_neg ham0] at hsw; dsimp only at hsw; simp only [Bool.and_eq_true, beq_iff_eq] at hsw
  rcases hsw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hry_m, hrn_m⟩, haf_m⟩, hry_d⟩, hrn_d⟩, haf_d⟩, huy_eq⟩, hun_eq⟩, han_eq⟩, hrl_eq⟩, hrh_eq⟩, hcap_eq⟩
  have han_a : get12 s.aNbr a.val = 0 := by by_contra h; exact han0 (by simp [h])
  have han_b : get12 s.aNbr b.val = 0 := by by_contra h; exact han0 (by simp [h])
  have ham_a : get6 s.aMask a.val = 0 := by by_contra h; exact ham0 (by simp [h])
  have ham_b : get6 s.aMask b.val = 0 := by by_contra h; exact ham0 (by simp [h])
  let σ := Equiv.swap a b
  have hσ_ne : ∀ u : Fin 12, u ≠ a -> u ≠ b -> Equiv.swap a b u = u := fun u h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hmask_tb : ∀ w : Fin 12, ((0xfff - ((1 <<< a.val) ||| (1 <<< b.val)))).testBit w.val = decide (w ≠ a /\ w ≠ b) := by
    intro w
    have hlt : ((1 <<< a.val) ||| (1 <<< b.val)) < 4096 := by
      refine ol4k ?_ ?_
      . rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : a.val ≤ 11)).trans_lt (by decide)
      . rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : b.val ≤ 11)).trans_lt (by decide)
    rw [tbc12 hlt w.isLt, Nat.testBit_or, tb1s, tb1s]
    by_cases h1 : w = a
    . subst h1; simp
    . by_cases h2 : w = b
      . subst h2; simp
      . have h1' : a.val ≠ w.val := fun h => h1 (Fin.ext h.symm)
        have h2' : b.val ≠ w.val := fun h => h2 (Fin.ext h.symm)
        simp [h1, h2, h1', h2']
  have hsym_eq : ∀ (M0 : Nat), (∀ u v : Fin 12, (get12 M0 u.val).testBit v.val = (get12 M0 v.val).testBit u.val) -> (get12 M0 a.val &&& (0xfff - ((1 <<< a.val) ||| (1 <<< b.val)))) =
        (get12 M0 b.val &&& (0xfff - ((1 <<< a.val) ||| (1 <<< b.val)))) ->
      ((get12 M0 a.val >>> a.val) &&& 1) = ((get12 M0 b.val >>> b.val) &&& 1) ->
      ∀ u v : Fin 12, (get12 M0 (σ u).val).testBit (σ v).val = (get12 M0 u.val).testBit v.val := by
    intro M0 hsym hm_eq hd_eq u v
    have hdiag : (get12 M0 a.val).testBit a.val = (get12 M0 b.val).testBit b.val := by
      have h1 : ∀ x i, ((x >>> i) &&& 1) = if x.testBit i then 1 else 0 := by
        intro x i; rw [Nat.and_one_is_mod, Nat.testBit, Nat.shiftRight_eq_div_pow]
        cases h : (x / 2 ^ i) % 2 == 1 <;> simp_all [Nat.and_one_is_mod]
      have h2 := h1 (get12 M0 a.val) a.val; have h3 := h1 (get12 M0 b.val) b.val; rw [h2, h3] at hd_eq
      cases ha : (get12 M0 a.val).testBit a.val <;> cases hb : (get12 M0 b.val).testBit b.val <;> simp_all
    have hother : ∀ w : Fin 12, w ≠ a -> w ≠ b -> (get12 M0 a.val).testBit w.val = (get12 M0 b.val).testBit w.val := by intro w hwa hwb; have htb := congrArg (fun x => x.testBit w.val) hm_eq; rw [Nat.testBit_and, Nat.testBit_and, hmask_tb w] at htb; simp [hwa, hwb] at htb; exact htb
    by_cases hu1 : u = a
    . rw [hu1]; simp only [σ, Equiv.swap_apply_left]
      by_cases hv1 : v = a
      . rw [hv1]; simp [hdiag]
      . by_cases hv2 : v = b
        . rw [hv2]; simp [hsym b a]
        . rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]; exact (hother v hv1 hv2).symm
    . by_cases hu2 : u = b
      . rw [hu2]; simp only [σ, Equiv.swap_apply_right]
        by_cases hv1 : v = a
        . rw [hv1]; simp [hsym a b]
        . by_cases hv2 : v = b
          . rw [hv2]; simp [hdiag]
          . rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]; exact hother v hv1 hv2
      . rw [show σ u = u from hσ_ne u hu1 hu2]
        by_cases hv1 : v = a
        . rw [hv1]; simp only [σ, Equiv.swap_apply_left]; rw [hsym u b, hsym u a]; exact (hother u hu1 hu2).symm
        . by_cases hv2 : v = b
          . rw [hv2]; simp only [σ, Equiv.swap_apply_right]; rw [hsym u a, hsym u b]; exact hother u hu1 hu2
          . rw [show σ v = v from hσ_ne v hv1 hv2]
  have hry_inv := hsym_eq s.rYes hs.hrYes_sym hry_m hry_d; have hrn_inv := hsym_eq s.rNo hs.hrNo_sym hrn_m hrn_d; have haf_inv := hsym_eq s.aForb hs.haForb_sym haf_m haf_d
  have hσ_cyc : ∀ k : Fin 12, k.val < m -> Equiv.swap a b k = k := fun k hk => hσ_ne k (by intro h; subst h; omega) (by intro h; subst h; omega)
  have hσ_invol : ∀ u : Fin 12, σ (σ u) = u := fun u => Equiv.swap_apply_self a b u
  refine {
    hA := hs.hA, hmin2 := hs.hmin2, hr6 := hs.hr6, hno3 := hs.hno3, hs_m := hs.hs_m
    hrYes_sym := hs.hrYes_sym, hrNo_sym := hs.hrNo_sym, hrNo_diag := hs.hrNo_diag
    haNbr_sym := hs.haNbr_sym, haForb_sym := hs.haForb_sym, hacCnt_eq := hs.hacCnt_eq
    hrYes := fun u v h => by
      have h' : (get12 s.rYes (σ u).val).testBit (σ v).val = true := by rw [hry_inv u v]; exact h
      exact hs.hrYes (σ u) (σ v) h'
    hrNo := fun u v h => by
      have h' : (get12 s.rNo (σ u).val).testBit (σ v).val = true := by rw [hrn_inv u v]; exact h
      exact hs.hrNo (σ u) (σ v) h'
    huYes := fun v j h => by
      have h' : (get6 s.uYes (σ v).val).testBit j.val = true := by
        by_cases h1 : v = a
        . subst h1; simp only [σ, Equiv.swap_apply_left]; rw [← huy_eq]; exact h
        . by_cases h2 : v = b
          . subst h2; simp only [σ, Equiv.swap_apply_right]; rw [huy_eq]; exact h
          . rw [show σ v = v from hσ_ne v h1 h2]; exact h
      exact hs.huYes (σ v) j h'
    huNo := fun v j h => by
      have h' : (get6 s.uNo (σ v).val).testBit j.val = true := by
        by_cases h1 : v = a
        . subst h1; simp only [σ, Equiv.swap_apply_left]; rw [← hun_eq]; exact h
        . by_cases h2 : v = b
          . subst h2; simp only [σ, Equiv.swap_apply_right]; rw [hun_eq]; exact h
          . rw [show σ v = v from hσ_ne v h1 h2]; exact h
      exact hs.huNo (σ v) j h'
    hrdLo := fun v => by
      have h' : get3 s.rdLo v.val = get3 s.rdLo (σ v).val := by
        by_cases h1 : v = a
        . subst h1; simp [σ, hrl_eq]
        . by_cases h2 : v = b
          . subst h2; simp [σ, hrl_eq]
          . rw [show σ v = v from hσ_ne v h1 h2]
      rw [h']; exact hs.hrdLo (σ v)
    hrdHi_le6 := fun v => hs.hrdHi_le6 v
    hrdHi := fun v => by
      have h' : get3 s.rdHi v.val = get3 s.rdHi (σ v).val := by
        by_cases h1 : v = a
        . subst h1; simp [σ, hrh_eq]
        . by_cases h2 : v = b
          . subst h2; simp [σ, hrh_eq]
          . rw [show σ v = v from hσ_ne v h1 h2]
      rw [h']; exact hs.hrdHi (σ v)
    haMask := fun v j h => by
      have hva : v ≠ a := fun he => by subst he; rw [ham_a, Nat.zero_testBit] at h; exact Bool.noConfusion h
      have hvb : v ≠ b := fun he => by subst he; rw [ham_b, Nat.zero_testBit] at h; exact Bool.noConfusion h
      simpa [Equiv.trans_apply, hσ_ne v hva hvb] using hs.haMask v j h
    haMask_edge := fun v j h => by
      have hva : v ≠ a := fun he => by subst he; rw [ham_a, Nat.zero_testBit] at h; exact Bool.noConfusion h
      have hvb : v ≠ b := fun he => by subst he; rw [ham_b, Nat.zero_testBit] at h; exact Bool.noConfusion h
      obtain ⟨u, hu, hnbr, he⟩ := hs.haMask_edge v j h
      have hua : u ≠ a := fun h0 => by subst h0; rw [ham_a, Nat.zero_testBit] at hu; exact Bool.noConfusion hu
      have hub : u ≠ b := fun h0 => by subst h0; rw [ham_b, Nat.zero_testBit] at hu; exact Bool.noConfusion hu
      exact ⟨u, hu, hnbr, by simpa [Equiv.trans_apply, hσ_ne v hva hvb, hσ_ne u hua hub] using he⟩
    haNo := fun v j h => by
      have h' : (get6 s.aNo (σ v).val).testBit j.val = true := by
        by_cases h1 : v = a
        . subst h1; simp only [σ, Equiv.swap_apply_left]; rw [← han_eq]; exact h
        . by_cases h2 : v = b
          . subst h2; simp only [σ, Equiv.swap_apply_right]; rw [han_eq]; exact h
          . rw [show σ v = v from hσ_ne v h1 h2]; exact h
      exact hs.haNo (σ v) j h'
    haNbr := fun u v h => by
      have hua : u ≠ a := fun he => by subst he; rw [han_a, Nat.zero_testBit] at h; exact Bool.noConfusion h
      have hub : u ≠ b := fun he => by subst he; rw [han_b, Nat.zero_testBit] at h; exact Bool.noConfusion h
      have hvu := hs.haNbr_sym u v ▸ h
      have hva : v ≠ a := fun he => by rw [he, han_a, Nat.zero_testBit] at hvu; exact Bool.noConfusion hvu
      have hvb : v ≠ b := fun he => by subst he; rw [han_b, Nat.zero_testBit] at hvu; exact Bool.noConfusion hvu
      simpa [Equiv.trans_apply, hσ_ne u hua hub, hσ_ne v hva hvb] using hs.haNbr u v h
    haNbr_aMask := fun u v h => by
      have hua : u ≠ a := fun he => by subst he; rw [han_a, Nat.zero_testBit] at h; exact Bool.noConfusion h
      have hub : u ≠ b := fun he => by subst he; rw [han_b, Nat.zero_testBit] at h; exact Bool.noConfusion h
      have hvu := hs.haNbr_sym u v ▸ h
      have hva : v ≠ a := fun he => by rw [he, han_a, Nat.zero_testBit] at hvu; exact Bool.noConfusion hvu
      have hvb : v ≠ b := fun he => by subst he; rw [han_b, Nat.zero_testBit] at hvu; exact Bool.noConfusion hvu
      obtain ⟨j, hj, he⟩ := hs.haNbr_aMask u v h
      exact ⟨j, hj, by simpa [Equiv.trans_apply, hσ_ne u hua hub, hσ_ne v hva hvb] using he⟩
    haForb := fun u v h => by
      have h' : (get12 s.aForb (σ u).val).testBit (σ v).val = true := by rw [haf_inv u v]; exact h
      exact hs.haForb (σ u) (σ v) h'
    hcap8 := fun v h => by
      have htb_eq : s.cap8.testBit a.val = s.cap8.testBit b.val := by
        have h1 : ∀ x i, ((x >>> i) &&& 1) = if x.testBit i then 1 else 0 := by
          intro x i; rw [Nat.and_one_is_mod, Nat.testBit, Nat.shiftRight_eq_div_pow]
          cases h0 : (x / 2 ^ i) % 2 == 1 <;> simp_all [Nat.and_one_is_mod]
        rw [h1 s.cap8 a.val, h1 s.cap8 b.val] at hcap_eq
        cases ha : s.cap8.testBit a.val <;> cases hb : s.cap8.testBit b.val <;> simp_all
      have h' : s.cap8.testBit (σ v).val = true := by
        by_cases h1 : v = a
        . subst h1; simp [σ, ← htb_eq, h]
        . by_cases h2 : v = b
          . subst h2; simp [σ, htb_eq, h]
          . rw [show σ v = v from hσ_ne v h1 h2]; exact h
      exact hs.hcap8 (σ v) h'
    haEdges := fun e he => by
      obtain ⟨hu, hv, hc', hmem, hnbr, hm1, hm2⟩ := hs.haEdges e he
      have hua : (⟨e.1, hu⟩ : Fin 12) ≠ a := fun h0 => by have h1 : e.1 = a.val := congrArg Fin.val h0; rw [h1, han_a, Nat.zero_testBit] at hnbr; exact Bool.noConfusion hnbr
      have hub : (⟨e.1, hu⟩ : Fin 12) ≠ b := fun h0 => by have h1 : e.1 = b.val := congrArg Fin.val h0; rw [h1, han_b, Nat.zero_testBit] at hnbr; exact Bool.noConfusion hnbr
      have hvu : (get12 s.aNbr e.2.1).testBit e.1 = true := by rw [← hs.haNbr_sym ⟨e.1, hu⟩ ⟨e.2.1, hv⟩]; exact hnbr
      have hva : (⟨e.2.1, hv⟩ : Fin 12) ≠ a := fun h0 => by have h1 : e.2.1 = a.val := congrArg Fin.val h0; rw [h1, han_a, Nat.zero_testBit] at hvu; exact Bool.noConfusion hvu
      have hvb : (⟨e.2.1, hv⟩ : Fin 12) ≠ b := fun h0 => by have h1 : e.2.1 = b.val := congrArg Fin.val h0; rw [h1, han_b, Nat.zero_testBit] at hvu; exact Bool.noConfusion hvu
      exact ⟨hu, hv, hc', by simpa [Equiv.trans_apply, hσ_ne _ hua hub, hσ_ne _ hva hvb] using hmem, hnbr, hm1, hm2⟩
    haEdges_nodup := by
      have heq_map : s.aEdges.map (fun e =>
          if h : e.1 < 12 /\ e.2.1 < 12 /\ e.2.2 < 6 then
            (({((Equiv.swap a b).trans vmap) ⟨e.1, h.1⟩, ((Equiv.swap a b).trans vmap) ⟨e.2.1, h.2.1⟩} : B), cmap ⟨e.2.2, h.2.2⟩)
          else (∅, cmap 0)) =
          s.aEdges.map (fun e =>
          if h : e.1 < 12 /\ e.2.1 < 12 /\ e.2.2 < 6 then
            (({vmap ⟨e.1, h.1⟩, vmap ⟨e.2.1, h.2.1⟩} : B), cmap ⟨e.2.2, h.2.2⟩)
          else (∅, cmap 0)) := by
        refine List.map_congr_left fun e he => ?_
        obtain ⟨hu, hv, hc', _, hnbr, _, _⟩ := hs.haEdges e he
        have hua : (⟨e.1, hu⟩ : Fin 12) ≠ a := fun h0 => by have h1 : e.1 = a.val := congrArg Fin.val h0; rw [h1, han_a, Nat.zero_testBit] at hnbr; exact Bool.noConfusion hnbr
        have hub : (⟨e.1, hu⟩ : Fin 12) ≠ b := fun h0 => by have h1 : e.1 = b.val := congrArg Fin.val h0; rw [h1, han_b, Nat.zero_testBit] at hnbr; exact Bool.noConfusion hnbr
        have hvu : (get12 s.aNbr e.2.1).testBit e.1 = true := by rw [← hs.haNbr_sym ⟨e.1, hu⟩ ⟨e.2.1, hv⟩]; exact hnbr
        have hva : (⟨e.2.1, hv⟩ : Fin 12) ≠ a := fun h0 => by have h1 : e.2.1 = a.val := congrArg Fin.val h0; rw [h1, han_a, Nat.zero_testBit] at hvu; exact Bool.noConfusion hvu
        have hvb : (⟨e.2.1, hv⟩ : Fin 12) ≠ b := fun h0 => by have h1 : e.2.1 = b.val := congrArg Fin.val h0; rw [h1, han_b, Nat.zero_testBit] at hvu; exact Bool.noConfusion hvu
        simp [hu, hv, hc', Equiv.trans_apply, hσ_ne _ hua hub, hσ_ne _ hva hvb]
      rw [heq_map]; exact hs.haEdges_nodup
    hcyc_edge := fun k hk => by
      have hk2 : (k.val + 1) % m < m := Nat.mod_lt _ (by omega)
      simpa [Equiv.trans_apply, hσ_cyc k hk, hσ_cyc ⟨(k.val + 1) % m, by omega⟩ hk2] using hs.hcyc_edge k hk
    hcyc_rdeg := fun k hk => by simpa [Equiv.trans_apply, hσ_cyc k hk] using hs.hcyc_rdeg k hk
    hcyc_out := by
      have hbij : ∑ w ∈ (univ : Finset (Fin 12)).filter (fun w => m ≤ w.val), ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap (σ w), vmap (σ k)} : B) ∈ remaining M A).card =
          ∑ w ∈ (univ : Finset (Fin 12)).filter (fun w => m ≤ w.val),
          ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card := by
        refine sum_bij (fun w _ => σ w) ?_ ?_ ?_ ?_
        . intro w hw; have hwm := (mem_filter.mp hw).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_cases h1 : w = a
          . subst h1; simpa [σ] using hbm
          . by_cases h2 : w = b
            . subst h2; simpa [σ] using ham
            . rw [show σ w = w from hσ_ne w h1 h2]; exact hwm
        . intro x _ y _ h; exact σ.injective h
        . intro w hw
          refine ⟨σ w, mem_filter.mpr ⟨mem_univ _, ?_⟩, hσ_invol w⟩
          by_cases h1 : w = a
          . subst h1; simpa [σ] using hbm
          . by_cases h2 : w = b
            . subst h2; simpa [σ] using ham
            . rw [show σ w = w from hσ_ne w h1 h2]; exact (mem_filter.mp hw).2
        . intro w _
          congr 1; ext k; simp only [mem_filter, mem_univ, true_and]
          constructor
          . rintro ⟨hk, he⟩; rw [show σ k = k from hσ_cyc k hk] at he; exact ⟨hk, he⟩
          . rintro ⟨hk, he⟩; rw [show σ k = k from hσ_cyc k hk]; exact ⟨hk, he⟩
      exact hbij.trans hs.hcyc_out
  }
private lemma sameC_spec {s : State} {c1 c2 : Nat} (h : sameC s c1 c2 = true) : c1 ≠ c2 /\ c1 < 6 /\ c2 < 6 /\ ∀ v : Fin 12, (get6 s.aMask v.val).testBit c1 = false /\ (get6 s.aMask v.val).testBit c2 = false /\ (get6 s.uYes v.val).testBit c1 = (get6 s.uYes v.val).testBit c2 /\ (get6 s.uNo v.val).testBit c1 = (get6 s.uNo v.val).testBit c2 /\ (get6 s.aNo v.val).testBit c1 = (get6 s.aNo v.val).testBit c2 := by
  unfold sameC at h
  have hpre : ¬ (c1 == c2 || c1 >= 6 || c2 >= 6) = true := by intro h0; rw [if_pos h0] at h; exact Bool.noConfusion h
  rw [if_neg hpre] at h
  have hne : c1 ≠ c2 := fun h0 => hpre (by simp [h0])
  have hc1 : c1 < 6 := by by_contra! h0; exact hpre (by simp [show c1 ≥ 6 by omega])
  have hc2 : c2 < 6 := by by_contra! h0; exact hpre (by simp [show c2 ≥ 6 by omega])
  have hgo : ∀ k : Nat, sameC.go s c1 c2 k = true -> ∀ v : Nat, v < k -> (get6 s.aMask v).testBit c1 = false /\ (get6 s.aMask v).testBit c2 = false /\ (get6 s.uYes v).testBit c1 = (get6 s.uYes v).testBit c2 /\ (get6 s.uNo v).testBit c1 = (get6 s.uNo v).testBit c2 /\ (get6 s.aNo v).testBit c1 = (get6 s.aNo v).testBit c2 := by
    intro k
    induction k with
    | zero => intro _ v hv; omega
    | succ k ih =>
      intro hk v hv; unfold sameC.go at hk; dsimp only at hk; rw [bzs, bzs] at hk
      have ham : ¬ ((get6 s.aMask k).testBit c1 || (get6 s.aMask k).testBit c2) = true := by intro h0; rw [if_pos h0] at hk; exact Bool.noConfusion hk
      rw [if_neg ham] at hk
      have heq_b : ¬ ((((get6 s.uYes k >>> c1) &&& 1) != ((get6 s.uYes k >>> c2) &&& 1)) || (((get6 s.uNo k >>> c1) &&& 1) != ((get6 s.uNo k >>> c2) &&& 1)) || (((get6 s.aNo k >>> c1) &&& 1) != ((get6 s.aNo k >>> c2) &&& 1))) = true := by intro h0; rw [if_pos h0] at hk; exact Bool.noConfusion hk
      rw [if_neg heq_b] at hk
      by_cases hvk : v = k
      . subst hvk
        have hbit : ∀ x, ((x >>> c1) &&& 1) = ((x >>> c2) &&& 1) -> x.testBit c1 = x.testBit c2 := by
          intro x he
          have h1 : ∀ i, ((x >>> i) &&& 1) = if x.testBit i then 1 else 0 := by
            intro i; rw [Nat.and_one_is_mod, Nat.testBit, Nat.shiftRight_eq_div_pow]
            cases h0 : (x / 2 ^ i) % 2 == 1 <;> simp_all [Nat.and_one_is_mod]
          rw [h1 c1, h1 c2] at he
          cases h1' : x.testBit c1 <;> cases h2' : x.testBit c2 <;> simp_all
        simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, not_not] at ham heq_b; exact ⟨Bool.eq_false_iff.mpr ham.1, Bool.eq_false_iff.mpr ham.2, hbit _ heq_b.1.1, hbit _ heq_b.1.2, hbit _ heq_b.2⟩
      . exact ih hk v (by omega)
  exact ⟨hne, hc1, hc2, fun v => hgo 12 h v.val v.isLt⟩
private lemma Snd.swap_sameC {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s)
    {c1 c2 : Fin 6} (hsc : sameC s c1.val c2.val = true) :
    Snd hL hM hc m hm vmap ((Equiv.swap c1 c2).trans cmap) A s := by
  obtain ⟨_, _, _, hspec⟩ := sameC_spec hsc; let τ := Equiv.swap c1 c2
  have hτ_ne : ∀ j : Fin 6, j ≠ c1 -> j ≠ c2 -> τ j = j := fun j h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hnot_am : ∀ (v : Fin 12) (j : Fin 6), (get6 s.aMask v.val).testBit j.val = true -> j ≠ c1 /\ j ≠ c2 := by
    intro v j hj; obtain ⟨h1, h2, _⟩ := hspec v
    exact ⟨fun he => by subst he; rw [h1] at hj; exact Bool.noConfusion hj, fun he => by subst he; rw [h2] at hj; exact Bool.noConfusion hj⟩
  refine {
    hA := hs.hA, hmin2 := hs.hmin2, hr6 := hs.hr6, hno3 := hs.hno3, hs_m := hs.hs_m
    hrYes := hs.hrYes, hrNo := hs.hrNo, hrYes_sym := hs.hrYes_sym, hrNo_sym := hs.hrNo_sym
    hrNo_diag := hs.hrNo_diag, hrdLo := hs.hrdLo, hrdHi := hs.hrdHi, hrdHi_le6 := hs.hrdHi_le6
    haNbr := hs.haNbr, haNbr_sym := hs.haNbr_sym, haForb := hs.haForb, haForb_sym := hs.haForb_sym
    hacCnt_eq := hs.hacCnt_eq, hcap8 := hs.hcap8
    hcyc_edge := hs.hcyc_edge, hcyc_rdeg := hs.hcyc_rdeg, hcyc_out := hs.hcyc_out
    huYes := fun v j h => by
      obtain ⟨_, _, huy, _, _⟩ := hspec v
      have h' : (get6 s.uYes v.val).testBit (τ j).val = true := by
        by_cases h1 : j = c1
        . subst h1; simpa [τ, ← huy] using h
        . by_cases h2 : j = c2
          . subst h2; simpa [τ, huy] using h
          . rw [hτ_ne j h1 h2]; exact h
      exact hs.huYes v (τ j) h'
    huNo := fun v j h => by
      obtain ⟨_, _, _, hun, _⟩ := hspec v
      have h' : (get6 s.uNo v.val).testBit (τ j).val = true := by
        by_cases h1 : j = c1
        . subst h1; simpa [τ, ← hun] using h
        . by_cases h2 : j = c2
          . subst h2; simpa [τ, hun] using h
          . rw [hτ_ne j h1 h2]; exact h
      exact hs.huNo v (τ j) h'
    haMask := fun v j h => by obtain ⟨h1, h2⟩ := hnot_am v j h; have hj : Equiv.swap c1 c2 j = j := hτ_ne j h1 h2; simpa [Equiv.trans_apply, hj] using hs.haMask v j h
    haMask_edge := fun v j h => by
      obtain ⟨h1, h2⟩ := hnot_am v j h; obtain ⟨u, hu, hnbr, he⟩ := hs.haMask_edge v j h
      have hj : Equiv.swap c1 c2 j = j := hτ_ne j h1 h2; exact ⟨u, hu, hnbr, by simpa [Equiv.trans_apply, hj] using he⟩
    haNo := fun v j h => by
      obtain ⟨_, _, _, _, han⟩ := hspec v
      have h' : (get6 s.aNo v.val).testBit (τ j).val = true := by
        by_cases h1 : j = c1
        . subst h1; simpa [τ, ← han] using h
        . by_cases h2 : j = c2
          . subst h2; simpa [τ, han] using h
          . rw [hτ_ne j h1 h2]; exact h
      exact hs.haNo v (τ j) h'
    haNbr_aMask := fun u v h => by
      obtain ⟨j, hj, he⟩ := hs.haNbr_aMask u v h; obtain ⟨h1, h2⟩ := hnot_am u j hj
      have hj' : Equiv.swap c1 c2 j = j := hτ_ne j h1 h2; exact ⟨j, hj, by simpa [Equiv.trans_apply, hj'] using he⟩
    haEdges := fun e he => by
      obtain ⟨hu, hv, hc', hmem, hnbr, hm1, hm2⟩ := hs.haEdges e he; obtain ⟨h1, h2⟩ := hnot_am ⟨e.1, hu⟩ ⟨e.2.2, hc'⟩ hm1
      have hj' : Equiv.swap c1 c2 ⟨e.2.2, hc'⟩ = ⟨e.2.2, hc'⟩ := hτ_ne _ h1 h2; exact ⟨hu, hv, hc', by simpa [Equiv.trans_apply, hj'] using hmem, hnbr, hm1, hm2⟩
    haEdges_nodup := by
      have heq_map : s.aEdges.map (fun e =>
          if h : e.1 < 12 /\ e.2.1 < 12 /\ e.2.2 < 6 then
            (({vmap ⟨e.1, h.1⟩, vmap ⟨e.2.1, h.2.1⟩} : B), ((Equiv.swap c1 c2).trans cmap) ⟨e.2.2, h.2.2⟩)
          else (∅, ((Equiv.swap c1 c2).trans cmap) 0)) =
          s.aEdges.map (fun e =>
          if h : e.1 < 12 /\ e.2.1 < 12 /\ e.2.2 < 6 then
            (({vmap ⟨e.1, h.1⟩, vmap ⟨e.2.1, h.2.1⟩} : B), cmap ⟨e.2.2, h.2.2⟩)
          else (∅, cmap 0)) := by
        refine List.map_congr_left fun e he => ?_
        obtain ⟨hu, hv, hc', _, _, hm1, _⟩ := hs.haEdges e he; obtain ⟨h1, h2⟩ := hnot_am ⟨e.1, hu⟩ ⟨e.2.2, hc'⟩ hm1; have hj' : Equiv.swap c1 c2 ⟨e.2.2, hc'⟩ = ⟨e.2.2, hc'⟩ := hτ_ne _ h1 h2; simp [hu, hv, hc', Equiv.trans_apply, hj']
      rw [heq_map]; exact hs.haEdges_nodup
  }
private lemma foldValidFast_sound {α : Type*} {cc : CycCache} {free rdLoW rdHiW sCapW uNoW ryW : Nat}
    {step : Nat -> Nat -> Nat -> α -> α} {P : α -> Prop}
    {Tstar dstar ustar : Nat}
    (hstep_pres : ∀ T d c a, P a -> P (step T d c a))
    (hstep_hit : ∀ a, P (step Tstar dstar (max rdLoW (dstar + ryW) + popc6 ustar) a)) :
    ∀ (k T0 d0 u0 : Nat) (acc : α), (∀ i, k ≤ i -> Tstar.testBit i = T0.testBit i) -> (∀ i < k, T0.testBit i = true -> Tstar.testBit i = true) -> (∀ i < k, T0.testBit i = false -> Tstar.testBit i = true -> free.testBit i = true) -> (∀ i, Tstar.testBit i = false -> T0.testBit i = false) -> (d0 + (univ.filter fun i : Fin k => T0.testBit i.val = false /\ Tstar.testBit i.val = true).card = dstar) ->
      (∀ j, ustar.testBit j = (u0.testBit j || decide (∃ i < k, T0.testBit i = false /\ Tstar.testBit i = true /\ (cc.un i).testBit j = true))) ->
      (ustar &&& uNoW) = 0 ->
      max rdLoW (dstar + ryW) ≤ (if hasCycEdge cc.m Tstar then min rdHiW 5 else rdHiW) ->
      max rdLoW (dstar + ryW) + popc6 ustar ≤ sCapW ->
      okPairFast cc sCapW Tstar ustar (max rdLoW (dstar + ryW)) = true ->
      u0 < 64 -> ustar < 64 -> (∀ i < k, cc.un i < 64) ->
      P (foldValidFast cc free rdLoW rdHiW sCapW uNoW ryW step k T0 d0 u0 acc) := by
  intro k
  induction k with
  | zero =>
    intro T0 d0 u0 acc hge _ _ _ hd hu _ hle1 hle2 hok hu0 hust _
    have hTeq : T0 = Tstar := Nat.eq_of_testBit_eq fun i => (hge i (Nat.zero_le i)).symm
    have hdeq : d0 = dstar := by simpa using hd
    have hueq : u0 = ustar := Nat.eq_of_testBit_eq fun j => by have := hu j; simp at this; exact this.symm
    subst hTeq; subst hdeq; subst hueq; unfold foldValidFast
    have h1 : ¬ (max rdLoW (d0 + ryW) > if hasCycEdge cc.m T0 then min rdHiW 5 else rdHiW) := by omega
    have h2 : ¬ (max rdLoW (d0 + ryW) + popc6 u0 > sCapW) := by omega
    simp only [h1, h2, hok, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact hstep_hit acc
  | succ k ih =>
    intro T0 d0 u0 acc hge hsub hfree hzero hd hu hdisj hle1 hle2 hok hu0 hust hun_lt
    have hpres : ∀ (n T d u : Nat) (a : α), P a -> P (foldValidFast cc free rdLoW rdHiW sCapW uNoW ryW step n T d u a) := by
      intro n
      induction n with
      | zero =>
        intro T d u a ha; unfold foldValidFast; dsimp only
        split_ifs <;> first | exact ha | exact hstep_pres _ _ _ _ ha
      | succ n ihn =>
        intro T d u a ha; unfold foldValidFast; dsimp only
        split_ifs <;> first | exact ihn _ _ _ _ ha | exact ihn _ _ _ _ (ihn _ _ _ _ ha)
    unfold foldValidFast; dsimp only; rw [bzs, bzs]
    by_cases hT0k : T0.testBit k = true
    . rw [if_pos hT0k]; have hTsk : Tstar.testBit k = true := hsub k (Nat.lt_succ_self k) hT0k
      refine ih T0 d0 u0 acc ?_ ?_ ?_ hzero ?_ ?_ hdisj hle1 hle2 hok hu0 hust (fun i hi => hun_lt i (by omega))
      . intro i hi; by_cases hik : i = k
        . subst hik; rw [hTsk, hT0k]
        . exact hge i (by omega)
      . intro i hi; exact hsub i (by omega)
      . intro i hi; exact hfree i (by omega)
      . rw [← hd]; congr 1
        refine card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
        . intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
        . intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        . intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
          have hne : i.val ≠ k := fun h => by rw [h, hT0k] at hi; exact Bool.noConfusion hi.1
          exact ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, Fin.ext rfl⟩
      . intro j; rw [hu j]; congr 1; simp only [decide_eq_decide]
        constructor
        . rintro ⟨i, hik, h1, h2, h3⟩
          have hne : i ≠ k := fun h => by subst h; rw [hT0k] at h1; exact Bool.noConfusion h1
          exact ⟨i, by omega, h1, h2, h3⟩
        . rintro ⟨i, hik, h1, h2, h3⟩; exact ⟨i, by omega, h1, h2, h3⟩
    . have hT0kf : T0.testBit k = false := Bool.eq_false_iff.mpr hT0k
      rw [if_neg (by simp [hT0kf])]
      by_cases hTsk : Tstar.testBit k = true
      . have hfk : free.testBit k = true := hfree k (Nat.lt_succ_self k) hT0kf hTsk; rw [if_pos hfk]; set uNext := u0 ||| cc.un k; have huNext_lt : uNext < 64 := ol64 hu0 (hun_lt k (Nat.lt_succ_self k))
        have huNext_sub : ∀ j, uNext.testBit j = true -> ustar.testBit j = true := by
          intro j hj; rw [Nat.testBit_or, Bool.or_eq_true] at hj; rw [hu j, Bool.or_eq_true]
          rcases hj with h | h
          . exact Or.inl h
          . exact Or.inr (decide_eq_true ⟨k, Nat.lt_succ_self k, hT0kf, hTsk, h⟩)
        have hdisj_next : (uNext &&& uNoW) = 0 := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hj : uNext.testBit j = true
          . have hst := huNext_sub j hj; have hz := congrArg (fun n => n.testBit j) hdisj; rw [Nat.testBit_and, Nat.zero_testBit, hst, Bool.true_and] at hz; simp [hz]
          . simp [Bool.eq_false_iff.mpr hj]
        have hd_le_star : d0 + 1 ≤ dstar := by
          have hmem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈
              univ.filter (fun i : Fin (k + 1) => T0.testBit i.val = false /\ Tstar.testBit i.val = true) :=
            mem_filter.mpr ⟨mem_univ _, hT0kf, hTsk⟩
          have hpos : 1 ≤ (univ.filter fun i : Fin (k + 1) => T0.testBit i.val = false /\ Tstar.testBit i.val = true).card :=
            card_pos.mpr ⟨_, hmem⟩
          omega
        have hpop_le : popc6 uNext ≤ popc6 ustar := by
          rw [p6c huNext_lt, p6c hust]
          exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, huNext_sub j.val (mem_filter.mp hj).2⟩
        have hrdHi_ge : d0 + 1 + ryW ≤ rdHiW := by
          have : (if hasCycEdge cc.m Tstar then min rdHiW 5 else rdHiW) ≤ rdHiW := by split_ifs <;> omega
          omega
        have hcap_le : max rdLoW (d0 + 1 + ryW) + popc6 uNext ≤ sCapW := by omega
        have hcond_f : ((uNext &&& uNoW) != 0 || d0 + 1 + ryW > rdHiW || max rdLoW (d0 + 1 + ryW) + popc6 uNext > sCapW) = false := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_lt]; exact ⟨⟨hdisj_next, hrdHi_ge⟩, hcap_le⟩
        rw [if_neg (by simp [hcond_f])]
        refine ih (T0 ||| (1 <<< k)) (d0 + 1) uNext _ ?_ ?_ ?_ ?_ ?_ ?_ hdisj hle1 hle2 hok huNext_lt hust (fun i hi => hun_lt i (by omega))
        . intro i hi; rw [Nat.testBit_or, tb1s]
          by_cases hik : i = k
          . subst hik; simp [hTsk]
          . simp [Ne.symm hik, hge i (by omega)]
        . intro i hi htb; rw [Nat.testBit_or, tb1s] at htb
          have hne : k ≠ i := by omega
          simp [hne] at htb; exact hsub i (by omega) htb
        . intro i hi h1 h2; rw [Nat.testBit_or, tb1s] at h1
          have hne : k ≠ i := by omega
          simp [hne] at h1; exact hfree i (by omega) h1 h2
        . intro i hi; rw [Nat.testBit_or, tb1s]
          have hne : k ≠ i := fun h => by subst h; rw [hTsk] at hi; exact Bool.noConfusion hi
          simp [hne, hzero i hi]
        . have hcard : (univ.filter fun i : Fin (k + 1) => T0.testBit i.val = false /\ Tstar.testBit i.val = true).card =
              (univ.filter fun i : Fin k => (T0 ||| (1 <<< k)).testBit i.val = false /\ Tstar.testBit i.val = true).card + 1 := by
            have hk_in : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈
                univ.filter (fun i : Fin (k + 1) => T0.testBit i.val = false /\ Tstar.testBit i.val = true) :=
              mem_filter.mpr ⟨mem_univ _, hT0kf, hTsk⟩
            rw [← card_erase_add_one hk_in]
            congr 1
            refine card_bij (fun i _ => ⟨i.val, by
              have hne : i ≠ ⟨k, Nat.lt_succ_self k⟩ := (mem_erase.mp ‹_›).1
              have hik : i.val ≠ k := fun h => hne (Fin.ext h)
              have := i.isLt; omega⟩) ?_ ?_ ?_
            . intro i hi; obtain ⟨hne, hf⟩ := mem_erase.mp hi
              have hkv : i.val ≠ k := fun h => hne (Fin.ext h)
              simp only [mem_filter, mem_univ, true_and] at hf ⊢; rw [Nat.testBit_or, tb1s]; simp [Ne.symm hkv, hf.1, hf.2]
            . intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            . intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
              have hne : k ≠ i.val := by omega
              rw [Nat.testBit_or, tb1s] at hi; simp [hne] at hi
              exact ⟨⟨i.val, by omega⟩, mem_erase.mpr ⟨fun h => hne (congrArg Fin.val h).symm, mem_filter.mpr ⟨mem_univ _, hi.1, hi.2⟩⟩, Fin.ext rfl⟩
          omega
        . intro j; rw [hu j]; simp only [uNext, Nat.testBit_or]
          by_cases h1 : u0.testBit j = true
          . simp [h1]
          . have h1f := Bool.eq_false_iff.mpr h1; simp only [h1f, Bool.false_or]
            by_cases h2 : (cc.un k).testBit j = true
            . simp only [h2, Bool.true_or, decide_eq_true_eq]; exact ⟨k, Nat.lt_succ_self k, hT0kf, hTsk, h2⟩
            . have h2f := Bool.eq_false_iff.mpr h2; simp only [h2f, Bool.false_or, decide_eq_decide]
              constructor
              . rintro ⟨i, hik, hi1, hi2, hi3⟩
                have hne : i ≠ k := fun h => by subst h; rw [hi3] at h2f; exact Bool.noConfusion h2f
                refine ⟨i, by omega, ?_, hi2, hi3⟩
                rw [tb1s]; simp [Ne.symm hne, hi1]
              . rintro ⟨i, hik, hi1, hi2, hi3⟩
                rw [tb1s] at hi1
                have hne : k ≠ i := by omega
                simp [hne] at hi1
                exact ⟨i, by omega, hi1, hi2, hi3⟩
      . have hTskf : Tstar.testBit k = false := Bool.eq_false_iff.mpr hTsk
        have hP1 : P (foldValidFast cc free rdLoW rdHiW sCapW uNoW ryW step k T0 d0 u0 acc) := by
          refine ih T0 d0 u0 acc ?_ ?_ ?_ hzero ?_ ?_ hdisj hle1 hle2 hok hu0 hust (fun i hi => hun_lt i (by omega))
          . intro i hi; by_cases hik : i = k
            . subst hik; rw [hTskf, hT0kf]
            . exact hge i (by omega)
          . intro i hi; exact hsub i (by omega)
          . intro i hi; exact hfree i (by omega)
          . rw [← hd]; congr 1
            refine card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
            . intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
            . intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            . intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
              have hne : i.val ≠ k := fun h => by rw [h, hTskf] at hi; exact Bool.noConfusion hi.2
              exact ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, Fin.ext rfl⟩
          . intro j; rw [hu j]; congr 1; simp only [decide_eq_decide]
            constructor
            . rintro ⟨i, hik, h1, h2, h3⟩
              have hne : i ≠ k := fun h => by subst h; rw [hTskf] at h2; exact Bool.noConfusion h2
              exact ⟨i, by omega, h1, h2, h3⟩
            . rintro ⟨i, hik, h1, h2, h3⟩; exact ⟨i, by omega, h1, h2, h3⟩
        split_ifs
        . exact hP1
        . exact hpres _ _ _ _ _ hP1
        . exact hP1
private lemma computeW_real_T {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (w : Fin 12) (hwm : m ≤ w.val) :
    let cc := mkCycCache s; let cMask := (1 <<< m) - 1; let wp := getWParams s cMask w.val
    let dC := ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card
    let costW := rdeg M A (vmap w) + (used c A (vmap w)).card; let is9W := if costW ≥ 10 then 1 else 0
    (computeMaxDP cc wp).1 = true /\ dC ≤ (computeMaxDP cc wp).2 /\
    ∀ a b : Nat, (computeDualWP cc wp a b).1 = true /\ (computeDualWP cc wp a b).2 ≤ 50 + costW + b * is9W - a * dC := by
  intro cc cMask wp dC costW is9W; have hs_m := hs.hs_m
  let S_C : Finset (Fin 12) := univ.filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A
  let Tstar : Nat := ∑ k ∈ S_C, 2 ^ k.val
  have hTstar_tb : ∀ i : Nat, Tstar.testBit i = decide (∃ k ∈ S_C, k.val = i) := by
    have hgen : ∀ (X : Finset (Fin 12)) (i : Nat), (∑ k ∈ X, 2 ^ k.val).testBit i = decide (∃ k ∈ X, k.val = i) := by
      intro X
      induction X using Finset.induction with
      | empty => intro i; simp
      | @insert a X ha ih =>
        intro i
        have hdisj : (∑ k ∈ X, 2 ^ k.val).testBit a.val = false := by rw [ih, decide_eq_false_iff_not]; rintro ⟨k, hkX, hka⟩; exact ha (Fin.ext hka ▸ hkX)
        have hadd_or : 2 ^ a.val + ∑ k ∈ X, 2 ^ k.val = 2 ^ a.val ||| ∑ k ∈ X, 2 ^ k.val := by
          set Sx := ∑ k ∈ X, 2 ^ k.val
          have hor_tb : (2 ^ a.val ||| Sx).testBit a.val = true := by rw [Nat.testBit_or, Nat.testBit_two_pow]; simp
          have hsub_eq : (2 ^ a.val ||| Sx) - 2 ^ a.val = Sx := by
            apply Nat.eq_of_testBit_eq; intro x
            rw [tbsp hor_tb x, Nat.testBit_or, Nat.testBit_two_pow]
            by_cases hx : x = a.val
            . subst hx; simp [hdisj]
            . simp [hx, Ne.symm hx]
          have hle_or : 2 ^ a.val ≤ 2 ^ a.val ||| Sx := by by_contra! hlt; have := Nat.testBit_lt_two_pow hlt; rw [this] at hor_tb; exact Bool.noConfusion hor_tb
          omega
        rw [sum_insert ha, hadd_or, Nat.testBit_or, Nat.testBit_two_pow, ih]
        by_cases hai : a.val = i
        . subst hai; simp
        . simp [hai]
    exact hgen S_C
  have hTstar_lt : Tstar < 2 ^ m := by
    have hpow : ∀ i, m ≤ i -> Tstar.testBit i = false := fun i hi => by rw [hTstar_tb, decide_eq_false_iff_not]; rintro ⟨k, hk, rfl⟩; have := (mem_filter.mp hk).2.1; omega
    by_contra! h
    have hpos : Tstar / 2 ^ m ≠ 0 := by
      intro hz
      have hlt2 := (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by omega : 0 < 2))).mp hz
      omega
    obtain ⟨j, hj⟩ : ∃ j, (Tstar / 2 ^ m).testBit j = true := by
      by_contra! hall
      have hz : Tstar / 2 ^ m = 0 := Nat.eq_of_testBit_eq fun j => by rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall j)
      exact hpos hz
    have hitb : Tstar.testBit (m + j) = true := by rw [Nat.testBit_div_two_pow] at hj; rwa [Nat.add_comm] at hj
    rw [hpow (m + j) (by omega)] at hitb; exact Bool.noConfusion hitb
  have hcMask_eq : cMask = 2 ^ m - 1 := by simp [cMask, Nat.shiftLeft_eq]
  have hcMask_lt : cMask < 64 := by dsimp [cMask]; obtain ⟨hm3, hm6⟩ := hm; interval_cases m <;> decide
  have hcMask_tb : ∀ i : Nat, cMask.testBit i = decide (i < m) := by
    intro i; obtain ⟨hm3, hm6⟩ := hm
    by_cases hi : i < m
    . rw [decide_eq_true hi]
      have hfin : ∀ (m0 : Fin 7) (i0 : Fin 7), 3 ≤ m0.val -> i0.val < m0.val -> ((1 <<< m0.val) - 1).testBit i0.val = true := by decide +kernel
      exact hfin ⟨m, by omega⟩ ⟨i, by omega⟩ hm3 hi
    . rw [decide_eq_false hi]
      refine Nat.testBit_lt_two_pow ?_
      have h1 : cMask < 2 ^ m := by rw [hcMask_eq]; have := Nat.pow_pos (a := 2) (n := m) (by omega); omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hreq_sub_T : ∀ i : Nat, wp.req.testBit i = true -> Tstar.testBit i = true := by
    intro i hi; simp only [wp, getWParams, Nat.testBit_and, hcMask_tb, Bool.and_eq_true, decide_eq_true_eq] at hi; rw [hTstar_tb, decide_eq_true_eq]
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi.2, hs.hrYes w ⟨i, by omega⟩ hi.1⟩, rfl⟩
  have hT_sub_avail : ∀ i : Nat, Tstar.testBit i = true -> wp.avail.testBit i = true := by
    intro i hi; rw [hTstar_tb, decide_eq_true_eq] at hi; obtain ⟨k, hk, rfl⟩ := hi; obtain ⟨hkm, hrwk⟩ := (mem_filter.mp hk).2; simp only [wp, getWParams, Nat.testBit_and, hcMask_tb, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, hkm⟩
    rw [tbc12 (g12l s.rNo w.val) k.isLt, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun h => hs.hrNo w k h hrwk
  have hreq_and_avail : (wp.req &&& wp.avail) = wp.req := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    by_cases h : wp.req.testBit i = true
    . simp [h, hT_sub_avail i (hreq_sub_T i h)]
    . simp [Bool.eq_false_iff.mpr h]
  have hreq_lt128 : wp.req < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (hcMask_lt); have havail_lt128 : wp.avail < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (hcMask_lt)
  let foldUn : Nat -> Nat := Nat.rec 0 fun k acc =>
    if Tstar.testBit k then acc ||| cc.un k else acc
  let ustar : Nat := wp.uYesW ||| foldUn m
  have hcc_un : ∀ i < m, cc.un i = get6 s.uNo i := by intro i hi; obtain ⟨hm3, hm6⟩ := hm; interval_cases m <;> interval_cases i <;> rfl
  have hcc_uy : ∀ i < m, cc.uy i = get6 s.uYes i := by intro i hi; obtain ⟨hm3, hm6⟩ := hm; interval_cases m <;> interval_cases i <;> rfl
  have hcc_sc : ∀ i < m, cc.sc i = sumCap s i := by intro i hi; obtain ⟨hm3, hm6⟩ := hm; interval_cases m <;> interval_cases i <;> rfl
  have hfold_tb : ∀ (n j : Nat), (foldUn n).testBit j =
      decide (∃ i < n, Tstar.testBit i = true /\ (cc.un i).testBit j = true) := by
    intro n
    induction n with
    | zero => intro j; simp [foldUn]
    | succ n ih =>
      intro j; change (if Tstar.testBit n then foldUn n ||| cc.un n else foldUn n).testBit j = _
      by_cases hTn : Tstar.testBit n = true
      . rw [if_pos hTn, Nat.testBit_or, ih j]
        by_cases hcn : (cc.un n).testBit j = true
        . rw [hcn, Bool.or_true]; exact (decide_eq_true ⟨n, Nat.lt_succ_self n, hTn, hcn⟩).symm
        . have hcnf := Bool.eq_false_iff.mpr hcn; rw [hcnf, Bool.or_false]; simp only [decide_eq_decide]
          constructor
          . rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
          . rintro ⟨i, hi, h1, h2⟩
            have hne : i ≠ n := fun h => by subst h; rw [h2] at hcnf; exact Bool.noConfusion hcnf
            exact ⟨i, by omega, h1, h2⟩
      . have hTnf := Bool.eq_false_iff.mpr hTn; rw [if_neg hTn, ih j]; simp only [decide_eq_decide]
        constructor
        . rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
        . rintro ⟨i, hi, h1, h2⟩
          have hne : i ≠ n := fun h => by subst h; rw [h1] at hTnf; exact Bool.noConfusion hTnf
          exact ⟨i, by omega, h1, h2⟩
  have hustar_tb : ∀ j : Nat, ustar.testBit j =
      (wp.uYesW.testBit j || decide (∃ k ∈ S_C, (cc.un k.val).testBit j = true)) := by
    intro j; simp only [ustar, Nat.testBit_or, hfold_tb]
    congr 1; simp only [decide_eq_decide]
    constructor
    . rintro ⟨i, _, hTi, hci⟩
      rw [hTstar_tb, decide_eq_true_eq] at hTi; obtain ⟨k, hk, hki⟩ := hTi; exact ⟨k, hk, hki.symm ▸ hci⟩
    . rintro ⟨k, hk, hck⟩
      exact ⟨k.val, (mem_filter.mp hk).2.1, by rw [hTstar_tb, decide_eq_true_eq]; exact ⟨k, hk, rfl⟩, hck⟩
  have hustar_sub_used : ∀ j : Fin 6, ustar.testBit j.val = true -> cmap j ∈ used c A (vmap w) := by
    intro j hj; rw [hustar_tb, Bool.or_eq_true, decide_eq_true_eq] at hj
    rcases hj with h | ⟨k, hk, hkj⟩
    . exact hs.huYes w j h
    . obtain ⟨hkm, hrwk⟩ := (mem_filter.mp hk).2; rw [hcc_un k.val hkm] at hkj; have hna := no_add hs.hA hs.hmin hrwk; have hmem : cmap j ∈ used c A (vmap w) ∪ used c A (vmap k) := hna ▸ mem_univ _; exact (mem_union.mp hmem).resolve_right (hs.huNo k j hkj)
  have hustar_lt : ustar < 64 := by
    have hfold_lt : ∀ n ≤ m, foldUn n < 64 := by
      intro n
      induction n with
      | zero => intro _; simp [foldUn]
      | succ n ih =>
        intro hnm; change (if Tstar.testBit n then foldUn n ||| cc.un n else foldUn n) < 64
        split_ifs
        . refine ol64 (ih (by omega)) ?_
          rw [hcc_un n (by omega)]; exact g6l s.uNo n
        . exact ih (by omega)
    exact ol64 (g6l s.uYes w.val) (hfold_lt m (le_refl m))
  have hpop_ustar : popc6 ustar ≤ (used c A (vmap w)).card := by
    rw [p6c hustar_lt]
    have hsub : (univ.filter fun j : Fin 6 => ustar.testBit j.val = true).image cmap ⊆ used c A (vmap w) := by intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hustar_sub_used j (mem_filter.mp hj).2
    calc _ = ((univ.filter fun j : Fin 6 => ustar.testBit j.val = true).image cmap).card :=
          (card_image_of_injective _ cmap.injective).symm
      _ ≤ (used c A (vmap w)).card := card_le_card hsub
  have hustar_disj : (ustar &&& wp.uNoW) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j < 6
    . by_cases h1 : ustar.testBit j = true
      . have h2 : wp.uNoW.testBit j = false := Bool.eq_false_iff.mpr fun hu =>
          hs.huNo w ⟨j, hj⟩ hu (hustar_sub_used ⟨j, hj⟩ h1)
        simp [h2]
      . simp [Bool.eq_false_iff.mpr h1]
    . have hj7 : 6 ≤ j := Nat.not_lt.mp hj
      have : ustar.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show ustar < 2 ^ 6 by omega) (Nat.pow_le_pow_right (by omega) hj7))
      simp [this]
  have hdC_add_ryW : dC + wp.ryW ≤ rdeg M A (vmap w) := by
    have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
    rw [show rdeg M A (vmap w) = (nb (remaining M A) (vmap w)).card from (nb_card hrem2 (vmap w)).symm]
    let S_W : Finset (Fin 12) := univ.filter fun u => (get12 s.rYes w.val &&& (0xfff - cMask)).testBit u.val = true
    have hryW_eq : wp.ryW = S_W.card := p12c (al4k (sl4k cMask)); rw [hryW_eq]
    have hdisj : Disjoint S_C S_W := by
      rw [disjoint_left]; intro u huC huW; have h1 : u.val < m := (mem_filter.mp huC).2.1; have h2 := (mem_filter.mp huW).2
      rw [Nat.testBit_and, tbc12 (lt_trans hcMask_lt (by omega)) u.isLt, hcMask_tb, decide_eq_true h1] at h2
      simp at h2
    have hsub : (S_C ∪ S_W).image vmap ⊆ nb (remaining M A) (vmap w) := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hu with h | h
      . exact mem_nb.mpr (mem_filter.mp h).2.2
      . have htb := (mem_filter.mp h).2; rw [Nat.testBit_and, Bool.and_eq_true] at htb; exact mem_nb.mpr (hs.hrYes w u htb.1)
    calc dC + S_W.card = (S_C ∪ S_W).card := (card_union_of_disjoint hdisj).symm
      _ = ((S_C ∪ S_W).image vmap).card := (card_image_of_injective _ vmap.injective).symm
      _ ≤ (nb (remaining M A) (vmap w)).card := card_le_card hsub
  have hrdMin_le : max wp.rdLoW (dC + wp.ryW) ≤ rdeg M A (vmap w) :=
    max_le (hs.hrdLo w) hdC_add_ryW
  have hcyc_rdeg_le : rdeg M A (vmap w) ≤ if hasCycEdge cc.m Tstar then min wp.rdHiW 5 else wp.rdHiW := by
    split_ifs with he
    . refine le_min (hs.hrdHi w) ?_
      by_contra! hgt
      have h5w : rdeg M A (vmap w) = 6 := le_antisymm (hs.hr6 (vmap w)) hgt
      have hm_ge4 : 4 ≤ m := by
        obtain ⟨hm3, hm6⟩ := hm
        by_contra! h3
        have hm3eq : m = 3 := by omega
        subst hm3eq; rw [show cc.m = 3 from hs_m] at he; simp [hasCycEdge] at he
      have hex : ∃ k : Fin 12, k.val < m /\ Tstar.testBit k.val = true /\ Tstar.testBit ((k.val + 1) % m) = true := by
        rw [show cc.m = m from hs_m] at he; obtain ⟨hm3, hm6⟩ := hm
        interval_cases m
        . obtain ⟨k, hk1, hk2⟩ := (hasCycEdge_4_iff hTstar_lt).mp he
          exact ⟨⟨k.val, by omega⟩, k.isLt, hk1, hk2⟩
        . obtain ⟨k, hk1, hk2⟩ := (hasCycEdge_5_iff hTstar_lt).mp he
          exact ⟨⟨k.val, by omega⟩, k.isLt, hk1, hk2⟩
        . obtain ⟨k, hk1, hk2⟩ := (hasCycEdge_6_iff hTstar_lt).mp he
          exact ⟨⟨k.val, by omega⟩, k.isLt, hk1, hk2⟩
      obtain ⟨k, hkm, hk1, hk2⟩ := hex
      let k1 : Fin 12 := ⟨(k.val + 1) % m, by have := Nat.mod_lt (k.val + 1) (by omega : 0 < m); omega⟩
      have hwk : ({vmap w, vmap k} : B) ∈ remaining M A := by rw [hTstar_tb, decide_eq_true_eq] at hk1; obtain ⟨k', hk', heq⟩ := hk1; have : k' = k := Fin.ext heq; subst this; exact (mem_filter.mp hk').2.2
      have hwk1 : ({vmap w, vmap k1} : B) ∈ remaining M A := by rw [hTstar_tb, decide_eq_true_eq] at hk2; obtain ⟨k', hk', heq⟩ := hk2; have : k' = k1 := Fin.ext heq; subst this; exact (mem_filter.mp hk').2.2
      have hkk1 : ({vmap k, vmap k1} : B) ∈ remaining M A := hs.hcyc_edge k hkm
      have hne_wk : w ≠ k := fun h => by subst h; omega
      have hne_wk1 : w ≠ k1 := fun h => by have := congrArg Fin.val h; have : k1.val < m := Nat.mod_lt _ (by omega); omega
      have hne_kk1 : k ≠ k1 := fun h => mem_pair_ne (mem_sdiff.mp hkk1).1 (congrArg vmap h)
      let g : Fin 3 -> V := ![vmap w, vmap k, vmap k1]
      refine hs.hno3 hm_ge4 g ⟨by omega, ?_, ?_, ?_⟩
      . intro a b hab; fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
        . exact (hne_wk hab).elim
        . exact (hne_wk1 hab).elim
        . exact (hne_wk hab.symm).elim
        . exact (hne_kk1 hab).elim
        . exact (hne_wk1 hab.symm).elim
        . exact (hne_kk1 hab.symm).elim
      . intro a; fin_cases a
        . exact h5w
        . exact hs.hcyc_rdeg k hkm
        . exact hs.hcyc_rdeg k1 (Nat.mod_lt _ (by omega))
      . intro a b; fin_cases a <;> fin_cases b <;> dsimp only [g]
        . exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
        . exact ⟨fun _ => by decide, fun _ => hwk⟩
        . exact ⟨fun _ => by decide, fun _ => hwk1⟩
        . exact ⟨fun _ => by decide, fun _ => Finset.pair_comm (vmap k) (vmap w) ▸ hwk⟩
        . exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
        . exact ⟨fun _ => by decide, fun _ => hkk1⟩
        . exact ⟨fun _ => by decide, fun _ => Finset.pair_comm (vmap k1) (vmap w) ▸ hwk1⟩
        . exact ⟨fun _ => by decide, fun _ => Finset.pair_comm (vmap k1) (vmap k) ▸ hkk1⟩
        . exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
    . exact hs.hrdHi w
  have hle1 : max wp.rdLoW (dC + wp.ryW) ≤ if hasCycEdge cc.m Tstar then min wp.rdHiW 5 else wp.rdHiW :=
    hrdMin_le.trans hcyc_rdeg_le
  have hcost_le : max wp.rdLoW (dC + wp.ryW) + popc6 ustar ≤ costW := add_le_add hrdMin_le hpop_ustar; have hle2 : max wp.rdLoW (dC + wp.ryW) + popc6 ustar ≤ wp.sCapW := hcost_le.trans (hs.sumCap_bound w)
  have hok : okPairFast cc wp.sCapW Tstar ustar (max wp.rdLoW (dC + wp.ryW)) = true := by
    have hgo : ∀ k ≤ m, okPairFast.go cc wp.sCapW Tstar ustar (max wp.rdLoW (dC + wp.ryW)) k = true := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkm; unfold okPairFast.go; rw [bzs]
        split_ifs with hTk hbad
        . exfalso
          rw [hTstar_tb, decide_eq_true_eq] at hTk; obtain ⟨k', hk', heq⟩ := hTk
          have hk'eq : k' = ⟨k, by omega⟩ := Fin.ext heq; rw [hk'eq] at hk'
          have hrwk := (mem_filter.mp hk').2.2
          have hpair := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin hrwk (hs.sumCap_bound w) (hs.sumCap_bound ⟨k, by omega⟩)
          have hov : popc6 (ustar &&& cc.uy k) ≤ (used c A (vmap w) ∩ used c A (vmap ⟨k, by omega⟩)).card := by
            rw [hcc_uy k (by omega), p6c (al64 (g6l s.uYes k))]
            have hsub : (univ.filter fun j : Fin 6 => (ustar &&& get6 s.uYes k).testBit j.val = true).image cmap ⊆
                used c A (vmap w) ∩ used c A (vmap ⟨k, by omega⟩) := by
              intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; have htb := (mem_filter.mp hj).2; rw [Nat.testBit_and, Bool.and_eq_true] at htb
              exact mem_inter.mpr ⟨hustar_sub_used j htb.1, hs.huYes ⟨k, by omega⟩ j htb.2⟩
            calc _ = ((univ.filter fun j : Fin 6 => (ustar &&& get6 s.uYes k).testBit j.val = true).image cmap).card :=
                  (card_image_of_injective _ cmap.injective).symm
              _ ≤ _ := card_le_card hsub
          have hrk5 := hs.hcyc_rdeg ⟨k, by omega⟩ (by omega)
          rw [hcc_sc k (by omega)] at hbad
          have hsc : wp.sCapW = sumCap s w.val := rfl; rw [hsc] at hbad; dsimp only at hpair; omega
        . exact ih (by omega)
        . exact ih (by omega)
    unfold okPairFast; rw [show cc.m = m from hs_m]; exact hgo m (le_refl m)
  have hinit_gen : ∀ (k dA uA : Nat), k ≤ m -> uA < 64 ->
      let res := initReqInfo.go cc wp.req k dA uA
      res.1 = dA + (univ.filter fun i : Fin k => wp.req.testBit i.val = true).card /\
      res.2 < 64 /\
      ∀ j, res.2.testBit j = (uA.testBit j || decide (∃ i < k, wp.req.testBit i = true /\ (cc.un i).testBit j = true)) := by
    intro k
    induction k with
    | zero =>
      intro dA uA _ huA
      refine ⟨by simp [initReqInfo.go], huA, fun j => by simp [initReqInfo.go]⟩
    | succ k ih =>
      intro dA uA hkm huA; unfold initReqInfo.go; rw [bzs]
      by_cases hreqk : wp.req.testBit k = true
      . rw [if_pos hreqk]
        have hunk_lt : cc.un k < 64 := by rw [hcc_un k (by omega)]; exact g6l s.uNo k
        obtain ⟨h1, h2, h3⟩ := ih (dA + 1) (uA ||| cc.un k) (by omega) (ol64 huA hunk_lt)
        refine ⟨?_, h2, ?_⟩
        . rw [h1]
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
            . intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_erase.mp hi).2).2⟩
            . intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            . intro i hi
              exact ⟨⟨i.val, by omega⟩, mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩⟩, Fin.ext rfl⟩
          omega
        . intro j; rw [h3 j, Nat.testBit_or]
          by_cases hu : uA.testBit j = true
          . simp [hu]
          . have huf := Bool.eq_false_iff.mpr hu; simp only [huf, Bool.false_or]
            by_cases hk : (cc.un k).testBit j = true
            . simp only [hk, Bool.true_or]; exact (decide_eq_true ⟨k, Nat.lt_succ_self k, hreqk, hk⟩).symm
            . have hkf := Bool.eq_false_iff.mpr hk; simp only [hkf, Bool.false_or, decide_eq_decide]
              constructor
              . rintro ⟨i, hik, h1', h2'⟩; exact ⟨i, by omega, h1', h2'⟩
              . rintro ⟨i, hik, h1', h2'⟩
                have hne : i ≠ k := fun h => by subst h; rw [h2'] at hkf; exact Bool.noConfusion hkf
                exact ⟨i, by omega, h1', h2'⟩
      . have hreqkf := Bool.eq_false_iff.mpr hreqk
        rw [if_neg (by simp [hreqkf])]
        obtain ⟨h1, h2, h3⟩ := ih dA uA (by omega) huA
        refine ⟨?_, h2, ?_⟩
        . rw [h1]; congr 1
          refine card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
          . intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
          . intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          . intro i hi
            have hne : i.val ≠ k := fun h => by have hf := (mem_filter.mp hi).2; rw [h, hreqkf] at hf; exact Bool.noConfusion hf
            exact ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, Fin.ext rfl⟩
        . intro j; rw [h3 j]; congr 1; simp only [decide_eq_decide]
          constructor
          . rintro ⟨i, hik, h1', h2'⟩; exact ⟨i, by omega, h1', h2'⟩
          . rintro ⟨i, hik, h1', h2'⟩
            have hne : i ≠ k := fun h => by subst h; rw [hreqkf] at h1'; exact Bool.noConfusion h1'
            exact ⟨i, by omega, h1', h2'⟩
  obtain ⟨hd0_eq, hu0_lt, hu0_tb⟩ := hinit_gen m 0 wp.uYesW (le_refl m) (g6l s.uYes w.val); change (initReqInfo.go cc wp.req m 0 wp.uYesW).1 = _ at hd0_eq
  have hinit_eq : initReqInfo cc wp.req wp.uYesW = initReqInfo.go cc wp.req m 0 wp.uYesW := by unfold initReqInfo; rw [show cc.m = m from hs_m]
  rw [← hinit_eq] at hd0_eq hu0_lt hu0_tb; rw [zero_add] at hd0_eq; set d0 := (initReqInfo cc wp.req wp.uYesW).1; set u0 := (initReqInfo cc wp.req wp.uYesW).2
  have hu0_sub_ustar : ∀ j, u0.testBit j = true -> ustar.testBit j = true := by
    intro j hj; rw [hu0_tb j, Bool.or_eq_true, decide_eq_true_eq] at hj; rw [hustar_tb j, Bool.or_eq_true, decide_eq_true_eq]
    rcases hj with h | ⟨i, him, hreqi, huni⟩
    . exact Or.inl h
    . right
      have hTi := hreq_sub_T i hreqi; rw [hTstar_tb, decide_eq_true_eq] at hTi; obtain ⟨k, hk, hki⟩ := hTi; exact ⟨k, hk, hki.symm ▸ huni⟩
  have hu0_disj : (u0 &&& wp.uNoW) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : u0.testBit j = true
    . have hst := hu0_sub_ustar j hj; have hz := congrArg (fun n => n.testBit j) hustar_disj; rw [Nat.testBit_and, Nat.zero_testBit, hst, Bool.true_and] at hz; simp [hz]
    . simp [Bool.eq_false_iff.mpr hj]
  have hd0_add_diff : d0 + (univ.filter fun i : Fin m => wp.req.testBit i.val = false /\ Tstar.testBit i.val = true).card = dC := by
    rw [hd0_eq]
    have hdisj : Disjoint (univ.filter fun i : Fin m => wp.req.testBit i.val = true)
        (univ.filter fun i : Fin m => wp.req.testBit i.val = false /\ Tstar.testBit i.val = true) := by
      rw [disjoint_left]; intro i h1 h2; have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2.1; rw [h1'] at h2'; exact Bool.noConfusion h2'
    rw [← card_union_of_disjoint hdisj]
    refine card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
    . intro i hi
      have hTi : Tstar.testBit i.val = true := by
        rcases mem_union.mp hi with h | h
        . exact hreq_sub_T i.val (mem_filter.mp h).2
        . exact (mem_filter.mp h).2.2
      rw [hTstar_tb, decide_eq_true_eq] at hTi; obtain ⟨k, hk, hki⟩ := hTi
      have : k = ⟨i.val, by omega⟩ := Fin.ext hki; exact this ▸ hk
    . intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    . intro k hk; have hkm : k.val < m := (mem_filter.mp hk).2.1
      have hTk : Tstar.testBit k.val = true := by rw [hTstar_tb, decide_eq_true_eq]; exact ⟨k, hk, rfl⟩
      refine ⟨⟨k.val, hkm⟩, ?_, Fin.ext rfl⟩
      by_cases hr : wp.req.testBit k.val = true
      . exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hr⟩)
      . exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Bool.eq_false_iff.mpr hr, hTk⟩)
  have hd0_le_rdHi : d0 + wp.ryW ≤ wp.rdHiW := by
    have : (if hasCycEdge cc.m Tstar then min wp.rdHiW 5 else wp.rdHiW) ≤ wp.rdHiW := by split_ifs <;> omega
    omega
  have hu0_cond_f : ((u0 &&& wp.uNoW) != 0 || d0 + wp.ryW > wp.rdHiW) = false := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_lt]; exact ⟨hu0_disj, hd0_le_rdHi⟩
  have hge_m : ∀ i, m ≤ i -> Tstar.testBit i = wp.req.testBit i := by
    intro i hi
    have h1 : Tstar.testBit i = false := by rw [hTstar_tb, decide_eq_false_iff_not]; rintro ⟨k, hk, rfl⟩; have := (mem_filter.mp hk).2.1; omega
    have h2 : wp.req.testBit i = false := by simp only [wp, getWParams, Nat.testBit_and, hcMask_tb, decide_eq_false (Nat.not_lt.mpr hi), Bool.and_false]
    rw [h1, h2]
  have hfree_m : ∀ i < m, wp.req.testBit i = false -> Tstar.testBit i = true -> (wp.avail - wp.req).testBit i = true := by
    intro i him hrf hTt
    have h7 : i < 6 := by omega
    rw [testBit_sub_of_and_eq_64 havail_lt128 hreq_lt128 (Nat.and_comm wp.avail wp.req ▸ hreq_and_avail) i h7]; simp [hT_sub_avail i hTt, hrf]
  have hzero_m : ∀ i, Tstar.testBit i = false -> wp.req.testBit i = false := by
    intro i hTf
    by_contra h
    have hrt : wp.req.testBit i = true := Bool.eq_true_of_not_eq_false h; rw [hreq_sub_T i hrt] at hTf; exact Bool.noConfusion hTf
  have hustar_eq_u0 : ∀ j, ustar.testBit j =
      (u0.testBit j || decide (∃ i < m, wp.req.testBit i = false /\ Tstar.testBit i = true /\ (cc.un i).testBit j = true)) := by
    intro j; rw [hustar_tb j, hu0_tb j]
    by_cases hw : wp.uYesW.testBit j = true
    . simp [hw]
    . have hwf := Bool.eq_false_iff.mpr hw; simp only [hwf, Bool.false_or]; rw [← Bool.decide_or]; simp only [decide_eq_decide]
      constructor
      . rintro ⟨k, hk, hkj⟩
        have hkm := (mem_filter.mp hk).2.1
        have hTk : Tstar.testBit k.val = true := by rw [hTstar_tb, decide_eq_true_eq]; exact ⟨k, hk, rfl⟩
        by_cases hr : wp.req.testBit k.val = true
        . exact Or.inl ⟨k.val, hkm, hr, hkj⟩
        . exact Or.inr ⟨k.val, hkm, Bool.eq_false_iff.mpr hr, hTk, hkj⟩
      . rintro (⟨i, him, hri, huni⟩ | ⟨i, him, _, hTi, huni⟩)
        . have hTi := hreq_sub_T i hri; rw [hTstar_tb, decide_eq_true_eq] at hTi; obtain ⟨k, hk, hki⟩ := hTi; exact ⟨k, hk, hki.symm ▸ huni⟩
        . rw [hTstar_tb, decide_eq_true_eq] at hTi; obtain ⟨k, hk, hki⟩ := hTi; exact ⟨k, hk, hki.symm ▸ huni⟩
  have hun_lt_m : ∀ i < m, cc.un i < 64 := fun i hi => by rw [hcc_un i hi]; exact g6l s.uNo i
  have hmaxD : (computeMaxDP cc wp).1 = true /\ dC ≤ (computeMaxDP cc wp).2 := by
    unfold computeMaxDP
    rw [if_neg (by simp [hreq_and_avail])]
    dsimp only
    rw [if_neg (by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_ne_iff, not_lt]
      exact ⟨hu0_disj, hd0_le_rdHi⟩)]
    rw [show cc.m = m from hs_m]
    exact foldValidFast_sound (P := fun p : Bool × Nat => p.1 = true /\ dC ≤ p.2)
      (Tstar := Tstar) (dstar := dC) (ustar := ustar)
      (fun _ d _ p hp => ⟨rfl, by rw [hp.1]; simp only [↓reduceIte]; exact hp.2.trans (le_max_left _ _)⟩)
      (fun p => ⟨rfl, by split_ifs <;> [exact le_max_right _ _; exact le_refl dC]⟩)
      m wp.req d0 u0 (false, 0) hge_m (fun i _ h => hreq_sub_T i h) hfree_m hzero_m
      hd0_add_diff hustar_eq_u0 hustar_disj hle1 hle2 hok hu0_lt hustar_lt hun_lt_m
  refine ⟨hmaxD.1, hmaxD.2, fun a b => ?_⟩
  unfold computeDualWP
  rw [if_neg (by simp [hreq_and_avail])]
  dsimp only
  rw [if_neg (by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_ne_iff, not_lt]
    exact ⟨hu0_disj, hd0_le_rdHi⟩)]
  rw [show cc.m = m from hs_m]; have hcost_star : max wp.rdLoW (dC + wp.ryW) + popc6 ustar ≤ costW := hcost_le
  have his9_le : (if max wp.rdLoW (dC + wp.ryW) + popc6 ustar ≥ 10 then 1 else 0) ≤ is9W := by dsimp only [is9W]; split_ifs <;> omega
  have hv_le : 50 + (max wp.rdLoW (dC + wp.ryW) + popc6 ustar) + b * (if max wp.rdLoW (dC + wp.ryW) + popc6 ustar ≥ 10 then 1 else 0) - a * dC ≤
      50 + costW + b * is9W - a * dC := by
    have : b * (if max wp.rdLoW (dC + wp.ryW) + popc6 ustar ≥ 10 then 1 else 0) ≤ b * is9W := Nat.mul_le_mul_left b his9_le; omega
  exact foldValidFast_sound
    (P := fun p : Bool × Nat => p.1 = true /\ p.2 ≤ 50 + costW + b * is9W - a * dC)
    (Tstar := Tstar) (dstar := dC) (ustar := ustar)
    (fun _ d cost p hp => ⟨rfl, by rw [hp.1]; simp only [↓reduceIte]; exact (min_le_left _ _).trans hp.2⟩)
    (fun p => ⟨rfl, by
      by_cases hp1 : p.1 = true
      . rw [if_pos hp1]; exact (min_le_right _ _).trans hv_le
      . rw [if_neg hp1]; exact hv_le⟩)
    m wp.req d0 u0 (false, 100000) hge_m (fun i _ h => hreq_sub_T i h) hfree_m hzero_m
    hd0_add_diff hustar_eq_u0 hustar_disj hle1 hle2 hok hu0_lt hustar_lt hun_lt_m
private lemma WParams.eq_of_beq {a b : WParams} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  change (((((((a1 == b1 && a2 == b2) && a3 == b3) && a4 == b4) && a5 == b5) && a6 == b6) && a7 == b7) && a8 == b8) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl
private lemma checkDualDC_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {code : Nat}
    (hdead : checkDualDC s code = true) : False := by
  have hs_m := hs.hs_m
  have hsumC_gen : ∀ (n sA dA : Nat), n ≤ m ->
      let r := sumCAndD9.go s n sA dA
      r.1 = sA + ∑ k ∈ (univ : Finset (Fin 12)).filter (fun k => k.val < n), (6 + popc6 (get6 s.uYes k.val)) /\
      r.2 = dA + ((univ : Finset (Fin 12)).filter (fun k => k.val < n /\ 6 + popc6 (get6 s.uYes k.val) ≥ 10)).card := by
    intro n
    induction n with
    | zero =>
      intro sA dA _; unfold sumCAndD9.go
      have h1 : (univ : Finset (Fin 12)).filter (fun k => k.val < 0) = ∅ := by ext x; simp
      have h2 : (univ : Finset (Fin 12)).filter (fun k => k.val < 0 /\ 6 + popc6 (get6 s.uYes k.val) ≥ 10) = ∅ := by ext x; simp
      rw [h1, h2, sum_empty, card_empty, add_zero, add_zero]; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro sA dA hnm; unfold sumCAndD9.go
      obtain ⟨h1, h2⟩ := ih (sA + (6 + popc6 (get6 s.uYes n))) (if 6 + popc6 (get6 s.uYes n) ≥ 10 then dA + 1 else dA) (by omega)
      refine ⟨?_, ?_⟩
      . rw [h1]
        have hsp : (univ : Finset (Fin 12)).filter (fun k => k.val < n + 1) =
            insert ⟨n, by omega⟩ ((univ : Finset (Fin 12)).filter (fun k => k.val < n)) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hsp, sum_insert (by simp)]; dsimp only; omega
      . rw [h2]
        by_cases h10 : 6 + popc6 (get6 s.uYes n) ≥ 10
        . rw [if_pos h10]
          have hsp : (univ : Finset (Fin 12)).filter (fun k => k.val < n + 1 /\ 6 + popc6 (get6 s.uYes k.val) ≥ 10) =
              insert ⟨n, by omega⟩ ((univ : Finset (Fin 12)).filter (fun k => k.val < n /\ 6 + popc6 (get6 s.uYes k.val) ≥ 10)) := by
            ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
            constructor
            . rintro ⟨hx, hge⟩; by_cases hxn : x.val = n; exact Or.inl hxn; exact Or.inr ⟨by omega, hge⟩
            . rintro (rfl | ⟨hx, hge⟩); exact ⟨by omega, h10⟩; exact ⟨by omega, hge⟩
          rw [hsp, card_insert_of_notMem (by simp)]; omega
        . rw [if_neg h10]
          have hsp : (univ : Finset (Fin 12)).filter (fun k => k.val < n + 1 /\ 6 + popc6 (get6 s.uYes k.val) ≥ 10) =
              (univ : Finset (Fin 12)).filter (fun k => k.val < n /\ 6 + popc6 (get6 s.uYes k.val) ≥ 10) := by
            ext x; simp only [mem_filter, mem_univ, true_and]
            constructor
            . rintro ⟨hx, hge⟩
              have hne : x.val ≠ n := fun h => h10 (h ▸ hge)
              exact ⟨by omega, hge⟩
            . rintro ⟨hx, hge⟩; exact ⟨by omega, hge⟩
          rw [hsp]
  obtain ⟨hsumC_eq, hd9C_eq⟩ := hsumC_gen m 0 0 (le_refl m); rw [zero_add] at hsumC_eq hd9C_eq; set sumC := (sumCAndD9 s).1; set d9C := (sumCAndD9 s).2
  have hsumC_unfold : sumCAndD9 s = sumCAndD9.go s m 0 0 := by unfold sumCAndD9; rw [hs_m]
  rw [← hsumC_unfold] at hsumC_eq hd9C_eq
  let C_idx : Finset (Fin 12) := univ.filter fun k => k.val < m
  let W_idx : Finset (Fin 12) := univ.filter fun w => m ≤ w.val
  have hsumC_le : sumC ≤ ∑ k ∈ C_idx, (rdeg M A (vmap k) + (used c A (vmap k)).card) := by
    show (sumCAndD9 s).1 ≤ _
    rw [hsumC_eq]
    refine sum_le_sum fun k hk => ?_
    have hkm : k.val < m := (mem_filter.mp hk).2; rw [hs.hcyc_rdeg k hkm]; exact Nat.add_le_add_left (hs.uy_le_used k) 6
  let D9_idx : Finset (Fin 12) := univ.filter fun v => pd M (vmap v) = 9
  have hD9_le5 : D9_idx.card ≤ 5 := by
    have hbij : D9_idx.card = (univ.filter fun v : V => pd M v = 9).card := by
      refine card_bij (fun v _ => vmap v) ?_ (fun a _ b _ h => vmap.injective h) ?_
      . intro v hv; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
      . intro x hx; exact ⟨vmap.symm x, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hx).2⟩, vmap.apply_symm_apply x⟩
    rw [hbij]; exact card_D9_le_five hL hM
  have hd9C_le : d9C ≤ (D9_idx ∩ C_idx).card := by
    show (sumCAndD9 s).2 ≤ _
    rw [hd9C_eq]
    refine card_le_card fun k hk => ?_
    obtain ⟨hkm, h10⟩ := (mem_filter.mp hk).2
    have hge : 10 ≤ rdeg M A (vmap k) + (used c A (vmap k)).card := by rw [hs.hcyc_rdeg k hkm]; have := hs.uy_le_used k; omega
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, pd_eq_nine_of_rdeg_add_used_ge_ten hM hc hs.hA hge⟩, mem_filter.mpr ⟨mem_univ _, hkm⟩⟩
  have hd9C_le5 : d9C ≤ 5 := hd9C_le.trans ((card_le_card inter_subset_left).trans hD9_le5)
  have htot_le100 : (∑ k ∈ C_idx, (rdeg M A (vmap k) + (used c A (vmap k)).card)) + (∑ w ∈ W_idx, (rdeg M A (vmap w) + (used c A (vmap w)).card)) ≤ 100 := by
    have hdisj : Disjoint C_idx W_idx := by rw [disjoint_left]; intro x h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : C_idx ∪ W_idx = univ := by ext x; simp only [C_idx, W_idx, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
    rw [← sum_union hdisj, hun, sum_add_distrib]
    have h1 : (∑ v : Fin 12, rdeg M A (vmap v)) = ∑ x : V, rdeg M A x :=
      Equiv.sum_comp vmap (rdeg M A)
    have h2 : (∑ v : Fin 12, (used c A (vmap v)).card) = ∑ x : V, (used c A x).card :=
      Equiv.sum_comp vmap (fun x => (used c A x).card)
    have h100 := sum_rdeg_add_used_le_100 hL hM hc hs.hA; omega
  unfold checkDualDC at hdead; dsimp only at hdead; rw [hs_m] at hdead
  by_cases hc66 : code = 66
  . rw [if_pos (by simp [hc66])] at hdead
    have := of_decide_eq_true hdead; omega
  rw [if_neg (by simp [hc66]), if_neg (by omega : ¬ d9C > 5)] at hdead
  let cc := mkCycCache s; let cMask := (1 <<< m) - 1
  by_cases hc64 : code = 64
  . rw [if_pos (by simp [hc64])] at hdead
    have hgo : ∀ rem ≤ 12, checkDualDC.anyEmpty s m cc cMask rem = false := by
      intro rem
      induction rem with
      | zero => intro _; rfl
      | succ rem ih =>
        intro hle; unfold checkDualDC.anyEmpty
        by_cases hwm : 11 - rem < m
        . rw [if_pos hwm]; exact ih (by omega)
        . rw [if_neg hwm]
          have hreal := (computeW_real_T hs ⟨11 - rem, by omega⟩ (by show m ≤ 11 - rem; omega)).1
          change (computeMaxDP cc (getWParams s cMask (11 - rem))).1 = true at hreal; rw [hreal]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih (by omega)
    rw [hgo 12 (le_refl 12)] at hdead; exact Bool.noConfusion hdead
  rw [if_neg (by simp [hc64])] at hdead
  by_cases hc65 : code = 65
  . rw [if_pos (by simp [hc65])] at hdead
    have hgo : ∀ (rem tot : Nat) (prev : Option (WParams × Nat)), rem ≤ 12 -> (∀ pwp pmd, prev = some (pwp, pmd) -> computeMaxDP cc pwp = (true, pmd)) -> (∑ w ∈ W_idx.filter (fun w => w.val < 12 - rem), ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card) ≤ tot -> checkDualDC.goSum s m cc cMask rem tot prev = false := by
      intro rem
      induction rem with
      | zero =>
        intro tot prev _ _ hle; unfold checkDualDC.goSum
        have hflt : W_idx.filter (fun w => w.val < 12 - 0) = W_idx := by ext w; simp
        rw [hflt, hs.hcyc_out] at hle; simp only [decide_eq_false_iff_not, not_lt]; exact hle
      | succ rem ih =>
        intro tot prev hrem hprev hle; unfold checkDualDC.goSum; set wv := 11 - rem
        have hwv12 : wv < 12 := by omega
        by_cases hwm : wv < m
        . rw [if_pos hwm]
          refine ih tot prev (by omega) hprev ?_
          have hflt : W_idx.filter (fun w => w.val < 12 - rem) = W_idx.filter (fun w => w.val < 12 - (rem + 1)) := by ext w; simp only [W_idx, mem_filter, mem_univ, true_and]; omega
          rw [hflt]; exact hle
        . rw [if_neg hwm]
          have hw_ge : m ≤ wv := by omega
          have hreal := computeW_real_T hs ⟨wv, hwv12⟩ hw_ge; set wp := getWParams s cMask wv
          have hstep_sum : ∀ md, ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap ⟨wv, hwv12⟩, vmap k} : B) ∈ remaining M A).card ≤ md -> (∑ w ∈ W_idx.filter (fun w => w.val < 12 - rem), ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card) ≤ tot + md := by
            intro md hmd
            have hsp : W_idx.filter (fun w => w.val < 12 - rem) =
                insert ⟨wv, hwv12⟩ (W_idx.filter (fun w => w.val < 12 - (rem + 1))) := by
              ext w; simp only [W_idx, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
            rw [hsp, sum_insert (by simp; omega)]; omega
          cases prev with
          | none =>
            dsimp only; have h1 : (computeMaxDP cc wp).1 = true := hreal.1
            have h2 : ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap ⟨wv, hwv12⟩, vmap k} : B) ∈ remaining M A).card ≤ (computeMaxDP cc wp).2 := hreal.2.1
            simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ih (tot + (computeMaxDP cc wp).2) (some (wp, (computeMaxDP cc wp).2)) (by omega)
              (fun pwp pmd heq => by cases heq; exact Prod.ext h1 rfl) (hstep_sum _ h2)
          | some p =>
            rcases p with ⟨pwp, pmd⟩
            dsimp only
            by_cases heq : (wp == pwp) = true
            . rw [if_pos heq]; have hwp_eq : wp = pwp := WParams.eq_of_beq heq; have hcomp : computeMaxDP cc wp = (true, pmd) := hwp_eq ▸ hprev pwp pmd rfl
              have h2 : ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap ⟨wv, hwv12⟩, vmap k} : B) ∈ remaining M A).card ≤ pmd := by have := hreal.2.1; rw [hcomp] at this; exact this
              exact ih (tot + pmd) (some (pwp, pmd)) (by omega) hprev (hstep_sum pmd h2)
            . rw [if_neg heq]; have h1 : (computeMaxDP cc wp).1 = true := hreal.1
              have h2 : ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap ⟨wv, hwv12⟩, vmap k} : B) ∈ remaining M A).card ≤ (computeMaxDP cc wp).2 := hreal.2.1
              simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact ih (tot + (computeMaxDP cc wp).2) (some (wp, (computeMaxDP cc wp).2)) (by omega)
                (fun pwp' pmd' heq' => by cases heq'; exact Prod.ext h1 rfl) (hstep_sum _ h2)
    have h0 := hgo 12 0 none (le_refl 12) (fun _ _ h => nomatch h) (by
      have : W_idx.filter (fun w => w.val < 12 - 12) = ∅ := by ext x; simp
      rw [this, sum_empty])
    rw [h0] at hdead; exact Bool.noConfusion hdead
  rw [if_neg (by simp [hc65])] at hdead
  set a := code &&& 7; set b := (code >>> 3) &&& 7; set remD9 := 5 - d9C; set nW := 12 - m; set rhs := nW * 50 + (100 - sumC) + b * remD9 - a * (4 * m)
  have hgo : ∀ (rem lhs : Nat) (prev : Option (WParams × Nat)), rem ≤ 12 -> (∀ pwp pbw, prev = some (pwp, pbw) -> computeDualWP cc pwp a b = (true, pbw)) -> lhs ≤ ∑ w ∈ W_idx.filter (fun w => w.val < 12 - rem), (50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) + b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) - a * ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card) ->
      checkDualDC.goDual s m cc cMask a b rhs rem lhs prev = false := by
    intro rem
    induction rem with
    | zero =>
      intro lhs prev _ _ hle; unfold checkDualDC.goDual
      have hflt : W_idx.filter (fun w => w.val < 12 - 0) = W_idx := by ext w; simp
      rw [hflt] at hle
      have hW_card : W_idx.card = nW := by dsimp [W_idx, nW]; obtain ⟨hm3, hm6⟩ := hm; interval_cases m <;> decide
      have hsum_le : ∑ w ∈ W_idx, (50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) + b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) - a * ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card) ≤ rhs := by
        have hterm : ∀ w ∈ W_idx, a * ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card ≤ 50 := by
          intro w _
          have ha7 : a ≤ 7 := by have : a < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega); omega
          have hd_le6 : ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card ≤ 6 := by
            have hsub : ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A) ⊆ C_idx :=
              fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.1⟩
            have hCcard : C_idx.card = m := by dsimp [C_idx]; obtain ⟨hm3, hm6⟩ := hm; interval_cases m <;> decide
            exact (card_le_card hsub).trans (by omega)
          nlinarith
        have hadd_eq : (∑ w ∈ W_idx, (50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) + b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) - a * ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card)) + a * (∑ w ∈ W_idx, ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card) =
            nW * 50 + (∑ w ∈ W_idx, (rdeg M A (vmap w) + (used c A (vmap w)).card)) +
            b * (∑ w ∈ W_idx, if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) := by
          rw [mul_sum, ← sum_add_distrib]
          have hcongr : ∑ w ∈ W_idx, ((50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) + b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) - a * ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card) + a * ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card) =
              ∑ w ∈ W_idx, (50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) + b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0)) := by
            refine sum_congr rfl fun w hw => Nat.sub_add_cancel (by have := hterm w hw; omega)
          rw [hcongr, sum_add_distrib, sum_add_distrib, sum_const, hW_card, smul_eq_mul, ← mul_sum]
        rw [hs.hcyc_out] at hadd_eq
        have hd9W_le : (∑ w ∈ W_idx, if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) ≤ remD9 := by
          have h1 : (∑ w ∈ W_idx, if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) =
              (W_idx.filter fun w => rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10).card := by
            rw [← sum_filter, card_eq_sum_ones]
          rw [h1]
          have hsub : W_idx.filter (fun w => rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10) ⊆ D9_idx ∩ W_idx := by intro w hw; obtain ⟨hwW, h10⟩ := mem_filter.mp hw; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, pd_eq_nine_of_rdeg_add_used_ge_ten hM hc hs.hA h10⟩, hwW⟩
          have hdisj : Disjoint (D9_idx ∩ C_idx) (D9_idx ∩ W_idx) := by rw [disjoint_left]; intro x h1 h2; have := (mem_filter.mp (mem_inter.mp h1).2).2; have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
          have hun : (D9_idx ∩ C_idx) ∪ (D9_idx ∩ W_idx) ⊆ D9_idx := union_subset inter_subset_left inter_subset_left; have hle_tot := (card_le_card hun).trans hD9_le5; rw [card_union_of_disjoint hdisj] at hle_tot; have := card_le_card hsub; omega
        have hb_mul : b * (∑ w ∈ W_idx, if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) ≤ b * remD9 :=
          Nat.mul_le_mul_left b hd9W_le
        omega
      simp only [decide_eq_false_iff_not, not_lt]; exact hle.trans hsum_le
    | succ rem ih =>
      intro lhs prev hrem hprev hle; unfold checkDualDC.goDual; set wv := 11 - rem
      have hwv12 : wv < 12 := by omega
      by_cases hwm : wv < m
      . rw [if_pos hwm]
        refine ih lhs prev (by omega) hprev ?_
        have hflt : W_idx.filter (fun w => w.val < 12 - rem) = W_idx.filter (fun w => w.val < 12 - (rem + 1)) := by ext w; simp only [W_idx, mem_filter, mem_univ, true_and]; omega
        rw [hflt]; exact hle
      . rw [if_neg hwm]
        have hw_ge : m ≤ wv := by omega
        have hreal := (computeW_real_T hs ⟨wv, hwv12⟩ hw_ge).2.2 a b; set wp := getWParams s cMask wv
        have hstep_sum : ∀ bw, bw ≤ 50 + (rdeg M A (vmap ⟨wv, hwv12⟩) + (used c A (vmap ⟨wv, hwv12⟩)).card) + b * (if rdeg M A (vmap ⟨wv, hwv12⟩) + (used c A (vmap ⟨wv, hwv12⟩)).card ≥ 10 then 1 else 0) -
              a * ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap ⟨wv, hwv12⟩, vmap k} : B) ∈ remaining M A).card ->
            lhs + bw ≤ ∑ w ∈ W_idx.filter (fun w => w.val < 12 - rem), (50 + (rdeg M A (vmap w) + (used c A (vmap w)).card) + b * (if rdeg M A (vmap w) + (used c A (vmap w)).card ≥ 10 then 1 else 0) - a * ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card) := by
          intro bw hbw
          have hsp : W_idx.filter (fun w => w.val < 12 - rem) =
              insert ⟨wv, hwv12⟩ (W_idx.filter (fun w => w.val < 12 - (rem + 1))) := by
            ext w; simp only [W_idx, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
          rw [hsp, sum_insert (by simp; omega)]; omega
        cases prev with
        | none =>
          dsimp only; have h1 : (computeDualWP cc wp a b).1 = true := hreal.1; simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih (lhs + (computeDualWP cc wp a b).2) (some (wp, (computeDualWP cc wp a b).2)) (by omega)
            (fun pwp pbw heq => by cases heq; exact Prod.ext h1 rfl) (hstep_sum _ hreal.2)
        | some p =>
          rcases p with ⟨pwp, pbw⟩
          dsimp only
          by_cases heq : (wp == pwp) = true
          . rw [if_pos heq]; have hwp_eq : wp = pwp := WParams.eq_of_beq heq; have hcomp : computeDualWP cc wp a b = (true, pbw) := hwp_eq ▸ hprev pwp pbw rfl; have h2 := hreal.2; rw [hcomp] at h2
            exact ih (lhs + pbw) (some (pwp, pbw)) (by omega) hprev (hstep_sum pbw h2)
          . rw [if_neg heq]; have h1 : (computeDualWP cc wp a b).1 = true := hreal.1; simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ih (lhs + (computeDualWP cc wp a b).2) (some (wp, (computeDualWP cc wp a b).2)) (by omega)
              (fun pwp' pbw' heq' => by cases heq'; exact Prod.ext h1 rfl) (hstep_sum _ hreal.2)
  have h0 := hgo 12 0 none (le_refl 12) (fun _ _ h => nomatch h) (Nat.zero_le _); rw [h0] at hdead; exact Bool.noConfusion hdead
private lemma getAEdge_mem {es : List (Nat × Nat × Nat)} {k : Nat} {e : Nat × Nat × Nat} (h : getAEdge es k = some e) : e ∈ es := by
  unfold getAEdge at h
  cases hd : es.drop k with
  | nil => rw [hd] at h; dsimp only at h; exact nomatch h
  | cons x xs =>
    rw [hd] at h; have hx : x = e := Option.some.inj h; subst hx; exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
private lemma Snd.setRdLo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {a : Fin 12} {val : Nat}
    (hval : val ≤ rdeg M A (vmap a)) :
    Snd hL hM hc m hm vmap cmap A (setRdLo s a.val val) := by
  unfold setRdLo; dsimp only
  split_ifs with hgt
  . have hval8 : val < 8 := by have := hs.hr6 (vmap a); omega
    have hand7 : val &&& 7 = val := by
      have : ∀ x : Fin 8, x.val &&& 7 = x.val := by decide
      exact this ⟨val, hval8⟩
    refine { hs with
      hrdLo := fun v => by
        rw [get3_set3 a.isLt v.isLt]
        split_ifs with hva
        . rw [hand7, show v = a from Fin.ext hva]; exact hval
        . exact hs.hrdLo v }
  . exact hs
private lemma Snd.setRdHi_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {a : Fin 12} {val : Nat}
    (hval : rdeg M A (vmap a) ≤ val) :
    Snd hL hM hc m hm vmap cmap A (setRdHi s a.val val) := by
  unfold setRdHi; dsimp only
  split_ifs with hlt
  . have hval8 : val < 8 := lt_trans hlt (g3l s.rdHi a.val)
    have hand7 : val &&& 7 = val := by
      have : ∀ x : Fin 8, x.val &&& 7 = x.val := by decide
      exact this ⟨val, hval8⟩
    refine { hs with
      hrdHi := fun v => by
        rw [get3_set3 a.isLt v.isLt]
        split_ifs with hva
        . rw [hand7, show v = a from Fin.ext hva]; exact hval
        . exact hs.hrdHi v
      hrdHi_le6 := fun v => by
        rw [get3_set3 a.isLt v.isLt]
        split_ifs with hva
        . have hle6 : val ≤ 6 := by have := hs.hrdHi_le6 a; omega
          have hand : val &&& 7 = val := by
            have h8 : ∀ x : Fin 8, x.val &&& 7 = x.val := by decide
            exact h8 ⟨val, by omega⟩
          rw [hand]; exact hle6
        . exact hs.hrdHi_le6 v }
  . exact hs
private lemma Snd.orRYes_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {a b : Fin 12}
    (he : ({vmap a, vmap b} : B) ∈ remaining M A) :
    Snd hL hM hc m hm vmap cmap A { s with rYes := or12 s.rYes a.val b.val } := by
  refine { hs with
    hrYes := fun u v huv => by
      rw [tb12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      . exact hs.hrYes u v h1
      . rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        . obtain ⟨h1, h2⟩ := of_decide_eq_true h2a; rw [show u = a from Fin.ext h1, show v = b from Fin.ext h2]; exact he
        . obtain ⟨h1, h2⟩ := of_decide_eq_true h2b; rw [show u = b from Fin.ext h1, show v = a from Fin.ext h2, Finset.pair_comm]; exact he
    hrYes_sym := fun u v => by
      rw [tb12 a.isLt b.isLt u.isLt v.isLt, tb12 a.isLt b.isLt v.isLt u.isLt, hs.hrYes_sym u v]
      have h1 : (decide (u.val = a.val /\ v.val = b.val) || decide (u.val = b.val /\ v.val = a.val)) =
          (decide (v.val = a.val /\ u.val = b.val) || decide (v.val = b.val /\ u.val = a.val)) := by
        rw [Bool.or_comm]; congr 1 <;> simp only [decide_eq_decide] <;> exact and_comm
      rw [h1] }
private lemma Snd.orRNo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {a b : Fin 12}
    (he : ({vmap a, vmap b} : B) ∉ remaining M A) :
    Snd hL hM hc m hm vmap cmap A { s with rNo := or12 s.rNo a.val b.val } := by
  refine { hs with
    hrNo := fun u v huv => by
      rw [tb12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      . exact hs.hrNo u v h1
      . rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        . obtain ⟨h1, h2⟩ := of_decide_eq_true h2a; rw [show u = a from Fin.ext h1, show v = b from Fin.ext h2]; exact he
        . obtain ⟨h1, h2⟩ := of_decide_eq_true h2b; rw [show u = b from Fin.ext h1, show v = a from Fin.ext h2, Finset.pair_comm]; exact he
    hrNo_sym := fun u v => by
      rw [tb12 a.isLt b.isLt u.isLt v.isLt, tb12 a.isLt b.isLt v.isLt u.isLt, hs.hrNo_sym u v]
      have h1 : (decide (u.val = a.val /\ v.val = b.val) || decide (u.val = b.val /\ v.val = a.val)) =
          (decide (v.val = a.val /\ u.val = b.val) || decide (v.val = b.val /\ u.val = a.val)) := by
        rw [Bool.or_comm]; congr 1 <;> simp only [decide_eq_decide] <;> exact and_comm
      rw [h1]
    hrNo_diag := fun v => by rw [tb12 a.isLt b.isLt v.isLt v.isLt, hs.hrNo_diag v, Bool.true_or] }
private lemma Snd.orUYes_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 6, bits.testBit j.val = true -> cmap j ∈ used c A (vmap a)) :
    Snd hL hM hc m hm vmap cmap A { s with uYes := or6 s.uYes a.val bits } := by
  refine { hs with
    huYes := fun v j hvj => by
      rw [tb6 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      . rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        . exact hs.huYes v j h1
        . rw [show v = a from Fin.ext hva]; exact hbits j h2
      . exact hs.huYes v j hvj }
private lemma Snd.orUNo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 6, bits.testBit j.val = true -> cmap j ∉ used c A (vmap a)) :
    Snd hL hM hc m hm vmap cmap A { s with uNo := or6 s.uNo a.val bits } := by
  refine { hs with
    huNo := fun v j hvj => by
      rw [tb6 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      . rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        . exact hs.huNo v j h1
        . rw [show v = a from Fin.ext hva]; exact hbits j h2
      . exact hs.huNo v j hvj }
private lemma Snd.no_c3_of_rYes {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (hm4 : 4 ≤ m) {a b d : Fin 12}
    (ha5 : rdeg M A (vmap a) = 6) (hb5 : rdeg M A (vmap b) = 6) (hd5 : rdeg M A (vmap d) = 6)
    (hab : ({vmap a, vmap b} : B) ∈ remaining M A)
    (had : ({vmap a, vmap d} : B) ∈ remaining M A)
    (hbd : ({vmap b, vmap d} : B) ∈ remaining M A) : False := by
  have hne_ab : a ≠ b := fun h => mem_pair_ne (mem_sdiff.mp hab).1 (congrArg vmap h)
  have hne_ad : a ≠ d := fun h => mem_pair_ne (mem_sdiff.mp had).1 (congrArg vmap h)
  have hne_bd : b ≠ d := fun h => mem_pair_ne (mem_sdiff.mp hbd).1 (congrArg vmap h)
  let g : Fin 3 -> V := ![vmap a, vmap b, vmap d]
  refine hs.hno3 hm4 g ⟨by omega, ?_, ?_, ?_⟩
  . intro x y hxy; fin_cases x <;> fin_cases y <;> simp [g] at hxy ⊢
    . exact (hne_ab hxy).elim
    . exact (hne_ad hxy).elim
    . exact (hne_ab hxy.symm).elim
    . exact (hne_bd hxy).elim
    . exact (hne_ad hxy.symm).elim
    . exact (hne_bd hxy.symm).elim
  . intro x; fin_cases x
    . exact ha5
    . exact hb5
    . exact hd5
  . intro x y; fin_cases x <;> fin_cases y <;> dsimp only [g]
    . exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
    . exact ⟨fun _ => by decide, fun _ => hab⟩
    . exact ⟨fun _ => by decide, fun _ => had⟩
    . exact ⟨fun _ => by decide, fun _ => Finset.pair_comm (vmap b) (vmap a) ▸ hab⟩
    . exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
    . exact ⟨fun _ => by decide, fun _ => hbd⟩
    . exact ⟨fun _ => by decide, fun _ => Finset.pair_comm (vmap d) (vmap a) ▸ had⟩
    . exact ⟨fun _ => by decide, fun _ => Finset.pair_comm (vmap d) (vmap b) ▸ hbd⟩
    . exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
private lemma Snd.addAEdge_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {a b : Fin 12} {j : Fin 6}
    (hAab : (({vmap a, vmap b} : B), cmap j) ∈ A) {ns : State}
    (hadd : addAEdge s a.val b.val j.val = some ns) :
    Snd hL hM hc m hm vmap cmap A ns := by
  unfold addAEdge at hadd; dsimp only at hadd
  split_ifs at hadd with hbad
  have hns : ns = { s with
      rNo := or12 s.rNo a.val b.val
      aNbr := or12 s.aNbr a.val b.val
      aMask := or6 (or6 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)
      uYes := or6 (or6 s.uYes a.val (1 <<< j.val)) b.val (1 <<< j.val)
      acCnt := set3 (set3 s.acCnt a.val (get3 s.acCnt a.val + 1)) b.val (get3 s.acCnt b.val + 1)
      aEdges := s.aEdges ++ [(a.val, b.val, j.val)] } := (Option.some.inj hadd).symm
  rw [hns]; simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_not, not_le] at hbad; obtain ⟨⟨⟨⟨⟨⟨hab_ne, _⟩, hana0⟩, _⟩, hba0⟩, hbb0⟩, _⟩ := hbad
  have hab : a ≠ b := fun h => hab_ne (congrArg Fin.val h)
  have hana_f : (get12 s.aNbr a.val).testBit b.val = false := by have := bzs (get12 s.aNbr a.val) b.val; rw [hana0, bne_self_eq_false] at this; exact this.symm
  have hama_f : (get6 s.aMask a.val).testBit j.val = false := by
    have htb : (get6 s.aMask a.val ||| get6 s.aNo a.val ||| get6 s.uNo a.val).testBit j.val = false := by have := bzs (get6 s.aMask a.val ||| get6 s.aNo a.val ||| get6 s.uNo a.val) j.val; rw [hba0, bne_self_eq_false] at this; exact this.symm
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at htb; exact htb.1.1
  have hamb_f : (get6 s.aMask b.val).testBit j.val = false := by
    have htb : (get6 s.aMask b.val ||| get6 s.aNo b.val ||| get6 s.uNo b.val).testBit j.val = false := by have := bzs (get6 s.aMask b.val ||| get6 s.aNo b.val ||| get6 s.uNo b.val) j.val; rw [hbb0, bne_self_eq_false] at this; exact this.symm
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at htb; exact htb.1.1
  have hnot_rem : ({vmap a, vmap b} : B) ∉ remaining M A :=
    fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨_, hAab, rfl⟩)
  have hpc_a : cmap j ∈ pc A (vmap a) := mem_pc.mpr ⟨_, hAab, by simp, rfl⟩
  have hpc_b : cmap j ∈ pc A (vmap b) := mem_pc.mpr ⟨_, hAab, by simp, rfl⟩
  have hand7 : ∀ x : Nat, x < 8 -> x &&& 7 = x := fun x hx => by
    have : ∀ y : Fin 8, y.val &&& 7 = y.val := by decide
    exact this ⟨x, hx⟩
  have haca_lt7 : get3 s.acCnt a.val < 7 := by
    have h1 := hs.hacCnt_eq a
    have h2 : popc6 (get6 s.aMask a.val ||| (1 <<< j.val)) ≤ 6 := by
      rw [p6c (show _ < 2 ^ 6 from ol64 (g6l _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 5)).trans_lt (by decide)))]
      exact (card_le_univ _).trans_eq (by decide)
    rw [popc6_or_bit (g6l _ _) j.isLt hama_f] at h2; omega
  have hacb_lt7 : get3 s.acCnt b.val < 7 := by
    have h1 := hs.hacCnt_eq b
    have h2 : popc6 (get6 s.aMask b.val ||| (1 <<< j.val)) ≤ 6 := by
      rw [p6c (show _ < 2 ^ 6 from ol64 (g6l _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 5)).trans_lt (by decide)))]
      exact (card_le_univ _).trans_eq (by decide)
    rw [popc6_or_bit (g6l _ _) j.isLt hamb_f] at h2; omega
  have hs_rn := hs.orRNo_sound hnot_rem
  have hs_uy1 := hs.orUYes_sound (a := a) (bits := 1 <<< j.val) (fun k hk => by rw [tb1s] at hk; rw [show k = j from Fin.ext (of_decide_eq_true hk).symm]; exact mem_union_right _ hpc_a)
  have hs_uy2 := hs_uy1.orUYes_sound (a := b) (bits := 1 <<< j.val) (fun k hk => by rw [tb1s] at hk; rw [show k = j from Fin.ext (of_decide_eq_true hk).symm]; exact mem_union_right _ hpc_b)
  have ham_mono : ∀ (v : Fin 12) (k : Fin 6), (get6 s.aMask v.val).testBit k.val = true -> (get6 (or6 (or6 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)) v.val).testBit k.val = true := fun v k h => by
    rw [tb6 b.isLt v.isLt k.isLt]; split_ifs
    . rw [tb6 a.isLt v.isLt k.isLt]; split_ifs <;> simp [h]
    . rw [tb6 a.isLt v.isLt k.isLt]; split_ifs <;> simp [h]
  refine { hs with
    hrNo := hs_rn.hrNo, hrNo_sym := hs_rn.hrNo_sym, hrNo_diag := hs_rn.hrNo_diag, huYes := hs_uy2.huYes
    haMask := fun v k hvk => by
      rw [tb6 b.isLt v.isLt k.isLt] at hvk
      split_ifs at hvk with hvb
      . rw [tb6 a.isLt v.isLt k.isLt, if_neg (fun h => hab (Fin.ext (h.symm.trans hvb)))] at hvk
        rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
        . exact hs.haMask v k h1
        . rw [tb1s] at h2; rw [show v = b from Fin.ext hvb, show k = j from Fin.ext (of_decide_eq_true h2).symm]; exact hpc_b
      . rw [tb6 a.isLt v.isLt k.isLt] at hvk
        split_ifs at hvk with hva
        . rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
          . exact hs.haMask v k h1
          . rw [tb1s] at h2; rw [show v = a from Fin.ext hva, show k = j from Fin.ext (of_decide_eq_true h2).symm]; exact hpc_a
        . exact hs.haMask v k hvk
    haMask_edge := fun v k hvk => by
      rw [tb6 b.isLt v.isLt k.isLt] at hvk
      split_ifs at hvk with hvb
      . rw [tb6 a.isLt v.isLt k.isLt, if_neg (fun h => hab (Fin.ext (h.symm.trans hvb)))] at hvk
        rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
        . obtain ⟨u, hu, hnbr, hmem⟩ := hs.haMask_edge v k h1
          exact ⟨u, ham_mono u k hu, by rw [tb12 a.isLt b.isLt v.isLt u.isLt, hnbr, Bool.true_or], hmem⟩
        . rw [tb1s] at h2; rw [show v = b from Fin.ext hvb, show k = j from Fin.ext (of_decide_eq_true h2).symm]
          refine ⟨a, ?_, by rw [tb12 a.isLt b.isLt b.isLt a.isLt]; simp, Finset.pair_comm (vmap a) (vmap b) ▸ hAab⟩
          rw [tb6 b.isLt a.isLt j.isLt, if_neg (fun h => hab (Fin.ext h)), tb6 a.isLt a.isLt j.isLt, if_pos rfl, tb1s]; simp
      . rw [tb6 a.isLt v.isLt k.isLt] at hvk
        split_ifs at hvk with hva
        . rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
          . obtain ⟨u, hu, hnbr, hmem⟩ := hs.haMask_edge v k h1
            exact ⟨u, ham_mono u k hu, by rw [tb12 a.isLt b.isLt v.isLt u.isLt, hnbr, Bool.true_or], hmem⟩
          . rw [tb1s] at h2; rw [show v = a from Fin.ext hva, show k = j from Fin.ext (of_decide_eq_true h2).symm]
            refine ⟨b, ?_, by rw [tb12 a.isLt b.isLt a.isLt b.isLt]; simp, hAab⟩
            rw [tb6 b.isLt b.isLt j.isLt, if_pos rfl, tb1s]; simp
        . obtain ⟨u, hu, hnbr, hmem⟩ := hs.haMask_edge v k hvk
          exact ⟨u, ham_mono u k hu, by rw [tb12 a.isLt b.isLt v.isLt u.isLt, hnbr, Bool.true_or], hmem⟩
    haNbr := fun u v huv => by
      rw [tb12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      . exact hs.haNbr u v h1
      . rcases Bool.or_eq_true_iff.mp h2 with h3 | h4
        . obtain ⟨h1', h2'⟩ := of_decide_eq_true h3; rw [show u = a from Fin.ext h1', show v = b from Fin.ext h2']; exact mem_image.mpr ⟨_, hAab, rfl⟩
        . obtain ⟨h1', h2'⟩ := of_decide_eq_true h4; rw [show u = b from Fin.ext h1', show v = a from Fin.ext h2', Finset.pair_comm]; exact mem_image.mpr ⟨_, hAab, rfl⟩
    haNbr_aMask := fun u v huv => by
      rw [tb12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      . obtain ⟨k, hk, hmem⟩ := hs.haNbr_aMask u v h1; exact ⟨k, ham_mono u k hk, hmem⟩
      . rcases Bool.or_eq_true_iff.mp h2 with h3 | h4
        . obtain ⟨h1', h2'⟩ := of_decide_eq_true h3; rw [show u = a from Fin.ext h1', show v = b from Fin.ext h2']
          refine ⟨j, ?_, hAab⟩
          rw [tb6 b.isLt a.isLt j.isLt, if_neg (fun h => hab (Fin.ext h)), tb6 a.isLt a.isLt j.isLt, if_pos rfl, tb1s]; simp
        . obtain ⟨h1', h2'⟩ := of_decide_eq_true h4; rw [show u = b from Fin.ext h1', show v = a from Fin.ext h2', Finset.pair_comm]
          refine ⟨j, ?_, hAab⟩
          rw [tb6 b.isLt b.isLt j.isLt, if_pos rfl, tb1s]; simp
    haNbr_sym := fun u v => by
      rw [tb12 a.isLt b.isLt u.isLt v.isLt, tb12 a.isLt b.isLt v.isLt u.isLt, hs.haNbr_sym u v]
      by_cases h1 : u.val = a.val /\ v.val = b.val <;> by_cases h2 : u.val = b.val /\ v.val = a.val <;> simp [h1, h2, and_comm]
    hacCnt_eq := fun v => by
      have hm_eq : ∀ u : Fin 12, get6 (or6 (or6 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)) u.val =
          if u = b then get6 s.aMask b.val ||| (1 <<< j.val)
          else if u = a then get6 s.aMask a.val ||| (1 <<< j.val)
          else get6 s.aMask u.val := fun u => by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 6
        . rw [tb6 b.isLt u.isLt hk]
          by_cases hub : u = b
          . subst hub; rw [if_pos rfl, if_pos rfl, tb6 a.isLt u.isLt hk, if_neg (fun h => hab (Fin.ext h.symm)), Nat.testBit_or]
          . rw [if_neg (fun h => hub (Fin.ext h)), if_neg hub, tb6 a.isLt u.isLt hk]
            by_cases hua : u = a
            . subst hua; rw [if_pos rfl, if_pos rfl, Nat.testBit_or]
            . rw [if_neg (fun h => hua (Fin.ext h)), if_neg hua]
        . have hk6 : 6 ≤ k := Nat.not_lt.mp hk
          have h1 : (get6 (or6 (or6 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)) u.val).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 6 from g6l _ _) (Nat.pow_le_pow_right (by omega) hk6))
          rw [h1]; split_ifs
          . symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 6 from ol64 (g6l _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 5)).trans_lt (by decide))) (Nat.pow_le_pow_right (by omega) hk6))
          . symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 6 from ol64 (g6l _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 5)).trans_lt (by decide))) (Nat.pow_le_pow_right (by omega) hk6))
          . symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 6 from g6l _ _) (Nat.pow_le_pow_right (by omega) hk6))
      rw [hm_eq v, get3_set3 b.isLt v.isLt]
      by_cases hvb : v = b
      . subst hvb; rw [if_pos rfl, if_pos rfl, hand7 _ (by omega), hs.hacCnt_eq v, popc6_or_bit (g6l _ _) j.isLt hamb_f]
      . rw [if_neg (fun h => hvb (Fin.ext h)), if_neg hvb, get3_set3 a.isLt v.isLt]
        by_cases hva : v = a
        . subst hva; rw [if_pos rfl, if_pos rfl, hand7 _ (by omega), hs.hacCnt_eq v, popc6_or_bit (g6l _ _) j.isLt hama_f]
        . rw [if_neg (fun h => hva (Fin.ext h)), if_neg hva]; exact hs.hacCnt_eq v
    haEdges := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      . obtain ⟨hu, hv, hc', hmem, hnb, hm1, hm2⟩ := hs.haEdges e h1
        exact ⟨hu, hv, hc', hmem, by rw [tb12 a.isLt b.isLt hu hv, hnb, Bool.true_or], ham_mono ⟨e.1, hu⟩ ⟨e.2.2, hc'⟩ hm1, ham_mono ⟨e.2.1, hv⟩ ⟨e.2.2, hc'⟩ hm2⟩
      . rcases List.mem_singleton.mp h2 with rfl
        refine ⟨a.isLt, b.isLt, j.isLt, hAab, by rw [tb12 a.isLt b.isLt a.isLt b.isLt]; simp, ?_, ?_⟩
        . rw [tb6 b.isLt a.isLt j.isLt, if_neg (fun h => hab (Fin.ext h)), tb6 a.isLt a.isLt j.isLt, if_pos rfl, tb1s]; simp
        . rw [tb6 b.isLt b.isLt j.isLt, if_pos rfl, tb1s]; simp
    haEdges_nodup := by
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hs.haEdges_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
      rw [List.mem_singleton] at hy; subst hy; subst hxy; rw [List.mem_map] at hx; obtain ⟨e, he, hfeq⟩ := hx; obtain ⟨hu, hv, hc', _, hnbr, _, _⟩ := hs.haEdges e he; simp only [hu, hv, hc', a.isLt, b.isLt, j.isLt, and_self, ↓reduceDIte, Prod.mk.injEq] at hfeq; have hpair_eq := hfeq.1
      have hba : vmap a ∈ ({vmap ⟨e.1, hu⟩, vmap ⟨e.2.1, hv⟩} : B) := hpair_eq.symm ▸ (by simp)
      have hbb : vmap b ∈ ({vmap ⟨e.1, hu⟩, vmap ⟨e.2.1, hv⟩} : B) := hpair_eq.symm ▸ (by simp)
      rcases (show vmap a = vmap ⟨e.1, hu⟩ \/ vmap a = vmap ⟨e.2.1, hv⟩ by simpa using hba) with h1 | h1 <;>
      rcases (show vmap b = vmap ⟨e.1, hu⟩ \/ vmap b = vmap ⟨e.2.1, hv⟩ by simpa using hbb) with h2 | h2
      . exact hab (vmap.injective (h1.trans h2.symm))
      . have he1 : a = ⟨e.1, hu⟩ := vmap.injective h1; have he2 : b = ⟨e.2.1, hv⟩ := vmap.injective h2; rw [congrArg Fin.val he1, congrArg Fin.val he2] at hana_f; rw [hana_f] at hnbr; exact Bool.noConfusion hnbr
      . have he1 : a = ⟨e.2.1, hv⟩ := vmap.injective h1; have he2 : b = ⟨e.1, hu⟩ := vmap.injective h2
        have hnbr' : (get12 s.aNbr e.2.1).testBit e.1 = true := by rw [← hs.haNbr_sym ⟨e.1, hu⟩ ⟨e.2.1, hv⟩]; exact hnbr
        rw [congrArg Fin.val he1, congrArg Fin.val he2] at hana_f; rw [hana_f] at hnbr'; exact Bool.noConfusion hnbr'
      . exact hab (vmap.injective (h1.trans h2.symm)) }
private lemma hasDupW_true_exists {s : State} {seenW w : Nat} (h : hasDupW s seenW w = true) : ∃ w2, s.m ≤ w2 /\ w2 < w /\ seenW.testBit w2 = true /\ sameW s w2 w = true := by
  unfold hasDupW at h
  split_ifs at h with hlt
  have hgo : ∀ rem ≤ w, hasDupW.go s seenW w rem = true -> ∃ w2, s.m ≤ w2 /\ w2 < w /\ seenW.testBit w2 = true /\ sameW s w2 w = true := by
    intro rem
    induction rem with
    | zero => intro _ hb; exact Bool.noConfusion hb
    | succ rem ih =>
      intro hle hb; unfold hasDupW.go at hb; dsimp only at hb
      split_ifs at hb with hc
      . simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; rw [bzs] at hc
        exact ⟨w - 1 - rem, hc.1.1, by omega, hc.1.2, hc.2⟩
      . exact ih (by omega) hb
  exact hgo w (le_refl w) h
private lemma setRNoSameW_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {cur : State}
    (hcur : Snd hL hM hc m hm vmap cmap A cur)
    {af wcf : Fin 12} (hwc_nea : wcf ≠ af)
    (hno_step : ∀ vmap' : Fin 12 ≃ V, Snd hL hM hc m hm vmap' cmap A cur -> ({vmap' af, vmap' wcf} : B) ∉ remaining M A) :
    Snd hL hM hc m hm vmap cmap A (setRNoSameW cur af.val wcf.val) := by
  unfold setRNoSameW; dsimp only; have hbase := hcur.orRNo_sound (a := af) (b := wcf) (hno_step vmap hcur)
  split_ifs with hwm
  . exact hbase
  . have hgo : ∀ (k rn : Nat), k ≤ 12 -> Snd hL hM hc m hm vmap cmap A { cur with rNo := rn } -> Snd hL hM hc m hm vmap cmap A { cur with rNo := setRNoSameW.go cur af.val wcf.val k rn } := by
      intro k
      induction k with
      | zero => intro rn _ hrn; exact hrn
      | succ k ihk =>
        intro rn hk hrn; unfold setRNoSameW.go
        split_ifs with hsame
        . simp only [Bool.and_eq_true, decide_eq_true_eq] at hsame
          let uf : Fin 12 := ⟨k, by omega⟩
          have hnot_u : ({vmap af, vmap uf} : B) ∉ remaining M A := by
            intro hru
            have hu_nea : uf ≠ af := fun h => mem_pair_ne (mem_sdiff.mp hru).1 (congrArg vmap h.symm)
            have hsw := hcur.swap_sameW (a := wcf) (b := uf) hsame.2; have hfix_a : Equiv.swap wcf uf af = af := Equiv.swap_apply_of_ne_of_ne hwc_nea.symm hu_nea.symm
            have hru' : ({((Equiv.swap wcf uf).trans vmap) af, ((Equiv.swap wcf uf).trans vmap) wcf} : B) ∈ remaining M A := by change ({vmap (Equiv.swap wcf uf af), vmap (Equiv.swap wcf uf wcf)} : B) ∈ remaining M A; rw [hfix_a, Equiv.swap_apply_left]; exact hru
            exact hno_step _ hsw hru'
          exact ihk _ (by omega) (hrn.orRNo_sound (a := af) (b := uf) hnot_u)
        . exact ihk rn (by omega) hrn
    exact hgo 12 (or12 cur.rNo af.val wcf.val) (le_refl 12) hbase
private lemma setRNoSameW_rno_mono (cur : State) {a wc : Nat} (ha : a < 12) (hwc : wc < 12) (w : Fin 12) (hw : (get12 cur.rNo a).testBit w.val = true) : (get12 (setRNoSameW cur a wc).rNo a).testBit w.val = true := by
  unfold setRNoSameW; dsimp only
  have h0 : (get12 (or12 cur.rNo a wc) a).testBit w.val = true := by rw [tb12 ha hwc ha w.isLt, hw, Bool.true_or]
  split_ifs
  . exact h0
  . have hgo : ∀ (k rn : Nat), k ≤ 12 -> (get12 rn a).testBit w.val = true -> (get12 (setRNoSameW.go cur a wc k rn) a).testBit w.val = true := by
      intro k; induction k with
      | zero => intro rn _ h; exact h
      | succ k ihk =>
        intro rn hk h; unfold setRNoSameW.go; split_ifs
        . exact ihk _ (by omega) (by rw [tb12 ha (by omega) ha w.isLt, h, Bool.true_or])
        . exact ihk rn (by omega) h
    exact hgo 12 _ (le_refl 12) h0
private lemma setRNoSameW_wc (cur : State) {a wc : Nat} (ha : a < 12) (hwc : wc < 12) : (get12 (setRNoSameW cur a wc).rNo a).testBit wc = true := by
  unfold setRNoSameW; dsimp only
  have h0 : (get12 (or12 cur.rNo a wc) a).testBit wc = true := by rw [tb12 ha hwc ha hwc]; simp
  split_ifs
  . exact h0
  . have hgo : ∀ (k rn : Nat), k ≤ 12 -> (get12 rn a).testBit wc = true -> (get12 (setRNoSameW.go cur a wc k rn) a).testBit wc = true := by
      intro k; induction k with
      | zero => intro rn _ h; exact h
      | succ k ihk =>
        intro rn hk h; unfold setRNoSameW.go; split_ifs
        . exact ihk _ (by omega) (by rw [tb12 ha (by omega) ha hwc, h, Bool.true_or])
        . exact ihk rn (by omega) h
    exact hgo 12 _ (le_refl 12) h0
set_option maxHeartbeats 2400000 in
private lemma Snd.orANo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 6, bits.testBit j.val = true -> cmap j ∉ pc A (vmap a)) :
    Snd hL hM hc m hm vmap cmap A { s with aNo := or6 s.aNo a.val bits } :=
  { hs with
    haNo := fun v j hvj => by
      rw [tb6 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      . rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        . exact hs.haNo v j h1
        . rw [show v = a from Fin.ext hva]; exact hbits j h2
      . exact hs.haNo v j hvj }
private lemma Snd.orAForb_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {a b : Fin 12}
    (hnot : ({vmap a, vmap b} : B) ∉ A.image Prod.fst) :
    Snd hL hM hc m hm vmap cmap A { s with aForb := or12 s.aForb a.val b.val } :=
  { hs with
    haForb := fun u v huv => by
      rw [tb12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      . exact hs.haForb u v h1
      . rcases Bool.or_eq_true_iff.mp h2 with h3 | h4
        . obtain ⟨h1', h2'⟩ := of_decide_eq_true h3; rw [show u = a from Fin.ext h1', show v = b from Fin.ext h2']; exact hnot
        . obtain ⟨h1', h2'⟩ := of_decide_eq_true h4; rw [show u = b from Fin.ext h1', show v = a from Fin.ext h2', Finset.pair_comm]; exact hnot
    haForb_sym := fun u v => by
      rw [tb12 a.isLt b.isLt u.isLt v.isLt, tb12 a.isLt b.isLt v.isLt u.isLt, hs.haForb_sym u v]
      by_cases h1 : u.val = a.val /\ v.val = b.val <;> by_cases h2 : u.val = b.val /\ v.val = a.val <;>
        simp [h1, h2, and_comm] }
private lemma hasDupC_true_exists {s : State} {seenC c0 : Nat} (h : hasDupC s seenC c0 = true) : ∃ c2, c2 < c0 /\ seenC.testBit c2 = true /\ sameC s c2 c0 = true := by
  unfold hasDupC at h
  have hgo : ∀ rem ≤ c0, hasDupC.go s seenC c0 rem = true -> ∃ c2, c2 < c0 /\ seenC.testBit c2 = true /\ sameC s c2 c0 = true := by
    intro rem
    induction rem with
    | zero => intro _ hb; exact Bool.noConfusion hb
    | succ rem ih =>
      intro hle hb; unfold hasDupC.go at hb; dsimp only at hb
      split_ifs at hb with hc
      . simp only [Bool.and_eq_true] at hc; rw [bzs] at hc
        exact ⟨c0 - 1 - rem, by omega, hc.1, hc.2⟩
      . exact ih (by omega) hb
  exact hgo c0 (le_refl c0) h
private lemma setANoSameC_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s)
    {af : Fin 12} {cf : Fin 6}
    (hno_c : ∀ cmap' : Fin 6 ≃ I, Snd hL hM hc m hm vmap cmap' A s -> cmap' cf ∉ pc A (vmap af)) :
    Snd hL hM hc m hm vmap cmap A (setANoSameC s af.val cf.val) := by
  unfold setANoSameC; dsimp only
  have hbase : Snd hL hM hc m hm vmap cmap A { s with aNo := or6 s.aNo af.val (1 <<< cf.val) } :=
    hs.orANo_sound (a := af) (bits := 1 <<< cf.val) fun j hj => by rw [tb1s] at hj; rw [show j = cf from Fin.ext (of_decide_eq_true hj).symm]; exact hno_c cmap hs
  have hgo : ∀ (k an : Nat), k ≤ 6 -> Snd hL hM hc m hm vmap cmap A { s with aNo := an } -> Snd hL hM hc m hm vmap cmap A { s with aNo := setANoSameC.go s af.val cf.val k an } := by
    intro k
    induction k with
    | zero => intro an _ han; exact han
    | succ k ihk =>
      intro an hk han; unfold setANoSameC.go
      split_ifs with hsame
      . let kf : Fin 6 := ⟨k, by omega⟩
        have hnot_k : cmap kf ∉ pc A (vmap af) := by
          have hsw := hs.swap_sameC (c1 := cf) (c2 := kf) hsame; have := hno_c ((Equiv.swap cf kf).trans cmap) hsw
          simpa [Equiv.trans_apply, Equiv.swap_apply_left] using this
        have hstep := han.orANo_sound (a := af) (bits := 1 <<< k) fun j hj => by rw [tb1s] at hj; rw [show j = kf from Fin.ext (of_decide_eq_true hj).symm]; exact hnot_k
        exact ihk _ (by omega) hstep
      . exact ihk an (by omega) han
  exact hgo 6 (or6 s.aNo af.val (1 <<< cf.val)) (le_refl 6) hbase
set_option maxHeartbeats 800000 in
private lemma Snd.vUpdAll_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) :
    Snd hL hM hc m hm vmap cmap A (vUpdAll s) := by
  have hgo : ∀ (rem : Nat) (cur : State), rem ≤ 12 -> Snd hL hM hc m hm vmap cmap A cur -> Snd hL hM hc m hm vmap cmap A (vUpdAll.go rem cur) := by
    intro rem
    induction rem with
    | zero => intro cur _ hcur; exact hcur
    | succ rem ih =>
      intro cur hrem hcur; unfold vUpdAll.go; dsimp only; let a : Nat := 11 - rem
      have ha12 : a < 12 := by omega
      let af : Fin 12 := ⟨a, ha12⟩; have hlo1 := hcur.hrdLo af; have hlo2 := hcur.ry_le_rdeg af; have hhi1 := hcur.hrdHi af; have hhi2 := hcur.hr6 (vmap af); have hhi3 := hcur.rdeg_le_twelve_sub_rn af; have hhi4 := hcur.sumCap_bound af; have huy := hcur.uy_le_used af; have hun := hcur.used_le_six_sub_un af; have hpm := hcur.pdMax_bound af; have hac := hcur.hacCnt af; have htd := hcur.tdLo_le_td af; have hres := residual_split hcur.hA (vmap af)
      have hdb := d_bound_quad hM (vmap af); have haf : af.val = a := rfl; rw [haf] at hlo1 hlo2 hhi1 hhi3 hhi4 huy hun hpm hac htd
      have hno_bad : ¬ (decide (max (get3 cur.rdLo a) (popc12 (get12 cur.rYes a)) > min (get3 cur.rdHi a) (min 6 (min (12 - popc12 (get12 cur.rNo a)) (min (sumCap cur a - popc6 (get6 cur.uYes a)) (min (pdMax cur a - get3 cur.acCnt a) (11 - get3 cur.acCnt a - 2 * popc6 (get6 cur.uYes a &&& get6 cur.aNo a))))))) || decide (popc6 (get6 cur.uYes a) > min (6 - popc6 (get6 cur.uNo a)) (sumCap cur a - max (get3 cur.rdLo a) (popc12 (get12 cur.rYes a))))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]
        exact ⟨le_min (max_le (by omega) (by omega)) (le_min (by omega) (le_min (by omega) (le_min (by omega) (le_min (by omega) (by omega))))), le_min (by omega) (by omega)⟩
      rw [if_neg hno_bad]; have hs1a := hcur.setRdLo_sound (a := af) hlo2
      have hs1 : Snd hL hM hc m hm vmap cmap A
          (setRdHi (setRdLo cur a (popc12 (get12 cur.rYes a))) a (min (get3 cur.rdHi a) (min 6 (min (12 - popc12 (get12 cur.rNo a)) (min (sumCap cur a - popc6 (get6 cur.uYes a)) (min (pdMax cur a - get3 cur.acCnt a) (11 - get3 cur.acCnt a - 2 * popc6 (get6 cur.uYes a &&& get6 cur.aNo a)))))))) :=
        hs1a.setRdHi_sound (a := af) (le_min hhi1 (le_min hhi2 (le_min hhi3 (le_min (by omega) (le_min (by omega) (by omega))))))
      set s1 := setRdHi (setRdLo cur a (popc12 (get12 cur.rYes a))) a
          (min (get3 cur.rdHi a) (min 6 (min (12 - popc12 (get12 cur.rNo a)) (min (sumCap cur a - popc6 (get6 cur.uYes a)) (min (pdMax cur a - get3 cur.acCnt a) (11 - get3 cur.acCnt a - 2 * popc6 (get6 cur.uYes a &&& get6 cur.aNo a)))))))
      have hs1_uy : s1.uYes = cur.uYes := by dsimp only [s1, setRdHi, setRdLo]; split_ifs <;> rfl
      have hs1_un : s1.uNo = cur.uNo := by dsimp only [s1, setRdHi, setRdLo]; split_ifs <;> rfl
      have hs1_ry : s1.rYes = cur.rYes := by dsimp only [s1, setRdHi, setRdLo]; split_ifs <;> rfl
      have hs1_rn : s1.rNo = cur.rNo := by dsimp only [s1, setRdHi, setRdLo]; split_ifs <;> rfl
      have hs2 : Snd hL hM hc m hm vmap cmap A
          (if popc6 (get6 cur.uYes a) == min (6 - popc6 (get6 cur.uNo a)) (sumCap cur a - max (get3 cur.rdLo a) (popc12 (get12 cur.rYes a))) then { s1 with uNo := or6 s1.uNo a (0x3f - get6 s1.uYes a) } else s1) := by
        split_ifs with heq
        . have hu_eq : popc6 (get6 s1.uYes a) = (used c A (vmap af)).card := by
            rw [hs1_uy]; have hbeq := beq_iff_eq.mp heq; omega
          have hsub : (univ.filter fun j : Fin 6 => (get6 s1.uYes a).testBit j.val = true).image cmap ⊆ used c A (vmap af) := by intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hs1.huYes af j (mem_filter.mp hj).2
          have hcard : ((univ.filter fun j : Fin 6 => (get6 s1.uYes a).testBit j.val = true).image cmap).card = (used c A (vmap af)).card := by rw [card_image_of_injective _ cmap.injective, ← p6c (g6l s1.uYes a), hu_eq]
          have hEq := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          exact hs1.orUNo_sound (a := af) (bits := 0x3f - get6 s1.uYes a) fun j hj hmem => by rw [tbc6 (g6l s1.uYes a) j.isLt, Bool.not_eq_true'] at hj; rw [← hEq] at hmem; obtain ⟨j', hj', he⟩ := mem_image.mp hmem; have : j' = j := cmap.injective he; subst this; rw [(mem_filter.mp hj').2] at hj; exact Bool.noConfusion hj
        . exact hs1
      set s2 := if popc6 (get6 cur.uYes a) == min (6 - popc6 (get6 cur.uNo a))
              (sumCap cur a - max (get3 cur.rdLo a) (popc12 (get12 cur.rYes a)))
           then { s1 with uNo := or6 s1.uNo a (0x3f - get6 s1.uYes a) } else s1
      have hs3 : Snd hL hM hc m hm vmap cmap A
          (if get3 s2.rdLo a + get3 s2.acCnt a == 9 then { s2 with aNo := or6 s2.aNo a (0x3f - get6 s2.aMask a) } else s2) := by
        split_ifs with heq
        . have h9 : get3 s2.rdLo a + get3 s2.acCnt a = 9 := beq_iff_eq.mp heq; have hrl2 := hs2.hrdLo af; have hac2 := hs2.hacCnt af; rw [haf] at hrl2 hac2; have hpd9 := pd_le_nine hM (vmap af)
          have hpc_card : (pc A (vmap af)).card = ac A (vmap af) := by
            unfold pc
            exact card_image_of_injOn fun x hx y hy he => by
              by_contra hn
              exact disjoint_left.mp ((hs2.hA.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hn).2 he)
                (mem_filter.mp hx).2 (mem_filter.mp hy).2
          have hsub : (univ.filter fun j : Fin 6 => (get6 s2.aMask a).testBit j.val = true).image cmap ⊆ pc A (vmap af) := by intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hs2.haMask af j (mem_filter.mp hj).2
          have hcard : ((univ.filter fun j : Fin 6 => (get6 s2.aMask a).testBit j.val = true).image cmap).card = (pc A (vmap af)).card := by rw [card_image_of_injective _ cmap.injective, ← p6c (g6l s2.aMask a), ← hs2.hacCnt_eq af, hpc_card, haf]; omega
          have hEq := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          exact hs2.orANo_sound (a := af) (bits := 0x3f - get6 s2.aMask a) fun j hj hmem => by rw [tbc6 (g6l s2.aMask a) j.isLt, Bool.not_eq_true'] at hj; rw [← hEq] at hmem; obtain ⟨j', hj', he⟩ := mem_image.mp hmem; have : j' = j := cmap.injective he; subst this; rw [(mem_filter.mp hj').2] at hj; exact Bool.noConfusion hj
        . exact hs2
      set s3 := if get3 s2.rdLo a + get3 s2.acCnt a == 9
           then { s2 with aNo := or6 s2.aNo a (0x3f - get6 s2.aMask a) } else s2
      have hs3_rn : s3.rNo = cur.rNo := by dsimp only [s3, s2]; split_ifs <;> simp [hs1_rn]
      have hs3_ry : s3.rYes = cur.rYes := by dsimp only [s3, s2]; split_ifs <;> simp [hs1_ry]
      have hs4 : Snd hL hM hc m hm vmap cmap A
          (if get3 s3.rdLo a == 12 - popc12 (get12 cur.rNo a) then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3) := by
        split_ifs with heq
        . have hrl3 := hs3.hrdLo af; rw [haf] at hrl3; have h12 := beq_iff_eq.mp heq
          have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
          let S_no : Finset V := (univ.filter fun w : Fin 12 => (get12 s3.rNo a).testBit w.val = true).image vmap
          have hdisj : Disjoint (nb (remaining M A) (vmap af)) S_no := by rw [disjoint_left]; intro y hy hno; obtain ⟨w, hw, rfl⟩ := mem_image.mp hno; exact hs3.hrNo af w (mem_filter.mp hw).2 (mem_nb.mp hy)
          have hcard : (nb (remaining M A) (vmap af) ∪ S_no).card = 12 := by
            rw [card_union_of_disjoint hdisj, nb_card hrem2, ← rdeg, card_image_of_injective _ vmap.injective, ← p12c (g12l s3.rNo a), hs3_rn]; have hrn_c := hcur.rdeg_le_twelve_sub_rn af; rw [haf] at hrn_c
            have hpop12 : popc12 (get12 cur.rNo a) ≤ 12 := by rw [p12c (g12l _ _)]; exact (card_le_univ _).trans (by simp)
            omega
          have hEq : nb (remaining M A) (vmap af) ∪ S_no = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega)
          have hall_in : ∀ w : Fin 12, (0xfff - get12 s3.rNo a).testBit w.val = true -> ({vmap af, vmap w} : B) ∈ remaining M A := by
            intro w hw; rw [tbc12 (g12l s3.rNo a) w.isLt, Bool.not_eq_true'] at hw; have hmem : vmap w ∈ nb (remaining M A) (vmap af) ∪ S_no := hEq ▸ mem_univ _
            rcases mem_union.mp hmem with h1 | h2
            . exact mem_nb.mp h1
            . obtain ⟨w', hw', he⟩ := mem_image.mp h2; have : w' = w := vmap.injective he; subst this; rw [(mem_filter.mp hw').2] at hw; exact Bool.noConfusion hw
          refine { hs3 with
            hrYes := fun u v huv => by
              rw [testBit_orMaskRYes af.isLt u.isLt v.isLt] at huv
              rcases Bool.or_eq_true_iff.mp huv with h1 | h2
              . exact hs3.hrYes u v h1
              . rcases Bool.or_eq_true_iff.mp h2 with h3 | h4
                . rw [Bool.and_eq_true, decide_eq_true_eq] at h3; rw [show u = af from Fin.ext h3.1]; exact hall_in v h3.2
                . rw [Bool.and_eq_true, decide_eq_true_eq] at h4; rw [show v = af from Fin.ext h4.1, Finset.pair_comm]; exact hall_in u h4.2
            hrYes_sym := fun u v => by
              rw [testBit_orMaskRYes af.isLt u.isLt v.isLt, testBit_orMaskRYes af.isLt v.isLt u.isLt, hs3.hrYes_sym u v]
              cases (get12 s3.rYes v.val).testBit u.val <;>
                cases (decide (u.val = a) && (0xfff - get12 s3.rNo a).testBit v.val) <;>
                cases (decide (v.val = a) && (0xfff - get12 s3.rNo a).testBit u.val) <;> rfl }
        . exact hs3
      set s4 := if get3 s3.rdLo a == 12 - popc12 (get12 cur.rNo a)
           then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3
      have hs5 : Snd hL hM hc m hm vmap cmap A
          (if popc12 (get12 cur.rYes a) == get3 s4.rdHi a then { s4 with rNo := orMaskRYes s4.rNo a (0xfff - get12 s4.rYes a) } else s4) := by
        split_ifs with heq
        . have hhi4' := hs4.hrdHi af; have hry4 := hs4.ry_le_rdeg af
          have hry_le : popc12 (get12 cur.rYes a) ≤ popc12 (get12 s4.rYes a) := by
            have hle_tb : ∀ w : Fin 12, (get12 cur.rYes a).testBit w.val = true -> (get12 s4.rYes a).testBit w.val = true := by
              intro w hw; dsimp only [s4]; split_ifs
              . rw [testBit_orMaskRYes af.isLt af.isLt w.isLt, hs3_ry, hw, Bool.true_or]
              . rw [hs3_ry]; exact hw
            rw [p12c (g12l cur.rYes a), p12c (g12l s4.rYes a)]
            exact card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, hle_tb w (mem_filter.mp hw).2⟩
          have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
          have hsub : (univ.filter fun w : Fin 12 => (get12 s4.rYes a).testBit w.val = true).image vmap ⊆
              nb (remaining M A) (vmap af) := by
            intro y hy; obtain ⟨w, hw, rfl⟩ := mem_image.mp hy; exact mem_nb.mpr (hs4.hrYes af w (mem_filter.mp hw).2)
          have hcard : ((univ.filter fun w : Fin 12 => (get12 s4.rYes a).testBit w.val = true).image vmap).card =
              (nb (remaining M A) (vmap af)).card := by
            rw [card_image_of_injective _ vmap.injective, ← p12c (g12l s4.rYes a), nb_card hrem2, ← rdeg]; have := beq_iff_eq.mp heq; have hry4 := hs4.ry_le_rdeg af; have hhi4 := hs4.hrdHi af; rw [haf] at hry4 hhi4; omega
          have hEq := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          have hall_no : ∀ w : Fin 12, (0xfff - get12 s4.rYes a).testBit w.val = true -> ({vmap af, vmap w} : B) ∉ remaining M A := by intro w hw hmem; rw [tbc12 (g12l s4.rYes a) w.isLt, Bool.not_eq_true'] at hw; have hnb : vmap w ∈ nb (remaining M A) (vmap af) := mem_nb.mpr hmem; rw [← hEq] at hnb; obtain ⟨w', hw', he⟩ := mem_image.mp hnb; have : w' = w := vmap.injective he; subst this; rw [(mem_filter.mp hw').2] at hw; exact Bool.noConfusion hw
          refine { hs4 with
            hrNo := fun u v huv => by
              rw [testBit_orMaskRYes af.isLt u.isLt v.isLt] at huv
              rcases Bool.or_eq_true_iff.mp huv with h1 | h2
              . exact hs4.hrNo u v h1
              . rcases Bool.or_eq_true_iff.mp h2 with h3 | h4
                . rw [Bool.and_eq_true, decide_eq_true_eq] at h3; rw [show u = af from Fin.ext h3.1]; exact hall_no v h3.2
                . rw [Bool.and_eq_true, decide_eq_true_eq] at h4; rw [show v = af from Fin.ext h4.1, Finset.pair_comm]; exact hall_no u h4.2
            hrNo_sym := fun u v => by
              rw [testBit_orMaskRYes af.isLt u.isLt v.isLt, testBit_orMaskRYes af.isLt v.isLt u.isLt, hs4.hrNo_sym u v]
              cases (get12 s4.rNo v.val).testBit u.val <;>
                cases (decide (u.val = a) && (0xfff - get12 s4.rYes a).testBit v.val) <;>
                cases (decide (v.val = a) && (0xfff - get12 s4.rYes a).testBit u.val) <;> rfl
            hrNo_diag := fun v => by rw [testBit_orMaskRYes af.isLt v.isLt v.isLt, hs4.hrNo_diag v, Bool.true_or] }
        . exact hs4
      exact ih _ (by omega) hs5
  exact hgo 12 s (le_refl 12) hs
private lemma Snd.applyL3All_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s)
    {uf vf wf : Fin 12} {cf : Fin 6}
    (hp : (({vmap vf, vmap wf} : B), cmap cf) ∈ A)
    (hvuR : ({vmap vf, vmap uf} : B) ∈ remaining M A)
    (hcuN : cmap cf ∉ used c A (vmap uf)) :
    Snd hL hM hc m hm vmap cmap A (applyL3All s uf.val vf.val wf.val cf.val) := by
  have hgo : ∀ (rem : Nat) (cur : State), rem ≤ 12 -> Snd hL hM hc m hm vmap cmap A cur -> Snd hL hM hc m hm vmap cmap A (applyL3All.go uf.val vf.val wf.val (1 <<< cf.val) rem cur) := by
    intro rem
    induction rem with
    | zero => intro cur _ hcur; exact hcur
    | succ rem ih =>
      intro cur hrem hcur; unfold applyL3All.go; dsimp only
      let zf : Fin 12 := ⟨11 - rem, by omega⟩
      by_cases hskip : (zf.val == uf.val || zf.val == vf.val || zf.val == wf.val) = true
      . rw [if_pos hskip]; exact ih cur (by omega) hcur
      rw [if_neg hskip]; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hskip
      have hzu_ne : vmap zf ≠ vmap uf := fun h => hskip.1.1 (congrArg Fin.val (vmap.injective h))
      have hs1 : Snd hL hM hc m hm vmap cmap A
          (if (get12 cur.rYes wf.val &&& (1 <<< zf.val)) != 0 then { cur with uYes := or6 cur.uYes zf.val (1 <<< cf.val) } else cur) := by
        split_ifs with hwz
        . rw [bzs] at hwz; have hcz := no_two_add_after_drop hcur.hA hcur.hmin hp hvuR hcuN (hcur.hrYes wf zf hwz) hzu_ne
          exact hcur.orUYes_sound (a := zf) (bits := 1 <<< cf.val) fun j hj => by rw [tb1s] at hj; rw [show j = cf from Fin.ext (of_decide_eq_true hj).symm]; exact hcz
        . exact hcur
      set s1 := if (get12 cur.rYes wf.val &&& (1 <<< zf.val)) != 0
           then { cur with uYes := or6 cur.uYes zf.val (1 <<< cf.val) } else cur
      have hs2 : Snd hL hM hc m hm vmap cmap A
          (if (get6 s1.uNo zf.val &&& (1 <<< cf.val)) != 0 then { s1 with rNo := or12 s1.rNo wf.val zf.val } else s1) := by
        split_ifs with hcz
        . rw [bzs] at hcz
          have hnot : ({vmap wf, vmap zf} : B) ∉ remaining M A := fun hwz =>
            hs1.huNo zf cf hcz (no_two_add_after_drop hs1.hA hs1.hmin hp hvuR hcuN hwz hzu_ne)
          exact hs1.orRNo_sound (a := wf) (b := zf) hnot
        . exact hs1
      exact ih _ (by omega) hs2
  exact hgo 12 s (le_refl 12) hs
private lemma Snd.aEdge_partner_eq {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {v u w : Fin 12} {j : Fin 6}
    (h1 : (({vmap v, vmap u} : B), cmap j) ∈ A)
    (h2 : (({vmap v, vmap w} : B), cmap j) ∈ A) : u = w := by
  have heq : (({vmap v, vmap u} : B), cmap j) = (({vmap v, vmap w} : B), cmap j) := by
    by_contra hne
    exact disjoint_left.mp ((hs.hA.2 _ h1 _ h2 hne).2 rfl) (mem_insert_self (vmap v) _) (mem_insert_self (vmap v) _)
  have hpeq : ({vmap v, vmap u} : B) = {vmap v, vmap w} := congrArg Prod.fst heq; have hvu : vmap v ≠ vmap u := mem_pair_ne (hs.hA.1 _ h1).1
  have huin : vmap u ∈ ({vmap v, vmap w} : B) := hpeq ▸ (by simp)
  rcases mem_insert.mp huin with h | h
  . exact (hvu h.symm).elim
  . exact vmap.injective (mem_singleton.mp h)
private lemma Snd.aEdge_avail {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {v w : Fin 12} {j : Fin 6}
    (hA_vw : (({vmap v, vmap w} : B), cmap j) ∈ A)
    (hnot_an : (get12 s.aNbr v.val).testBit w.val = false) :
    (0x3f - (get6 s.uNo v.val ||| get6 s.aMask v.val ||| get6 s.aNo v.val)).testBit j.val = true /\
    (0x3f - (get6 s.uNo w.val ||| get6 s.aMask w.val ||| get6 s.aNo w.val)).testBit j.val = true := by
  have hpc_v : cmap j ∈ pc A (vmap v) := mem_pc.mpr ⟨_, hA_vw, by simp, rfl⟩
  have hpc_w : cmap j ∈ pc A (vmap w) := mem_pc.mpr ⟨_, hA_vw, by simp, rfl⟩
  have hltv : (get6 s.uNo v.val ||| get6 s.aMask v.val ||| get6 s.aNo v.val) < 64 :=
    ol64 (ol64 (g6l _ _) (g6l _ _)) (g6l _ _)
  have hltw : (get6 s.uNo w.val ||| get6 s.aMask w.val ||| get6 s.aNo w.val) < 64 :=
    ol64 (ol64 (g6l _ _) (g6l _ _)) (g6l _ _)
  have hnot_am_v : (get6 s.aMask v.val).testBit j.val = false := by
    by_contra h; rw [Bool.not_eq_false] at h
    obtain ⟨u, _, hnbr, hA_vu⟩ := hs.haMask_edge v j h; have huw := hs.aEdge_partner_eq hA_vu hA_vw; subst huw; rw [hnot_an] at hnbr; exact Bool.noConfusion hnbr
  have hnot_am_w : (get6 s.aMask w.val).testBit j.val = false := by
    by_contra h; rw [Bool.not_eq_false] at h
    obtain ⟨u, _, hnbr, hA_wu⟩ := hs.haMask_edge w j h; have huv := hs.aEdge_partner_eq hA_wu (Finset.pair_comm (vmap v) (vmap w) ▸ hA_vw); rw [huv, hs.haNbr_sym w v, hnot_an] at hnbr; exact Bool.noConfusion hnbr
  have hun_v : (get6 s.uNo v.val).testBit j.val = false :=
    Bool.eq_false_iff.mpr fun h => hs.huNo v j h (mem_union_right _ hpc_v)
  have hun_w : (get6 s.uNo w.val).testBit j.val = false :=
    Bool.eq_false_iff.mpr fun h => hs.huNo w j h (mem_union_right _ hpc_w)
  have han_v : (get6 s.aNo v.val).testBit j.val = false :=
    Bool.eq_false_iff.mpr fun h => hs.haNo v j h hpc_v
  have han_w : (get6 s.aNo w.val).testBit j.val = false :=
    Bool.eq_false_iff.mpr fun h => hs.haNo w j h hpc_w
  rw [tbc6 hltv j.isLt, tbc6 hltw j.isLt, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]; simp [hun_v, hnot_am_v, han_v, hun_w, hnot_am_w, han_w]
private lemma Snd.computeNonA_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {v w : Fin 12}
    (h : (computeNonA s v.val).testBit w.val = true) :
    ({vmap v, vmap w} : B) ∉ A.image Prod.fst := by
  have hgo : ∀ (k acc : Nat), k ≤ 12 -> (∀ u : Fin 12, acc.testBit u.val = true -> ({vmap v, vmap u} : B) ∉ A.image Prod.fst) -> ∀ u : Fin 12, (computeNonA.go s v.val (0x3f - (get6 s.uNo v.val ||| get6 s.aMask v.val ||| get6 s.aNo v.val)) (get12 s.aNbr v.val) k acc).testBit u.val = true -> ({vmap v, vmap u} : B) ∉ A.image Prod.fst := by
    intro k
    induction k with
    | zero => intro acc _ hacc u hu; exact hacc u hu
    | succ k ih =>
      intro acc hk hacc u hu; unfold computeNonA.go at hu; dsimp only at hu
      split_ifs at hu with h1 h2
      . exact ih acc (by omega) hacc u hu
      . refine ih _ (by omega) (fun u' hu' => ?_) u hu
        rw [Nat.testBit_or, tb1s] at hu'
        rcases Bool.or_eq_true_iff.mp hu' with ha | hb
        . exact hacc u' ha
        . have hu'k : u' = ⟨k, by omega⟩ := Fin.ext (of_decide_eq_true hb).symm
          subst hu'k; intro hmem; obtain ⟨p, hpA, hpeq⟩ := mem_image.mp hmem
          have hpair : (({vmap v, vmap ⟨k, by omega⟩} : B), p.2) ∈ A := by rcases p with ⟨e, col⟩; dsimp only at hpeq ⊢; subst hpeq; exact hpA
          let jf : Fin 6 := cmap.symm p.2
          have hA' : (({vmap v, vmap ⟨k, by omega⟩} : B), cmap jf) ∈ A := by simpa [jf] using hpair
          simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at h1
          have hnot_an : (get12 s.aNbr v.val).testBit k = false := by have := bzs (get12 s.aNbr v.val) k; rw [h1.1.2, bne_self_eq_false] at this; exact this.symm
          obtain ⟨hv_av, hw_av⟩ := hs.aEdge_avail hA' hnot_an; have hzero := beq_iff_eq.mp h2; have htb := congrArg (fun x => x.testBit jf.val) hzero; rw [Nat.testBit_and, Nat.zero_testBit, hv_av, hw_av] at htb; exact Bool.noConfusion htb
      . exact ih acc (by omega) hacc u hu
  exact hgo 12 (get12 s.aForb v.val) (le_refl 12) (fun u hu => hs.haForb v u hu) w h
private lemma computeNonA_lt (s : State) (v : Nat) : computeNonA s v < 4096 := by
  have hgo : ∀ (k acc : Nat), k ≤ 12 -> acc < 4096 -> computeNonA.go s v (0x3f - (get6 s.uNo v ||| get6 s.aMask v ||| get6 s.aNo v)) (get12 s.aNbr v) k acc < 4096 := by
    intro k; induction k with
    | zero => intro acc _ h; exact h
    | succ k ih =>
      intro acc hk hacc; unfold computeNonA.go; dsimp only
      split_ifs
      . exact ih acc (by omega) hacc
      . refine ih _ (by omega) (ol4k hacc ?_)
        rw [Nat.shiftLeft_eq, one_mul]
        exact (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 11)).trans_lt (by decide)
      . exact ih acc (by omega) hacc
  exact hgo 12 (get12 s.aForb v) (le_refl 12) (g12l s.aForb v)
private lemma tbs2 {m a b : Nat} (ha : m.testBit a = true) (hb : m.testBit b = true) (hab : a ≠ b) (j : Nat) : (m - (1 <<< a) - (1 <<< b)).testBit j = (m.testBit j && decide (j ≠ a) && decide (j ≠ b)) := by
  have h1 : (m - (1 <<< a)).testBit b = true := by rw [Nat.shiftLeft_eq, one_mul, tbsp ha b, hb]; simp [hab.symm]
  have hstep1 : ∀ t, (m - (1 <<< a)).testBit t = (m.testBit t && decide (t ≠ a)) := fun t => by
    rw [Nat.shiftLeft_eq, one_mul, tbsp ha t]
    by_cases h : t = a
    . subst h; simp
    . simp [h, Ne.symm h]
  have hstep2 : (m - (1 <<< a) - (1 <<< b)).testBit j = ((m - (1 <<< a)).testBit j && decide (j ≠ b)) := by
    rw [show (1 <<< b) = 2 ^ b by rw [Nat.shiftLeft_eq, one_mul], tbsp h1 j]
    by_cases h : j = b
    . subst h; simp
    . simp [h, Ne.symm h]
  rw [hstep2, hstep1]
private lemma Snd.tight_nonpair {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {v : Fin 12} (hpd9 : pd M (vmap v) = 9) :
    ∃ a b : Fin 12, a ≠ b /\ a ≠ v /\ b ≠ v /\ ({vmap v, vmap a} : B) ∉ Pairs M /\ ({vmap v, vmap b} : B) ∉ Pairs M /\ ∀ w : Fin 12, w ≠ v -> w ≠ a -> w ≠ b -> ({vmap v, vmap w} : B) ∈ remaining M A \/ ∃ j : Fin 6, (({vmap v, vmap w} : B), cmap j) ∈ A := by
  let N := nb (Pairs M) (vmap v)
  have hN_card : N.card = 9 := by rw [nb_card (fun _ h => pair2 h), ← pd, hpd9]
  have hv_notN : vmap v ∉ N := fun h => mem_pair_ne (mem_nb.mp h) rfl
  let R := ((univ : B).erase (vmap v)) \ N
  have hN_sub : N ⊆ (univ : B).erase (vmap v) := fun y hy => mem_erase.mpr ⟨fun h => hv_notN (h ▸ hy), mem_univ y⟩
  have hR_card : R.card = 2 := by rw [card_sdiff_of_subset hN_sub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hN_card]
  obtain ⟨va, vb, hvab, hReq⟩ := card_eq_two.mp hR_card; let a := vmap.symm va; let b := vmap.symm vb; have hva : vmap a = va := vmap.apply_symm_apply va; have hvb : vmap b = vb := vmap.apply_symm_apply vb
  have haR : va ∈ R := hReq.symm ▸ (by simp)
  have hbR : vb ∈ R := hReq.symm ▸ (by simp)
  have hav : a ≠ v := fun h => (mem_erase.mp (mem_sdiff.mp haR).1).1 (by rw [← hva, h])
  have hbv : b ≠ v := fun h => (mem_erase.mp (mem_sdiff.mp hbR).1).1 (by rw [← hvb, h])
  have hab : a ≠ b := fun h => hvab (by rw [← hva, ← hvb, h])
  refine ⟨a, b, hab, hav, hbv, fun h => (mem_sdiff.mp haR).2 (hva ▸ mem_nb.mpr h), fun h => (mem_sdiff.mp hbR).2 (hvb ▸ mem_nb.mpr h), fun w hwv hwa hwb => ?_⟩
  have hwN : vmap w ∈ N := by
    by_contra hnot
    have hwR : vmap w ∈ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hwv (vmap.injective h), mem_univ _⟩, hnot⟩; rw [hReq] at hwR
    rcases (show vmap w = va \/ vmap w = vb by simpa using hwR) with h1 | h2
    . exact hwa (vmap.injective (h1.trans hva.symm))
    . exact hwb (vmap.injective (h2.trans hvb.symm))
  have hpair : ({vmap v, vmap w} : B) ∈ Pairs M := mem_nb.mp hwN
  by_cases hA : ({vmap v, vmap w} : B) ∈ A.image Prod.fst
  . obtain ⟨p, hpA, hpeq⟩ := mem_image.mp hA
    right; refine ⟨cmap.symm p.2, ?_⟩
    rcases p with ⟨e, col⟩; dsimp only at hpeq ⊢; subst hpeq; simpa using hpA
  . left; exact mem_sdiff.mpr ⟨hpair, hA⟩
private lemma Snd.tight_triple_of_td1 {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {v a b : Fin 12}
    (hpd9 : pd M (vmap v) = 9) (htd1 : 1 ≤ td M (vmap v))
    (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v)
    (hna : ({vmap v, vmap a} : B) ∉ Pairs M) (hnb : ({vmap v, vmap b} : B) ∉ Pairs M) :
    ∃ cT : Fin 6, tc c (vmap v) = {cmap cT} /\ cmap cT ∈ used c A (vmap a) /\ cmap cT ∈ used c A (vmap b) /\ cmap cT ∉ pc A (vmap v) /\ cmap cT ∉ pc A (vmap a) /\ cmap cT ∉ pc A (vmap b) /\ ({vmap a, vmap b} : B) ∉ remaining M A /\ ({vmap a, vmap b} : B) ∉ A.image Prod.fst := by
  have hdb := d_bound_quad hM (vmap v)
  have htd_eq : td M (vmap v) = 1 := by omega
  have hq0 : (M.filter fun bl => bl.card = 4 /\ vmap v ∈ bl).card = 0 := by
    have hvb := QuadCore.vertexBudget hM (vmap v); rw [← pd_eq_pairDegree] at hvb
    have hqL : quadDegree L (vmap v) = 0 := by
      by_contra hne
      have h1 : 1 ≤ quadDegree L (vmap v) := by omega
      have hle : quadDegree L (vmap v) ≤ largeDegree L (vmap v) := card_le_card fun bl hbl => by obtain ⟨hL', h4, hv'⟩ := mem_filter.mp hbl; exact mem_filter.mpr ⟨hL', by omega, hv'⟩
      omega
    have hsub : (M.filter fun bl => bl.card = 4 /\ vmap v ∈ bl) ⊆ L.filter fun bl => bl.card = 4 /\ vmap v ∈ bl :=
      filter_subset_filter _ (QuadCore.subset hM)
    have := card_le_card hsub; change _ ≤ quadDegree L (vmap v) at this; omega
  have hpart := full_partition_of_tight hL hM (by omega : pd M (vmap v) + 2 * td M (vmap v) = 11) hq0
  obtain ⟨Ta, hvTa, haTa⟩ := (hpart (vmap a) (fun h => hav (vmap.injective h))).resolve_left hna; obtain ⟨Tb, hvTb, hbTb⟩ := (hpart (vmap b) (fun h => hbv (vmap.injective h))).resolve_left hnb
  have hT_eq : Ta = Tb := by
    by_contra hne
    have h2 : 2 ≤ (M.filter fun bl => 3 ≤ bl.card /\ vmap v ∈ bl).card :=
      one_lt_card.mpr ⟨Ta.1, mem_filter.mpr ⟨(mem_filter.mp Ta.2).1, (mem_filter.mp Ta.2).2, hvTa⟩, Tb.1, mem_filter.mpr ⟨(mem_filter.mp Tb.2).1, (mem_filter.mp Tb.2).2, hvTb⟩, fun h => hne (Subtype.ext h)⟩
    have htd_eq' : (M.filter fun bl => 3 ≤ bl.card /\ vmap v ∈ bl).card = 1 := by simpa only [td, Triples, PairDegree, Finset.filter_filter, and_comm, and_assoc] using htd_eq
    omega
  subst hT_eq; let cT := cmap.symm (c Ta); have hcT : cmap cT = c Ta := cmap.apply_symm_apply _
  have htc_eq : tc c (vmap v) = {cmap cT} := by
    ext i; simp only [mem_tc, mem_singleton]
    constructor
    . rintro ⟨T', hvT', rfl⟩
      have hT'_eq : T' = Ta := by
        by_contra hne
        have h2 : 2 ≤ (M.filter fun bl => 3 ≤ bl.card /\ vmap v ∈ bl).card :=
          one_lt_card.mpr ⟨T'.1, mem_filter.mpr ⟨(mem_filter.mp T'.2).1, (mem_filter.mp T'.2).2, hvT'⟩, Ta.1, mem_filter.mpr ⟨(mem_filter.mp Ta.2).1, (mem_filter.mp Ta.2).2, hvTa⟩, fun h => hne (Subtype.ext h)⟩
        have htd_eq' : (M.filter fun bl => 3 ≤ bl.card /\ vmap v ∈ bl).card = 1 := by simpa only [td, Triples, PairDegree, Finset.filter_filter, and_comm, and_assoc] using htd_eq
        omega
      rw [hT'_eq, hcT]
    . rintro rfl; exact ⟨Ta, hvTa, hcT.symm⟩
  have hnot_pc : ∀ x ∈ Ta.1, cmap cT ∉ pc A x := fun x hxT hpc => by obtain ⟨p, hpA, hxp, hpcol⟩ := mem_pc.mp hpc; exact disjoint_left.mp ((hs.hA.1 p hpA).2 Ta (hcT.symm.trans hpcol.symm)) hxT hxp
  have hnot_ab : ({vmap a, vmap b} : B) ∉ Pairs M := fun hp => by
    have hpM := (mem_filter.mp hp).1; have hTaM := (mem_filter.mp Ta.2).1; have hTa3 := (mem_filter.mp Ta.2).2
    have hne : ({vmap a, vmap b} : B) ≠ Ta.1 := fun h => by have := congrArg Finset.card h; rw [card_pair (fun h0 => hab (vmap.injective h0))] at this; omega
    have hlin := QuadFrame.linear hL _ (QuadCore.subset hM hpM) _ (QuadCore.subset hM hTaM) hne
    have hsub : ({vmap a, vmap b} : B) ⊆ ({vmap a, vmap b} : B) ∩ Ta.1 := fun z hz => by rcases (show z = vmap a \/ z = vmap b by simpa using hz) with rfl | rfl <;> exact mem_inter.mpr ⟨hz, by assumption⟩
    have := card_le_card hsub; rw [card_pair (fun h0 => hab (vmap.injective h0))] at this; omega
  refine ⟨cT, htc_eq, mem_union_left _ (mem_tc.mpr ⟨Ta, haTa, hcT.symm⟩), mem_union_left _ (mem_tc.mpr ⟨Ta, hbTb, hcT.symm⟩), hnot_pc _ hvTa, hnot_pc _ haTa, hnot_pc _ hbTb, fun h => hnot_ab (mem_sdiff.mp h).1, fun h => ?_⟩
  obtain ⟨p, hpA, hpeq⟩ := mem_image.mp h; exact hnot_ab (hpeq ▸ (hs.hA.1 p hpA).1)
private lemma two_bits_of_popc12_eq_two {mask : Nat} (hm : mask < 4096) (h2 : popc12 mask = 2) :
    let a := ctz12 mask; let b := ctz12 (mask - (1 <<< a))
    a < 12 /\ b < 12 /\ a ≠ b /\ mask.testBit a = true /\ mask.testBit b = true /\
    ∀ w : Fin 12, mask.testBit w.val = true ↔ w.val = a \/ w.val = b := by
  intro a b
  have hne : mask ≠ 0 := by intro h; subst h; simp [popc12] at h2
  obtain ⟨ha12, hatb⟩ := ctz12_spec hm hne
  have hsub_tb : ∀ j : Nat, (mask - (1 <<< a)).testBit j = (mask.testBit j && decide (j ≠ a)) := by
    intro j; rw [Nat.shiftLeft_eq, one_mul, tbsp hatb j]
    by_cases hja : j = a
    . rw [if_pos hja, decide_eq_false (not_not.mpr hja), Bool.and_false]
    . rw [if_neg hja, decide_eq_true hja, Bool.and_true]
  have hsub_lt : mask - (1 <<< a) < 4096 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm
  have hsub_ne : mask - (1 <<< a) ≠ 0 := by
    intro hz; have hcard := p12c hm
    have hle : (univ.filter fun w : Fin 12 => mask.testBit w.val = true) ⊆ {⟨a, ha12⟩} := by
      intro w hw; rw [mem_singleton]; by_contra hwa; have htb := (mem_filter.mp hw).2
      have h0 : (mask - (1 <<< a)).testBit w.val = false := by rw [hz, Nat.zero_testBit]
      rw [hsub_tb w.val, htb, Bool.true_and, decide_eq_false_iff_not, not_not] at h0; exact hwa (Fin.ext h0)
    have := card_le_card hle; rw [card_singleton] at this; omega
  obtain ⟨hb12, hbtb'⟩ := ctz12_spec hsub_lt hsub_ne; rw [hsub_tb b, Bool.and_eq_true, decide_eq_true_eq] at hbtb'; have hab : a ≠ b := hbtb'.2.symm
  refine ⟨ha12, hb12, hab, hatb, hbtb'.1, ?_⟩
  intro w
  constructor
  . intro hw
    by_contra hnot
    have h3 : ({⟨a, ha12⟩, ⟨b, hb12⟩, w} : Finset (Fin 12)) ⊆ univ.filter (fun u : Fin 12 => mask.testBit u.val = true) := by
      intro u hu
      rcases (show u = ⟨a, ha12⟩ \/ u = ⟨b, hb12⟩ \/ u = w by simpa using hu) with rfl | rfl | rfl
      . exact mem_filter.mpr ⟨mem_univ _, hatb⟩
      . exact mem_filter.mpr ⟨mem_univ _, hbtb'.1⟩
      . exact mem_filter.mpr ⟨mem_univ _, hw⟩
    have hne1 : (⟨a, ha12⟩ : Fin 12) ≠ ⟨b, hb12⟩ := fun h => hab (congrArg Fin.val h)
    have hne2 : (⟨a, ha12⟩ : Fin 12) ≠ w := fun h => hnot (Or.inl (congrArg Fin.val h).symm)
    have hne3 : (⟨b, hb12⟩ : Fin 12) ≠ w := fun h => hnot (Or.inr (congrArg Fin.val h).symm)
    have hc3 : ({⟨a, ha12⟩, ⟨b, hb12⟩, w} : Finset (Fin 12)).card = 3 := by rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3]
    have hle := card_le_card h3; rw [← p12c hm, h2] at hle; omega
  . rintro (h | h) <;> rw [h]; exact hatb; exact hbtb'.1
private lemma one_bit_of_popc6_eq_one {mask : Nat} (hm : mask < 64) (h1 : popc6 mask = 1) :
    let j := ctz6 mask
    j < 6 /\ mask.testBit j = true /\ ∀ k : Fin 6, mask.testBit k.val = true ↔ k.val = j := by
  have hall : ∀ x : Fin 64, popc6 x.val = 1 -> ctz6 x.val < 6 /\ x.val.testBit (ctz6 x.val) = true /\ ∀ k : Fin 6, x.val.testBit k.val = true ↔ k.val = ctz6 x.val := by decide +kernel
  exact hall ⟨mask, hm⟩ h1
private lemma Snd.applyTightW_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {v a b : Fin 12} {nonA avV : Nat}
    (hnonA : ∀ w : Fin 12, nonA.testBit w.val = true -> ({vmap v, vmap w} : B) ∉ A.image Prod.fst)
    (hpart : ∀ w : Fin 12, w ≠ v -> w ≠ a -> w ≠ b -> ({vmap v, vmap w} : B) ∈ remaining M A \/ ∃ j : Fin 6, (({vmap v, vmap w} : B), cmap j) ∈ A)
    (havV_eq : ∀ j : Fin 6, (0x3f - (get6 s.uNo v.val ||| get6 s.aMask v.val ||| get6 s.aNo v.val)).testBit j.val = true -> avV.testBit j.val = true) :
    Snd hL hM hc m hm vmap cmap A (applyTightW s v.val a.val b.val nonA avV) := by
  have hgo : ∀ (rem : Nat) (cur : State), rem ≤ 12 -> Snd hL hM hc m hm vmap cmap A cur -> (∀ j : Fin 6, (0x3f - (get6 cur.uNo v.val ||| get6 cur.aMask v.val ||| get6 cur.aNo v.val)).testBit j.val = true -> avV.testBit j.val = true) -> Snd hL hM hc m hm vmap cmap A (applyTightW.go v.val a.val b.val nonA avV rem cur) := by
    intro rem
    induction rem with
    | zero => intro cur _ hcur _; exact hcur
    | succ rem ih =>
      intro cur hrem hcur hav_cur; unfold applyTightW.go; dsimp only
      let wf : Fin 12 := ⟨11 - rem, by omega⟩
      by_cases hskip1 : (wf.val == v.val || wf.val == a.val || wf.val == b.val) = true
      . rw [if_pos hskip1]; exact ih cur (by omega) hcur hav_cur
      rw [if_neg hskip1]; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hskip1
      have hwv : wf ≠ v := fun h => hskip1.1.1 (congrArg Fin.val h)
      have hwa : wf ≠ a := fun h => hskip1.1.2 (congrArg Fin.val h)
      have hwb : wf ≠ b := fun h => hskip1.2 (congrArg Fin.val h)
      by_cases hskip2 : ((get12 cur.rYes v.val &&& (1 <<< wf.val)) != 0 || (get12 cur.aNbr v.val &&& (1 <<< wf.val)) != 0) = true
      . rw [if_pos hskip2]; exact ih cur (by omega) hcur hav_cur
      rw [if_neg hskip2]; simp only [Bool.or_eq_true, not_or] at hskip2; rw [bzs, bzs] at hskip2; have hnot_an : (get12 cur.aNbr v.val).testBit wf.val = false := Bool.eq_false_iff.mpr hskip2.2
      by_cases hna : ((nonA &&& (1 <<< wf.val)) != 0) = true
      . rw [if_pos hna]; rw [bzs] at hna
        have hrem_vw : ({vmap v, vmap wf} : B) ∈ remaining M A := by
          rcases hpart wf hwv hwa hwb with hR | ⟨j, hA⟩
          . exact hR
          . exact (hnonA wf hna (mem_image.mpr ⟨_, hA, rfl⟩)).elim
        exact ih _ (by omega) (hcur.orRYes_sound hrem_vw) hav_cur
      rw [if_neg hna]
      by_cases hrno : ((get12 cur.rNo v.val &&& (1 <<< wf.val)) != 0) = true
      . rw [if_pos hrno]; rw [bzs] at hrno
        obtain ⟨j0, hA0⟩ : ∃ j : Fin 6, (({vmap v, vmap wf} : B), cmap j) ∈ A := by
          rcases hpart wf hwv hwa hwb with hR | hA
          . exact (hcur.hrNo v wf hrno hR).elim
          . exact hA
        set candC := avV &&& (0x3f - (get6 cur.uNo wf.val ||| get6 cur.aMask wf.val ||| get6 cur.aNo wf.val))
        by_cases hp1 : (popc6 candC == 1) = true
        . rw [if_pos hp1]; have hcand_lt : candC < 64 := al64 (sl64 _); obtain ⟨hc6, _, huniq⟩ := one_bit_of_popc6_eq_one hcand_lt (beq_iff_eq.mp hp1); obtain ⟨hv_av, hw_av⟩ := hcur.aEdge_avail hA0 hnot_an
          have hj0_in : candC.testBit j0.val = true := by rw [Nat.testBit_and, hav_cur j0 hv_av, hw_av]; rfl
          have hj0_eq : j0.val = ctz6 candC := (huniq j0).mp hj0_in
          have hA_ctz : (({vmap v, vmap wf} : B), cmap ⟨ctz6 candC, hc6⟩) ∈ A := by have : (⟨ctz6 candC, hc6⟩ : Fin 6) = j0 := Fin.ext hj0_eq.symm; rw [this]; exact hA0
          cases hadd : addAEdge cur v.val wf.val (ctz6 candC) with
          | none => exact ih cur (by omega) hcur hav_cur
          | some ns =>
            have hns := hcur.addAEdge_sound (a := v) (b := wf) (j := ⟨ctz6 candC, hc6⟩) hA_ctz hadd
            have hav_ns : ∀ j : Fin 6, (0x3f - (get6 ns.uNo v.val ||| get6 ns.aMask v.val ||| get6 ns.aNo v.val)).testBit j.val = true -> avV.testBit j.val = true := by
              intro j hj; apply hav_cur j
              unfold addAEdge at hadd; dsimp only at hadd
              split_ifs at hadd with hbad
              have hns_eq := (Option.some.inj hadd).symm; rw [hns_eq] at hj; dsimp only at hj
              have hlt1 : (get6 cur.uNo v.val ||| get6 cur.aMask v.val ||| get6 cur.aNo v.val) < 64 :=
                ol64 (ol64 (g6l _ _) (g6l _ _)) (g6l _ _)
              have hlt2 : (get6 cur.uNo v.val ||| get6 (or6 (or6 cur.aMask v.val (1 <<< ctz6 candC)) wf.val (1 <<< ctz6 candC)) v.val ||| get6 cur.aNo v.val) < 64 :=
                ol64 (ol64 (g6l _ _) (g6l _ _)) (g6l _ _)
              rw [tbc6 hlt2 j.isLt, Bool.not_eq_true'] at hj; rw [tbc6 hlt1 j.isLt, Bool.not_eq_true']; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hj ⊢
              refine ⟨⟨hj.1.1, ?_⟩, hj.2⟩
              have ham_tb := hj.1.2; rw [tb6 wf.isLt v.isLt j.isLt, if_neg (fun h => hwv (Fin.ext h.symm)), tb6 v.isLt v.isLt j.isLt, if_pos rfl, Bool.or_eq_false_iff] at ham_tb; exact ham_tb.1
            exact ih ns (by omega) hns hav_ns
        . rw [if_neg hp1]; exact ih cur (by omega) hcur hav_cur
      . rw [if_neg hrno]; exact ih cur (by omega) hcur hav_cur
  exact hgo 12 s (le_refl 12) hs havV_eq
private lemma Snd.checkTightDeadW_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {v a b : Fin 12} {nonA : Nat}
    (hnonA : ∀ w : Fin 12, nonA.testBit w.val = true -> ({vmap v, vmap w} : B) ∉ A.image Prod.fst)
    (hpart : ∀ w : Fin 12, w ≠ v -> w ≠ a -> w ≠ b -> ({vmap v, vmap w} : B) ∈ remaining M A \/ ∃ j : Fin 6, (({vmap v, vmap w} : B), cmap j) ∈ A)
    (hdead : checkTightDeadW s v.val a.val b.val nonA (0x3f - (get6 s.uNo v.val ||| get6 s.aMask v.val ||| get6 s.aNo v.val)) = true) :
    False := by
  have hgo : ∀ rem : Nat, rem ≤ 12 -> checkTightDeadW.go s v.val a.val b.val nonA (0x3f - (get6 s.uNo v.val ||| get6 s.aMask v.val ||| get6 s.aNo v.val)) rem = true -> False := by
    intro rem
    induction rem with
    | zero => intro _ h; exact Bool.noConfusion h
    | succ rem ih =>
      intro hrem h; unfold checkTightDeadW.go at h; dsimp only at h
      let wf : Fin 12 := ⟨11 - rem, by omega⟩
      by_cases hskip1 : (wf.val == v.val || wf.val == a.val || wf.val == b.val) = true
      . rw [if_pos hskip1] at h; exact ih (by omega) h
      rw [if_neg hskip1] at h; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hskip1
      have hwv : wf ≠ v := fun h0 => hskip1.1.1 (congrArg Fin.val h0)
      have hwa : wf ≠ a := fun h0 => hskip1.1.2 (congrArg Fin.val h0)
      have hwb : wf ≠ b := fun h0 => hskip1.2 (congrArg Fin.val h0)
      by_cases hskip2 : ((get12 s.rYes v.val &&& (1 <<< wf.val)) != 0 || (get12 s.aNbr v.val &&& (1 <<< wf.val)) != 0) = true
      . rw [if_pos hskip2] at h; exact ih (by omega) h
      rw [if_neg hskip2] at h; simp only [Bool.or_eq_true, not_or] at hskip2; rw [bzs, bzs] at hskip2; have hnot_an : (get12 s.aNbr v.val).testBit wf.val = false := Bool.eq_false_iff.mpr hskip2.2
      by_cases hna : ((nonA &&& (1 <<< wf.val)) != 0) = true
      . rw [if_pos hna] at h; rw [bzs] at hna
        by_cases hrno : ((get12 s.rNo v.val &&& (1 <<< wf.val)) != 0) = true
        . rw [bzs] at hrno
          rcases hpart wf hwv hwa hwb with hR | ⟨j, hA⟩
          . exact hs.hrNo v wf hrno hR
          . exact hnonA wf hna (mem_image.mpr ⟨_, hA, rfl⟩)
        . rw [if_neg hrno] at h; exact ih (by omega) h
      rw [if_neg hna] at h
      by_cases hrno : ((get12 s.rNo v.val &&& (1 <<< wf.val)) != 0) = true
      . rw [if_pos hrno] at h; rw [bzs] at hrno
        by_cases h0 : (((0x3f - (get6 s.uNo v.val ||| get6 s.aMask v.val ||| get6 s.aNo v.val)) &&& (0x3f - (get6 s.uNo wf.val ||| get6 s.aMask wf.val ||| get6 s.aNo wf.val))) == 0) = true
        . obtain ⟨j0, hA0⟩ : ∃ j : Fin 6, (({vmap v, vmap wf} : B), cmap j) ∈ A := by
            rcases hpart wf hwv hwa hwb with hR | hA
            . exact (hs.hrNo v wf hrno hR).elim
            . exact hA
          obtain ⟨hv_av, hw_av⟩ := hs.aEdge_avail hA0 hnot_an; have htb := congrArg (fun x => x.testBit j0.val) (beq_iff_eq.mp h0); rw [Nat.testBit_and, Nat.zero_testBit, hv_av, hw_av] at htb; exact Bool.noConfusion htb
        . rw [if_neg h0] at h; exact ih (by omega) h
      . rw [if_neg hrno] at h; exact ih (by omega) h
  exact hgo 12 (le_refl 12) hdead
private lemma mkMust6Can6_spec (s : State) : (mkMust6Can6 s).1 < 4096 /\ (mkMust6Can6 s).2 < 4096 /\ (∀ x : Fin 12, (mkMust6Can6 s).1.testBit x.val = decide (get3 s.rdLo x.val = 6)) /\ (∀ x : Fin 12, (mkMust6Can6 s).2.testBit x.val = decide (get3 s.rdHi x.val = 6)) := by
  have hgo : ∀ (k m6 c6 : Nat), k ≤ 12 -> m6 < 4096 -> c6 < 4096 -> (mkMust6Can6.go s k m6 c6).1 < 4096 /\ (mkMust6Can6.go s k m6 c6).2 < 4096 /\ (∀ x : Fin 12, (mkMust6Can6.go s k m6 c6).1.testBit x.val = (m6.testBit x.val || decide (x.val < k /\ get3 s.rdLo x.val = 6))) /\ (∀ x : Fin 12, (mkMust6Can6.go s k m6 c6).2.testBit x.val = (c6.testBit x.val || decide (x.val < k /\ get3 s.rdHi x.val = 6))) := by
    intro k
    induction k with
    | zero => intro m6 c6 _ hm hc; exact ⟨hm, hc, fun x => by simp [mkMust6Can6.go], fun x => by simp [mkMust6Can6.go]⟩
    | succ k ih =>
      intro m6 c6 hk hm hc; unfold mkMust6Can6.go; dsimp only
      have hm' : (if get3 s.rdLo k == 6 then m6 ||| (1 <<< k) else m6) < 4096 := by
        split_ifs
        . refine ol4k hm ?_; rw [Nat.shiftLeft_eq, one_mul]
          exact (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 11)).trans_lt (by decide)
        . exact hm
      have hc' : (if get3 s.rdHi k == 6 then c6 ||| (1 <<< k) else c6) < 4096 := by
        split_ifs
        . refine ol4k hc ?_; rw [Nat.shiftLeft_eq, one_mul]
          exact (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 11)).trans_lt (by decide)
        . exact hc
      obtain ⟨h1, h2, h3, h4⟩ := ih _ _ (by omega) hm' hc'
      refine ⟨h1, h2, fun x => ?_, fun x => ?_⟩
      . rw [h3 x]; split_ifs with hlo
        . have hlo' := beq_iff_eq.mp hlo; rw [Nat.testBit_or, tb1s]
          by_cases hxk : x.val = k
          . rw [hxk]; simp [hlo']
          . have : (x.val < k + 1) ↔ (x.val < k) := by omega
            simp [Ne.symm hxk, this]
        . have hlo' : get3 s.rdLo k ≠ 6 := fun h => hlo (beq_iff_eq.mpr h)
          by_cases hxk : x.val = k
          . rw [hxk]; simp [hlo']
          . have : (x.val < k + 1) ↔ (x.val < k) := by omega
            simp [this]
      . rw [h4 x]; split_ifs with hhi
        . have hhi' := beq_iff_eq.mp hhi; rw [Nat.testBit_or, tb1s]
          by_cases hxk : x.val = k
          . rw [hxk]; simp [hhi']
          . have : (x.val < k + 1) ↔ (x.val < k) := by omega
            simp [Ne.symm hxk, this]
        . have hhi' : get3 s.rdHi k ≠ 6 := fun h => hhi (beq_iff_eq.mpr h)
          by_cases hxk : x.val = k
          . rw [hxk]; simp [hhi']
          . have : (x.val < k + 1) ↔ (x.val < k) := by omega
            simp [this]
  obtain ⟨h1, h2, h3, h4⟩ := hgo 12 0 0 (le_refl 12) (by omega) (by omega)
  exact ⟨h1, h2, fun x => by simpa [mkMust6Can6, x.isLt] using h3 x, fun x => by simpa [mkMust6Can6, x.isLt] using h4 x⟩
private lemma Snd.phi2_bound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s)
    {uf vf wf : Fin 12} {cf : Fin 6}
    (hp : (({vmap vf, vmap wf} : B), cmap cf) ∈ A)
    (hvuR : ({vmap vf, vmap uf} : B) ∈ remaining M A)
    (hcuN : cmap cf ∉ used c A (vmap uf))
    (hru6 : rdeg M A (vmap uf) = 6) (hrv6 : rdeg M A (vmap vf) = 6) (hrw5 : rdeg M A (vmap wf) = 5) :
    let must6 := (mkMust6Can6 s).1; let can6 := (mkMust6Can6 s).2; let d6uLo := popc12 (get12 s.rYes uf.val &&& must6); let cand6w := ((0xfff - get12 s.rNo wf.val) &&& can6) &&& (0xfff - (1 <<< uf.val))
    d6uLo ≤ popc12 cand6w + 1 /\
    (popc12 cand6w + 1 = d6uLo -> ∀ z : Fin 12, cand6w.testBit z.val = true -> ({vmap wf, vmap z} : B) ∈ remaining M A /\ rdeg M A (vmap z) = 6) := by
  intro must6 can6 d6uLo cand6w; obtain ⟨hm6_lt, hc6_lt, hm6_tb, hc6_tb⟩ := mkMust6Can6_spec s
  obtain ⟨_, hDv, hphi_eq, _, he6_eq⟩ := phi2_swap_65 hs.hA hs.hmin2 hs.hr6 hp hvuR hcuN hru6 (by omega)
  have hphi2_le := hs.hmin2 _ hDv
  have he6_le : e6 M A ≤ e6 M (insert (({vmap vf, vmap uf} : B), cmap cf) (A.erase (({vmap vf, vmap wf} : B), cmap cf))) := by unfold phi2 at hphi2_le; rw [hphi_eq] at hphi2_le; omega
  rw [if_pos hrv6] at he6_eq
  have hineq : (nb (remaining M A) (vmap uf) ∩ S6 M A).card ≤ ((nb (remaining M A) (vmap wf) ∩ S6 M A).erase (vmap uf)).card + 1 := by omega
  have hd6u_le : d6uLo ≤ (nb (remaining M A) (vmap uf) ∩ S6 M A).card := by
    dsimp only [d6uLo]; rw [p12c (al4k hm6_lt)]
    have hsub : (univ.filter fun z : Fin 12 => (get12 s.rYes uf.val &&& must6).testBit z.val = true).image vmap ⊆
        nb (remaining M A) (vmap uf) ∩ S6 M A := by
      intro x hx; obtain ⟨z, hz, rfl⟩ := mem_image.mp hx; have htb := (mem_filter.mp hz).2; rw [Nat.testBit_and, Bool.and_eq_true, hm6_tb z, decide_eq_true_eq] at htb; have hrz : rdeg M A (vmap z) = 6 := le_antisymm (hs.hr6 (vmap z)) (htb.2 ▸ hs.hrdLo z)
      exact mem_inter.mpr ⟨mem_nb.mpr (hs.hrYes uf z htb.1), by simp [S6, hrz]⟩
    calc _ = ((univ.filter fun z : Fin 12 => (get12 s.rYes uf.val &&& must6).testBit z.val = true).image vmap).card :=
          (card_image_of_injective _ vmap.injective).symm
      _ ≤ _ := card_le_card hsub
  have hcand_lt : cand6w < 4096 := al4k (sl4k _)
  have hcand_sub : ((nb (remaining M A) (vmap wf) ∩ S6 M A).erase (vmap uf)) ⊆
      (univ.filter fun z : Fin 12 => cand6w.testBit z.val = true).image vmap := by
    intro x hx; have h1 := mem_erase.mp hx; have hxu : x ≠ vmap uf := h1.1; have hxnb : x ∈ nb (remaining M A) (vmap wf) := (mem_inter.mp h1.2).1; have hxS6 : x ∈ S6 M A := (mem_inter.mp h1.2).2; let z := vmap.symm x; have hzx : vmap z = x := vmap.apply_symm_apply x
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, ?_⟩, hzx⟩
    have hrz : rdeg M A (vmap z) = 6 := by simpa [S6, hzx] using hxS6
    have hrn_f : (get12 s.rNo wf.val).testBit z.val = false :=
      Bool.eq_false_iff.mpr fun h => hs.hrNo wf z h (hzx ▸ mem_nb.mp hxnb)
    have hhi_eq : get3 s.rdHi z.val = 6 := by have h1 := hs.hrdHi z; have h2 := hs.hrdHi_le6 z; omega
    have hzu : z ≠ uf := fun h => hxu (by rw [← hzx, h])
    have h1u_lt : (1 <<< uf.val) < 4096 := by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : uf.val ≤ 11)).trans_lt (by decide)
    dsimp only [cand6w]; rw [Nat.testBit_and, Nat.testBit_and, tbc12 (g12l s.rNo wf.val) z.isLt, hc6_tb z, tbc12 h1u_lt z.isLt, tb1s]
    have hne_uz : uf.val ≠ z.val := fun h => hzu (Fin.ext h.symm); simp [hrn_f, hhi_eq, hne_uz]
  have hcand_ge : ((nb (remaining M A) (vmap wf) ∩ S6 M A).erase (vmap uf)).card ≤ popc12 cand6w := by
    calc ((nb (remaining M A) (vmap wf) ∩ S6 M A).erase (vmap uf)).card
      _ ≤ ((univ.filter fun z : Fin 12 => cand6w.testBit z.val = true).image vmap).card := card_le_card hcand_sub
      _ = (univ.filter fun z : Fin 12 => cand6w.testBit z.val = true).card := card_image_of_injective _ vmap.injective
      _ = popc12 cand6w := (p12c hcand_lt).symm
  refine ⟨by omega, fun heq z hz => ?_⟩
  have hcard_eq : ((nb (remaining M A) (vmap wf) ∩ S6 M A).erase (vmap uf)).card =
      ((univ.filter fun u : Fin 12 => cand6w.testBit u.val = true).image vmap).card := by
    rw [card_image_of_injective _ vmap.injective, ← p12c hcand_lt]; omega
  have hEq := eq_of_subset_of_card_le hcand_sub (le_of_eq hcard_eq.symm)
  have hmem : vmap z ∈ (nb (remaining M A) (vmap wf) ∩ S6 M A).erase (vmap uf) :=
    hEq ▸ mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
  have h2 := mem_inter.mp (mem_erase.mp hmem).2
  exact ⟨mem_nb.mp h2.1, by simpa [S6] using h2.2⟩
private lemma Snd.applyPhi2Upd_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {wf : Fin 12} {cand6w : Nat}
    (h : ∀ z : Fin 12, cand6w.testBit z.val = true -> ({vmap wf, vmap z} : B) ∈ remaining M A /\ rdeg M A (vmap z) = 6) :
    Snd hL hM hc m hm vmap cmap A (applyPhi2Upd s wf.val cand6w) := by
  have hgo : ∀ (rem : Nat) (cur : State), rem ≤ 12 -> Snd hL hM hc m hm vmap cmap A cur -> Snd hL hM hc m hm vmap cmap A (applyPhi2Upd.go wf.val cand6w rem cur) := by
    intro rem; induction rem with
    | zero => intro cur _ hcur; exact hcur
    | succ rem ih =>
      intro cur hrem hcur; unfold applyPhi2Upd.go; dsimp only
      let zf : Fin 12 := ⟨11 - rem, by omega⟩
      by_cases hzc : ((cand6w &&& (1 <<< zf.val)) != 0) = true
      . rw [if_pos hzc]; rw [bzs] at hzc; obtain ⟨hR, hr6⟩ := h zf hzc
        exact ih _ (by omega) ((hcur.orRYes_sound hR).setRdLo_sound (a := zf) (by omega))
      . rw [if_neg hzc]; exact ih cur (by omega) hcur
  exact hgo 12 s (le_refl 12) hs
private lemma Snd.op7_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) (h5 : popc12 (mkMustD9 s) = 5) :
    Snd hL hM hc m hm vmap cmap A { s with cap8 := s.cap8 ||| (0xfff - mkMustD9 s) } := by
  let S9 : Finset V := (univ.filter fun v : Fin 12 => (mkMustD9 s).testBit v.val = true).image vmap
  let D9 : Finset V := univ.filter fun v : V => pd M v = 9
  have hsub : S9 ⊆ D9 := by intro x hx; obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact mem_filter.mpr ⟨mem_univ _, hs.mustD9_pd9 v (mem_filter.mp hv).2⟩
  have hcard : S9.card = 5 := by rw [card_image_of_injective _ vmap.injective, ← p12c (mkMustD9_lt s), h5]
  have hD9_eq : S9 = D9 := eq_of_subset_of_card_le hsub (by have h5' := card_D9_le_five hL hM; change D9.card ≤ 5 at h5'; omega)
  refine { hs with
    hcap8 := fun v hv => by
      rw [Nat.testBit_or] at hv
      rcases Bool.or_eq_true_iff.mp hv with h1 | h2
      . exact hs.hcap8 v h1
      . rw [tbc12 (mkMustD9_lt s) v.isLt, Bool.not_eq_true'] at h2; have hle9 := pd_le_nine hM (vmap v)
        by_contra! hgt
        have h9 : vmap v ∈ D9 := mem_filter.mpr ⟨mem_univ _, by omega⟩
        rw [← hD9_eq] at h9; obtain ⟨u, hu, he⟩ := mem_image.mp h9; have : u = v := vmap.injective he; subst this
        rw [(mem_filter.mp hu).2] at h2; exact Bool.noConfusion h2 }
private lemma Snd.op10_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {af bf : Fin 12}
    (habR : ({vmap af, vmap bf} : B) ∈ remaining M A) :
    let ov := popc6 (get6 s.uYes af.val &&& get6 s.uYes bf.val); let lim := sumCap s af.val + sumCap s bf.val - 6; let s1 := { s with uYes := or6 (or6 s.uYes af.val (get6 s.uNo bf.val)) bf.val (get6 s.uNo af.val) }; let s2 := if lim ≥ ov + get3 s1.rdLo bf.val then setRdHi s1 af.val (lim - ov - get3 s1.rdLo bf.val) else s1; let s3 := if lim ≥ ov + get3 s2.rdLo af.val then setRdHi s2 bf.val (lim - ov - get3 s2.rdLo af.val) else s2
    Snd hL hM hc m hm vmap cmap A s3 := by
  intro ov lim s1 s2 s3
  have huniv : used c A (vmap af) ∪ used c A (vmap bf) = univ := by
    apply eq_univ_of_forall; intro j; by_contra hnj; rw [mem_union, not_or] at hnj
    exact disjoint_left.mp (free_disj_of_rem hs.hA hs.hmin habR)
      (mem_sdiff.mpr ⟨mem_univ j, hnj.1⟩) (mem_sdiff.mpr ⟨mem_univ j, hnj.2⟩)
  have hs1a := hs.orUYes_sound (a := af) (bits := get6 s.uNo bf.val) fun j hj =>
    (mem_union.mp (huniv ▸ mem_univ (cmap j))).resolve_right (hs.huNo bf j hj)
  have hs1 : Snd hL hM hc m hm vmap cmap A s1 :=
    hs1a.orUYes_sound (a := bf) (bits := get6 s.uNo af.val) fun j hj =>
      (mem_union.mp (huniv ▸ mem_univ (cmap j))).resolve_left (hs.huNo af j hj)
  have hcap := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin habR (hs.sumCap_bound af) (hs.sumCap_bound bf); have hov := hs.inter_uYes_le af bf
  have hs2 : Snd hL hM hc m hm vmap cmap A s2 := by
    dsimp only [s2]; split_ifs with hge
    . have hrb := hs1.hrdLo bf; exact hs1.setRdHi_sound (a := af) (by omega)
    . exact hs1
  dsimp only [s3]; split_ifs with hge
  . have hra := hs2.hrdLo af; exact hs2.setRdHi_sound (a := bf) (by omega)
  . exact hs2
private lemma Snd.op12_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {uf vf wf : Fin 12} {cf : Fin 6}
    (hp : (({vmap vf, vmap wf} : B), cmap cf) ∈ A)
    (hvuR : ({vmap vf, vmap uf} : B) ∈ remaining M A)
    (hcuN : cmap cf ∉ used c A (vmap uf)) :
    let s1 := { s with uYes := or6 (or6 s.uYes wf.val (get6 s.uNo vf.val)) vf.val (get6 s.uNo wf.val) }; let rlu := get3 s1.rdLo uf.val; let s2 := if rlu > 0 then setRdLo s1 wf.val (rlu - 1) else s1
    Snd hL hM hc m hm vmap cmap A (applyL3All s2 uf.val vf.val wf.val cf.val) := by
  intro s1 rlu s2; have huvR : ({vmap uf, vmap vf} : B) ∈ remaining M A := Finset.pair_comm (vmap vf) (vmap uf) ▸ hvuR; have huniv := recolor_used_univ hs.hA hs.hmin huvR hp hcuN; have hrge := (swap_rdeg_ge hs.hA hs.hmin huvR hp hcuN).2
  have hs1a := hs.orUYes_sound (a := wf) (bits := get6 s.uNo vf.val) fun j hj =>
    (mem_union.mp (huniv ▸ mem_univ (cmap j))).resolve_left (hs.huNo vf j hj)
  have hs1 : Snd hL hM hc m hm vmap cmap A s1 :=
    hs1a.orUYes_sound (a := vf) (bits := get6 s.uNo wf.val) fun j hj =>
      (mem_union.mp (huniv ▸ mem_univ (cmap j))).resolve_right (hs.huNo wf j hj)
  have hs2 : Snd hL hM hc m hm vmap cmap A s2 := by
    dsimp only [s2]; split_ifs with hpos
    . have hlu := hs1.hrdLo uf; exact hs1.setRdLo_sound (a := wf) (by omega)
    . exact hs1
  exact hs2.applyL3All_sound hp hvuR hcuN
private lemma runBranchAW_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {step : State -> List Nat -> Option (List Nat)}
    (hstep : ∀ vmap cmap A t ts rest, Snd hL hM hc m hm vmap cmap A t -> step t ts = some rest -> False)
    {s : State} {af : Fin 12} {cf : Fin 6} {ts rest : List Nat}
    (hnot_bad_a : ((get6 s.uNo af.val ||| get6 s.aMask af.val ||| get6 s.aNo af.val) &&& (1 <<< cf.val)) = 0)
    (hrun : runBranchAW step s af.val cf.val 12 0 ts = some rest) :
    ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), Snd hL hM hc m hm vmap cmap A s -> cmap cf ∉ pc A (vmap af) := by
  have hgo : ∀ (rem seenW : Nat) (ts0 rest0 : List Nat), rem ≤ 12 -> seenW.testBit af.val = false -> runBranchAW step s af.val cf.val rem seenW ts0 = some rest0 -> (∀ (w : Fin 12), seenW.testBit w.val = true -> ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), Snd hL hM hc m hm vmap cmap A s -> (({vmap af, vmap w} : B), cmap cf) ∉ A) -> ∀ (w : Fin 12), 12 - rem ≤ w.val -> ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign),
          Snd hL hM hc m hm vmap cmap A s -> (({vmap af, vmap w} : B), cmap cf) ∉ A := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _ w hw; omega
    | succ rem ih =>
      intro seenW ts0 rest0 hrem hseen_a hrun hseen; unfold runBranchAW at hrun; dsimp only at hrun
      let wf : Fin 12 := ⟨11 - rem, by omega⟩
      have hstep_w : (∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), Snd hL hM hc m hm vmap cmap A s -> (({vmap af, vmap wf} : B), cmap cf) ∉ A) /\ ∃ seenW' ts', seenW'.testBit af.val = false /\ runBranchAW step s af.val cf.val rem seenW' ts' = some rest0 /\ (∀ (u : Fin 12), seenW'.testBit u.val = true -> ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), Snd hL hM hc m hm vmap cmap A s -> (({vmap af, vmap u} : B), cmap cf) ∉ A) := by
        split_ifs at hrun with hskip hdup
        . refine ⟨fun vmap cmap A hs hA => ?_, seenW, ts0, hseen_a, hrun, hseen⟩
          simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hskip
          have hpc_w : cmap cf ∈ pc A (vmap wf) := mem_pc.mpr ⟨_, hA, by simp, rfl⟩
          have hmem_fst : ({vmap af, vmap wf} : B) ∈ A.image Prod.fst := mem_image.mpr ⟨_, hA, rfl⟩
          rcases hskip with (((h1 | h2) | h3) | h4) | h5
          . exact mem_pair_ne (hs.hA.1 _ hA).1 (congrArg vmap (Fin.ext h1.symm))
          . exact (mem_sdiff.mp (hs.hrYes af wf (by rw [← bzs]; exact bne_iff_ne.mpr h2))).2 hmem_fst
          . obtain ⟨j, hj, hA2⟩ := hs.haNbr_aMask af wf (by rw [← bzs]; exact bne_iff_ne.mpr h3)
            have hjeq : cmap j = cmap cf := by
              by_contra hne
              exact (hs.hA.2 _ hA2 _ hA (fun h => hne (congrArg Prod.snd h))).1 rfl
            have hjcf : j = cf := cmap.injective hjeq; subst hjcf; have h0 := congrArg (fun x => x.testBit j.val) hnot_bad_a; rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, tb1s, Nat.zero_testBit, hj] at h0; simp at h0
          . exact hs.haForb af wf (by rw [← bzs]; exact bne_iff_ne.mpr h4) hmem_fst
          . have htb : (get6 s.aMask wf.val ||| get6 s.aNo wf.val ||| get6 s.uNo wf.val).testBit cf.val = true := by
              rw [← bzs]; exact bne_iff_ne.mpr h5
            rw [Nat.testBit_or, Nat.testBit_or] at htb
            rcases Bool.or_eq_true_iff.mp htb with h5a | h5c
            . rcases Bool.or_eq_true_iff.mp h5a with h51 | h52
              . obtain ⟨u, hu, _, hA2⟩ := hs.haMask_edge wf cf h51; have hu_eq := hs.aEdge_partner_eq hA2 (Finset.pair_comm (vmap af) (vmap wf) ▸ hA); subst hu_eq; have h0 := congrArg (fun x => x.testBit cf.val) hnot_bad_a; rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, tb1s, Nat.zero_testBit, hu] at h0; simp at h0
              . exact hs.haNo wf cf h52 hpc_w
            . exact hs.huNo wf cf h5c (mem_union_right _ hpc_w)
        . refine ⟨fun vmap cmap A hs hA => ?_, seenW, ts0, hseen_a, hrun, hseen⟩
          obtain ⟨w2, _, hw2_lt, hw2_seen, hsame⟩ := hasDupW_true_exists hdup
          let w2f : Fin 12 := ⟨w2, by omega⟩
          have hsw := hs.swap_sameW (a := w2f) (b := wf) hsame
          have haf_ne_wf : af ≠ wf := fun h => mem_pair_ne (hs.hA.1 _ hA).1 (congrArg vmap h)
          have haf_ne_w2 : af ≠ w2f := fun h => by have : w2 = af.val := (congrArg Fin.val h).symm; rw [this, hseen_a] at hw2_seen; exact Bool.noConfusion hw2_seen
          have hfix_a : Equiv.swap w2f wf af = af := Equiv.swap_apply_of_ne_of_ne haf_ne_w2 haf_ne_wf
          have hA' : (({((Equiv.swap w2f wf).trans vmap) af, ((Equiv.swap w2f wf).trans vmap) w2f} : B), cmap cf) ∈ A := by change (({vmap (Equiv.swap w2f wf af), vmap (Equiv.swap w2f wf w2f)} : B), cmap cf) ∈ A; rw [hfix_a, Equiv.swap_apply_left]; exact hA
          exact hseen w2f hw2_seen _ cmap A hsw hA'
        . have hwa : wf ≠ af := fun h => hskip (by have hv : wf.val = af.val := congrArg Fin.val h; dsimp only [wf] at hv; simp [hv])
          cases hadd : addAEdge s af.val wf.val cf.val with
          | none => rw [hadd] at hrun; exact nomatch hrun
          | some ns =>
            rw [hadd] at hrun; dsimp only at hrun
            cases hst : step ns ts0 with
            | none => rw [hst] at hrun; exact nomatch hrun
            | some ts' =>
              rw [hst] at hrun
              have hnot_wf : ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), Snd hL hM hc m hm vmap cmap A s -> (({vmap af, vmap wf} : B), cmap cf) ∉ A :=
                fun vmap cmap A hs hA => hstep vmap cmap A ns ts0 ts' (hs.addAEdge_sound hA hadd) hst
              have hseen_a' : (seenW ||| (1 <<< wf.val)).testBit af.val = false := by
                rw [Nat.testBit_or, hseen_a, tb1s, Bool.false_or, decide_eq_false_iff_not]
                exact fun h => hwa (Fin.ext h)
              refine ⟨hnot_wf, seenW ||| (1 <<< wf.val), ts', hseen_a', hrun, fun u hu vmap cmap A hs => ?_⟩
              rw [Nat.testBit_or, tb1s] at hu
              rcases Bool.or_eq_true_iff.mp hu with h1 | h2
              . exact hseen u h1 vmap cmap A hs
              . rw [show u = wf from Fin.ext (of_decide_eq_true h2).symm]; exact hnot_wf vmap cmap A hs
      obtain ⟨hnot_wf, seenW', ts', hseen_a', hrun', hseen'⟩ := hstep_w; intro w hw vmap cmap A hs
      by_cases hweq : w = wf
      . subst hweq; exact hnot_wf vmap cmap A hs
      . exact ih seenW' ts' rest0 (by omega) hseen_a' hrun' hseen' w
          (by have : w.val ≠ wf.val := fun h => hweq (Fin.ext h); dsimp [wf] at this; omega) vmap cmap A hs
  intro vmap cmap A hs hpc; obtain ⟨p, hpA, hav, hpcol⟩ := mem_pc.mp hpc; obtain ⟨y, _, hpeq⟩ := ends (pair2 (hs.hA.1 p hpA).1) hav; let wf := vmap.symm y; have hwf : vmap wf = y := vmap.apply_symm_apply y
  have hA_aw : (({vmap af, vmap wf} : B), cmap cf) ∈ A := by rcases p with ⟨e, col⟩; dsimp only at hpeq hpcol ⊢; rw [hwf, ← hpeq, ← hpcol]; exact hpA
  exact hgo 12 0 ts rest (le_refl 12) (Nat.zero_testBit _) hrun (fun w hw => by simp at hw) wf (by omega) vmap cmap A hs hA_aw
private lemma runBranchE_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {step : State -> List Nat -> Option (List Nat)}
    (hstep : ∀ vmap cmap A t ts rest, Snd hL hM hc m hm vmap cmap A t -> step t ts = some rest -> False)
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    {af : Fin 12} {ts rest : List Nat}
    (hs : Snd hL hM hc m hm vmap cmap A s)
    (hneed : popc12 (get12 s.rYes af.val) < get3 s.rdLo af.val)
    (hrun : runBranchE step af.val 12 s ts = some rest) : False := by
  have hgo : ∀ (rem : Nat) (cur : State) (ts0 : List Nat), rem ≤ 12 -> Snd hL hM hc m hm vmap cmap A cur -> (∀ w : Fin 12, w.val < 12 - rem -> (get12 cur.rYes af.val).testBit w.val = false -> (get12 cur.rNo af.val).testBit w.val = true) -> runBranchE step af.val rem cur ts0 = some rest -> ∃ final : State, Snd hL hM hc m hm vmap cmap A final /\ final.rYes = cur.rYes /\ final.rdLo = cur.rdLo /\
        ∀ w : Fin 12, (get12 final.rYes af.val).testBit w.val = false -> (get12 final.rNo af.val).testBit w.val = true := by
    intro rem
    induction rem with
    | zero =>
      intro cur ts0 _ hcur hcov _
      exact ⟨cur, hcur, rfl, rfl, fun w hw => hcov w (by omega) hw⟩
    | succ rem ih =>
      intro cur ts0 hrem hcur hcov hrun; unfold runBranchE at hrun; dsimp only at hrun
      let wf : Fin 12 := ⟨11 - rem, by omega⟩
      by_cases hskip : (((get12 cur.rYes af.val ||| get12 cur.rNo af.val) &&& (1 <<< wf.val)) != 0) = true
      . rw [if_pos hskip] at hrun; rw [bzs, Nat.testBit_or] at hskip
        refine ih cur ts0 (by omega) hcur (fun w hw hny => ?_) hrun
        by_cases hweq : w = wf
        . subst hweq; rcases Bool.or_eq_true_iff.mp hskip with h1 | h2
          . rw [h1] at hny; exact Bool.noConfusion hny
          . exact h2
        . exact hcov w (by have : w.val ≠ wf.val := fun h => hweq (Fin.ext h); dsimp [wf] at this; omega) hny
      . rw [if_neg hskip] at hrun
        cases hst : step { cur with rYes := or12 cur.rYes af.val wf.val } ts0 with
        | none => rw [hst] at hrun; exact nomatch hrun
        | some ts' =>
          rw [hst] at hrun
          have hwf_nea : wf ≠ af := fun h => hskip (by rw [bzs, Nat.testBit_or, h, hcur.hrNo_diag af, Bool.or_true])
          have hno_step : ∀ vmap' : Fin 12 ≃ V, Snd hL hM hc m hm vmap' cmap A cur -> ({vmap' af, vmap' wf} : B) ∉ remaining M A :=
            fun vmap' hs' hR => hstep vmap' cmap A _ ts0 ts' (hs'.orRYes_sound hR) hst
          have hnext := setRNoSameW_sound hcur hwf_nea hno_step
          have hnext_ry : (setRNoSameW cur af.val wf.val).rYes = cur.rYes := by unfold setRNoSameW; dsimp; split_ifs <;> rfl
          have hnext_rl : (setRNoSameW cur af.val wf.val).rdLo = cur.rdLo := by unfold setRNoSameW; dsimp; split_ifs <;> rfl
          obtain ⟨fin, hfin, hry, hrl, hfcov⟩ := ih _ ts' (by omega) hnext (fun w hw hny => by
            rw [hnext_ry] at hny
            by_cases hweq : w = wf
            . subst hweq; exact setRNoSameW_wc cur af.isLt wf.isLt
            . exact setRNoSameW_rno_mono cur af.isLt wf.isLt w
                (hcov w (by have : w.val ≠ wf.val := fun h => hweq (Fin.ext h); dsimp [wf] at this; omega) hny)) hrun
          exact ⟨fin, hfin, hry.trans hnext_ry, hrl.trans hnext_rl, hfcov⟩
  obtain ⟨fin, hfin, hry, hrl, hcov⟩ := hgo 12 s ts (le_refl 12) hs (fun w hw => by omega) hrun
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hsub : nb (remaining M A) (vmap af) ⊆
      (univ.filter fun w : Fin 12 => (get12 fin.rYes af.val).testBit w.val = true).image vmap := by
    intro y hy; let wf := vmap.symm y; have hwf : vmap wf = y := vmap.apply_symm_apply y
    refine mem_image.mpr ⟨wf, mem_filter.mpr ⟨mem_univ _, ?_⟩, hwf⟩
    by_contra hny; rw [Bool.not_eq_true] at hny
    exact hfin.hrNo af wf (hcov wf hny) (hwf ▸ mem_nb.mp hy)
  have hle : rdeg M A (vmap af) ≤ popc12 (get12 fin.rYes af.val) := by
    rw [rdeg, ← nb_card hrem2, p12c (g12l fin.rYes af.val)]
    calc (nb (remaining M A) (vmap af)).card
        ≤ ((univ.filter fun w : Fin 12 => (get12 fin.rYes af.val).testBit w.val = true).image vmap).card := card_le_card hsub
      _ = _ := card_image_of_injective _ vmap.injective
  have hlo := hfin.hrdLo af; rw [hry] at hle; rw [hrl] at hlo; omega
private lemma Snd.branchT_extract {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {vf : Fin 12}
    (hpre : branchTPrecond s vf.val = true) :
    let remV := 0xfff - (get12 s.rYes vf.val ||| (1 <<< vf.val)); let remC := get6 s.uYes vf.val
    ∃ (cT : Fin 6) (x y : Fin 12), x.val < y.val /\ remC.testBit cT.val = true /\ remV.testBit x.val = true /\ remV.testBit y.val = true /\ cmap cT ∈ used c A (vmap x) /\ cmap cT ∈ used c A (vmap y) /\ cmap cT ∉ pc A (vmap vf) /\ cmap cT ∉ pc A (vmap x) /\ cmap cT ∉ pc A (vmap y) /\ ({vmap vf, vmap x} : B) ∉ remaining M A /\ ({vmap vf, vmap x} : B) ∉ A.image Prod.fst /\ ({vmap vf, vmap y} : B) ∉ remaining M A /\ ({vmap vf, vmap y} : B) ∉ A.image Prod.fst /\
      ({vmap x, vmap y} : B) ∉ remaining M A /\ ({vmap x, vmap y} : B) ∉ A.image Prod.fst /\
      (∀ w : Fin 12, (remV - (1 <<< x.val) - (1 <<< y.val)).testBit w.val = true -> ∃ j : Fin 6, (remC - (1 <<< cT.val)).testBit j.val = true /\ (({vmap vf, vmap w} : B), cmap j) ∈ A) /\
      (∀ j : Fin 6, (remC - (1 <<< cT.val)).testBit j.val = true -> ∃ w : Fin 12, (remV - (1 <<< x.val) - (1 <<< y.val)).testBit w.val = true /\ (({vmap vf, vmap w} : B), cmap j) ∈ A) := by
  intro remV remC; unfold branchTPrecond at hpre; dsimp only at hpre; simp only [Bool.and_eq_true, beq_iff_eq] at hpre
  rcases hpre with ⟨⟨⟨⟨⟨⟨⟨hrl6, hry6⟩, huy4⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hrv6 : rdeg M A (vmap vf) = 6 := le_antisymm (hs.hr6 (vmap vf)) (hrl6 ▸ hs.hrdLo vf)
  have hu4 : (used c A (vmap vf)).card = 4 := by have h1 := hs.uy_le_used vf; have h2 := rdeg_add_used_le_ten hM hc hs.hA (vmap vf); omega
  have hpd9 : pd M (vmap vf) = 9 := pd_eq_nine_of_rdeg_add_used_ge_ten hM hc hs.hA (by omega)
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hry_eq : (univ.filter fun w : Fin 12 => (get12 s.rYes vf.val).testBit w.val = true).image vmap =
      nb (remaining M A) (vmap vf) := by
    refine eq_of_subset_of_card_le (fun z hz => by obtain ⟨w, hw, rfl⟩ := mem_image.mp hz; exact mem_nb.mpr (hs.hrYes vf w (mem_filter.mp hw).2)) ?_
    rw [card_image_of_injective _ vmap.injective, ← p12c (g12l s.rYes vf.val), hry6, nb_card hrem2, ← rdeg, hrv6]
  have huy_eq : (univ.filter fun j : Fin 6 => remC.testBit j.val = true).image cmap = used c A (vmap vf) := by
    refine eq_of_subset_of_card_le (fun col hcol => by obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hs.huYes vf j (mem_filter.mp hj).2) ?_
    rw [card_image_of_injective _ cmap.injective, ← p6c (g6l s.uYes vf.val), huy4, hu4]
  have hremV_tb : ∀ w : Fin 12, remV.testBit w.val = true ↔ w ≠ vf /\ ({vmap vf, vmap w} : B) ∉ remaining M A := by
    intro w
    have hlt : (get12 s.rYes vf.val ||| (1 <<< vf.val)) < 4096 :=
      ol4k (g12l _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : vf.val ≤ 11)).trans_lt (by decide))
    rw [tbc12 hlt w.isLt, Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff, tb1s, decide_eq_false_iff_not]
    constructor
    . rintro ⟨h1, h2⟩
      refine ⟨fun h => h2 (congrArg Fin.val h.symm), fun hR => ?_⟩
      have hmem : vmap w ∈ nb (remaining M A) (vmap vf) := mem_nb.mpr hR; rw [← hry_eq] at hmem; obtain ⟨w', hw', he⟩ := mem_image.mp hmem; have : w' = w := vmap.injective he; subst this; rw [(mem_filter.mp hw').2] at h1; exact Bool.noConfusion h1
    . rintro ⟨hwv, hnotR⟩
      refine ⟨Bool.eq_false_iff.mpr (fun h => hnotR (hs.hrYes vf w h)), fun h => hwv (Fin.ext h.symm)⟩
  have htd1 : 1 ≤ td M (vmap vf) := by have := residual_split hs.hA (vmap vf); have := used_card hc hs.hA (vmap vf); omega
  obtain ⟨a, b, hab, hav, hbv, hna, hnb, hpart⟩ := hs.tight_nonpair hpd9; obtain ⟨cT, htc_eq, hca, hcb, hnpv, hnpa, hnpb, hrab, haab⟩ := hs.tight_triple_of_td1 hpd9 htd1 hab hav hbv hna hnb
  have hra : ({vmap vf, vmap a} : B) ∉ remaining M A := fun h => hna (mem_sdiff.mp h).1
  have haa : ({vmap vf, vmap a} : B) ∉ A.image Prod.fst := fun h => by obtain ⟨p, hpA, hpeq⟩ := mem_image.mp h; exact hna (hpeq ▸ (hs.hA.1 p hpA).1)
  have hrb : ({vmap vf, vmap b} : B) ∉ remaining M A := fun h => hnb (mem_sdiff.mp h).1
  have hab' : ({vmap vf, vmap b} : B) ∉ A.image Prod.fst := fun h => by obtain ⟨p, hpA, hpeq⟩ := mem_image.mp h; exact hnb (hpeq ▸ (hs.hA.1 p hpA).1)
  have hex_ord : ∃ x y : Fin 12, x.val < y.val /\ ((x = a /\ y = b) \/ (x = b /\ y = a)) := by
    by_cases h : a.val < b.val
    . exact ⟨a, b, h, Or.inl ⟨rfl, rfl⟩⟩
    . exact ⟨b, a, by have : a.val ≠ b.val := fun he => hab (Fin.ext he); omega, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨x, y, hxy_lt, hxy_eq⟩ := hex_ord
  have hremC_cT : remC.testBit cT.val = true := by have hmem : cmap cT ∈ used c A (vmap vf) := mem_union_left _ (htc_eq ▸ mem_singleton_self _); rw [← huy_eq] at hmem; obtain ⟨j, hj, he⟩ := mem_image.mp hmem; have : j = cT := cmap.injective he; subst this; exact (mem_filter.mp hj).2
  have hremV_a : remV.testBit a.val = true := (hremV_tb a).mpr ⟨hav, hra⟩; have hremV_b : remV.testBit b.val = true := (hremV_tb b).mpr ⟨hbv, hrb⟩
  have hremV_x : remV.testBit x.val = true := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hremV_y : remV.testBit y.val = true := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hremV2_tb : ∀ w : Fin 12, (remV - (1 <<< x.val) - (1 <<< y.val)).testBit w.val = true ↔
      remV.testBit w.val = true /\ w ≠ x /\ w ≠ y := fun w => by
    rw [tbs2 hremV_x hremV_y (by omega) w.val]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff, ne_eq, and_assoc]
  have hremC1_tb : ∀ j : Fin 6, (remC - (1 <<< cT.val)).testBit j.val = true ↔
      remC.testBit j.val = true /\ j ≠ cT := by
    intro j; rw [Nat.shiftLeft_eq, one_mul, tbsp hremC_cT j.val]
    by_cases hj : j = cT
    . subst hj; simp
    . have : j.val ≠ cT.val := fun h => hj (Fin.ext h)
      simp [hj, this]
  refine ⟨cT, x, y, hxy_lt, hremC_cT, hremV_x, hremV_y, ?_, ?_, hnpv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  . rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  . rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  . rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  . rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  . rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  . rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  . rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  . rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  . rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hrab; rwa [Finset.pair_comm]
  . rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact haab; rwa [Finset.pair_comm]
  . intro w hw; obtain ⟨hwV, hwx, hwy⟩ := (hremV2_tb w).mp hw; obtain ⟨hwv, hnotR⟩ := (hremV_tb w).mp hwV
    have hwa : w ≠ a := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hwb : w ≠ b := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    obtain ⟨j, hAj⟩ := (hpart w hwv hwa hwb).resolve_left hnotR
    have hpc : cmap j ∈ pc A (vmap vf) := mem_pc.mpr ⟨_, hAj, by simp, rfl⟩
    have hj_in : remC.testBit j.val = true := by have hmem : cmap j ∈ used c A (vmap vf) := mem_union_right _ hpc; rw [← huy_eq] at hmem; obtain ⟨j', hj', he⟩ := mem_image.mp hmem; have : j' = j := cmap.injective he; subst this; exact (mem_filter.mp hj').2
    have hj_ne : j ≠ cT := fun h => hnpv (h ▸ hpc)
    exact ⟨j, (hremC1_tb j).mpr ⟨hj_in, hj_ne⟩, hAj⟩
  . intro j hj; obtain ⟨hjC, hjne⟩ := (hremC1_tb j).mp hj; have huse : cmap j ∈ used c A (vmap vf) := hs.huYes vf j hjC
    have hpc : cmap j ∈ pc A (vmap vf) := by
      rcases mem_union.mp huse with ht | hp
      . rw [htc_eq, mem_singleton] at ht; exact (hjne (cmap.injective ht)).elim
      . exact hp
    obtain ⟨p, hpA, hvp, hpcol⟩ := mem_pc.mp hpc; obtain ⟨z, hzv, hpeq⟩ := ends (pair2 (hs.hA.1 p hpA).1) hvp; let wf := vmap.symm z; have hwf : vmap wf = z := vmap.apply_symm_apply z
    have hA_vw : (({vmap vf, vmap wf} : B), cmap j) ∈ A := by rcases p with ⟨e, col⟩; dsimp only at hpeq hpcol ⊢; rw [hwf, ← hpeq, ← hpcol]; exact hpA
    have hwf_v : wf ≠ vf := fun h => hzv (by rw [← hwf, h])
    have hwf_notR : ({vmap vf, vmap wf} : B) ∉ remaining M A :=
      fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨_, hA_vw, rfl⟩)
    have hwf_a : wf ≠ a := fun h => haa (h ▸ mem_image.mpr ⟨_, hA_vw, rfl⟩)
    have hwf_b : wf ≠ b := fun h => hab' (h ▸ mem_image.mpr ⟨_, hA_vw, rfl⟩)
    have hwf_x : wf ≠ x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hwf_y : wf ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    exact ⟨wf, (hremV2_tb wf).mpr ⟨(hremV_tb wf).mpr ⟨hwf_v, hwf_notR⟩, hwf_x, hwf_y⟩, hA_vw⟩
private lemma Snd.aEdges_len_lt_32 {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) : s.aEdges.length < 32 := by
  have hpd := sum_pd_add_6m_6q_le_132 hL hM; have hml := QuadFrame.enoughLarge hL; have hq := one_le_quad_card hL
  have hsplit : ∑ v : V, pd M v = (∑ v : V, rdeg M A v) + (∑ v : V, ac A v) := by rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => (residual_split hs.hA v).symm
  have hsum_ac := sum_ac_eq_two_mul hs.hA
  have hrdeg_ge18 : 18 ≤ ∑ v : V, rdeg M A v := by
    rw [← Equiv.sum_comp vmap (rdeg M A)]
    let C0 : Finset (Fin 12) := univ.filter fun k => k.val < m
    have hC0_card : C0.card = m := by dsimp [C0]; obtain ⟨hm3, hm6⟩ := hm; interval_cases m <;> decide
    calc 18 ≤ 6 * m := by omega
      _ = ∑ _k ∈ C0, 6 := by rw [sum_const, hC0_card, smul_eq_mul, mul_comm]
      _ = ∑ k ∈ C0, rdeg M A (vmap k) := sum_congr rfl fun k hk => (hs.hcyc_rdeg k (mem_filter.mp hk).2).symm
      _ ≤ ∑ k : Fin 12, rdeg M A (vmap k) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hA_le27 : A.card ≤ 27 := by omega
  have hlen_le : s.aEdges.length ≤ A.card := by
    let f : Nat × Nat × Nat -> B × I := fun e =>
      if h : e.1 < 12 /\ e.2.1 < 12 /\ e.2.2 < 6 then
        ({vmap ⟨e.1, h.1⟩, vmap ⟨e.2.1, h.2.1⟩}, cmap ⟨e.2.2, h.2.2⟩)
      else (∅, cmap 0)
    have hsub : (s.aEdges.map f).toFinset ⊆ A := by
      intro x hx; rw [List.mem_toFinset, List.mem_map] at hx; obtain ⟨e, he, rfl⟩ := hx; obtain ⟨hu, hv, hc', hmem, _⟩ := hs.haEdges e he
      simpa [f, hu, hv, hc'] using hmem
    have hcard : (s.aEdges.map f).toFinset.card = s.aEdges.length := by rw [List.toFinset_card_of_nodup hs.haEdges_nodup, List.length_map]
    calc s.aEdges.length = (s.aEdges.map f).toFinset.card := hcard.symm
      _ ≤ A.card := card_le_card hsub
  omega
private def MatchInv {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) (m : Nat) (hm : 3 ≤ m /\ m ≤ 6)
    (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign) (s : State)
    (vf : Fin 12) (remV remC : Nat) : Prop :=
  Snd hL hM hc m hm vmap cmap A s /\
  remV < 4096 /\ remC < 64 /\ remV.testBit vf.val = false /\
  (∀ w : Fin 12, remV.testBit w.val = true -> (get12 s.aNbr vf.val).testBit w.val = false /\ ∃ j : Fin 6, remC.testBit j.val = true /\ (({vmap vf, vmap w} : B), cmap j) ∈ A) /\
  (∀ j : Fin 6, remC.testBit j.val = true -> (get6 s.aMask vf.val).testBit j.val = false /\ (get6 s.aNo vf.val).testBit j.val = false /\ (get6 s.uNo vf.val).testBit j.val = false /\ ∃ w : Fin 12, remV.testBit w.val = true /\ (({vmap vf, vmap w} : B), cmap j) ∈ A)
private lemma MatchInv.addAEdge_step {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    {vf wf : Fin 12} {cf : Fin 6} {remV remC : Nat}
    (hinv : MatchInv hL hM hc m hm vmap cmap A s vf remV remC)
    (hw_in : remV.testBit wf.val = true) (hc_in : remC.testBit cf.val = true)
    (hA_vw : (({vmap vf, vmap wf} : B), cmap cf) ∈ A)
    (hnot_wbit : ((get6 s.aMask wf.val ||| get6 s.aNo wf.val ||| get6 s.uNo wf.val) &&& (1 <<< cf.val)) = 0) :
    ∃ ns, addAEdge s vf.val wf.val cf.val = some ns /\ MatchInv hL hM hc m hm vmap cmap A ns vf (remV - (1 <<< wf.val)) (remC - (1 <<< cf.val)) /\ popc6 (remC - (1 <<< cf.val)) + 1 = popc6 remC := by
  obtain ⟨hs, hVlt, hClt, hVvf, hV, hC⟩ := hinv
  have hne_vw : vf ≠ wf := fun h => by subst h; rw [hVvf] at hw_in; exact Bool.noConfusion hw_in
  have hmem_fst : ({vmap vf, vmap wf} : B) ∈ A.image Prod.fst := mem_image.mpr ⟨_, hA_vw, rfl⟩
  have hry0 : (get12 s.rYes vf.val &&& (1 <<< wf.val)) = 0 := by
    by_contra hne; have htb : (get12 s.rYes vf.val).testBit wf.val = true := by rw [← bzs]; exact bne_iff_ne.mpr hne
    exact (mem_sdiff.mp (hs.hrYes vf wf htb)).2 hmem_fst
  have han0 : (get12 s.aNbr vf.val &&& (1 <<< wf.val)) = 0 := by
    by_contra hne; have htb : (get12 s.aNbr vf.val).testBit wf.val = true := by rw [← bzs]; exact bne_iff_ne.mpr hne
    rw [(hV wf hw_in).1] at htb; exact Bool.noConfusion htb
  have haf0 : (get12 s.aForb vf.val &&& (1 <<< wf.val)) = 0 := by
    by_contra hne; have htb : (get12 s.aForb vf.val).testBit wf.val = true := by rw [← bzs]; exact bne_iff_ne.mpr hne
    exact hs.haForb vf wf htb hmem_fst
  have hbv0 : ((get6 s.aMask vf.val ||| get6 s.aNo vf.val ||| get6 s.uNo vf.val) &&& (1 <<< cf.val)) = 0 := by
    by_contra hne; have htb : (get6 s.aMask vf.val ||| get6 s.aNo vf.val ||| get6 s.uNo vf.val).testBit cf.val = true := by rw [← bzs]; exact bne_iff_ne.mpr hne
    obtain ⟨h1, h2, h3, _⟩ := hC cf hc_in; rw [Nat.testBit_or, Nat.testBit_or, h1, h2, h3] at htb; exact Bool.noConfusion htb
  have hlen := hs.aEdges_len_lt_32
  have hadd_ok : ∃ ns, addAEdge s vf.val wf.val cf.val = some ns := by
    unfold addAEdge; dsimp only
    rw [if_neg (by
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_not, not_le]
      exact ⟨⟨⟨⟨⟨⟨fun h => hne_vw (Fin.ext h), hry0⟩, han0⟩, haf0⟩, hbv0⟩, hnot_wbit⟩, hlen⟩)]
    exact ⟨_, rfl⟩
  obtain ⟨ns, hadd⟩ := hadd_ok; have hns := hs.addAEdge_sound hA_vw hadd
  have hns_eq : ns = { s with
      rNo := or12 s.rNo vf.val wf.val, aNbr := or12 s.aNbr vf.val wf.val,
      aMask := or6 (or6 s.aMask vf.val (1 <<< cf.val)) wf.val (1 <<< cf.val),
      uYes := or6 (or6 s.uYes vf.val (1 <<< cf.val)) wf.val (1 <<< cf.val),
      acCnt := set3 (set3 s.acCnt vf.val (get3 s.acCnt vf.val + 1)) wf.val (get3 s.acCnt wf.val + 1),
      aEdges := s.aEdges ++ [(vf.val, wf.val, cf.val)] } := by
    unfold addAEdge at hadd; dsimp only at hadd; split_ifs at hadd; exact (Option.some.inj hadd).symm
  have hVsub_tb : ∀ u : Fin 12, (remV - (1 <<< wf.val)).testBit u.val = (remV.testBit u.val && decide (u ≠ wf)) := by
    intro u; rw [Nat.shiftLeft_eq, one_mul, tbsp hw_in u.val]
    by_cases h : u = wf
    . subst h; simp
    . have : u.val ≠ wf.val := fun he => h (Fin.ext he); simp [h, this]
  have hCsub_tb : ∀ j : Fin 6, (remC - (1 <<< cf.val)).testBit j.val = (remC.testBit j.val && decide (j ≠ cf)) := by
    intro j; rw [Nat.shiftLeft_eq, one_mul, tbsp hc_in j.val]
    by_cases h : j = cf
    . subst h; simp
    . have : j.val ≠ cf.val := fun he => h (Fin.ext he); simp [h, this]
  have hpop : popc6 (remC - (1 <<< cf.val)) + 1 = popc6 remC := by
    have hall : ∀ (x : Fin 64) (k : Fin 6), x.val.testBit k.val = true -> popc6 (x.val - (1 <<< k.val)) + 1 = popc6 x.val := by decide +kernel
    exact hall ⟨remC, hClt⟩ cf hc_in
  refine ⟨ns, hadd, ⟨hns, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hVlt, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hClt, by rw [hVsub_tb vf, hVvf, Bool.false_and], ?_, ?_⟩, hpop⟩
  . intro u hu; rw [hVsub_tb u, Bool.and_eq_true, decide_eq_true_eq] at hu; obtain ⟨han_u, j, hjC, hA_vu⟩ := hV u hu.1
    have hjne : j ≠ cf := fun h => by subst h; exact hu.2 (hs.aEdge_partner_eq hA_vu hA_vw)
    refine ⟨?_, j, by rw [hCsub_tb j, hjC, decide_eq_true hjne]; rfl, hA_vu⟩
    rw [hns_eq]; dsimp only; rw [tb12 vf.isLt wf.isLt vf.isLt u.isLt, han_u, Bool.false_or]
    have h1 : u.val ≠ wf.val := fun h => hu.2 (Fin.ext h)
    have h2 : vf.val ≠ wf.val := fun h => hne_vw (Fin.ext h)
    simp [h1, h2]
  . intro j hj; rw [hCsub_tb j, Bool.and_eq_true, decide_eq_true_eq] at hj; obtain ⟨ham_j, han_j, hun_j, u, huV, hA_vu⟩ := hC j hj.1
    have hune : u ≠ wf := fun h => by
      subst h
      have hjeq : cmap j = cmap cf := by
        by_contra hne
        exact (hs.hA.2 _ hA_vu _ hA_vw (fun he => hne (congrArg Prod.snd he))).1 rfl
      exact hj.2 (cmap.injective hjeq)
    refine ⟨?_, ?_, ?_, u, by rw [hVsub_tb u, huV, decide_eq_true hune]; rfl, hA_vu⟩
    . rw [hns_eq]; dsimp only; rw [tb6 wf.isLt vf.isLt j.isLt, if_neg (fun h => hne_vw (Fin.ext h)), tb6 vf.isLt vf.isLt j.isLt, if_pos rfl, ham_j, Bool.false_or, tb1s]
      have : cf.val ≠ j.val := fun h => hj.2 (Fin.ext h.symm)
      simp [this]
    . rw [hns_eq]; exact han_j
    . rw [hns_eq]; exact hun_j
private lemma runMatchRemA_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {step : State -> List Nat -> Option (List Nat)}
    (hstep : ∀ vmap cmap A t ts rest, Snd hL hM hc m hm vmap cmap A t -> step t ts = some rest -> False)
    {vf : Fin 12} :
    ∀ (fuel : Nat) (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign) (s : State)
      (remV remC : Nat) (ts rest : List Nat),
      MatchInv hL hM hc m hm vmap cmap A s vf remV remC ->
      popc6 remC ≤ fuel ->
      runMatchRemA step vf.val fuel s remV remC ts = some rest -> False := by
  intro fuel
  induction fuel with
  | zero =>
    intro vmap cmap A s remV remC ts rest hinv hpop hrun; unfold runMatchRemA at hrun
    have h0 : remC = 0 := by
      have hall : ∀ x : Fin 64, popc6 x.val = 0 -> x.val = 0 := by decide +kernel
      have hpop0 : popc6 remC = 0 := by omega
      exact hall ⟨remC, hinv.2.2.1⟩ hpop0
    rw [if_pos (beq_iff_eq.mpr h0)] at hrun; exact hstep vmap cmap A s ts rest hinv.1 hrun
  | succ fuel ih =>
    intro vmap cmap A s remV remC ts rest hinv hpop hrun; unfold runMatchRemA at hrun; dsimp only at hrun
    by_cases h0 : (remC == 0) = true
    . rw [if_pos h0] at hrun; exact hstep vmap cmap A s ts rest hinv.1 hrun
    rw [if_neg h0] at hrun
    have hCne : remC ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    obtain ⟨c0, hc0_lt, hc0_tb⟩ : ∃ c0, c0 < 6 /\ remC.testBit c0 = true := by obtain ⟨h1, h2⟩ := ctz6_spec hinv.2.2.1 hCne; exact ⟨ctz6 remC, h1, h2⟩
    obtain ⟨_, _, _, w_ex, hw_ex, _⟩ := hinv.2.2.2.2.2 ⟨c0, hc0_lt⟩ hc0_tb
    have hVne : remV ≠ 0 := fun h => by rw [h, Nat.zero_testBit] at hw_ex; exact Bool.noConfusion hw_ex
    obtain ⟨hw0_12, hw0_tb⟩ := ctz12_spec hinv.2.1 hVne; let w0f : Fin 12 := ⟨ctz12 remV, hw0_12⟩
    split_ifs at hrun with hw0m
    . have hgoC : ∀ (rem seenC : Nat) (ts0 : List Nat), rem ≤ 6 -> (∀ j : Fin 6, seenC.testBit j.val = true -> remC.testBit j.val = true) -> (∀ j : Fin 6, seenC.testBit j.val = true -> ∀ cmap' : Fin 6 ≃ I, MatchInv hL hM hc m hm vmap cmap' A s vf remV remC -> (({vmap vf, vmap w0f} : B), cmap' j) ∉ A) -> runMatchRemAC step s vf.val w0f.val remV remC
            (fun ns rV rC ts' => runMatchRemA step vf.val fuel ns rV rC ts') rem seenC ts0 = some rest ->
          ∀ (j : Fin 6), 6 - rem ≤ j.val -> remC.testBit j.val = true -> ∀ cmap' : Fin 6 ≃ I, MatchInv hL hM hc m hm vmap cmap' A s vf remV remC -> (({vmap vf, vmap w0f} : B), cmap' j) ∉ A := by
        intro rem; induction rem with
        | zero => intro _ _ _ _ _ _ j hj; omega
        | succ rem ihc =>
          intro seenC ts0 hrem hseen_sub hseen_no hrunC; unfold runMatchRemAC at hrunC; dsimp only at hrunC
          let cf : Fin 6 := ⟨5 - rem, by omega⟩
          have hstep_c : (remC.testBit cf.val = true -> ∀ cmap' : Fin 6 ≃ I, MatchInv hL hM hc m hm vmap cmap' A s vf remV remC -> (({vmap vf, vmap w0f} : B), cmap' cf) ∉ A) /\ ∃ seenC' ts', (∀ j : Fin 6, seenC'.testBit j.val = true -> remC.testBit j.val = true) /\ (∀ j : Fin 6, seenC'.testBit j.val = true -> ∀ cmap' : Fin 6 ≃ I, MatchInv hL hM hc m hm vmap cmap' A s vf remV remC -> (({vmap vf, vmap w0f} : B), cmap' j) ∉ A) /\ runMatchRemAC step s vf.val w0f.val remV remC
                  (fun ns rV rC ts' => runMatchRemA step vf.val fuel ns rV rC ts') rem seenC' ts' = some rest := by
            split_ifs at hrunC with hnotC hbadW hdupC
            . refine ⟨fun htb => by rw [← bzs, beq_iff_eq.mp hnotC] at htb; simp at htb, seenC, ts0, hseen_sub, hseen_no, hrunC⟩
            . refine ⟨fun htb cmap' hinv' hA_vw => ?_, seenC, ts0, hseen_sub, hseen_no, hrunC⟩
              have htbW : (get6 s.aMask w0f.val ||| get6 s.aNo w0f.val ||| get6 s.uNo w0f.val).testBit cf.val = true := by rw [← bzs]; exact hbadW
              have hpc_w : cmap' cf ∈ pc A (vmap w0f) := mem_pc.mpr ⟨_, hA_vw, by simp, rfl⟩
              rw [Nat.testBit_or, Nat.testBit_or] at htbW
              rcases Bool.or_eq_true_iff.mp htbW with h1 | h3
              . rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b
                . obtain ⟨u, hu, _, hA2⟩ := hinv'.1.haMask_edge w0f cf h1a; have huv := hinv'.1.aEdge_partner_eq hA2 (Finset.pair_comm (vmap vf) (vmap w0f) ▸ hA_vw); subst huv; rw [(hinv'.2.2.2.2.2 cf htb).1] at hu; exact Bool.noConfusion hu
                . exact hinv'.1.haNo w0f cf h1b hpc_w
              . exact hinv'.1.huNo w0f cf h3 (mem_union_right _ hpc_w)
            . refine ⟨fun htb cmap' hinv' hA_vw => ?_, seenC, ts0, hseen_sub, hseen_no, hrunC⟩
              obtain ⟨c2, hc2_lt, hc2_seen, hsame⟩ := hasDupC_true_exists hdupC
              let c2f : Fin 6 := ⟨c2, by omega⟩
              have hsw := hinv'.1.swap_sameC (c1 := c2f) (c2 := cf) hsame; have hc2_in : remC.testBit c2f.val = true := hseen_sub c2f hc2_seen
              have hinv_sw : MatchInv hL hM hc m hm vmap ((Equiv.swap c2f cf).trans cmap') A s vf remV remC := by
                obtain ⟨_, hVlt, hClt, hVvf, hV, hC⟩ := hinv'
                refine ⟨hsw, hVlt, hClt, hVvf, ?_, ?_⟩
                . intro w hw; obtain ⟨han, j, hj, hA⟩ := hV w hw
                  refine ⟨han, Equiv.swap c2f cf j, ?_, by simpa [Equiv.trans_apply, Equiv.swap_apply_self] using hA⟩
                  by_cases h1 : j = c2f; subst h1; simpa using htb
                  by_cases h2 : j = cf; subst h2; simpa using hc2_in
                  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hj
                . intro j hj; obtain ⟨_, _, _, hspec⟩ := sameC_spec hsame; obtain ⟨hm1, hm2, _, hun_eq, han_eq⟩ := hspec vf
                  have hτj : remC.testBit (Equiv.swap c2f cf j).val = true := by
                    by_cases h1 : j = c2f; subst h1; simpa using htb
                    by_cases h2 : j = cf; subst h2; simpa using hc2_in
                    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hj
                  obtain ⟨ham, han, hun, w, hw, hA⟩ := hC (Equiv.swap c2f cf j) hτj
                  have h1 : (get6 s.aMask vf.val).testBit j.val = false := by
                    by_cases e1 : j = c2f; subst e1; exact hm1
                    by_cases e2 : j = cf; subst e2; exact hm2
                    rw [Equiv.swap_apply_of_ne_of_ne e1 e2] at ham; exact ham
                  have h2 : (get6 s.aNo vf.val).testBit j.val = false := by
                    by_cases e1 : j = c2f; subst e1; rw [han_eq]; simpa using han
                    by_cases e2 : j = cf; subst e2; rw [← han_eq]; simpa using han
                    rw [Equiv.swap_apply_of_ne_of_ne e1 e2] at han; exact han
                  have h3 : (get6 s.uNo vf.val).testBit j.val = false := by
                    by_cases e1 : j = c2f; subst e1; rw [hun_eq]; simpa using hun
                    by_cases e2 : j = cf; subst e2; rw [← hun_eq]; simpa using hun
                    rw [Equiv.swap_apply_of_ne_of_ne e1 e2] at hun; exact hun
                  exact ⟨h1, h2, h3, w, hw, by simpa [Equiv.trans_apply] using hA⟩
              exact hseen_no c2f hc2_seen _ hinv_sw (by simpa [Equiv.trans_apply, Equiv.swap_apply_left] using hA_vw)
            . have hcf_in : remC.testBit cf.val = true := by
                rw [← bzs]; exact bne_iff_ne.mpr (fun h => hnotC (beq_iff_eq.mpr h))
              have hnot_wbit : ((get6 s.aMask w0f.val ||| get6 s.aNo w0f.val ||| get6 s.uNo w0f.val) &&& (1 <<< cf.val)) = 0 := by by_contra hne; exact hbadW (bne_iff_ne.mpr hne)
              cases hadd : addAEdge s vf.val w0f.val cf.val with
              | none =>
                rw [hadd] at hrunC
                have hno_cf : remC.testBit cf.val = true -> ∀ cmap' : Fin 6 ≃ I, MatchInv hL hM hc m hm vmap cmap' A s vf remV remC -> (({vmap vf, vmap w0f} : B), cmap' cf) ∉ A := by
                  intro htb cmap' hinv' hA_vw; obtain ⟨ns, hadd', _⟩ := hinv'.addAEdge_step hw0_tb htb hA_vw hnot_wbit
                  cases hadd.symm.trans hadd'
                refine ⟨hno_cf, seenC ||| (1 <<< cf.val), ts0, ?_, ?_, hrunC⟩
                . intro j hj; rw [Nat.testBit_or, tb1s] at hj
                  rcases Bool.or_eq_true_iff.mp hj with h1 | h2
                  . exact hseen_sub j h1
                  . rw [show j = cf from Fin.ext (of_decide_eq_true h2).symm]; exact hcf_in
                . intro j hj cmap' hinv'; rw [Nat.testBit_or, tb1s] at hj
                  rcases Bool.or_eq_true_iff.mp hj with h1 | h2
                  . exact hseen_no j h1 cmap' hinv'
                  . rw [show j = cf from Fin.ext (of_decide_eq_true h2).symm]; exact hno_cf hcf_in cmap' hinv'
              | some ns =>
                rw [hadd] at hrunC; dsimp only at hrunC
                cases hrec : runMatchRemA step vf.val fuel ns (remV - (1 <<< w0f.val)) (remC - (1 <<< cf.val)) ts0 with
                | none => rw [hrec] at hrunC; exact nomatch hrunC
                | some ts' =>
                  rw [hrec] at hrunC
                  have hno_cf : remC.testBit cf.val = true -> ∀ cmap' : Fin 6 ≃ I, MatchInv hL hM hc m hm vmap cmap' A s vf remV remC -> (({vmap vf, vmap w0f} : B), cmap' cf) ∉ A := by
                    intro htb cmap' hinv' hA_vw; obtain ⟨ns', hadd', hinv_ns, hpop'⟩ := hinv'.addAEdge_step hw0_tb htb hA_vw hnot_wbit; rw [hadd] at hadd'; cases hadd'
                    exact ih vmap cmap' A ns _ _ ts0 ts' hinv_ns (by omega) hrec
                  refine ⟨hno_cf, seenC ||| (1 <<< cf.val), ts', ?_, ?_, hrunC⟩
                  . intro j hj; rw [Nat.testBit_or, tb1s] at hj
                    rcases Bool.or_eq_true_iff.mp hj with h1 | h2
                    . exact hseen_sub j h1
                    . rw [show j = cf from Fin.ext (of_decide_eq_true h2).symm]; exact hcf_in
                  . intro j hj cmap' hinv'; rw [Nat.testBit_or, tb1s] at hj
                    rcases Bool.or_eq_true_iff.mp hj with h1 | h2
                    . exact hseen_no j h1 cmap' hinv'
                    . rw [show j = cf from Fin.ext (of_decide_eq_true h2).symm]; exact hno_cf hcf_in cmap' hinv'
          obtain ⟨hno_cf, seenC', ts', hsub', hno', hrun'⟩ := hstep_c; intro j hj htb cmap' hinv'
          by_cases hjeq : j = cf
          . subst hjeq; exact hno_cf htb cmap' hinv'
          . exact ihc seenC' ts' (by omega) hsub' hno' hrun' j
              (by have : j.val ≠ cf.val := fun h => hjeq (Fin.ext h); dsimp [cf] at this; omega) htb cmap' hinv'
      obtain ⟨_, j0, hj0_in, hA0⟩ := hinv.2.2.2.2.1 w0f hw0_tb
      exact hgoC 6 0 ts (le_refl 6) (fun _ h => by simp at h) (fun _ h => by simp at h) hrun j0 (by omega) hj0_in cmap hinv hA0
    . let cf : Fin 6 := ⟨ctz6 remC, (ctz6_spec hinv.2.2.1 hCne).1⟩; have hcf_tb : remC.testBit cf.val = true := (ctz6_spec hinv.2.2.1 hCne).2
      have hgoW : ∀ (rem seenW : Nat) (ts0 : List Nat), rem ≤ 12 -> (∀ w : Fin 12, seenW.testBit w.val = true -> remV.testBit w.val = true) -> (∀ w : Fin 12, seenW.testBit w.val = true -> ∀ vmap' : Fin 12 ≃ V, MatchInv hL hM hc m hm vmap' cmap A s vf remV remC -> (({vmap' vf, vmap' w} : B), cmap cf) ∉ A) -> runMatchRemAW step s vf.val cf.val remV (remC - (1 <<< cf.val))
            (fun ns rV rC ts' => runMatchRemA step vf.val fuel ns rV rC ts') rem seenW ts0 = some rest ->
          ∀ (w : Fin 12), 12 - rem ≤ w.val -> remV.testBit w.val = true -> ∀ vmap' : Fin 12 ≃ V, MatchInv hL hM hc m hm vmap' cmap A s vf remV remC -> (({vmap' vf, vmap' w} : B), cmap cf) ∉ A := by
        intro rem; induction rem with
        | zero => intro _ _ _ _ _ _ w hw; omega
        | succ rem ihw =>
          intro seenW ts0 hrem hseen_sub hseen_no hrunW; unfold runMatchRemAW at hrunW; dsimp only at hrunW
          let wf : Fin 12 := ⟨11 - rem, by omega⟩
          have hstep_w : (remV.testBit wf.val = true -> ∀ vmap' : Fin 12 ≃ V, MatchInv hL hM hc m hm vmap' cmap A s vf remV remC -> (({vmap' vf, vmap' wf} : B), cmap cf) ∉ A) /\ ∃ seenW' ts', (∀ u : Fin 12, seenW'.testBit u.val = true -> remV.testBit u.val = true) /\ (∀ u : Fin 12, seenW'.testBit u.val = true -> ∀ vmap' : Fin 12 ≃ V, MatchInv hL hM hc m hm vmap' cmap A s vf remV remC -> (({vmap' vf, vmap' u} : B), cmap cf) ∉ A) /\
                runMatchRemAW step s vf.val cf.val remV (remC - (1 <<< cf.val))
                  (fun ns rV rC ts' => runMatchRemA step vf.val fuel ns rV rC ts') rem seenW' ts' = some rest := by
            split_ifs at hrunW with hnotV hbadW hdupW
            . refine ⟨fun htb => by rw [← bzs, beq_iff_eq.mp hnotV] at htb; simp at htb, seenW, ts0, hseen_sub, hseen_no, hrunW⟩
            . refine ⟨fun _ vmap' hinv' hA_vw => ?_, seenW, ts0, hseen_sub, hseen_no, hrunW⟩
              rcases Bool.or_eq_true_iff.mp hbadW with hb1 | hb2
              . have htb : (get6 s.aMask wf.val ||| get6 s.aNo wf.val ||| get6 s.uNo wf.val).testBit cf.val = true := by
                  rw [← bzs]; exact hb1
                have hpc_w : cmap cf ∈ pc A (vmap' wf) := mem_pc.mpr ⟨_, hA_vw, by simp, rfl⟩
                rw [Nat.testBit_or, Nat.testBit_or] at htb
                rcases Bool.or_eq_true_iff.mp htb with h1 | h3
                . rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b
                  . obtain ⟨u, hu, _, hA2⟩ := hinv'.1.haMask_edge wf cf h1a; have huv := hinv'.1.aEdge_partner_eq hA2 (Finset.pair_comm (vmap' vf) (vmap' wf) ▸ hA_vw); subst huv; rw [(hinv'.2.2.2.2.2 cf hcf_tb).1] at hu; exact Bool.noConfusion hu
                  . exact hinv'.1.haNo wf cf h1b hpc_w
                . exact hinv'.1.huNo wf cf h3 (mem_union_right _ hpc_w)
              . rw [bzs] at hb2; exact hinv'.1.haForb vf wf hb2 (mem_image.mpr ⟨_, hA_vw, rfl⟩)
            . refine ⟨fun htb vmap' hinv' hA_vw => ?_, seenW, ts0, hseen_sub, hseen_no, hrunW⟩
              obtain ⟨w2, _, hw2_lt, hw2_seen, hsame⟩ := hasDupW_true_exists hdupW
              let w2f : Fin 12 := ⟨w2, by omega⟩
              have hw2_in : remV.testBit w2f.val = true := hseen_sub w2f hw2_seen
              have hv_ne_w2 : vf ≠ w2f := fun h => by subst h; rw [hinv'.2.2.2.1] at hw2_in; exact Bool.noConfusion hw2_in
              have hv_ne_wf : vf ≠ wf := fun h => by subst h; rw [hinv'.2.2.2.1] at htb; exact Bool.noConfusion htb
              have hfix_v : Equiv.swap w2f wf vf = vf := Equiv.swap_apply_of_ne_of_ne hv_ne_w2 hv_ne_wf; have hsw := hinv'.1.swap_sameW (a := w2f) (b := wf) hsame
              have hinv_sw : MatchInv hL hM hc m hm ((Equiv.swap w2f wf).trans vmap') cmap A s vf remV remC := by
                obtain ⟨_, hVlt, hClt, hVvf, hV, hC⟩ := hinv'
                refine ⟨hsw, hVlt, hClt, hVvf, ?_, ?_⟩
                . intro u hu
                  have hσu_in : remV.testBit (Equiv.swap w2f wf u).val = true := by
                    by_cases h1 : u = w2f; subst h1; simpa using htb
                    by_cases h2 : u = wf; subst h2; simpa using hw2_in
                    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hu
                  obtain ⟨han, j, hj, hA⟩ := hV (Equiv.swap w2f wf u) hσu_in
                  have han_u : (get12 s.aNbr vf.val).testBit u.val = false := by
                    by_cases h1 : u = w2f; subst h1; exact (hV w2f hw2_in).1
                    by_cases h2 : u = wf; subst h2; exact (hV wf htb).1
                    rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at han; exact han
                  exact ⟨han_u, j, hj, by simpa [Equiv.trans_apply, hfix_v] using hA⟩
                . intro j hj; obtain ⟨h1, h2, h3, u, hu, hA⟩ := hC j hj
                  refine ⟨h1, h2, h3, Equiv.swap w2f wf u, ?_, by simpa [Equiv.trans_apply, hfix_v, Equiv.swap_apply_self] using hA⟩
                  by_cases e1 : u = w2f; subst e1; simpa using htb
                  by_cases e2 : u = wf; subst e2; simpa using hw2_in
                  rw [Equiv.swap_apply_of_ne_of_ne e1 e2]; exact hu
              exact hseen_no w2f hw2_seen _ hinv_sw (by simpa [Equiv.trans_apply, hfix_v, Equiv.swap_apply_left] using hA_vw)
            . have hwf_in : remV.testBit wf.val = true := by
                rw [← bzs]; exact bne_iff_ne.mpr (fun h => hnotV (beq_iff_eq.mpr h))
              have hnot_wbit : ((get6 s.aMask wf.val ||| get6 s.aNo wf.val ||| get6 s.uNo wf.val) &&& (1 <<< cf.val)) = 0 := by by_contra hne; exact hbadW (Bool.or_eq_true_iff.mpr (Or.inl (bne_iff_ne.mpr hne)))
              cases hadd : addAEdge s vf.val wf.val cf.val with
              | none =>
                rw [hadd] at hrunW
                have hno_wf : remV.testBit wf.val = true -> ∀ vmap' : Fin 12 ≃ V, MatchInv hL hM hc m hm vmap' cmap A s vf remV remC -> (({vmap' vf, vmap' wf} : B), cmap cf) ∉ A := by
                  intro htb vmap' hinv' hA_vw; obtain ⟨ns, hadd', _⟩ := hinv'.addAEdge_step htb hcf_tb hA_vw hnot_wbit
                  cases hadd.symm.trans hadd'
                refine ⟨hno_wf, seenW ||| (1 <<< wf.val), ts0, ?_, ?_, hrunW⟩
                . intro u hu; rw [Nat.testBit_or, tb1s] at hu
                  rcases Bool.or_eq_true_iff.mp hu with h1 | h2
                  . exact hseen_sub u h1
                  . rw [show u = wf from Fin.ext (of_decide_eq_true h2).symm]; exact hwf_in
                . intro u hu vmap' hinv'; rw [Nat.testBit_or, tb1s] at hu
                  rcases Bool.or_eq_true_iff.mp hu with h1 | h2
                  . exact hseen_no u h1 vmap' hinv'
                  . rw [show u = wf from Fin.ext (of_decide_eq_true h2).symm]; exact hno_wf hwf_in vmap' hinv'
              | some ns =>
                rw [hadd] at hrunW; dsimp only at hrunW
                cases hrec : runMatchRemA step vf.val fuel ns (remV - (1 <<< wf.val)) (remC - (1 <<< cf.val)) ts0 with
                | none => rw [hrec] at hrunW; exact nomatch hrunW
                | some ts' =>
                  rw [hrec] at hrunW
                  have hno_wf : remV.testBit wf.val = true -> ∀ vmap' : Fin 12 ≃ V, MatchInv hL hM hc m hm vmap' cmap A s vf remV remC -> (({vmap' vf, vmap' wf} : B), cmap cf) ∉ A := by
                    intro htb vmap' hinv' hA_vw; obtain ⟨ns', hadd', hinv_ns, hpop'⟩ := hinv'.addAEdge_step htb hcf_tb hA_vw hnot_wbit; rw [hadd] at hadd'; cases hadd'
                    exact ih vmap' cmap A ns _ _ ts0 ts' hinv_ns (by omega) hrec
                  refine ⟨hno_wf, seenW ||| (1 <<< wf.val), ts', ?_, ?_, hrunW⟩
                  . intro u hu; rw [Nat.testBit_or, tb1s] at hu
                    rcases Bool.or_eq_true_iff.mp hu with h1 | h2
                    . exact hseen_sub u h1
                    . rw [show u = wf from Fin.ext (of_decide_eq_true h2).symm]; exact hwf_in
                  . intro u hu vmap' hinv'; rw [Nat.testBit_or, tb1s] at hu
                    rcases Bool.or_eq_true_iff.mp hu with h1 | h2
                    . exact hseen_no u h1 vmap' hinv'
                    . rw [show u = wf from Fin.ext (of_decide_eq_true h2).symm]; exact hno_wf hwf_in vmap' hinv'
          obtain ⟨hno_wf, seenW', ts', hsub', hno', hrun'⟩ := hstep_w; intro w hw htb vmap' hinv'
          by_cases hweq : w = wf
          . subst hweq; exact hno_wf htb vmap' hinv'
          . exact ihw seenW' ts' (by omega) hsub' hno' hrun' w
              (by have : w.val ≠ wf.val := fun h => hweq (Fin.ext h); dsimp [wf] at this; omega) htb vmap' hinv'
      obtain ⟨_, _, _, w0, hw0_in, hA0⟩ := hinv.2.2.2.2.2 cf hcf_tb
      exact hgoW 12 0 ts (le_refl 12) (fun _ h => by simp at h) (fun _ h => by simp at h) hrun w0 (by omega) hw0_in vmap hinv hA0
private lemma runBranchTC_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {step : State -> List Nat -> Option (List Nat)}
    (hstep : ∀ vmap cmap A t ts rest, Snd hL hM hc m hm vmap cmap A t -> step t ts = some rest -> False)
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State} {vf : Fin 12} {ts rest : List Nat}
    (hs : Snd hL hM hc m hm vmap cmap A s)
    (hpre : branchTPrecond s vf.val = true)
    (hrun : runBranchTC step s vf.val (0xfff - (get12 s.rYes vf.val ||| (1 <<< vf.val))) (get6 s.uYes vf.val) 6 0 ts = some rest) :
    False := by
  set remV := 0xfff - (get12 s.rYes vf.val ||| (1 <<< vf.val)); set remC := get6 s.uYes vf.val; have hpre' := hpre; unfold branchTPrecond at hpre'; dsimp only at hpre'; simp only [Bool.and_eq_true, beq_iff_eq] at hpre'
  rcases hpre' with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, huy4⟩, _⟩, _⟩, han0⟩, ham0⟩, _⟩
  have hVvf : remV.testBit vf.val = false := by
    have hlt : (get12 s.rYes vf.val ||| (1 <<< vf.val)) < 4096 :=
      ol4k (g12l _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : vf.val ≤ 11)).trans_lt (by decide))
    rw [tbc12 hlt vf.isLt, Nat.testBit_or, tb1s]; simp
  let IsTriple (vmap' : Fin 12 ≃ V) (cmap' : Fin 6 ≃ I) (cT : Fin 6) (x y : Fin 12) : Prop :=
    Snd hL hM hc m hm vmap' cmap' A s /\
    x.val < y.val /\ remC.testBit cT.val = true /\ remV.testBit x.val = true /\ remV.testBit y.val = true /\
    cmap' cT ∈ used c A (vmap' x) /\ cmap' cT ∈ used c A (vmap' y) /\
    cmap' cT ∉ pc A (vmap' vf) /\ cmap' cT ∉ pc A (vmap' x) /\ cmap' cT ∉ pc A (vmap' y) /\
    ({vmap' vf, vmap' x} : B) ∉ remaining M A /\ ({vmap' vf, vmap' x} : B) ∉ A.image Prod.fst /\
    ({vmap' vf, vmap' y} : B) ∉ remaining M A /\ ({vmap' vf, vmap' y} : B) ∉ A.image Prod.fst /\
    ({vmap' x, vmap' y} : B) ∉ remaining M A /\ ({vmap' x, vmap' y} : B) ∉ A.image Prod.fst /\
    (∀ w : Fin 12, (remV - (1 <<< x.val) - (1 <<< y.val)).testBit w.val = true -> ∃ j : Fin 6, (remC - (1 <<< cT.val)).testBit j.val = true /\ (({vmap' vf, vmap' w} : B), cmap' j) ∈ A) /\
    (∀ j : Fin 6, (remC - (1 <<< cT.val)).testBit j.val = true -> ∃ w : Fin 12, (remV - (1 <<< x.val) - (1 <<< y.val)).testBit w.val = true /\ (({vmap' vf, vmap' w} : B), cmap' j) ∈ A)
  have hswapW_T : ∀ (vmap' : Fin 12 ≃ V) (cmap' : Fin 6 ≃ I) (cT : Fin 6) (x y w2 w : Fin 12), sameW s w2.val w.val = true -> remV.testBit w2.val = true -> remV.testBit w.val = true -> IsTriple vmap' cmap' cT x y -> (Equiv.swap w2 w x).val < (Equiv.swap w2 w y).val -> IsTriple ((Equiv.swap w2 w).trans vmap') cmap' cT (Equiv.swap w2 w x) (Equiv.swap w2 w y) := by
    intro vmap' cmap' cT x y w2 w hsame hw2 hw hT hord; obtain ⟨hs', hxy, hcT, hx, hy, hux, huy, hnpv, hnpx, hnpy, hrx, hax, hry, hay, hrxy, haxy, hV, hC⟩ := hT; let σ := Equiv.swap w2 w
    have hv_ne2 : vf ≠ w2 := fun h => by subst h; rw [hVvf] at hw2; exact Bool.noConfusion hw2
    have hv_new : vf ≠ w := fun h => by subst h; rw [hVvf] at hw; exact Bool.noConfusion hw
    have hfix_v : σ vf = vf := Equiv.swap_apply_of_ne_of_ne hv_ne2 hv_new
    have hσ_remV : ∀ u : Fin 12, remV.testBit (σ u).val = remV.testBit u.val := fun u => by
      by_cases h1 : u = w2; subst h1; simp [σ, hw2, hw]
      by_cases h2 : u = w; subst h2; simp [σ, hw2, hw]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hσ_invol : ∀ u : Fin 12, σ (σ u) = u := fun u => Equiv.swap_apply_self w2 w u
    have hremV2_eq : ∀ u : Fin 12, (remV - (1 <<< (σ x).val) - (1 <<< (σ y).val)).testBit u.val =
        (remV - (1 <<< x.val) - (1 <<< y.val)).testBit (σ u).val := by
      intro u
      have hx' : remV.testBit (σ x).val = true := by rw [hσ_remV]; exact hx
      have hy' : remV.testBit (σ y).val = true := by rw [hσ_remV]; exact hy
      have hσne : (σ x).val ≠ (σ y).val := fun h => by have hxy' := σ.injective (Fin.ext h); have := hord; omega
      rw [tbs2 hx' hy' hσne u.val, tbs2 hx hy (by omega) (σ u).val, hσ_remV u]
      have h1 : (u.val ≠ (σ x).val) ↔ ((σ u).val ≠ x.val) := by
        simp only [ne_eq, ← Fin.ext_iff]; constructor
        . intro h he; exact h (by rw [← he, hσ_invol])
        . intro h he; exact h (by rw [he, hσ_invol])
      have h2 : (u.val ≠ (σ y).val) ↔ ((σ u).val ≠ y.val) := by
        simp only [ne_eq, ← Fin.ext_iff]; constructor
        . intro h he; exact h (by rw [← he, hσ_invol])
        . intro h he; exact h (by rw [he, hσ_invol])
      simp [h1, h2]
    refine ⟨hs'.swap_sameW hsame, hord, hcT, by rw [hσ_remV]; exact hx, by rw [hσ_remV]; exact hy, by simpa [Equiv.trans_apply, σ, hσ_invol] using hux, by simpa [Equiv.trans_apply, σ, hσ_invol] using huy, by simpa [Equiv.trans_apply, σ, hfix_v] using hnpv, by simpa [Equiv.trans_apply, σ, hσ_invol] using hnpx, by simpa [Equiv.trans_apply, σ, hσ_invol] using hnpy, by simpa [Equiv.trans_apply, σ, hfix_v, hσ_invol] using hrx,
      by simpa [Equiv.trans_apply, σ, hfix_v, hσ_invol] using hax,
      by simpa [Equiv.trans_apply, σ, hfix_v, hσ_invol] using hry,
      by simpa [Equiv.trans_apply, σ, hfix_v, hσ_invol] using hay,
      by simpa [Equiv.trans_apply, σ, hσ_invol] using hrxy,
      by simpa [Equiv.trans_apply, σ, hσ_invol] using haxy, ?_, ?_⟩
    . intro u hu; rw [hremV2_eq u] at hu; obtain ⟨j, hj, hA⟩ := hV (σ u) hu
      exact ⟨j, hj, by simpa [Equiv.trans_apply, σ, hfix_v] using hA⟩
    . intro j hj; obtain ⟨u, hu, hA⟩ := hC j hj
      exact ⟨σ u, by rw [hremV2_eq (σ u), hσ_invol]; exact hu, by simpa [Equiv.trans_apply, σ, hfix_v, hσ_invol] using hA⟩
  have hswapC_T : ∀ (vmap' : Fin 12 ≃ V) (cmap' : Fin 6 ≃ I) (cT c2 : Fin 6) (x y : Fin 12), sameC s c2.val cT.val = true -> remC.testBit c2.val = true -> IsTriple vmap' cmap' cT x y -> IsTriple vmap' ((Equiv.swap c2 cT).trans cmap') c2 x y := by
    intro vmap' cmap' cT c2 x y hsame hc2 hT; obtain ⟨hs', hxy, hcT, hx, hy, hux, huy, hnpv, hnpx, hnpy, hrx, hax, hry, hay, hrxy, haxy, hV, hC⟩ := hT; let τ := Equiv.swap c2 cT
    have hτ_remC : ∀ j : Fin 6, (remC - (1 <<< c2.val)).testBit j.val = (remC - (1 <<< cT.val)).testBit (τ j).val := by
      intro j; rw [Nat.shiftLeft_eq, one_mul, tbsp hc2 j.val, Nat.shiftLeft_eq, one_mul, tbsp hcT (τ j).val]
      by_cases h1 : j = c2
      . subst h1; simp [τ]
      . by_cases h2 : j = cT
        . rw [h2]; have hne : cT.val ≠ c2.val := fun h => h1 (h2 ▸ Fin.ext h); simp [τ, hc2, hcT, hne, hne.symm]
        . have hne1 : j.val ≠ c2.val := fun h => h1 (Fin.ext h)
          have hne2 : j.val ≠ cT.val := fun h => h2 (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [hne1, hne2]
    refine ⟨hs'.swap_sameC hsame, hxy, hc2, hx, hy, by simpa [Equiv.trans_apply, τ] using hux, by simpa [Equiv.trans_apply, τ] using huy, by simpa [Equiv.trans_apply, τ] using hnpv, by simpa [Equiv.trans_apply, τ] using hnpx, by simpa [Equiv.trans_apply, τ] using hnpy, hrx, hax, hry, hay, hrxy, haxy, ?_, ?_⟩
    . intro w hw; obtain ⟨j, hj, hA⟩ := hV w hw
      exact ⟨τ j, by rw [hτ_remC (τ j), Equiv.swap_apply_self]; exact hj, by simpa [Equiv.trans_apply, τ, Equiv.swap_apply_self] using hA⟩
    . intro j hj; rw [hτ_remC j] at hj; obtain ⟨w, hw, hA⟩ := hC (τ j) hj
      exact ⟨w, hw, by simpa [Equiv.trans_apply, τ] using hA⟩
  have hgoTY : ∀ (cT : Fin 6) (x : Fin 12) (rem seenY : Nat) (ts0 rest0 : List Nat), rem ≤ 12 -> (∀ y : Fin 12, seenY.testBit y.val = true -> x.val < y.val /\ remV.testBit y.val = true) -> (∀ y : Fin 12, seenY.testBit y.val = true -> ∀ vmap' cmap', ¬ IsTriple vmap' cmap' cT x y) -> runBranchTY step s vf.val cT.val x.val remV remC rem seenY ts0 = some rest0 -> ∀ (y : Fin 12), 12 - rem ≤ y.val -> ∀ vmap' cmap', ¬ IsTriple vmap' cmap' cT x y := by
    intro cT x rem; induction rem with
    | zero => intro _ _ _ _ _ _ _ y hy; omega
    | succ rem ihy =>
      intro seenY ts0 rest0 hrem hseen_sub hseen_no hrunY; unfold runBranchTY at hrunY; dsimp only at hrunY
      let yf : Fin 12 := ⟨11 - rem, by omega⟩
      have hstep_y : (∀ vmap' cmap', ¬ IsTriple vmap' cmap' cT x yf) /\ ∃ seenY' ts', (∀ u : Fin 12, seenY'.testBit u.val = true -> x.val < u.val /\ remV.testBit u.val = true) /\ (∀ u : Fin 12, seenY'.testBit u.val = true -> ∀ vmap' cmap', ¬ IsTriple vmap' cmap' cT x u) /\ runBranchTY step s vf.val cT.val x.val remV remC rem seenY' ts' = some rest0 := by
        split_ifs at hrunY with hskip1 hskip2 hdupY
        . refine ⟨fun vmap' cmap' hT => ?_, seenY, ts0, hseen_sub, hseen_no, hrunY⟩
          rcases Bool.or_eq_true_iff.mp hskip1 with hle | h0
          . have hle' := of_decide_eq_true hle; have hxy := hT.2.1; change yf.val ≤ x.val at hle'; omega
          . have htb := hT.2.2.2.2.1; rw [← bzs, beq_iff_eq.mp h0] at htb; simp at htb
        . refine ⟨fun vmap' cmap' hT => ?_, seenY, ts0, hseen_sub, hseen_no, hrunY⟩
          rcases Bool.or_eq_true_iff.mp hskip2 with h1 | h2
          . rw [bzs, Nat.testBit_or] at h1
            rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b
            . exact hT.1.huNo yf cT h1a hT.2.2.2.2.2.2.1
            . exact hT.2.2.2.2.2.2.2.2.2.1 (hT.1.haMask yf cT h1b)
          . rw [bzs, Nat.testBit_or] at h2
            rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
            . exact hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hT.1.hrYes x yf h2a)
            . exact hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hT.1.haNbr x yf h2b)
        . refine ⟨fun vmap' cmap' hT => ?_, seenY, ts0, hseen_sub, hseen_no, hrunY⟩
          obtain ⟨y2, _, hy2_lt, hy2_seen, hsame⟩ := hasDupW_true_exists hdupY
          let y2f : Fin 12 := ⟨y2, by omega⟩
          obtain ⟨hxy2, hy2V⟩ := hseen_sub y2f hy2_seen
          have hx_ne2 : x ≠ y2f := fun h => by rw [h] at hxy2; omega
          have hx_ney : x ≠ yf := fun h => by have := hT.2.1; rw [h] at this; omega
          have hfix_x : Equiv.swap y2f yf x = x := Equiv.swap_apply_of_ne_of_ne hx_ne2 hx_ney
          have hswT := hswapW_T vmap' cmap' cT x yf y2f yf hsame hy2V hT.2.2.2.2.1 hT
            (by rw [hfix_x, Equiv.swap_apply_right]; exact hxy2)
          rw [hfix_x, Equiv.swap_apply_right] at hswT; exact hseen_no y2f hy2_seen _ _ hswT
        . have hy_gt : x.val < yf.val := by
            by_contra! hle; exact hskip1 (Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true hle)))
          have hy_in : remV.testBit yf.val = true := by rw [← bzs]; exact bne_iff_ne.mpr fun h => hskip1 (Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr h)))
          set cbit := 1 <<< cT.val
          set ns := { s with
            rNo := or12 (or12 (or12 s.rNo vf.val x.val) vf.val yf.val) x.val yf.val
            aForb := or12 (or12 (or12 s.aForb vf.val x.val) vf.val yf.val) x.val yf.val
            uYes := or6 (or6 s.uYes x.val cbit) yf.val cbit
            aNo := or6 (or6 (or6 s.aNo vf.val cbit) x.val cbit) yf.val cbit }
          cases hrec : runMatchRemA step vf.val 4 ns (remV - (1 <<< x.val) - (1 <<< yf.val)) (remC - cbit) ts0 with
          | none => rw [hrec] at hrunY; exact nomatch hrunY
          | some ts' =>
            rw [hrec] at hrunY
            have hno_yf : ∀ vmap' cmap', ¬ IsTriple vmap' cmap' cT x yf := by
              intro vmap' cmap' hT; obtain ⟨hs', hxy, hcT, hx, hy, hux, huy, hnpv, hnpx, hnpy, hrx, hax, hry, hay, hrxy, haxy, hV, hC⟩ := hT; have hs1 := ((hs'.orRNo_sound hrx).orRNo_sound hry).orRNo_sound hrxy; have hs2 := ((hs1.orAForb_sound hax).orAForb_sound hay).orAForb_sound haxy
              have hs3 := (hs2.orUYes_sound (a := x) (bits := cbit) fun j hj => by
                rw [tb1s] at hj; rw [show j = cT from Fin.ext (of_decide_eq_true hj).symm]; exact hux).orUYes_sound
                (a := yf) (bits := cbit) fun j hj => by
                rw [tb1s] at hj; rw [show j = cT from Fin.ext (of_decide_eq_true hj).symm]; exact huy
              have hs4 : Snd hL hM hc m hm vmap' cmap' A ns :=
                ((hs3.orANo_sound (a := vf) (bits := cbit) fun j hj => by
                  rw [tb1s] at hj; rw [show j = cT from Fin.ext (of_decide_eq_true hj).symm]; exact hnpv).orANo_sound
                  (a := x) (bits := cbit) fun j hj => by
                  rw [tb1s] at hj; rw [show j = cT from Fin.ext (of_decide_eq_true hj).symm]; exact hnpx).orANo_sound
                  (a := yf) (bits := cbit) fun j hj => by
                  rw [tb1s] at hj; rw [show j = cT from Fin.ext (of_decide_eq_true hj).symm]; exact hnpy
              have hV2vf : (remV - (1 <<< x.val) - (1 <<< yf.val)).testBit vf.val = false := by rw [tbs2 hx hy (by omega) vf.val, hVvf]; rfl
              have hpop4 : popc6 (remC - cbit) ≤ 4 := by
                have hall : ∀ (a : Fin 64) (k : Fin 6), a.val.testBit k.val = true -> popc6 (a.val - (1 <<< k.val)) ≤ popc6 a.val := by decide +kernel
                exact (hall ⟨remC, g6l _ _⟩ cT hcT).trans (le_of_eq huy4)
              have hinv : MatchInv hL hM hc m hm vmap' cmap' A ns vf (remV - (1 <<< x.val) - (1 <<< yf.val)) (remC - cbit) := by
                refine ⟨hs4, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (sl4k _)), Nat.lt_of_le_of_lt (Nat.sub_le _ _) (g6l _ _), hV2vf, fun w hw => ⟨by simp [ns, han0], hV w hw⟩, fun j hj => ?_⟩
                obtain ⟨w, hw, hAj⟩ := hC j hj
                have hpc : cmap' j ∈ pc A (vmap' vf) := mem_pc.mpr ⟨_, hAj, by simp, rfl⟩
                exact ⟨by simp [ns, ham0], Bool.eq_false_iff.mpr fun h => hs4.haNo vf j h hpc, Bool.eq_false_iff.mpr fun h => hs4.huNo vf j h (mem_union_right _ hpc), w, hw, hAj⟩
              exact runMatchRemA_sound hstep 4 vmap' cmap' A ns _ _ ts0 ts' hinv hpop4 hrec
            refine ⟨hno_yf, seenY ||| (1 <<< yf.val), ts', ?_, ?_, hrunY⟩
            . intro u hu; rw [Nat.testBit_or, tb1s] at hu
              rcases Bool.or_eq_true_iff.mp hu with h1 | h2
              . exact hseen_sub u h1
              . rw [show u = yf from Fin.ext (of_decide_eq_true h2).symm]; exact ⟨hy_gt, hy_in⟩
            . intro u hu; rw [Nat.testBit_or, tb1s] at hu
              rcases Bool.or_eq_true_iff.mp hu with h1 | h2
              . exact hseen_no u h1
              . rw [show u = yf from Fin.ext (of_decide_eq_true h2).symm]; exact hno_yf
      obtain ⟨hno_yf, seenY', ts', hsub', hno', hrun'⟩ := hstep_y; intro y hy vmap' cmap'
      by_cases hyeq : y = yf
      . subst hyeq; exact hno_yf vmap' cmap'
      . exact ihy seenY' ts' rest0 (by omega) hsub' hno' hrun' y
          (by have : y.val ≠ yf.val := fun h => hyeq (Fin.ext h); dsimp [yf] at this; omega) vmap' cmap'
  have hgoTX : ∀ (cT : Fin 6) (rem seenX : Nat) (ts0 rest0 : List Nat), rem ≤ 12 -> (∀ x : Fin 12, seenX.testBit x.val = true -> remV.testBit x.val = true) -> (∀ x : Fin 12, seenX.testBit x.val = true -> ∀ y vmap' cmap', ¬ IsTriple vmap' cmap' cT x y) -> runBranchTX step s vf.val cT.val remV remC rem seenX ts0 = some rest0 -> ∀ (x : Fin 12), 12 - rem ≤ x.val -> ∀ y vmap' cmap', ¬ IsTriple vmap' cmap' cT x y := by
    intro cT rem; induction rem with
    | zero => intro _ _ _ _ _ _ _ x hx; omega
    | succ rem ihx =>
      intro seenX ts0 rest0 hrem hseen_sub hseen_no hrunX; unfold runBranchTX at hrunX; dsimp only at hrunX
      let xf : Fin 12 := ⟨11 - rem, by omega⟩
      have hstep_x : (∀ y vmap' cmap', ¬ IsTriple vmap' cmap' cT xf y) /\ ∃ seenX' ts', (∀ u : Fin 12, seenX'.testBit u.val = true -> remV.testBit u.val = true) /\ (∀ u : Fin 12, seenX'.testBit u.val = true -> ∀ y vmap' cmap', ¬ IsTriple vmap' cmap' cT u y) /\ runBranchTX step s vf.val cT.val remV remC rem seenX' ts' = some rest0 := by
        split_ifs at hrunX with hnotV hbadX hdupX
        . refine ⟨fun y vmap' cmap' hT => ?_, seenX, ts0, hseen_sub, hseen_no, hrunX⟩
          have htb := hT.2.2.2.1; rw [← bzs, beq_iff_eq.mp hnotV] at htb; simp at htb
        . refine ⟨fun y vmap' cmap' hT => ?_, seenX, ts0, hseen_sub, hseen_no, hrunX⟩
          rw [bzs, Nat.testBit_or] at hbadX
          rcases Bool.or_eq_true_iff.mp hbadX with h1 | h2
          . exact hT.1.huNo xf cT h1 hT.2.2.2.2.2.1
          . exact hT.2.2.2.2.2.2.2.2.1 (hT.1.haMask xf cT h2)
        . refine ⟨fun y vmap' cmap' hT => ?_, seenX, ts0, hseen_sub, hseen_no, hrunX⟩
          obtain ⟨x2, _, hx2_lt, hx2_seen, hsame⟩ := hasDupW_true_exists hdupX
          let x2f : Fin 12 := ⟨x2, by omega⟩
          have hx2V := hseen_sub x2f hx2_seen
          have hy_ne2 : y ≠ x2f := fun h => by have hv := congrArg Fin.val h; have hx2f : x2f.val = x2 := rfl; have hxf : xf.val = 11 - rem := rfl; have := hT.2.1; omega
          have hy_nex : y ≠ xf := fun h => by have hv := congrArg Fin.val h; have := hT.2.1; omega
          have hfix_y : Equiv.swap x2f xf y = y := Equiv.swap_apply_of_ne_of_ne hy_ne2 hy_nex
          have hswT := hswapW_T vmap' cmap' cT xf y x2f xf hsame hx2V hT.2.2.2.1 hT
            (by rw [hfix_y, Equiv.swap_apply_right]; have hx2f : x2f.val = x2 := rfl; have hxf : xf.val = 11 - rem := rfl; have := hT.2.1; omega)
          rw [hfix_y, Equiv.swap_apply_right] at hswT; exact hseen_no x2f hx2_seen y _ _ hswT
        . have hx_in : remV.testBit xf.val = true := by
            rw [← bzs]; exact bne_iff_ne.mpr fun h => hnotV (beq_iff_eq.mpr h)
          cases hrec : runBranchTY step s vf.val cT.val xf.val remV remC 12 0 ts0 with
          | none => rw [hrec] at hrunX; exact nomatch hrunX
          | some ts' =>
            rw [hrec] at hrunX
            have hno_xf : ∀ y vmap' cmap', ¬ IsTriple vmap' cmap' cT xf y := fun y vmap' cmap' =>
              hgoTY cT xf 12 0 ts0 ts' (le_refl 12) (fun _ h => by simp at h) (fun _ h => by simp at h) hrec y (by omega) vmap' cmap'
            refine ⟨hno_xf, seenX ||| (1 <<< xf.val), ts', ?_, ?_, hrunX⟩
            . intro u hu; rw [Nat.testBit_or, tb1s] at hu
              rcases Bool.or_eq_true_iff.mp hu with h1 | h2
              . exact hseen_sub u h1
              . rw [show u = xf from Fin.ext (of_decide_eq_true h2).symm]; exact hx_in
            . intro u hu; rw [Nat.testBit_or, tb1s] at hu
              rcases Bool.or_eq_true_iff.mp hu with h1 | h2
              . exact hseen_no u h1
              . rw [show u = xf from Fin.ext (of_decide_eq_true h2).symm]; exact hno_xf
      obtain ⟨hno_xf, seenX', ts', hsub', hno', hrun'⟩ := hstep_x; intro x hx y vmap' cmap'
      by_cases hxeq : x = xf
      . subst hxeq; exact hno_xf y vmap' cmap'
      . exact ihx seenX' ts' rest0 (by omega) hsub' hno' hrun' x
          (by have : x.val ≠ xf.val := fun h => hxeq (Fin.ext h); dsimp [xf] at this; omega) y vmap' cmap'
  have hgoTC : ∀ (rem seenC : Nat) (ts0 : List Nat), rem ≤ 6 -> (∀ cT : Fin 6, seenC.testBit cT.val = true -> remC.testBit cT.val = true) -> (∀ cT : Fin 6, seenC.testBit cT.val = true -> ∀ x y vmap' cmap', ¬ IsTriple vmap' cmap' cT x y) -> runBranchTC step s vf.val remV remC rem seenC ts0 = some rest -> ∀ (cT : Fin 6), 6 - rem ≤ cT.val -> ∀ x y vmap' cmap', ¬ IsTriple vmap' cmap' cT x y := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ cT hc; omega
    | succ rem ihc =>
      intro seenC ts0 hrem hseen_sub hseen_no hrunC; unfold runBranchTC at hrunC; dsimp only at hrunC
      let cf : Fin 6 := ⟨5 - rem, by omega⟩
      have hstep_c : (∀ x y vmap' cmap', ¬ IsTriple vmap' cmap' cf x y) /\ ∃ seenC' ts', (∀ j : Fin 6, seenC'.testBit j.val = true -> remC.testBit j.val = true) /\ (∀ j : Fin 6, seenC'.testBit j.val = true -> ∀ x y vmap' cmap', ¬ IsTriple vmap' cmap' j x y) /\ runBranchTC step s vf.val remV remC rem seenC' ts' = some rest := by
        split_ifs at hrunC with hnotC hdupC
        . refine ⟨fun x y vmap' cmap' hT => ?_, seenC, ts0, hseen_sub, hseen_no, hrunC⟩
          have htb := hT.2.2.1; rw [← bzs, beq_iff_eq.mp hnotC] at htb; simp at htb
        . refine ⟨fun x y vmap' cmap' hT => ?_, seenC, ts0, hseen_sub, hseen_no, hrunC⟩
          obtain ⟨c2, hc2_lt, hc2_seen, hsame⟩ := hasDupC_true_exists hdupC
          let c2f : Fin 6 := ⟨c2, by omega⟩
          exact hseen_no c2f hc2_seen x y vmap' _ (hswapC_T vmap' cmap' cf c2f x y hsame (hseen_sub c2f hc2_seen) hT)
        . have hc_in : remC.testBit cf.val = true := by
            rw [← bzs]; exact bne_iff_ne.mpr fun h => hnotC (beq_iff_eq.mpr h)
          cases hrec : runBranchTX step s vf.val cf.val remV remC 12 0 ts0 with
          | none => rw [hrec] at hrunC; exact nomatch hrunC
          | some ts' =>
            rw [hrec] at hrunC
            have hno_cf : ∀ x y vmap' cmap', ¬ IsTriple vmap' cmap' cf x y := fun x y vmap' cmap' =>
              hgoTX cf 12 0 ts0 ts' (le_refl 12) (fun _ h => by simp at h) (fun _ h => by simp at h) hrec x (by omega) y vmap' cmap'
            refine ⟨hno_cf, seenC ||| (1 <<< cf.val), ts', ?_, ?_, hrunC⟩
            . intro j hj; rw [Nat.testBit_or, tb1s] at hj
              rcases Bool.or_eq_true_iff.mp hj with h1 | h2
              . exact hseen_sub j h1
              . rw [show j = cf from Fin.ext (of_decide_eq_true h2).symm]; exact hc_in
            . intro j hj; rw [Nat.testBit_or, tb1s] at hj
              rcases Bool.or_eq_true_iff.mp hj with h1 | h2
              . exact hseen_no j h1
              . rw [show j = cf from Fin.ext (of_decide_eq_true h2).symm]; exact hno_cf
      obtain ⟨hno_cf, seenC', ts', hsub', hno', hrun'⟩ := hstep_c; intro cT hc x y vmap' cmap'
      by_cases hceq : cT = cf
      . subst hceq; exact hno_cf x y vmap' cmap'
      . exact ihc seenC' ts' (by omega) hsub' hno' hrun' cT
          (by have : cT.val ≠ cf.val := fun h => hceq (Fin.ext h); dsimp [cf] at this; omega) x y vmap' cmap'
  obtain ⟨cT, x, y, hrest⟩ := hs.branchT_extract hpre
  exact hgoTC 6 0 ts (le_refl 6) (fun _ h => by simp at h) (fun _ h => by simp at h) hrun cT (by omega) x y vmap cmap ⟨hs, hrest⟩
private lemma op0_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {tok : Nat} {tl rest : List Nat}
    (hrun : (let a := (tok >>> 5) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a); let rn := popc12 (get12 s.rNo a); let uy := popc6 (get6 s.uYes a); let un := popc6 (get6 s.uNo a); let tdLo := popc6 (get6 s.uYes a &&& get6 s.aNo a); let sCap := sumCap s a; let pMax := pdMax s a; let acA := get3 s.acCnt a; let nLo := max (get3 s.rdLo a) ry; let nHi := min (get3 s.rdHi a) (min 6 (min (12 - rn) (min (sCap - uy) (min (pMax - acA) (11 - acA - 2 * tdLo))))); let uHi := min (6 - un) (sCap - nLo)
      let needA := if 2 * uy + nLo > 11 then 2 * uy + nLo - 11 else 0; let avACnt := popc6 (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)); let pdLo := nLo + max acA needA
      if (get12 s.rYes a &&& get12 s.rNo a) != 0 || (get6 s.uYes a &&& get6 s.uNo a) != 0 || (get6 s.aMask a &&& (get6 s.uNo a ||| get6 s.aNo a)) != 0 || (get12 s.aNbr a &&& (get12 s.rYes a ||| get12 s.aForb a)) != 0 || nLo > nHi || uy > uHi || avACnt + acA < needA || pdLo > pMax then some tl else none) = some rest) : False := by
  dsimp only at hrun; set a := (tok >>> 5) &&& 15
  by_cases ha12 : a ≥ 12
  . rw [if_pos ha12] at hrun; exact nomatch hrun
  rw [if_neg ha12] at hrun
  let af : Fin 12 := ⟨a, by omega⟩
  have haf : af.val = a := rfl
  by_cases hdead : ((get12 s.rYes a &&& get12 s.rNo a) != 0 || (get6 s.uYes a &&& get6 s.uNo a) != 0 || (get6 s.aMask a &&& (get6 s.uNo a ||| get6 s.aNo a)) != 0 || (get12 s.aNbr a &&& (get12 s.rYes a ||| get12 s.aForb a)) != 0 || decide (max (get3 s.rdLo a) (popc12 (get12 s.rYes a)) > min (get3 s.rdHi a) (min 6 (min (12 - popc12 (get12 s.rNo a)) (min (sumCap s a - popc6 (get6 s.uYes a)) (min (pdMax s a - get3 s.acCnt a)
              (11 - get3 s.acCnt a - 2 * popc6 (get6 s.uYes a &&& get6 s.aNo a))))))) ||
      decide (popc6 (get6 s.uYes a) > min (6 - popc6 (get6 s.uNo a)) (sumCap s a - max (get3 s.rdLo a) (popc12 (get12 s.rYes a)))) ||
      decide (popc6 (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)) + get3 s.acCnt a <
        if 2 * popc6 (get6 s.uYes a) + max (get3 s.rdLo a) (popc12 (get12 s.rYes a)) > 11 then
          2 * popc6 (get6 s.uYes a) + max (get3 s.rdLo a) (popc12 (get12 s.rYes a)) - 11 else 0) ||
      decide (max (get3 s.rdLo a) (popc12 (get12 s.rYes a)) + max (get3 s.acCnt a) (if 2 * popc6 (get6 s.uYes a) + max (get3 s.rdLo a) (popc12 (get12 s.rYes a)) > 11 then 2 * popc6 (get6 s.uYes a) + max (get3 s.rdLo a) (popc12 (get12 s.rYes a)) - 11 else 0) > pdMax s a)) = true
  swap
  . rw [if_neg hdead] at hrun; exact nomatch hrun
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hdead
  rcases hdead with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8)
  . obtain ⟨j, hj⟩ : ∃ j < 12, (get12 s.rYes a &&& get12 s.rNo a).testBit j = true := by
      by_contra! hall; apply h1; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < 12
      . exact Bool.eq_false_iff.mpr (hall j hj)
      . exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 12 from al4k (g12l s.rNo a)) (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.not_lt.mp hj)))
    rw [Nat.testBit_and, Bool.and_eq_true] at hj; exact hs.hrNo af ⟨j, hj.1⟩ hj.2.2 (hs.hrYes af ⟨j, hj.1⟩ hj.2.1)
  . obtain ⟨j, hj⟩ : ∃ j < 6, (get6 s.uYes a &&& get6 s.uNo a).testBit j = true := by
      by_contra! hall; apply h2; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < 6
      . exact Bool.eq_false_iff.mpr (hall j hj)
      . exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 6 from al64 (g6l s.uNo a)) (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.not_lt.mp hj)))
    rw [Nat.testBit_and, Bool.and_eq_true] at hj; exact hs.huNo af ⟨j, hj.1⟩ hj.2.2 (hs.huYes af ⟨j, hj.1⟩ hj.2.1)
  . obtain ⟨j, hj⟩ : ∃ j < 6, (get6 s.aMask a &&& (get6 s.uNo a ||| get6 s.aNo a)).testBit j = true := by
      by_contra! hall; apply h3; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < 6
      . exact Bool.eq_false_iff.mpr (hall j hj)
      . exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 6 from al64 (ol64 (g6l _ _) (g6l _ _))) (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.not_lt.mp hj)))
    rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true] at hj
    rcases Bool.or_eq_true_iff.mp hj.2.2 with hu | ha'
    . exact hs.huNo af ⟨j, hj.1⟩ hu (mem_union_right _ (hs.haMask af ⟨j, hj.1⟩ hj.2.1))
    . exact hs.haNo af ⟨j, hj.1⟩ ha' (hs.haMask af ⟨j, hj.1⟩ hj.2.1)
  . obtain ⟨j, hj⟩ : ∃ j < 12, (get12 s.aNbr a &&& (get12 s.rYes a ||| get12 s.aForb a)).testBit j = true := by
      by_contra! hall; apply h4; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < 12
      . exact Bool.eq_false_iff.mpr (hall j hj)
      . exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 12 from al4k (ol4k (g12l _ _) (g12l _ _))) (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.not_lt.mp hj)))
    rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true] at hj
    rcases Bool.or_eq_true_iff.mp hj.2.2 with hr | hf
    . exact (mem_sdiff.mp (hs.hrYes af ⟨j, hj.1⟩ hr)).2 (hs.haNbr af ⟨j, hj.1⟩ hj.2.1)
    . exact hs.haForb af ⟨j, hj.1⟩ hf (hs.haNbr af ⟨j, hj.1⟩ hj.2.1)
  . have h1 := hs.hrdLo af; have h2 := hs.ry_le_rdeg af; have h3 := hs.hrdHi af; have h4 := hs.hr6 (vmap af); have h5 := hs.rdeg_le_twelve_sub_rn af; have h6 := hs.sumCap_bound af; have h7 := hs.uy_le_used af; have h8 := residual_split hs.hA (vmap af); have h9 := hs.pdMax_bound af; have h10 := hs.hacCnt af; have h11 := hs.tdLo_le_td af; have h12 := d_bound_quad hM (vmap af); rw [haf] at h1 h2 h3 h5 h6 h7 h9 h10 h11; omega
  . have h1 := hs.hrdLo af; have h2 := hs.ry_le_rdeg af; have h3 := hs.uy_le_used af; have h4 := hs.used_le_six_sub_un af; have h5 := hs.sumCap_bound af; rw [haf] at h1 h2 h3 h4 h5; omega
  . have hlo1 := hs.hrdLo af; have hlo2 := hs.ry_le_rdeg af; have huy := hs.uy_le_used af; have hna := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap af)
    have hpc_card : (pc A (vmap af)).card = ac A (vmap af) := by
      unfold pc
      exact card_image_of_injOn fun x hx y hy he => by
        by_contra hn; exact disjoint_left.mp ((hs.hA.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hn).2 he)
          (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hsub : pc A (vmap af) ⊆
        (univ.filter fun j : Fin 6 => (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)).testBit j.val = true).image cmap ∪
        (univ.filter fun j : Fin 6 => (get6 s.aMask a).testBit j.val = true).image cmap := by
      intro col hcol; let j := cmap.symm col; have hjc : cmap j = col := cmap.apply_symm_apply col
      by_cases ham : (get6 s.aMask a).testBit j.val = true
      . exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ham⟩, hjc⟩)
      . refine mem_union_left _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, hjc⟩)
        have hlt : (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a) < 64 :=
          ol64 (ol64 (g6l _ _) (g6l _ _)) (g6l _ _)
        rw [tbc6 hlt j.isLt, Nat.testBit_or, Nat.testBit_or]
        have hun : (get6 s.uNo a).testBit j.val = false := Bool.eq_false_iff.mpr fun h => hs.huNo af j h (mem_union_right _ (hjc ▸ hcol))
        have han : (get6 s.aNo a).testBit j.val = false := Bool.eq_false_iff.mpr fun h => hs.haNo af j h (hjc ▸ hcol)
        simp [hun, Bool.eq_false_iff.mpr ham, han]
    have hle_ac : ac A (vmap af) ≤
        popc6 (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)) + get3 s.acCnt a := by
      calc ac A (vmap af) = (pc A (vmap af)).card := hpc_card.symm
        _ ≤ ((univ.filter fun j : Fin 6 => (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)).testBit j.val = true).image cmap).card + ((univ.filter fun j : Fin 6 => (get6 s.aMask a).testBit j.val = true).image cmap).card := (card_le_card hsub).trans (card_union_le _ _)
        _ = (univ.filter fun j : Fin 6 => (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)).testBit j.val = true).card + (univ.filter fun j : Fin 6 => (get6 s.aMask a).testBit j.val = true).card := by rw [card_image_of_injective _ cmap.injective, card_image_of_injective _ cmap.injective]
        _ = popc6 (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)) + get3 s.acCnt a := by rw [← p6c (sl64 _), ← p6c (g6l _ _), ← hs.hacCnt_eq af, haf]
    rw [haf] at hlo1 hlo2 huy; split_ifs at h7 <;> omega
  . have hlo1 := hs.hrdLo af; have hlo2 := hs.ry_le_rdeg af; have huy := hs.uy_le_used af; have hac := hs.hacCnt af; have hpm := hs.pdMax_bound af; have hna := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap af); have hres := residual_split hs.hA (vmap af); rw [haf] at hlo1 hlo2 huy hac hpm; split_ifs at h8 <;> omega
set_option maxHeartbeats 1200000 in
private lemma op18_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s)
    {step : State -> List Nat -> Option (List Nat)}
    (ih : ∀ s', Snd hL hM hc m hm vmap cmap A s' -> ∀ tl rest, step s' tl = some rest -> False)
    {tok : Nat} {tl rest : List Nat}
    (hrun : (let v := (tok >>> 5) &&& 15
      if v >= 12 then none else
      let uy := popc6 (get6 s.uYes v); let rl := get3 s.rdLo v; let needA := if 2 * uy + rl > 11 then 2 * uy + rl - 11 else 0
      if rl + max (get3 s.acCnt v) needA < 9 then none else
      let nonA := computeNonA s v; let nonPair := (get12 s.rNo v &&& nonA) &&& (0xfff - (1 <<< v))
      if popc12 nonPair != 2 then none else
      let a := ctz12 nonPair; let b := ctz12 (nonPair - (1 <<< a))
      if a >= 12 || b >= 12 then none else
      let tcV := get6 s.uYes v &&& get6 s.aNo v; let hasT := rl + uy >= 10 || popc6 tcV >= 1; let s1 := if hasT then { s with rNo := or12 s.rNo a b, aForb := or12 s.aForb a b } else s
      let s2 := if popc6 tcV == 1 then
        { s1 with uYes := or6 (or6 s1.uYes a tcV) b tcV, aNo := or6 (or6 s1.aNo a tcV) b tcV }
        else s1
      let avV := 0x3f - (get6 s2.uNo v ||| get6 s2.aMask v ||| get6 s2.aNo v); let s3 := applyTightW s2 v a b nonA avV
      step s3 tl) = some rest) : False := by
  dsimp only at hrun; set v := (tok >>> 5) &&& 15
  by_cases hv12 : v ≥ 12
  . rw [if_pos hv12] at hrun; exact nomatch hrun
  rw [if_neg hv12] at hrun
  let vf : Fin 12 := ⟨v, by omega⟩
  by_cases hlt9 : get3 s.rdLo v + max (get3 s.acCnt v)
      (if 2 * popc6 (get6 s.uYes v) + get3 s.rdLo v > 11 then 2 * popc6 (get6 s.uYes v) + get3 s.rdLo v - 11 else 0) < 9
  . rw [if_pos hlt9] at hrun; exact nomatch hrun
  rw [if_neg hlt9] at hrun
  have hpd9 : pd M (vmap vf) = 9 := by
    have h1 := hs.hrdLo vf; have h2 := hs.uy_le_used vf; have h3 := hs.hacCnt vf; have hvf : vf.val = v := rfl; rw [hvf] at h1 h2 h3; have := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap vf); have := residual_split hs.hA (vmap vf); have := pd_le_nine hM (vmap vf)
    split_ifs at hlt9 <;> omega
  set nonA := computeNonA s v; set nonPair := (get12 s.rNo v &&& nonA) &&& (0xfff - (1 <<< v))
  by_cases hne2 : (popc12 nonPair != 2) = true
  . rw [if_pos hne2] at hrun; exact nomatch hrun
  rw [if_neg hne2] at hrun
  have hnp2 : popc12 nonPair = 2 := by by_contra h; exact hne2 (bne_iff_ne.mpr h)
  have hnp_lt : nonPair < 4096 := al4k (sl4k _); obtain ⟨ha12, hb12, hab_ne, ha_tb, hb_tb, _⟩ := two_bits_of_popc12_eq_two hnp_lt hnp2; set a := ctz12 nonPair; set b := ctz12 (nonPair - (1 <<< a))
  rw [if_neg (by simp [show ¬(a ≥ 12) by omega, show ¬(b ≥ 12) by omega])] at hrun
  let af : Fin 12 := ⟨a, ha12⟩; let bf : Fin 12 := ⟨b, hb12⟩; obtain ⟨a0, b0, ha0b0, ha0v, hb0v, hna0, hnb0, hpart0⟩ := hs.tight_nonpair hpd9
  have hmem_pair : ∀ u : Fin 12, nonPair.testBit u.val = true -> u = a0 \/ u = b0 := by
    intro u hu
    have h1v_lt : (1 <<< v) < 4096 := by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : v ≤ 11)).trans_lt (by decide)
    dsimp only [nonPair] at hu; rw [Nat.testBit_and, Nat.testBit_and, tbc12 h1v_lt u.isLt, tb1s] at hu; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hu
    have huv : u ≠ vf := fun h => hu.2 (congrArg Fin.val h.symm)
    by_contra hnot; push Not at hnot
    rcases hpart0 u huv hnot.1 hnot.2 with hR | ⟨j, hA⟩
    . exact hs.hrNo vf u hu.1.1 hR
    . exact hs.computeNonA_sound hu.1.2 (mem_image.mpr ⟨_, hA, rfl⟩)
  have hab_eq : (af = a0 /\ bf = b0) \/ (af = b0 /\ bf = a0) := by
    have ha_or := hmem_pair af ha_tb; have hb_or := hmem_pair bf hb_tb
    have hne_ab : af ≠ bf := fun h => hab_ne (congrArg Fin.val h)
    rcases ha_or with rfl | rfl <;> rcases hb_or with h1 | h2
    . exact (hne_ab h1.symm).elim
    . exact Or.inl ⟨rfl, h2⟩
    . exact Or.inr ⟨rfl, h1⟩
    . exact (hne_ab h2.symm).elim
  set tcV := get6 s.uYes v &&& get6 s.aNo v; set hasT := decide (get3 s.rdLo v + popc6 (get6 s.uYes v) ≥ 10) || decide (popc6 tcV ≥ 1)
  have htd1_of_hasT : hasT = true -> 1 ≤ td M (vmap vf) := fun hh => by
    rcases Bool.or_eq_true_iff.mp hh with h10 | h1
    . have := of_decide_eq_true h10; have := hs.hrdLo vf; have := hs.uy_le_used vf; have hres := residual_split hs.hA (vmap vf); have huc := used_card hc hs.hA (vmap vf); have h1 := hs.hrdLo vf; have h2 := hs.uy_le_used vf; have hvf : vf.val = v := rfl; rw [hvf] at h1 h2; omega
    . have h1' := of_decide_eq_true h1; dsimp only [tcV] at h1'; have htd := hs.tdLo_le_td vf; have hvf : vf.val = v := rfl; rw [hvf] at htd; omega
  have hs1_raw : Snd hL hM hc m hm vmap cmap A
      (if hasT = true then { s with rNo := or12 s.rNo a b, aForb := or12 s.aForb a b } else s) := by
    split_ifs with hh
    . obtain ⟨_, _, _, _, _, _, _, hrab0, haab0⟩ := hs.tight_triple_of_td1 hpd9 (htd1_of_hasT hh) ha0b0 ha0v hb0v hna0 hnb0
      have hrab : ({vmap af, vmap bf} : B) ∉ remaining M A := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hrab0; rwa [Finset.pair_comm]
      have haab : ({vmap af, vmap bf} : B) ∉ A.image Prod.fst := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact haab0; rwa [Finset.pair_comm]
      exact (hs.orRNo_sound (a := af) (b := bf) hrab).orAForb_sound (a := af) (b := bf) haab
    . exact hs
  generalize hs1_def : (if hasT = true then { s with rNo := or12 s.rNo a b, aForb := or12 s.aForb a b } else s) = s1 at hs1_raw hrun
  have hs2_raw : Snd hL hM hc m hm vmap cmap A
      (if (popc6 tcV == 1) = true then { s1 with uYes := or6 (or6 s1.uYes a tcV) b tcV, aNo := or6 (or6 s1.aNo a tcV) b tcV } else s1) := by
    split_ifs with h1
    . have htd1 : 1 ≤ td M (vmap vf) := by have h1' := beq_iff_eq.mp h1; dsimp only [tcV] at h1'; have htd := hs.tdLo_le_td vf; have hvf : vf.val = v := rfl; rw [hvf] at htd; omega
      obtain ⟨cT, htc_eq, hca0, hcb0, _, hnpa0, hnpb0, _, _⟩ := hs.tight_triple_of_td1 hpd9 htd1 ha0b0 ha0v hb0v hna0 hnb0
      have htc_bit : ∀ j : Fin 6, tcV.testBit j.val = true -> j = cT := by
        intro j hj; dsimp only [tcV] at hj; rw [Nat.testBit_and, Bool.and_eq_true] at hj
        rcases mem_union.mp (hs.huYes vf j hj.1) with ht | hp
        . rw [htc_eq, mem_singleton] at ht; exact cmap.injective ht
        . exact (hs.haNo vf j hj.2 hp).elim
      have hca : cmap cT ∈ used c A (vmap af) := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hca0; exact hcb0
      have hcb : cmap cT ∈ used c A (vmap bf) := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcb0; exact hca0
      have hnpa : cmap cT ∉ pc A (vmap af) := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnpa0; exact hnpb0
      have hnpb : cmap cT ∉ pc A (vmap bf) := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnpb0; exact hnpa0
      have hs2a := hs1_raw.orUYes_sound (a := af) (bits := tcV) fun j hj => htc_bit j hj ▸ hca
      have hs2b := hs2a.orUYes_sound (a := bf) (bits := tcV) fun j hj => htc_bit j hj ▸ hcb
      have hs2c := hs2b.orANo_sound (a := af) (bits := tcV) fun j hj => htc_bit j hj ▸ hnpa
      exact hs2c.orANo_sound (a := bf) (bits := tcV) fun j hj => htc_bit j hj ▸ hnpb
    . exact hs1_raw
  generalize hs2_def : (if (popc6 tcV == 1) = true then { s1 with uYes := or6 (or6 s1.uYes a tcV) b tcV, aNo := or6 (or6 s1.aNo a tcV) b tcV } else s1) = s2 at hs2_raw hrun
  have hs2 := hs2_raw
  have hpart : ∀ w : Fin 12, w ≠ vf -> w ≠ af -> w ≠ bf -> ({vmap vf, vmap w} : B) ∈ remaining M A \/ ∃ j : Fin 6, (({vmap vf, vmap w} : B), cmap j) ∈ A := by
    intro w hwv hwa hwb; rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    . exact hpart0 w hwv hwa hwb
    . exact hpart0 w hwv hwb hwa
  have hs3 := hs2.applyTightW_sound (v := vf) (a := af) (b := bf) (nonA := nonA)
    (avV := 0x3f - (get6 s2.uNo v ||| get6 s2.aMask v ||| get6 s2.aNo v))
    (fun w hw => hs.computeNonA_sound hw) hpart (fun _ h => h)
  exact ih _ hs3 tl rest hrun
set_option maxHeartbeats 1200000 in
private lemma op19_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc m hm vmap cmap A s) {tok : Nat} {tl rest : List Nat}
    (hrun : (let v := (tok >>> 5) &&& 15
      if v >= 12 then none else
      let uy := popc6 (get6 s.uYes v); let rl := get3 s.rdLo v; let needA := if 2 * uy + rl > 11 then 2 * uy + rl - 11 else 0
      if rl + max (get3 s.acCnt v) needA < 9 then none else
      let nonA := computeNonA s v; let nonPair := (get12 s.rNo v &&& nonA) &&& (0xfff - (1 <<< v)); let npCnt := popc12 nonPair
      if npCnt > 2 then some tl
      else if npCnt != 2 then none
      else
        let a := ctz12 nonPair; let b := ctz12 (nonPair - (1 <<< a))
        if a >= 12 || b >= 12 then none else
        let tcV := get6 s.uYes v &&& get6 s.aNo v; let avV := 0x3f - (get6 s.uNo v ||| get6 s.aMask v ||| get6 s.aNo v); let hasT := rl + uy >= 10 || popc6 tcV >= 1
        if (hasT && ((get12 s.rYes a &&& (1 <<< b)) != 0 || (get12 s.aNbr a &&& (1 <<< b)) != 0)) || (popc6 tcV == 1 && ((get6 s.uNo a &&& tcV) != 0 || (get6 s.aMask a &&& tcV) != 0 || (get6 s.uNo b &&& tcV) != 0 || (get6 s.aMask b &&& tcV) != 0)) || checkTightDeadW s v a b nonA avV then some tl else none) = some rest) : False := by
  dsimp only at hrun; set v := (tok >>> 5) &&& 15
  by_cases hv12 : v ≥ 12
  . rw [if_pos hv12] at hrun; exact nomatch hrun
  rw [if_neg hv12] at hrun
  let vf : Fin 12 := ⟨v, by omega⟩
  by_cases hlt9 : get3 s.rdLo v + max (get3 s.acCnt v)
      (if 2 * popc6 (get6 s.uYes v) + get3 s.rdLo v > 11 then 2 * popc6 (get6 s.uYes v) + get3 s.rdLo v - 11 else 0) < 9
  . rw [if_pos hlt9] at hrun; exact nomatch hrun
  rw [if_neg hlt9] at hrun
  have hpd9 : pd M (vmap vf) = 9 := by
    have h1 := hs.hrdLo vf; have h2 := hs.uy_le_used vf; have h3 := hs.hacCnt vf; have hvf : vf.val = v := rfl; rw [hvf] at h1 h2 h3; have := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap vf); have := residual_split hs.hA (vmap vf); have := pd_le_nine hM (vmap vf)
    split_ifs at hlt9 <;> omega
  set nonA := computeNonA s v; set nonPair := (get12 s.rNo v &&& nonA) &&& (0xfff - (1 <<< v)); obtain ⟨a0, b0, ha0b0, ha0v, hb0v, hna0, hnb0, hpart0⟩ := hs.tight_nonpair hpd9
  have hmem_pair : ∀ u : Fin 12, nonPair.testBit u.val = true -> u = a0 \/ u = b0 := by
    intro u hu
    have h1v_lt : (1 <<< v) < 4096 := by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : v ≤ 11)).trans_lt (by decide)
    dsimp only [nonPair] at hu; rw [Nat.testBit_and, Nat.testBit_and, tbc12 h1v_lt u.isLt, tb1s] at hu; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hu
    have huv : u ≠ vf := fun h => hu.2 (congrArg Fin.val h.symm)
    by_contra hnot; push Not at hnot
    rcases hpart0 u huv hnot.1 hnot.2 with hR | ⟨j, hA⟩
    . exact hs.hrNo vf u hu.1.1 hR
    . exact hs.computeNonA_sound hu.1.2 (mem_image.mpr ⟨_, hA, rfl⟩)
  have hnp_lt : nonPair < 4096 := al4k (sl4k _)
  have hnp_le2 : popc12 nonPair ≤ 2 := by
    rw [p12c hnp_lt]
    have hsub : univ.filter (fun u : Fin 12 => nonPair.testBit u.val = true) ⊆ ({a0, b0} : Finset (Fin 12)) := by intro u hu; rcases hmem_pair u (mem_filter.mp hu).2 with rfl | rfl <;> simp
    exact (card_le_card hsub).trans card_le_two
  by_cases hgt2 : popc12 nonPair > 2
  . omega
  rw [if_neg hgt2] at hrun
  by_cases hne2 : (popc12 nonPair != 2) = true
  . rw [if_pos hne2] at hrun; exact nomatch hrun
  rw [if_neg hne2] at hrun
  have hnp2 : popc12 nonPair = 2 := by by_contra h; exact hne2 (bne_iff_ne.mpr h)
  obtain ⟨ha12, hb12, hab_ne, ha_tb, hb_tb, _⟩ := two_bits_of_popc12_eq_two hnp_lt hnp2; set a := ctz12 nonPair; set b := ctz12 (nonPair - (1 <<< a))
  rw [if_neg (by simp [show ¬(a ≥ 12) by omega, show ¬(b ≥ 12) by omega])] at hrun
  let af : Fin 12 := ⟨a, ha12⟩; let bf : Fin 12 := ⟨b, hb12⟩
  have hab_eq : (af = a0 /\ bf = b0) \/ (af = b0 /\ bf = a0) := by
    have ha_or := hmem_pair af ha_tb; have hb_or := hmem_pair bf hb_tb
    have hne_ab : af ≠ bf := fun h => hab_ne (congrArg Fin.val h)
    rcases ha_or with rfl | rfl <;> rcases hb_or with h1 | h2
    . exact (hne_ab h1.symm).elim
    . exact Or.inl ⟨rfl, h2⟩
    . exact Or.inr ⟨rfl, h1⟩
    . exact (hne_ab h2.symm).elim
  set tcV := get6 s.uYes v &&& get6 s.aNo v
  have hpart : ∀ w : Fin 12, w ≠ vf -> w ≠ af -> w ≠ bf -> ({vmap vf, vmap w} : B) ∈ remaining M A \/ ∃ j : Fin 6, (({vmap vf, vmap w} : B), cmap j) ∈ A := by
    intro w hwv hwa hwb; rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    . exact hpart0 w hwv hwa hwb
    . exact hpart0 w hwv hwb hwa
  split_ifs at hrun with hdead
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hdead
  rcases hdead with (⟨hh, h1 | h2⟩ | ⟨h1tc, h3⟩) | h4
  . have htd1 : 1 ≤ td M (vmap vf) := by
      rcases hh with h10 | h1'
      . have hvf : vf.val = v := rfl; have h1 := hs.hrdLo vf; have h2 := hs.uy_le_used vf; have := residual_split hs.hA (vmap vf); have := used_card hc hs.hA (vmap vf); rw [hvf] at h1 h2; omega
      . have hvf : vf.val = v := rfl; dsimp only [tcV] at h1'; have htd := hs.tdLo_le_td vf; rw [hvf] at htd; omega
    obtain ⟨_, _, _, _, _, _, _, hrab0, _⟩ := hs.tight_triple_of_td1 hpd9 htd1 ha0b0 ha0v hb0v hna0 hnb0
    have hrab : ({vmap af, vmap bf} : B) ∉ remaining M A := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hrab0; rwa [Finset.pair_comm]
    exact hrab (hs.hrYes af bf (by rw [← bzs]; exact bne_iff_ne.mpr h1))
  . have htd1 : 1 ≤ td M (vmap vf) := by
      rcases hh with h10 | h1'
      . have hvf : vf.val = v := rfl; have h1 := hs.hrdLo vf; have h2 := hs.uy_le_used vf; have := residual_split hs.hA (vmap vf); have := used_card hc hs.hA (vmap vf); rw [hvf] at h1 h2; omega
      . have hvf : vf.val = v := rfl; dsimp only [tcV] at h1'; have htd := hs.tdLo_le_td vf; rw [hvf] at htd; omega
    obtain ⟨_, _, _, _, _, _, _, _, haab0⟩ := hs.tight_triple_of_td1 hpd9 htd1 ha0b0 ha0v hb0v hna0 hnb0
    have haab : ({vmap af, vmap bf} : B) ∉ A.image Prod.fst := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact haab0; rwa [Finset.pair_comm]
    exact haab (hs.haNbr af bf (by rw [← bzs]; exact bne_iff_ne.mpr h2))
  . have htd1 : 1 ≤ td M (vmap vf) := by have hvf : vf.val = v := rfl; dsimp only [tcV] at h1tc; have htd := hs.tdLo_le_td vf; rw [hvf] at htd; omega
    obtain ⟨cT, htc_eq, hca0, hcb0, _, hnpa0, hnpb0, _, _⟩ := hs.tight_triple_of_td1 hpd9 htd1 ha0b0 ha0v hb0v hna0 hnb0
    have htc_bit : ∀ j : Fin 6, tcV.testBit j.val = true -> j = cT := by
      intro j hj; dsimp only [tcV] at hj; rw [Nat.testBit_and, Bool.and_eq_true] at hj
      rcases mem_union.mp (hs.huYes vf j hj.1) with ht | hp
      . rw [htc_eq, mem_singleton] at ht; exact cmap.injective ht
      . exact (hs.haNo vf j hj.2 hp).elim
    have hca : cmap cT ∈ used c A (vmap af) := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hcb : cmap cT ∈ used c A (vmap bf) := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hnpa : cmap cT ∉ pc A (vmap af) := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hnpb : cmap cT ∉ pc A (vmap bf) := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hne0 : ∀ (m0 : Nat), m0 < 64 -> (m0 &&& tcV) ≠ 0 -> ∃ j : Fin 6, m0.testBit j.val = true /\ tcV.testBit j.val = true := by
      intro m0 hm0 hne; by_contra! hall; apply hne; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit, Nat.testBit_and]
      by_cases hj : j < 6
      . cases hm : m0.testBit j with
        | false => rfl
        | true => simp [Bool.eq_false_iff.mpr (hall ⟨j, hj⟩ hm)]
      . have : m0.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show m0 < 2 ^ 6 by omega) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
        simp [this]
    rcases h3 with ((h3a | h3b) | h3c) | h3d
    . obtain ⟨j, hj1, hj2⟩ := hne0 _ (g6l _ _) h3a; exact hs.huNo af j hj1 (htc_bit j hj2 ▸ hca)
    . obtain ⟨j, hj1, hj2⟩ := hne0 _ (g6l _ _) h3b; exact hnpa (htc_bit j hj2 ▸ hs.haMask af j hj1)
    . obtain ⟨j, hj1, hj2⟩ := hne0 _ (g6l _ _) h3c; exact hs.huNo bf j hj1 (htc_bit j hj2 ▸ hcb)
    . obtain ⟨j, hj1, hj2⟩ := hne0 _ (g6l _ _) h3d; exact hnpb (htc_bit j hj2 ▸ hs.haMask bf j hj1)
  . exact hs.checkTightDeadW_sound (fun w hw => hs.computeNonA_sound hw) hpart h4
set_option maxHeartbeats 2400000 in
private lemma runStep_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {okLeaf : State -> Bool}
    (hokLeaf : ∀ t, okLeaf t = true -> ∀ (vmap' : Fin 12 ≃ V) (cmap' : Fin 6 ≃ I) (A' : Assign), ¬ Snd hL hM hc m hm vmap' cmap' A' t) :
    ∀ (fuel : Nat) (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign) (s : State)
      (toks rest : List Nat),
      Snd hL hM hc m hm vmap cmap A s ->
      runStep okLeaf fuel s toks = some rest -> False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hrun; simp [runStep] at hrun
  | succ fuel ih =>
    intro vmap cmap A s toks rest hs hrun
    cases toks with
    | nil => simp [runStep] at hrun
    | cons tok tl =>
      unfold runStep at hrun; dsimp only at hrun
      split at hrun
      ·
        exact op0_sound hs hrun
      ·
        split_ifs at hrun with hgt
        have heq := sumRdUy_eq s
        have hle : sumRdUy s ≤ ∑ v : Fin 12, (rdeg M A (vmap v) + (used c A (vmap v)).card) := by rw [heq]; exact sum_le_sum fun v _ => Nat.add_le_add (hs.hrdLo v) (hs.uy_le_used v)
        have h100 := sum_rdeg_add_used_le_100 hL hM hc hs.hA; rw [sum_add_distrib, Equiv.sum_comp vmap (rdeg M A), Equiv.sum_comp vmap (fun x => (used c A x).card)] at hle; omega
      ·
        split_ifs at hrun with hgt
        have hsub : (univ.filter fun v : Fin 12 => (mkMustD9 s).testBit v.val = true).image vmap ⊆
            univ.filter fun x : V => pd M x = 9 := by
          intro x hx; obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact mem_filter.mpr ⟨mem_univ _, hs.mustD9_pd9 v (mem_filter.mp hv).2⟩
        have hle := (card_le_card hsub).trans (card_D9_le_five hL hM); rw [card_image_of_injective _ vmap.injective, ← p12c (mkMustD9_lt s)] at hle; omega
      ·
        set a := (tok >>> 5) &&& 15; set b := (tok >>> 9) &&& 15; set d := (tok >>> 13) &&& 15
        by_cases hbad : (decide (s.m < 4) || decide (a ≥ 12) || decide (b ≥ 12) || decide (d ≥ 12)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
        split_ifs at hrun with htri
        simp only [Bool.and_eq_true, beq_iff_eq] at htri; rw [bzs, bzs, bzs] at htri; let af : Fin 12 := ⟨a, hbad.1.1.2⟩; let bf : Fin 12 := ⟨b, hbad.1.2⟩; let df : Fin 12 := ⟨d, hbad.2⟩
        exact hs.no_c3_of_rYes (hs.hs_m ▸ hbad.1.1.1)
          (le_antisymm (hs.hr6 _) (htri.1.1.1.1.1 ▸ hs.hrdLo af))
          (le_antisymm (hs.hr6 _) (htri.1.1.1.1.2 ▸ hs.hrdLo bf))
          (le_antisymm (hs.hr6 _) (htri.1.1.1.2 ▸ hs.hrdLo df))
          (hs.hrYes af bf htri.1.1.2) (hs.hrYes af df htri.1.2) (hs.hrYes bf df htri.2)
      ·
        set a := (tok >>> 5) &&& 15; set b := (tok >>> 9) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (b ≥ 12)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        split_ifs at hrun with hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; rw [bzs] at hp; let af : Fin 12 := ⟨a, hbad.1⟩; let bf : Fin 12 := ⟨b, hbad.2⟩; have hcap := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin (hs.hrYes af bf hp.1) (hs.sumCap_bound af) (hs.sumCap_bound bf); have hov := hs.inter_uYes_le af bf; have hla := hs.hrdLo af; have hlb := hs.hrdLo bf; dsimp only [af, bf] at hov hla hlb hcap; omega
      ·
        split_ifs at hrun with hdc
        exact checkDualDC_sound hs hdc
      ·
        exact ih vmap cmap A (vUpdAll s) tl rest hs.vUpdAll_sound hrun
      ·
        split_ifs at hrun with hne
        have h5 : popc12 (mkMustD9 s) = 5 := by by_contra h; exact hne (bne_iff_ne.mpr h)
        exact ih vmap cmap A _ tl rest (hs.op7_sound h5) hrun
      ·
        set a := (tok >>> 5) &&& 15; set b := (tok >>> 9) &&& 15; set d := (tok >>> 13) &&& 15
        by_cases hbad : (decide (s.m < 4) || decide (a ≥ 12) || decide (b ≥ 12) || decide (d ≥ 12)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
        split_ifs at hrun with htri
        simp only [Bool.and_eq_true, beq_iff_eq] at htri; rw [bzs, bzs, bzs] at htri; let af : Fin 12 := ⟨a, hbad.1.1.2⟩; let bf : Fin 12 := ⟨b, hbad.1.2⟩; let df : Fin 12 := ⟨d, hbad.2⟩
        have hd5 : rdeg M A (vmap df) ≤ 5 := by
          by_contra! hgt
          exact hs.no_c3_of_rYes (hs.hs_m ▸ hbad.1.1.1)
            (le_antisymm (hs.hr6 _) (htri.1.1.1.1 ▸ hs.hrdLo af))
            (le_antisymm (hs.hr6 _) (htri.1.1.1.2 ▸ hs.hrdLo bf))
            (le_antisymm (hs.hr6 _) hgt) (hs.hrYes af bf htri.1.1.2) (hs.hrYes af df htri.1.2) (hs.hrYes bf df htri.2)
        exact ih vmap cmap A _ tl rest (hs.setRdHi_sound (a := df) hd5) hrun
      ·
        set a := (tok >>> 5) &&& 15; set b := (tok >>> 9) &&& 15; set d := (tok >>> 13) &&& 15
        by_cases hbad : (decide (s.m < 4) || decide (a ≥ 12) || decide (b ≥ 12) || decide (d ≥ 12)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
        split_ifs at hrun with htri
        simp only [Bool.and_eq_true, beq_iff_eq] at htri; rw [bzs, bzs] at htri; let af : Fin 12 := ⟨a, hbad.1.1.2⟩; let bf : Fin 12 := ⟨b, hbad.1.2⟩; let df : Fin 12 := ⟨d, hbad.2⟩
        have hnot : ({vmap bf, vmap df} : B) ∉ remaining M A := fun hbd => by
          exact hs.no_c3_of_rYes (hs.hs_m ▸ hbad.1.1.1)
            (le_antisymm (hs.hr6 _) (htri.1.1.1.1 ▸ hs.hrdLo af))
            (le_antisymm (hs.hr6 _) (htri.1.1.1.2 ▸ hs.hrdLo bf))
            (le_antisymm (hs.hr6 _) (htri.1.1.2 ▸ hs.hrdLo df))
            (hs.hrYes af bf htri.1.2) (hs.hrYes af df htri.2) hbd
        exact ih vmap cmap A _ tl rest (hs.orRNo_sound (a := bf) (b := df) hnot) hrun
      ·
        set a := (tok >>> 5) &&& 15; set b := (tok >>> 9) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (b ≥ 12) || (get12 s.rYes a &&& (1 <<< b)) == 0) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le] at hbad; let af : Fin 12 := ⟨a, hbad.1.1⟩; let bf : Fin 12 := ⟨b, hbad.1.2⟩
        have habR := hs.hrYes af bf (by rw [← bzs]; exact bne_iff_ne.mpr hbad.2)
        exact ih vmap cmap A _ tl rest (hs.op10_sound habR) hrun
      ·
        set a := (tok >>> 5) &&& 15; set b := (tok >>> 9) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (b ≥ 12)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad; let af : Fin 12 := ⟨a, hbad.1⟩; let bf : Fin 12 := ⟨b, hbad.2⟩
        split_ifs at hrun with hcond
        have hnot : ({vmap af, vmap bf} : B) ∉ remaining M A := by
          intro habR
          rcases Bool.or_eq_true_iff.mp hcond with hun | hov
          . obtain ⟨j, hj⟩ : ∃ j < 6, (get6 s.uNo a &&& get6 s.uNo b).testBit j = true := by
              by_contra! hall; apply bne_iff_ne.mp hun; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
              by_cases hj : j < 6
              . exact Bool.eq_false_iff.mpr (hall j hj)
              . exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 6 from al64 (g6l s.uNo b)) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
            rw [Nat.testBit_and, Bool.and_eq_true] at hj
            exact disjoint_left.mp (free_disj_of_rem hs.hA hs.hmin habR)
              (mem_sdiff.mpr ⟨mem_univ _, hs.huNo af ⟨j, hj.1⟩ hj.2.1⟩)
              (mem_sdiff.mpr ⟨mem_univ _, hs.huNo bf ⟨j, hj.1⟩ hj.2.2⟩)
          . have hcap := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin habR (hs.sumCap_bound af) (hs.sumCap_bound bf); have hi := hs.inter_uYes_le af bf; have hla := hs.hrdLo af; have hlb := hs.hrdLo bf; have haf : af.val = a := rfl; have hbf : bf.val = b := rfl; rw [haf] at hi hla hcap; rw [hbf] at hi hlb hcap; have := of_decide_eq_true hov; omega
        exact ih vmap cmap A _ tl rest (hs.orRNo_sound (a := af) (b := bf) hnot) hrun
      ·
        set k := (tok >>> 5) &&& 31; set dir := (tok >>> 10) &&& 1; set u := (tok >>> 11) &&& 15
        by_cases hu12 : u ≥ 12
        . rw [if_pos hu12] at hrun; exact nomatch hrun
        rw [if_neg hu12] at hrun
        cases hget : getAEdge s.aEdges k with
        | none => rw [hget] at hrun; exact nomatch hrun
        | some edge =>
          rcases edge with ⟨eu, ev, col⟩
          rw [hget] at hrun; dsimp only at hrun; obtain ⟨heu, hev, hcol, hmemA, _⟩ := hs.haEdges _ (getAEdge_mem hget); set v := if dir == 0 then eu else ev; set w := if dir == 0 then ev else eu
          let uf : Fin 12 := ⟨u, by omega⟩
          let vf : Fin 12 := ⟨v, by dsimp [v]; split_ifs <;> assumption⟩
          let wf : Fin 12 := ⟨w, by dsimp [w]; split_ifs <;> assumption⟩
          let cf : Fin 6 := ⟨col, hcol⟩
          have hp : (({vmap vf, vmap wf} : B), cmap cf) ∈ A := by
            by_cases hd0 : (dir == 0) = true
            . simpa [vf, wf, v, w, hd0, cf] using hmemA
            . have hd0f := Bool.eq_false_iff.mpr hd0; rw [Finset.pair_comm]; simpa [vf, wf, v, w, hd0f, cf] using hmemA
          by_cases hbad : ((u == v) || (u == w) || ((get12 s.rYes v &&& (1 <<< u)) == 0) || ((get6 s.uNo u &&& (1 <<< col)) == 0)) = true
          . rw [if_pos hbad] at hrun; exact nomatch hrun
          rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
          have hvuR := hs.hrYes vf uf (by rw [← bzs]; exact bne_iff_ne.mpr hbad.1.2)
          have hcuN := hs.huNo uf cf (by rw [← bzs]; exact bne_iff_ne.mpr hbad.2)
          exact ih vmap cmap A _ tl rest (hs.op12_sound hp hvuR hcuN) hrun
      ·
        set a := (tok >>> 5) &&& 15; set col := (tok >>> 9) &&& 15
        by_cases hbad1 : (decide (a ≥ 12) || decide (col ≥ 6)) = true
        . rw [if_pos hbad1] at hrun; exact nomatch hrun
        rw [if_neg hbad1] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad1
        by_cases hbad2 : (((get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a) &&& (1 <<< col)) != 0) = true
        . rw [if_pos hbad2] at hrun; exact nomatch hrun
        rw [if_neg hbad2] at hrun
        have hnb0 : ((get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a) &&& (1 <<< col)) = 0 := by by_contra h; exact hbad2 (bne_iff_ne.mpr h)
        let af : Fin 12 := ⟨a, hbad1.1⟩; let cf : Fin 6 := ⟨col, hbad1.2⟩
        cases hbr : runBranchAW (fun t ts => runStep okLeaf fuel t ts) s a col 12 0 tl with
        | none => rw [hbr] at hrun; exact nomatch hrun
        | some ts' =>
          rw [hbr] at hrun
          have hno_c : ∀ cmap' : Fin 6 ≃ I, Snd hL hM hc m hm vmap cmap' A s -> cmap' cf ∉ pc A (vmap af) :=
            fun cmap' hs' => runBranchAW_sound (fun v' c' A' t ts r ht hr => ih v' c' A' t ts r ht hr) hnb0 hbr vmap cmap' A hs'
          exact ih vmap cmap A (setANoSameC s a col) ts' rest (setANoSameC_sound hs hno_c) hrun
      ·
        set a := (tok >>> 5) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (popc12 (get12 s.rYes a) ≥ get3 s.rdLo a)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad; exact runBranchE_sound (fun v' c' A' t ts r ht hr => ih v' c' A' t ts r ht hr) (af := ⟨a, hbad.1⟩) hs hbad.2 hrun
      ·
        exact op18_sound hs (fun s' hs' tl' r' hr' => ih vmap cmap A s' tl' r' hs' hr') hrun
      ·
        exact op19_sound hs hrun
      ·
        set k := (tok >>> 5) &&& 31; set dir := (tok >>> 10) &&& 1; set u := (tok >>> 11) &&& 15
        by_cases hu12 : u ≥ 12
        . rw [if_pos hu12] at hrun; exact nomatch hrun
        rw [if_neg hu12] at hrun
        cases hget : getAEdge s.aEdges k with
        | none => rw [hget] at hrun; exact nomatch hrun
        | some edge =>
          rcases edge with ⟨eu, ev, col⟩
          rw [hget] at hrun; dsimp only at hrun; obtain ⟨heu, hev, hcol, hmemA, _⟩ := hs.haEdges _ (getAEdge_mem hget); set v := if dir == 0 then eu else ev; set w := if dir == 0 then ev else eu
          let uf : Fin 12 := ⟨u, by omega⟩
          let vf : Fin 12 := ⟨v, by dsimp [v]; split_ifs <;> assumption⟩
          let wf : Fin 12 := ⟨w, by dsimp [w]; split_ifs <;> assumption⟩
          let cf : Fin 6 := ⟨col, hcol⟩
          have hp : (({vmap vf, vmap wf} : B), cmap cf) ∈ A := by
            by_cases hd0 : (dir == 0) = true
            . simpa [vf, wf, v, w, hd0, cf] using hmemA
            . have hd0f := Bool.eq_false_iff.mpr hd0; rw [Finset.pair_comm]; simpa [vf, wf, v, w, hd0f, cf] using hmemA
          by_cases hbad1 : ((u == v) || (u == w) || ((get12 s.rYes v &&& (1 <<< u)) == 0) || ((get6 s.uNo u &&& (1 <<< col)) == 0)) = true
          . rw [if_pos hbad1] at hrun; exact nomatch hrun
          rw [if_neg hbad1] at hrun
          by_cases hbad2 : (get3 s.rdLo u != 6 || get3 s.rdLo v != 6 || get3 s.rdLo w != 5 || get3 s.rdHi w != 5) = true
          . rw [if_pos hbad2] at hrun; exact nomatch hrun
          rw [if_neg hbad2] at hrun; simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hbad1 hbad2
          have hvuR := hs.hrYes vf uf (by rw [← bzs]; exact bne_iff_ne.mpr hbad1.1.2)
          have hcuN := hs.huNo uf cf (by rw [← bzs]; exact bne_iff_ne.mpr hbad1.2)
          have hru6 : rdeg M A (vmap uf) = 6 := le_antisymm (hs.hr6 _) (hbad2.1.1.1 ▸ hs.hrdLo uf); have hrv6 : rdeg M A (vmap vf) = 6 := le_antisymm (hs.hr6 _) (hbad2.1.1.2 ▸ hs.hrdLo vf); have hrw5 : rdeg M A (vmap wf) = 5 := le_antisymm (hbad2.2 ▸ hs.hrdHi wf) (hbad2.1.2 ▸ hs.hrdLo wf); have hbnd := (hs.phi2_bound hp hvuR hcuN hru6 hrv6 hrw5).1
          split_ifs at hrun with hlt
          have huf : uf.val = u := rfl; have hwf : wf.val = w := rfl; rw [huf, hwf] at hbnd; omega
      ·
        set k := (tok >>> 5) &&& 31; set dir := (tok >>> 10) &&& 1; set u := (tok >>> 11) &&& 15
        by_cases hu12 : u ≥ 12
        . rw [if_pos hu12] at hrun; exact nomatch hrun
        rw [if_neg hu12] at hrun
        cases hget : getAEdge s.aEdges k with
        | none => rw [hget] at hrun; exact nomatch hrun
        | some edge =>
          rcases edge with ⟨eu, ev, col⟩
          rw [hget] at hrun; dsimp only at hrun; obtain ⟨heu, hev, hcol, hmemA, _⟩ := hs.haEdges _ (getAEdge_mem hget); set v := if dir == 0 then eu else ev; set w := if dir == 0 then ev else eu
          let uf : Fin 12 := ⟨u, by omega⟩
          let vf : Fin 12 := ⟨v, by dsimp [v]; split_ifs <;> assumption⟩
          let wf : Fin 12 := ⟨w, by dsimp [w]; split_ifs <;> assumption⟩
          let cf : Fin 6 := ⟨col, hcol⟩
          have hp : (({vmap vf, vmap wf} : B), cmap cf) ∈ A := by
            by_cases hd0 : (dir == 0) = true
            . simpa [vf, wf, v, w, hd0, cf] using hmemA
            . have hd0f := Bool.eq_false_iff.mpr hd0; rw [Finset.pair_comm]; simpa [vf, wf, v, w, hd0f, cf] using hmemA
          by_cases hbad1 : ((u == v) || (u == w) || ((get12 s.rYes v &&& (1 <<< u)) == 0) || ((get6 s.uNo u &&& (1 <<< col)) == 0)) = true
          . rw [if_pos hbad1] at hrun; exact nomatch hrun
          rw [if_neg hbad1] at hrun
          by_cases hbad2 : (get3 s.rdLo u != 6 || get3 s.rdLo v != 6 || get3 s.rdLo w != 5 || get3 s.rdHi w != 5) = true
          . rw [if_pos hbad2] at hrun; exact nomatch hrun
          rw [if_neg hbad2] at hrun; simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hbad1 hbad2
          have hvuR := hs.hrYes vf uf (by rw [← bzs]; exact bne_iff_ne.mpr hbad1.1.2)
          have hcuN := hs.huNo uf cf (by rw [← bzs]; exact bne_iff_ne.mpr hbad1.2)
          have hru6 : rdeg M A (vmap uf) = 6 := le_antisymm (hs.hr6 _) (hbad2.1.1.1 ▸ hs.hrdLo uf); have hrv6 : rdeg M A (vmap vf) = 6 := le_antisymm (hs.hr6 _) (hbad2.1.1.2 ▸ hs.hrdLo vf); have hrw5 : rdeg M A (vmap wf) = 5 := le_antisymm (hbad2.2 ▸ hs.hrdHi wf) (hbad2.1.2 ▸ hs.hrdLo wf); have hbnd := (hs.phi2_bound hp hvuR hcuN hru6 hrv6 hrw5).2
          split_ifs at hrun with hne
          have heq : popc12 (((0xfff - get12 s.rNo w) &&& (mkMust6Can6 s).2) &&& (0xfff - (1 <<< u))) + 1 =
              popc12 (get12 s.rYes u &&& (mkMust6Can6 s).1) := by by_contra h; exact hne (bne_iff_ne.mpr h)
          exact ih vmap cmap A _ tl rest (hs.applyPhi2Upd_sound (wf := wf) (hbnd heq)) hrun
      ·
        set a := (tok >>> 5) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (get3 s.rdLo a ≥ 6) || decide (get3 s.rdHi a < 6)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hbad; let af : Fin 12 := ⟨a, hbad.1.1⟩
        cases h1 : runStep okLeaf fuel (setRdLo s a 6) tl with
        | none => rw [h1] at hrun; exact nomatch hrun
        | some ts' =>
          rw [h1] at hrun
          by_cases hr6 : rdeg M A (vmap af) = 6
          . exact ih vmap cmap A _ tl ts' (hs.setRdLo_sound (a := af) (by omega)) h1
          . have hr5 : rdeg M A (vmap af) ≤ 5 := by have := hs.hr6 (vmap af); omega
            exact ih vmap cmap A _ ts' rest (hs.setRdHi_sound (a := af) hr5) hrun
      ·
        set v := (tok >>> 5) &&& 15
        by_cases hbad : (decide (v ≥ 12) || !branchTPrecond s v) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_le] at hbad; have hpre : branchTPrecond s v = true := Bool.eq_true_of_not_eq_false hbad.2; exact runBranchTC_sound (fun v' c' A' t ts r ht hr => ih v' c' A' t ts r ht hr) (vf := ⟨v, hbad.1⟩) hs hpre hrun
      ·
        split_ifs at hrun with hok
        exact hokLeaf s hok vmap cmap A hs
      . exact nomatch hrun
private lemma checkStream_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State} {ps : PackedStream}
    (hchk : checkStream s ps = true) (hs : Snd hL hM hc m hm vmap cmap A s) : False := by
  unfold checkStream at hchk; dsimp only at hchk
  split at hchk
  . rename_i heq
    exact runStep_sound (fun _ h => Bool.noConfusion h) _ vmap cmap A s _ [] hs heq
  . exact Bool.noConfusion hchk
private lemma checkOrbits_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign}
    {orbs : List (Nat × Nat)} {certs : List PackedStream}
    (hchk : checkOrbits m orbs certs = true)
    {sig rot : Nat} (hmem : (sig, rot) ∈ orbs)
    (hs : Snd hL hM hc m hm vmap cmap A (mkBase m sig rot)) : False := by
  unfold checkOrbits at hchk; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk; obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem; have hic : i < certs.length := hchk.1 ▸ hi
  have hzip : ((sig, rot), certs[i]) ∈ orbs.zip certs := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, hic], by simp [heq]⟩
  exact checkStream_sound (hchk.2 _ hzip) hs
private lemma checkStates_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {m : Nat} {hm : 3 ≤ m /\ m ≤ 6}
    {sts : List State} {certs : List PackedStream}
    (hchk : checkStates sts certs = true) :
    ∀ t ∈ sts, ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), ¬ Snd hL hM hc m hm vmap cmap A t := by
  unfold checkStates at hchk; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk; intro t ht vmap cmap A hs; obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ht; have hic : i < certs.length := hchk.1 ▸ hi
  have hzip : (t, certs[i]) ∈ sts.zip certs := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, hic], by simp [heq]⟩
  exact checkStream_sound (hchk.2 _ hzip) hs
private lemma SigTree.mem_of_has {t : SigTree} {x : Nat} (h : t.has x = true) : x ∈ t.toList := by
  induction t with
  | leaf => simp [SigTree.has] at h
  | node v l r ihl ihr =>
    unfold SigTree.has at h; simp only [SigTree.toList, List.mem_append, List.mem_cons]
    split_ifs at h with h1 h2
    . exact Or.inr (Or.inl (beq_iff_eq.mp h1))
    . exact Or.inl (ihl h)
    . exact Or.inr (Or.inr (ihr h))
private lemma mem_orbits3_of_has {x : Nat} (h : tree3Lit.has x = true) : ∃ rot, (x, rot) ∈ orbits3 := by
  have hall : tree3Lit.toList.all (fun y => orbits3.any (fun p => p.1 == y)) = true := by decide +kernel
  obtain ⟨p, hp, hpx⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall x (SigTree.mem_of_has h)); exact ⟨p.2, (beq_iff_eq.mp hpx) ▸ hp⟩
private lemma mem_orbits4_of_has {x : Nat} (h : tree4Lit.has x = true) : x = orbit4HiSig \/ (∃ rot, (x, rot) ∈ orbits4Lo) := by
  have hall : tree4Lit.toList.all (fun y => orbits4Lo.any (fun p => p.1 == y) || (y == orbit4HiSig)) = true := by decide +kernel
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hall x (SigTree.mem_of_has h)) with h1 | h2
  . obtain ⟨p, hp, hpx⟩ := List.any_eq_true.mp h1; exact Or.inr ⟨p.2, (beq_iff_eq.mp hpx) ▸ hp⟩
  . exact Or.inl (beq_iff_eq.mp h2)
private lemma mem_orbits5_of_has {x : Nat} (h : tree5Lit.has x = true) : ∃ rot, (x, rot) ∈ orbits5 := by
  have hall : tree5Lit.toList.all (fun y => orbits5.any (fun p => p.1 == y)) = true := by decide +kernel
  obtain ⟨p, hp, hpx⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall x (SigTree.mem_of_has h)); exact ⟨p.2, (beq_iff_eq.mp hpx) ▸ hp⟩
private lemma mem_orbits6_of_has {x : Nat} (h : tree6Lit.has x = true) : ∃ rot, (x, rot) ∈ orbits6 := by
  have hall : tree6Lit.toList.all (fun y => orbits6.any (fun p => p.1 == y)) = true := by decide +kernel
  obtain ⟨p, hp, hpx⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall x (SigTree.mem_of_has h)); exact ⟨p.2, (beq_iff_eq.mp hpx) ▸ hp⟩
private lemma rot1_3_lt {x : Nat} (hx : x < 8) : rot1_3 x < 8 := by unfold rot1_3; omega
private lemma rev_3_lt {x : Nat} (hx : x < 8) : rev_3 x < 8 := by unfold rev_3; omega
private lemma rot1_4_lt {x : Nat} (hx : x < 16) : rot1_4 x < 16 := by unfold rot1_4; omega
private lemma rev_4_lt {x : Nat} (hx : x < 16) : rev_4 x < 16 := by unfold rev_4; omega
private lemma testBit_rot1_3 {x : Nat} (hx : x < 8) (k : Fin 3) : (rot1_3 x).testBit k.val = x.testBit ((k.val + 1) % 3) := by
  have hall : ∀ (a : Fin 8) (j : Fin 3), (rot1_3 a.val).testBit j.val = a.val.testBit ((j.val + 1) % 3) := by decide +kernel
  exact hall ⟨x, hx⟩ k
private lemma testBit_rev_3 {x : Nat} (hx : x < 8) (k : Fin 3) : (rev_3 x).testBit k.val = x.testBit (2 - k.val) := by
  have hall : ∀ (a : Fin 8) (j : Fin 3), (rev_3 a.val).testBit j.val = a.val.testBit (2 - j.val) := by decide +kernel
  exact hall ⟨x, hx⟩ k
private lemma testBit_rot1_4 {x : Nat} (hx : x < 16) (k : Fin 4) : (rot1_4 x).testBit k.val = x.testBit ((k.val + 1) % 4) := by
  have hall : ∀ (a : Fin 16) (j : Fin 4), (rot1_4 a.val).testBit j.val = a.val.testBit ((j.val + 1) % 4) := by decide +kernel
  exact hall ⟨x, hx⟩ k
private lemma testBit_rev_4 {x : Nat} (hx : x < 16) (k : Fin 4) : (rev_4 x).testBit k.val = x.testBit (3 - k.val) := by
  have hall : ∀ (a : Fin 16) (j : Fin 4), (rev_4 a.val).testBit j.val = a.val.testBit (3 - j.val) := by decide +kernel
  exact hall ⟨x, hx⟩ k
private lemma rot1_6_lt {x : Nat} (hx : x < 64) : rot1_6 x < 64 := by unfold rot1_6; omega
private lemma rev_6_lt {x : Nat} (hx : x < 64) : rev_6 x < 64 := by
  have hall : ∀ y : Fin 64, rev_6 y.val < 64 := by decide +kernel
  exact hall ⟨x, hx⟩
private lemma rot1_5_lt {x : Nat} (hx : x < 32) : rot1_5 x < 32 := by unfold rot1_5; omega
private lemma rev_5_lt {x : Nat} (hx : x < 32) : rev_5 x < 32 := by
  have hall : ∀ y : Fin 32, rev_5 y.val < 32 := by decide +kernel
  exact hall ⟨x, hx⟩
private lemma testBit_rot1_6 {x : Nat} (hx : x < 64) (k : Fin 6) : (rot1_6 x).testBit k.val = x.testBit ((k.val + 1) % 6) := by
  have hall : ∀ (y : Fin 64) (j : Fin 6), (rot1_6 y.val).testBit j.val = y.val.testBit ((j.val + 1) % 6) := by decide +kernel
  exact hall ⟨x, hx⟩ k
private lemma testBit_rev_6 {x : Nat} (hx : x < 64) (k : Fin 6) : (rev_6 x).testBit k.val = x.testBit (5 - k.val) := by
  have hall : ∀ (y : Fin 64) (j : Fin 6), (rev_6 y.val).testBit j.val = y.val.testBit (5 - j.val) := by decide +kernel
  exact hall ⟨x, hx⟩ k
private lemma testBit_rot1_5 {x : Nat} (hx : x < 32) (k : Fin 5) : (rot1_5 x).testBit k.val = x.testBit ((k.val + 1) % 5) := by
  have hall : ∀ (y : Fin 32) (j : Fin 5), (rot1_5 y.val).testBit j.val = y.val.testBit ((j.val + 1) % 5) := by decide +kernel
  exact hall ⟨x, hx⟩ k
private lemma testBit_rev_5 {x : Nat} (hx : x < 32) (k : Fin 5) : (rev_5 x).testBit k.val = x.testBit (4 - k.val) := by
  have hall : ∀ (y : Fin 32) (j : Fin 5), (rev_5 y.val).testBit j.val = y.val.testBit (4 - j.val) := by decide +kernel
  exact hall ⟨x, hx⟩ k
private lemma pack6_extract {b0 b1 b2 b3 b4 b5 : Nat} (h0 : b0 < 64) (h1 : b1 < 64) (h2 : b2 < 64) (h3 : b3 < 64) (h4 : b4 < 64) (h5 : b5 < 64) :
    let p := (((((b0 * 64 + b1) * 64 + b2) * 64 + b3) * 64 + b4) * 64 + b5)
    ((p >>> 30) &&& 0x3f) = b0 /\ ((p >>> 24) &&& 0x3f) = b1 /\ ((p >>> 18) &&& 0x3f) = b2 /\
    ((p >>> 12) &&& 0x3f) = b3 /\ ((p >>> 6) &&& 0x3f) = b4 /\ ((p >>> 0) &&& 0x3f) = b5 := by
  intro p
  have hmod : ∀ x : Nat, (x &&& 0x3f) = x % 64 := fun x => by change x &&& (2 ^ 6 - 1) = x % 2 ^ 6; exact Nat.and_two_pow_sub_one_eq_mod x 6
  simp only [hmod, Nat.shiftRight_eq_div_pow, p]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
private lemma sort6Pack_exists_perm (g : Fin 6 -> Nat) (hg : ∀ i : Fin 6, g i < 64) : ∃ σ : Fin 6 ≃ Fin 6, ∀ c : Fin 6, ((sort6Pack (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) >>> (6 * (5 - c.val))) &&& 0x3f) = g (σ c) := by
  let applySwap (f : Fin 6 -> Nat) (i j : Fin 6) : Fin 6 ≃ Fin 6 :=
    if f i ≤ f j then Equiv.refl _ else Equiv.swap i j
  have happ : ∀ (f : Fin 6 -> Nat) (i j : Fin 6), (∀ k, k ≠ i -> k ≠ j -> f (applySwap f i j k) = f k) /\ (f (applySwap f i j i), f (applySwap f i j j)) = cswap (f i) (f j) := by
    intro f i j; dsimp only [applySwap, cswap]; split_ifs with h
    . exact ⟨fun _ _ _ => rfl, rfl⟩
    . exact ⟨fun k h1 h2 => by rw [Equiv.swap_apply_of_ne_of_ne h1 h2], by simp [Equiv.swap_apply_left, Equiv.swap_apply_right]⟩
  let τ1 := applySwap g 0 1; let g1 := g ∘ τ1; let τ2 := applySwap g1 2 3; let g2 := g1 ∘ τ2; let τ3 := applySwap g2 4 5; let g3 := g2 ∘ τ3; let τ4 := applySwap g3 0 2; let g4 := g3 ∘ τ4; let τ5 := applySwap g4 1 3; let g5 := g4 ∘ τ5; let τ6 := applySwap g5 0 4; let g6 := g5 ∘ τ6; let τ7 := applySwap g6 2 4; let g7 := g6 ∘ τ7; let τ8 := applySwap g7 1 5; let g8 := g7 ∘ τ8; let τ9 := applySwap g8 3 5; let g9 := g8 ∘ τ9; let τ10 := applySwap g9 1 2; let g10 := g9 ∘ τ10
  let τ11 := applySwap g10 3 4; let g11 := g10 ∘ τ11; let τ12 := applySwap g11 2 3; let g12 := g11 ∘ τ12
  let σ : Fin 6 ≃ Fin 6 :=
    τ12.trans (τ11.trans (τ10.trans (τ9.trans (τ8.trans (τ7.trans (τ6.trans (τ5.trans (τ4.trans (τ3.trans (τ2.trans τ1))))))))))
  have h12_eq : ∀ k : Fin 6, g12 k = g (σ k) := fun k => rfl
  have hstep : ∀ (f : Fin 6 -> Nat) (i j : Fin 6) (τ : Fin 6 ≃ Fin 6) (f' : Fin 6 -> Nat), τ = applySwap f i j -> f' = f ∘ τ -> (cswap (f i) (f j)).1 = f' i /\ (cswap (f i) (f j)).2 = f' j := by intro f i j τ f' hτ hf'; subst hτ hf'; have := (happ f i j).2; exact ⟨congrArg Prod.fst this.symm, congrArg Prod.snd this.symm⟩
  have hsort_eq : sort6Pack (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) =
      (((((g12 0 * 64 + g12 1) * 64 + g12 2) * 64 + g12 3) * 64 + g12 4) * 64 + g12 5) := by
    unfold sort6Pack; dsimp only; rw [(hstep g 0 1 τ1 g1 rfl rfl).1, (hstep g 0 1 τ1 g1 rfl rfl).2]
    have h1_2 : g 2 = g1 2 := ((happ g 0 1).1 2 (by decide) (by decide)).symm
    have h1_3 : g 3 = g1 3 := ((happ g 0 1).1 3 (by decide) (by decide)).symm
    have h1_4 : g 4 = g1 4 := ((happ g 0 1).1 4 (by decide) (by decide)).symm
    have h1_5 : g 5 = g1 5 := ((happ g 0 1).1 5 (by decide) (by decide)).symm
    rw [h1_2, h1_3, (hstep g1 2 3 τ2 g2 rfl rfl).1, (hstep g1 2 3 τ2 g2 rfl rfl).2]
    have h2_0 : g1 0 = g2 0 := ((happ g1 2 3).1 0 (by decide) (by decide)).symm
    have h2_1 : g1 1 = g2 1 := ((happ g1 2 3).1 1 (by decide) (by decide)).symm
    have h2_4 : g1 4 = g2 4 := ((happ g1 2 3).1 4 (by decide) (by decide)).symm
    have h2_5 : g1 5 = g2 5 := ((happ g1 2 3).1 5 (by decide) (by decide)).symm
    rw [h1_4, h2_4, h1_5, h2_5, (hstep g2 4 5 τ3 g3 rfl rfl).1, (hstep g2 4 5 τ3 g3 rfl rfl).2]
    have h3_0 : g2 0 = g3 0 := ((happ g2 4 5).1 0 (by decide) (by decide)).symm
    have h3_1 : g2 1 = g3 1 := ((happ g2 4 5).1 1 (by decide) (by decide)).symm
    have h3_2 : g2 2 = g3 2 := ((happ g2 4 5).1 2 (by decide) (by decide)).symm
    have h3_3 : g2 3 = g3 3 := ((happ g2 4 5).1 3 (by decide) (by decide)).symm
    rw [h2_0, h3_0, h3_2, (hstep g3 0 2 τ4 g4 rfl rfl).1, (hstep g3 0 2 τ4 g4 rfl rfl).2]
    have h4_1 : g3 1 = g4 1 := ((happ g3 0 2).1 1 (by decide) (by decide)).symm
    have h4_3 : g3 3 = g4 3 := ((happ g3 0 2).1 3 (by decide) (by decide)).symm
    have h4_4 : g3 4 = g4 4 := ((happ g3 0 2).1 4 (by decide) (by decide)).symm
    have h4_5 : g3 5 = g4 5 := ((happ g3 0 2).1 5 (by decide) (by decide)).symm
    rw [h2_1, h3_1, h4_1, h3_3, h4_3, (hstep g4 1 3 τ5 g5 rfl rfl).1, (hstep g4 1 3 τ5 g5 rfl rfl).2]
    have h5_0 : g4 0 = g5 0 := ((happ g4 1 3).1 0 (by decide) (by decide)).symm
    have h5_2 : g4 2 = g5 2 := ((happ g4 1 3).1 2 (by decide) (by decide)).symm
    have h5_4 : g4 4 = g5 4 := ((happ g4 1 3).1 4 (by decide) (by decide)).symm
    have h5_5 : g4 5 = g5 5 := ((happ g4 1 3).1 5 (by decide) (by decide)).symm
    rw [h5_0, h4_4, h5_4, (hstep g5 0 4 τ6 g6 rfl rfl).1, (hstep g5 0 4 τ6 g6 rfl rfl).2]
    have h6_1 : g5 1 = g6 1 := ((happ g5 0 4).1 1 (by decide) (by decide)).symm
    have h6_2 : g5 2 = g6 2 := ((happ g5 0 4).1 2 (by decide) (by decide)).symm
    have h6_3 : g5 3 = g6 3 := ((happ g5 0 4).1 3 (by decide) (by decide)).symm
    have h6_5 : g5 5 = g6 5 := ((happ g5 0 4).1 5 (by decide) (by decide)).symm
    rw [h5_2, h6_2, (hstep g6 2 4 τ7 g7 rfl rfl).1, (hstep g6 2 4 τ7 g7 rfl rfl).2]
    have h7_0 : g6 0 = g7 0 := ((happ g6 2 4).1 0 (by decide) (by decide)).symm
    have h7_1 : g6 1 = g7 1 := ((happ g6 2 4).1 1 (by decide) (by decide)).symm
    have h7_3 : g6 3 = g7 3 := ((happ g6 2 4).1 3 (by decide) (by decide)).symm
    have h7_5 : g6 5 = g7 5 := ((happ g6 2 4).1 5 (by decide) (by decide)).symm
    rw [h6_1, h7_1, h4_5, h5_5, h6_5, h7_5, (hstep g7 1 5 τ8 g8 rfl rfl).1, (hstep g7 1 5 τ8 g8 rfl rfl).2]
    have h8_0 : g7 0 = g8 0 := ((happ g7 1 5).1 0 (by decide) (by decide)).symm
    have h8_2 : g7 2 = g8 2 := ((happ g7 1 5).1 2 (by decide) (by decide)).symm
    have h8_3 : g7 3 = g8 3 := ((happ g7 1 5).1 3 (by decide) (by decide)).symm
    have h8_4 : g7 4 = g8 4 := ((happ g7 1 5).1 4 (by decide) (by decide)).symm
    rw [h6_3, h7_3, h8_3, (hstep g8 3 5 τ9 g9 rfl rfl).1, (hstep g8 3 5 τ9 g9 rfl rfl).2]
    have h9_0 : g8 0 = g9 0 := ((happ g8 3 5).1 0 (by decide) (by decide)).symm
    have h9_1 : g8 1 = g9 1 := ((happ g8 3 5).1 1 (by decide) (by decide)).symm
    have h9_2 : g8 2 = g9 2 := ((happ g8 3 5).1 2 (by decide) (by decide)).symm
    have h9_4 : g8 4 = g9 4 := ((happ g8 3 5).1 4 (by decide) (by decide)).symm
    rw [h9_1, h8_2, h9_2, (hstep g9 1 2 τ10 g10 rfl rfl).1, (hstep g9 1 2 τ10 g10 rfl rfl).2]
    have h10_0 : g9 0 = g10 0 := ((happ g9 1 2).1 0 (by decide) (by decide)).symm
    have h10_3 : g9 3 = g10 3 := ((happ g9 1 2).1 3 (by decide) (by decide)).symm
    have h10_4 : g9 4 = g10 4 := ((happ g9 1 2).1 4 (by decide) (by decide)).symm
    have h10_5 : g9 5 = g10 5 := ((happ g9 1 2).1 5 (by decide) (by decide)).symm
    rw [h10_3, h8_4, h9_4, h10_4, (hstep g10 3 4 τ11 g11 rfl rfl).1, (hstep g10 3 4 τ11 g11 rfl rfl).2]
    have h11_0 : g10 0 = g11 0 := ((happ g10 3 4).1 0 (by decide) (by decide)).symm
    have h11_1 : g10 1 = g11 1 := ((happ g10 3 4).1 1 (by decide) (by decide)).symm
    have h11_2 : g10 2 = g11 2 := ((happ g10 3 4).1 2 (by decide) (by decide)).symm
    have h11_5 : g10 5 = g11 5 := ((happ g10 3 4).1 5 (by decide) (by decide)).symm
    rw [h11_2, (hstep g11 2 3 τ12 g12 rfl rfl).1, (hstep g11 2 3 τ12 g12 rfl rfl).2]
    have h12_0 : g11 0 = g12 0 := ((happ g11 2 3).1 0 (by decide) (by decide)).symm
    have h12_1 : g11 1 = g12 1 := ((happ g11 2 3).1 1 (by decide) (by decide)).symm
    have h12_4 : g11 4 = g12 4 := ((happ g11 2 3).1 4 (by decide) (by decide)).symm
    have h12_5 : g11 5 = g12 5 := ((happ g11 2 3).1 5 (by decide) (by decide)).symm
    rw [h7_0, h8_0, h9_0, h10_0, h11_0, h12_0, h11_1, h12_1, h12_4, h10_5, h11_5, h12_5]
  have hlt : ∀ k : Fin 6, g12 k < 64 := fun k => hg (σ k)
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := pack6_extract (hlt 0) (hlt 1) (hlt 2) (hlt 3) (hlt 4) (hlt 5)
  refine ⟨σ, fun c => ?_⟩
  rw [hsort_eq]
  fin_cases c
  . simpa [h12_eq 0] using e0
  . simpa [h12_eq 1] using e1
  . simpa [h12_eq 2] using e2
  . simpa [h12_eq 3] using e3
  . simpa [h12_eq 4] using e4
  . simpa [h12_eq 5] using e5
private lemma isChordlessCycle_rot {M : S} {A : Assign} {m : Nat} (hm : 3 ≤ m) {f : Fin m -> V} (hC : IsChordlessCycle M A m f) (r : Nat) : IsChordlessCycle M A m (fun k => f ⟨(k.val + r) % m, Nat.mod_lt _ (by omega)⟩) := by
  refine ⟨hC.1, ?_, fun k => hC.2.2.1 _, fun i j => ?_⟩
  . intro a b hab; have h := congrArg Fin.val (hC.2.1 hab); dsimp only at h; have ha := a.isLt; have hb := b.isLt; have hmod : (a.val + r) % m = (b.val + r) % m := h
    have hmod_cancel : ∀ x : Nat, ((x + r) % m + (m - r % m)) % m = x % m := fun x => by
      have hdiv := Nat.div_add_mod r m
      have hrm := Nat.mod_lt r (by omega : 0 < m)
      rw [Nat.mod_add_mod, show x + r + (m - r % m) = x + (r / m + 1) * m by
        rw [Nat.add_mul, one_mul, Nat.mul_comm (r / m) m]; omega, Nat.add_mul_mod_self_right]
    have heq : a.val % m = b.val % m := by have := congrArg (fun x => (x + (m - r % m)) % m) hmod; rw [hmod_cancel a.val, hmod_cancel b.val] at this; exact this
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq; exact Fin.ext heq
  . rw [hC.2.2.2]
    have hmod_cancel : ∀ x : Nat, ((x + r) % m + (m - r % m)) % m = x % m := fun x => by
      have hdiv := Nat.div_add_mod r m
      have hrm := Nat.mod_lt r (by omega : 0 < m)
      rw [Nat.mod_add_mod, show x + r + (m - r % m) = x + (r / m + 1) * m by
        rw [Nat.add_mul, one_mul, Nat.mul_comm (r / m) m]; omega, Nat.add_mul_mod_self_right]
    have hshift : ∀ a b : Fin m, (((a.val + r) % m + 1) % m = (b.val + r) % m) ↔ ((a.val + 1) % m = b.val) := by
      intro a b
      rw [Nat.mod_add_mod, show a.val + r + 1 = (a.val + 1) + r by omega]
      constructor
      . intro h; have := congrArg (fun x => (x + (m - r % m)) % m) h; rw [hmod_cancel (a.val + 1), hmod_cancel b.val, Nat.mod_eq_of_lt b.isLt] at this; exact this
      . intro h; rw [← h, Nat.mod_add_mod]
    dsimp only; rw [hshift i j, hshift j i]
private lemma isChordlessCycle_rev {M : S} {A : Assign} {m : Nat} (hm : 3 ≤ m) {f : Fin m -> V} (hC : IsChordlessCycle M A m f) : IsChordlessCycle M A m (fun k => f ⟨m - 1 - k.val, by omega⟩) := by
  refine ⟨hC.1, ?_, fun k => hC.2.2.1 _, fun i j => ?_⟩
  . intro a b hab; have h := congrArg Fin.val (hC.2.1 hab); dsimp only at h; have ha := a.isLt; have hb := b.isLt
    exact Fin.ext (by omega)
  . rw [hC.2.2.2]; dsimp only
    have hstep : ∀ a b : Fin m, ((m - 1 - a.val + 1) % m = m - 1 - b.val) ↔ ((b.val + 1) % m = a.val) := by
      intro a b; have ha := a.isLt; have hb := b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb_last : b.val + 1 = m
      . simp [ha0, hb_last, show (m - 1 + 1) % m = 0 by rw [show m - 1 + 1 = m by omega, Nat.mod_self]]
      . rw [ha0, show m - 1 - 0 + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
        omega
      . rw [Nat.mod_eq_of_lt (by omega : m - 1 - a.val + 1 < m), hb_last, Nat.mod_self]
        omega
      . rw [Nat.mod_eq_of_lt (by omega : m - 1 - a.val + 1 < m), Nat.mod_eq_of_lt (by omega : b.val + 1 < m)]
        omega
    rw [hstep i j, hstep j i, or_comm]
private lemma sigToU_testBit (packedSig rot k m j : Nat) (hj : j < 6) : (sigToU packedSig rot k m).testBit j = ((((packedSig >>> (6 * (5 - j))) &&& 0x3f) &&& (1 <<< ((k + rot) % m))) == 0) := by
  unfold sigToU; dsimp only; set src := (k + rot) % m
  have hgo : ∀ (n acc : Nat), (sigToU.go packedSig src n acc).testBit j =
      (acc.testBit j || (decide (j < n) && ((((packedSig >>> (6 * (5 - j))) &&& 0x3f) &&& (1 <<< src)) == 0))) := by
    intro n
    induction n with
    | zero => intro acc; simp [sigToU.go]
    | succ n ih =>
      intro acc; unfold sigToU.go; rw [ih]
      by_cases hj_eq : j = n
      . subst hj_eq
        split_ifs with h0
        . rw [Nat.testBit_or, tb1s]; simp [h0]
        . rw [Bool.eq_false_iff.mpr h0]; simp
      . have hlt_iff : (j < n + 1) ↔ (j < n) := by omega
        split_ifs with h0
        . rw [Nat.testBit_or, tb1s]; simp [Ne.symm hj_eq, hlt_iff]
        . simp [hlt_iff]
  rw [hgo 6 0, Nat.zero_testBit, Bool.false_or, decide_eq_true hj, Bool.true_and]
private lemma sigToU_lt (packedSig rot k m : Nat) : sigToU packedSig rot k m < 64 := by
  unfold sigToU; dsimp only
  have hgo : ∀ (n acc : Nat), n ≤ 6 -> acc < 64 -> sigToU.go packedSig ((k + rot) % m) n acc < 64 := by
    intro n
    induction n with
    | zero => intro acc _ h; exact h
    | succ n ih =>
      intro acc hn hacc; unfold sigToU.go; apply ih _ (by omega)
      split_ifs
      . refine ol64 hacc ?_
        rw [Nat.shiftLeft_eq, one_mul]
        exact (Nat.pow_le_pow_right (by omega) (by omega : n ≤ 5)).trans_lt (by decide)
      . exact hacc
  exact hgo 6 0 (le_refl 6) (by omega)
set_option maxHeartbeats 600000 in
private lemma mkBase_sound {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D -> phi2 M A ≤ phi2 M D)
    (hr6 : ∀ x, rdeg M A x ≤ 6)
    {m : Nat} (hno3 : 4 ≤ m -> ∀ g : Fin 3 -> V, ¬ IsChordlessCycle M A 3 g)
    (hm : 3 ≤ m /\ m ≤ 6) {f : Fin m -> V} (hC : IsChordlessCycle M A m f)
    (cmap : Fin 6 ≃ I) {sig rot : Nat}
    (hsig : ∀ (k : Fin m) (j : Fin 6), (((sig >>> (6 * (5 - j.val))) &&& 0x3f).testBit k.val) = decide (cmap j ∉ used c A (f k))) :
    ∃ vmap : Fin 12 ≃ V, Snd hL hM hc m hm vmap cmap A (mkBase m sig rot) := by
  let f' : Fin m -> V := fun k => f ⟨(k.val + rot) % m, Nat.mod_lt _ (by omega)⟩
  have hC' : IsChordlessCycle M A m f' := isChordlessCycle_rot (by omega) hC rot
  let Cset : Finset V := univ.image f'; let Wset : Finset V := univ \ Cset
  have hC_card : Cset.card = m := by rw [card_image_of_injective _ hC'.2.1, card_univ, Fintype.card_fin]
  have hW_card : Wset.card = 12 - m := by
    have := card_sdiff_of_subset (subset_univ Cset)
    have h12 : (univ : Finset V).card = 12 := by simp
    change Wset.card = _ at this; omega
  let N0 : Finset V := nb (remaining M A) (f' ⟨0, by omega⟩) ∩ Wset
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hN0_card : N0.card = 4 := by
    have htot : (nb (remaining M A) (f' ⟨0, by omega⟩)).card = 6 := by rw [nb_card hrem2, ← rdeg, hC'.2.2.1 ⟨0, by omega⟩]
    have hdisj : Disjoint (nb (remaining M A) (f' ⟨0, by omega⟩) ∩ Cset) N0 := by rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hun : (nb (remaining M A) (f' ⟨0, by omega⟩) ∩ Cset) ∪ N0 = nb (remaining M A) (f' ⟨0, by omega⟩) := by ext x; simp [N0, Wset]; tauto
    have hadd := card_union_of_disjoint hdisj
    rw [hun, htot, rem_deg_in_cycle hC' ⟨0, by omega⟩] at hadd; omega
  let Wrest : Finset V := Wset \ N0; have hN0_sub : N0 ⊆ Wset := inter_subset_right
  have hWrest_card : Wrest.card = 12 - (m + 4) := by have := card_sdiff_of_subset hN0_sub; change Wrest.card = _ at this; omega
  let eN0 : Fin 4 ≃ N0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hN0_card])).symm
  let eWr : Fin (12 - (m + 4)) ≃ Wrest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWrest_card])).symm
  let vmapFun : Fin 12 -> V := fun i =>
    if hi : i.val < m then f' ⟨i.val, hi⟩
    else if hi2 : i.val < m + 4 then (eN0 ⟨i.val - m, by omega⟩).1
    else (eWr ⟨i.val - (m + 4), by omega⟩).1
  have hvmap_inj : Function.Injective vmapFun := by
    intro a b hab; dsimp only [vmapFun] at hab
    by_cases ha1 : a.val < m <;> by_cases hb1 : b.val < m
    . rw [dif_pos ha1, dif_pos hb1] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (hC'.2.1 hab))
    . rw [dif_pos ha1, dif_neg hb1] at hab; have h1 : f' ⟨a.val, ha1⟩ ∈ Cset := mem_image.mpr ⟨_, mem_univ _, rfl⟩
      by_cases hb2 : b.val < m + 4
      . rw [dif_pos hb2] at hab
        have h2 : (eN0 ⟨b.val - m, by omega⟩).1 ∈ Wset := hN0_sub (eN0 _).2
        rw [← hab] at h2; exact ((mem_sdiff.mp h2).2 h1).elim
      . rw [dif_neg hb2] at hab
        have h2 : (eWr ⟨b.val - (m + 4), by omega⟩).1 ∈ Wset := (mem_sdiff.mp (eWr _).2).1
        rw [← hab] at h2; exact ((mem_sdiff.mp h2).2 h1).elim
    . rw [dif_neg ha1, dif_pos hb1] at hab; have h1 : f' ⟨b.val, hb1⟩ ∈ Cset := mem_image.mpr ⟨_, mem_univ _, rfl⟩
      by_cases ha2 : a.val < m + 4
      . rw [dif_pos ha2] at hab
        have h2 : (eN0 ⟨a.val - m, by omega⟩).1 ∈ Wset := hN0_sub (eN0 _).2
        rw [hab] at h2; exact ((mem_sdiff.mp h2).2 h1).elim
      . rw [dif_neg ha2] at hab
        have h2 : (eWr ⟨a.val - (m + 4), by omega⟩).1 ∈ Wset := (mem_sdiff.mp (eWr _).2).1
        rw [hab] at h2; exact ((mem_sdiff.mp h2).2 h1).elim
    . rw [dif_neg ha1, dif_neg hb1] at hab
      by_cases ha2 : a.val < m + 4 <;> by_cases hb2 : b.val < m + 4
      . rw [dif_pos ha2, dif_pos hb2] at hab; have := congrArg Fin.val (eN0.injective (Subtype.ext hab))
        dsimp only at this; exact Fin.ext (by omega)
      . rw [dif_pos ha2, dif_neg hb2] at hab
        have h1 : (eN0 ⟨a.val - m, by omega⟩).1 ∈ N0 := (eN0 _).2
        have h2 : (eWr ⟨b.val - (m + 4), by omega⟩).1 ∉ N0 := (mem_sdiff.mp (eWr _).2).2
        exact (h2 (hab ▸ h1)).elim
      . rw [dif_neg ha2, dif_pos hb2] at hab
        have h1 : (eN0 ⟨b.val - m, by omega⟩).1 ∈ N0 := (eN0 _).2
        have h2 : (eWr ⟨a.val - (m + 4), by omega⟩).1 ∉ N0 := (mem_sdiff.mp (eWr _).2).2
        exact (h2 (hab.symm ▸ h1)).elim
      . rw [dif_neg ha2, dif_neg hb2] at hab; have := congrArg Fin.val (eWr.injective (Subtype.ext hab))
        dsimp only at this; exact Fin.ext (by omega)
  let vmap : Fin 12 ≃ V := Equiv.ofBijective vmapFun (Finite.injective_iff_bijective.mp hvmap_inj)
  have hvmap_C : ∀ (k : Fin 12) (hk : k.val < m), vmap k = f' ⟨k.val, hk⟩ := fun k hk => by change vmapFun k = _; simp only [vmapFun, hk, ↓reduceDIte]
  have hvmap_N0 : ∀ (k : Fin 12), m ≤ k.val -> k.val < m + 4 -> vmap k ∈ N0 := fun k h1 h2 => by change vmapFun k ∈ N0; simp only [vmapFun, Nat.not_lt.mpr h1, h2, ↓reduceDIte]; exact (eN0 _).2
  have hvmap_W : ∀ (w : Fin 12), m ≤ w.val -> vmap w ∈ Wset := fun w hw => by
    change vmapFun w ∈ Wset; simp only [vmapFun, Nat.not_lt.mpr hw, ↓reduceDIte]
    split_ifs
    . exact hN0_sub (eN0 _).2
    . exact (mem_sdiff.mp (eWr _).2).1
  have hdiag : ∀ (n acc : Nat) (u v : Fin 12), n ≤ 12 -> (get12 (mkBase.diag n acc) u.val).testBit v.val =
      ((get12 acc u.val).testBit v.val || decide (u.val < n /\ u.val = v.val)) := by
    intro n
    induction n with
    | zero => intro acc u v _; simp [mkBase.diag]
    | succ n ih =>
      intro acc u v hn
      unfold mkBase.diag; rw [ih _ u v (by omega)]
      have htb : (get12 (acc ||| (1 <<< (n * 12 + n))) u.val).testBit v.val =
          ((get12 acc u.val).testBit v.val || decide (u.val = n /\ v.val = n)) := by
        rw [testBit_get12, if_pos v.isLt, Nat.testBit_or, tb1s, testBit_get12, if_pos v.isLt]
        congr 1; simp only [decide_eq_decide]
        have hu := u.isLt; have hv := v.isLt; omega
      rw [htb, Bool.or_assoc]; congr 1
      by_cases h1 : u.val = n <;> by_cases h2 : v.val = n <;> by_cases h3 : u.val < n <;>
        by_cases h4 : u.val = v.val <;> simp [h1, h2, h3, h4] <;> omega
  have hcyc_go : ∀ (ni ry rn : Nat) (u v : Fin 12), ni ≤ m -> (get12 (mkBase.cycEdges m ni ry rn).1 u.val).testBit v.val =
      ((get12 ry u.val).testBit v.val || decide (u.val < m /\ v.val < m /\ (u.val < ni \/ v.val < ni) /\ ((u.val + 1) % m = v.val \/ (v.val + 1) % m = u.val))) /\
      (get12 (mkBase.cycEdges m ni ry rn).2 u.val).testBit v.val =
      ((get12 rn u.val).testBit v.val || decide (u.val < m /\ v.val < m /\ u.val ≠ v.val /\ (u.val < ni \/ v.val < ni) /\ ¬ ((u.val + 1) % m = v.val \/ (v.val + 1) % m = u.val))) := by
    intro ni
    induction ni with
    | zero => intro ry rn u v _; simp [mkBase.cycEdges]
    | succ ni ih =>
      intro ry rn u v hni; unfold mkBase.cycEdges; dsimp only
      have hinner : ∀ (nj ry' rn' : Nat), nj ≤ m -> (get12 (mkBase.cycEdges.inner m ni nj ry' rn').1 u.val).testBit v.val =
          ((get12 ry' u.val).testBit v.val || decide (u.val < m /\ v.val < m /\ ((u.val = ni /\ ni < v.val /\ v.val < nj) \/ (v.val = ni /\ ni < u.val /\ u.val < nj)) /\ ((u.val + 1) % m = v.val \/ (v.val + 1) % m = u.val))) /\
          (get12 (mkBase.cycEdges.inner m ni nj ry' rn').2 u.val).testBit v.val =
          ((get12 rn' u.val).testBit v.val || decide (u.val < m /\ v.val < m /\ ((u.val = ni /\ ni < v.val /\ v.val < nj) \/ (v.val = ni /\ ni < u.val /\ u.val < nj)) /\ ¬ ((u.val + 1) % m = v.val \/ (v.val + 1) % m = u.val))) := by
        intro nj
        induction nj with
        | zero => intro ry' rn' _; simp [mkBase.cycEdges.inner]
        | succ nj ihj =>
          intro ry' rn' hnj; unfold mkBase.cycEdges.inner
          by_cases hle : nj ≤ ni
          . rw [if_pos hle]
            obtain ⟨h1, h2⟩ := ihj ry' rn' (by omega)
            refine ⟨?_, ?_⟩
            . rw [h1]; congr 1; simp only [decide_eq_decide]; constructor <;> omega
            . rw [h2]; congr 1; simp only [decide_eq_decide]; constructor <;> omega
          . rw [if_neg hle]
            have hni12 : ni < 12 := by omega
            have hnj12 : nj < 12 := by omega
            by_cases hadj : ((ni + 1) % m == nj || (nj + 1) % m == ni) = true
            . rw [if_pos hadj]
              have hadj' : (ni + 1) % m = nj \/ (nj + 1) % m = ni := by simpa [Bool.or_eq_true, beq_iff_eq] using hadj
              obtain ⟨h1, h2⟩ := ihj (or12 ry' ni nj) rn' (by omega)
              refine ⟨?_, ?_⟩
              . rw [h1, tb12 hni12 hnj12 u.isLt v.isLt, Bool.or_assoc]; congr 1; rw [← Bool.decide_or, ← Bool.decide_or]; simp only [decide_eq_decide]
                constructor
                . rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hu, hv, hor, ha⟩)
                  . exact ⟨by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, hadj'⟩
                  . exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega, by omega⟩, hadj'.symm⟩
                  . exact ⟨hu, hv, by rcases hor with h | h <;> [exact Or.inl ⟨h.1, h.2.1, by omega⟩; exact Or.inr ⟨h.1, h.2.1, by omega⟩], ha⟩
                . rintro ⟨hu, hv, (⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩), ha⟩
                  . by_cases hvj : v.val = nj
                    . exact Or.inl (Or.inl ⟨rfl, hvj⟩)
                    . exact Or.inr ⟨hu, hv, Or.inl ⟨rfl, h1', by omega⟩, ha⟩
                  . by_cases huj : u.val = nj
                    . exact Or.inl (Or.inr ⟨huj, rfl⟩)
                    . exact Or.inr ⟨hu, hv, Or.inr ⟨rfl, h1', by omega⟩, ha⟩
              . rw [h2]; congr 1; simp only [decide_eq_decide]
                constructor
                . rintro ⟨hu, hv, hor, hna⟩
                  exact ⟨hu, hv, by rcases hor with h | h <;> [exact Or.inl ⟨h.1, h.2.1, by omega⟩; exact Or.inr ⟨h.1, h.2.1, by omega⟩], hna⟩
                . rintro ⟨hu, hv, (⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩), hna⟩
                  . have hvne : v.val ≠ nj := fun h => hna (h ▸ hadj')
                    exact ⟨hu, hv, Or.inl ⟨rfl, h1', by omega⟩, hna⟩
                  . have hune : u.val ≠ nj := fun h => hna (h ▸ hadj'.symm)
                    exact ⟨hu, hv, Or.inr ⟨rfl, h1', by omega⟩, hna⟩
            . rw [if_neg hadj]
              have hna' : ¬ ((ni + 1) % m = nj \/ (nj + 1) % m = ni) := by simpa [Bool.or_eq_true, beq_iff_eq] using hadj
              obtain ⟨h1, h2⟩ := ihj ry' (or12 rn' ni nj) (by omega)
              refine ⟨?_, ?_⟩
              . rw [h1]; congr 1; simp only [decide_eq_decide]
                constructor
                . rintro ⟨hu, hv, hor, ha⟩
                  exact ⟨hu, hv, by rcases hor with h | h <;> [exact Or.inl ⟨h.1, h.2.1, by omega⟩; exact Or.inr ⟨h.1, h.2.1, by omega⟩], ha⟩
                . rintro ⟨hu, hv, (⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩), ha⟩
                  . have hvne : v.val ≠ nj := fun h => hna' (h ▸ ha)
                    exact ⟨hu, hv, Or.inl ⟨rfl, h1', by omega⟩, ha⟩
                  . have hune : u.val ≠ nj := fun h => hna' (h ▸ ha.symm)
                    exact ⟨hu, hv, Or.inr ⟨rfl, h1', by omega⟩, ha⟩
              . rw [h2, tb12 hni12 hnj12 u.isLt v.isLt, Bool.or_assoc]; congr 1; rw [← Bool.decide_or, ← Bool.decide_or]; simp only [decide_eq_decide]
                constructor
                . rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hu, hv, hor, hna⟩)
                  . exact ⟨by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, hna'⟩
                  . exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega, by omega⟩, fun h => hna' h.symm⟩
                  . exact ⟨hu, hv, by rcases hor with h | h <;> [exact Or.inl ⟨h.1, h.2.1, by omega⟩; exact Or.inr ⟨h.1, h.2.1, by omega⟩], hna⟩
                . rintro ⟨hu, hv, (⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩), hna⟩
                  . by_cases hvj : v.val = nj
                    . exact Or.inl (Or.inl ⟨rfl, hvj⟩)
                    . exact Or.inr ⟨hu, hv, Or.inl ⟨rfl, h1', by omega⟩, hna⟩
                  . by_cases huj : u.val = nj
                    . exact Or.inl (Or.inr ⟨huj, rfl⟩)
                    . exact Or.inr ⟨hu, hv, Or.inr ⟨rfl, h1', by omega⟩, hna⟩
      obtain ⟨h1, h2⟩ := ih (mkBase.cycEdges.inner m ni m ry rn).1 (mkBase.cycEdges.inner m ni m ry rn).2 u v (by omega)
      obtain ⟨hi1, hi2⟩ := hinner m ry rn (le_refl m)
      refine ⟨?_, ?_⟩
      . rw [h1, hi1, Bool.or_assoc]; congr 1; rw [← Bool.decide_or]; simp only [decide_eq_decide]
        constructor
        . rintro (⟨hu, hv, hor, ha⟩ | ⟨hu, hv, hor, ha⟩) <;> refine ⟨hu, hv, ?_, ha⟩ <;> omega
        . rintro ⟨hu, hv, hor, ha⟩
          by_cases hlt : u.val < ni \/ v.val < ni
          . exact Or.inr ⟨hu, hv, hlt, ha⟩
          . have hne : u.val ≠ v.val := by intro heq; rw [heq] at ha; have hmod : (v.val + 1) % m = v.val := ha.elim id id; exact (Nat.lt_or_ge (v.val + 1) m).elim (fun hlt' => by rw [Nat.mod_eq_of_lt hlt'] at hmod; omega) (fun hge' => by have hv1 : v.val + 1 = m := (by omega); rw [hv1, Nat.mod_self] at hmod; omega)
            left; refine ⟨hu, hv, ?_, ha⟩; omega
      . rw [h2, hi2, Bool.or_assoc]; congr 1; rw [← Bool.decide_or]; simp only [decide_eq_decide]
        constructor
        . rintro (⟨hu, hv, hor, hna⟩ | ⟨hu, hv, hne, hor, hna⟩) <;> refine ⟨hu, hv, ?_, ?_, hna⟩ <;> omega
        . rintro ⟨hu, hv, hne, hor, hna⟩
          by_cases hlt : u.val < ni \/ v.val < ni
          . exact Or.inr ⟨hu, hv, hne, hlt, hna⟩
          . left; refine ⟨hu, hv, ?_, hna⟩; omega
  have hsetUs : ∀ (n uy un rl : Nat), n ≤ m -> (∀ (v : Fin 12) (j : Fin 6), (get6 (mkBase.setUs m sig rot n uy un rl).1 v.val).testBit j.val = ((get6 uy v.val).testBit j.val || (decide (v.val < n) && (sigToU sig rot v.val m).testBit j.val))) /\ (∀ (v : Fin 12) (j : Fin 6), (get6 (mkBase.setUs m sig rot n uy un rl).2.1 v.val).testBit j.val = ((get6 un v.val).testBit j.val || (decide (v.val < n) && !(sigToU sig rot v.val m).testBit j.val))) /\ (∀ v : Fin 12,
        get3 (mkBase.setUs m sig rot n uy un rl).2.2 v.val =
          if v.val < n then 6 else get3 rl v.val) := by
    intro n
    induction n with
    | zero => intro uy un rl _; exact ⟨fun _ _ => by simp [mkBase.setUs], fun _ _ => by simp [mkBase.setUs], fun _ => by simp [mkBase.setUs]⟩
    | succ n ih =>
      intro uy un rl hn; unfold mkBase.setUs; dsimp only
      obtain ⟨h1, h2, h3⟩ := ih (or6 uy n (sigToU sig rot n m)) (or6 un n (0x3f - sigToU sig rot n m)) (set3 rl n 6) (by omega)
      have hn12 : n < 12 := by omega
      refine ⟨fun v j => ?_, fun v j => ?_, fun v => ?_⟩
      . rw [h1 v j, tb6 hn12 v.isLt j.isLt]
        by_cases hvn : v.val = n
        . rw [hvn]; simp
        . have : (v.val < n + 1) ↔ (v.val < n) := by omega
          simp [hvn, this]
      . rw [h2 v j, tb6 hn12 v.isLt j.isLt]
        by_cases hvn : v.val = n
        . rw [hvn]; simp [tbc6 (sigToU_lt sig rot n m) j.isLt]
        . have : (v.val < n + 1) ↔ (v.val < n) := by omega
          simp [hvn, this]
      . rw [h3 v, get3_set3 hn12 v.isLt]
        by_cases hvn : v.val = n
        . rw [hvn]; simp
        . by_cases hlt : v.val < n
          . simp [hlt, show v.val < n + 1 by omega]
          . simp [hvn, hlt, show ¬(v.val < n + 1) by omega]
  have hall6 : ∀ (n acc : Nat) (v : Fin 12), n ≤ 12 -> get3 (mkBase.all6 n acc) v.val = if v.val < n then 6 else get3 acc v.val := by
    intro n
    induction n with
    | zero => intro acc v _; simp [mkBase.all6]
    | succ n ih =>
      intro acc v hn; unfold mkBase.all6; rw [ih _ v (by omega), get3_set3 (by omega) v.isLt]
      by_cases hvn : v.val = n
      . rw [hvn]; simp [show n < n + 1 by omega]
      . by_cases hlt : v.val < n
        . simp [hlt, show v.val < n + 1 by omega]
        . simp [hvn, hlt, show ¬(v.val < n + 1) by omega]
  refine ⟨vmap, ?_⟩
  have hcyc_full := hcyc_go m 0 (mkBase.diag 12 0); have hsu := hsetUs m 0 0 0 (le_refl m)
  have hmk_rYes : (mkBase m sig rot).rYes =
      or12 (or12 (or12 (or12 (mkBase.cycEdges m m 0 (mkBase.diag 12 0)).1 0 m) 0 (m + 1)) 0 (m + 2)) 0 (m + 3) := rfl
  have hmk_rNo : (mkBase m sig rot).rNo = (mkBase.cycEdges m m 0 (mkBase.diag 12 0)).2 := rfl; have hmk_uYes : (mkBase m sig rot).uYes = (mkBase.setUs m sig rot m 0 0 0).1 := rfl; have hmk_uNo : (mkBase m sig rot).uNo = (mkBase.setUs m sig rot m 0 0 0).2.1 := rfl; have hmk_rdLo : (mkBase m sig rot).rdLo = (mkBase.setUs m sig rot m 0 0 0).2.2 := rfl; have hmk_rdHi : (mkBase m sig rot).rdHi = mkBase.all6 12 0 := rfl
  refine
    { hA := hA
      hmin2 := hmin2
      hr6 := hr6
      hno3 := hno3
      hs_m := rfl
      hrYes := fun u v huv => by
        rw [hmk_rYes, tb12 (by omega) (by omega) u.isLt v.isLt, tb12 (by omega) (by omega) u.isLt v.isLt, tb12 (by omega) (by omega) u.isLt v.isLt, tb12 (by omega) (by omega) u.isLt v.isLt, (hcyc_full u v (le_refl m)).1] at huv
        simp only [get12, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at huv
        rcases huv with ((((⟨hu, hv, _, hadj⟩ | (⟨hu0, hvm⟩ | ⟨hum, hv0⟩)) | (⟨hu0, hvm⟩ | ⟨hum, hv0⟩)) | (⟨hu0, hvm⟩ | ⟨hum, hv0⟩)) | (⟨hu0, hvm⟩ | ⟨hum, hv0⟩))
        . rw [hvmap_C u hu, hvmap_C v hv]; exact (hC'.2.2.2 ⟨u.val, hu⟩ ⟨v.val, hv⟩).mpr hadj
        . rw [hvmap_C u (by omega)]; have hN := hvmap_N0 v (by omega) (by omega)
          have h0 : (⟨u.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hu0
          rw [h0]; exact mem_nb.mp (mem_inter.mp hN).1
        . rw [hvmap_C v (by omega)]; have hN := hvmap_N0 u (by omega) (by omega)
          have h0 : (⟨v.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hv0
          rw [h0, Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hN).1
        . rw [hvmap_C u (by omega)]; have hN := hvmap_N0 v (by omega) (by omega)
          have h0 : (⟨u.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hu0
          rw [h0]; exact mem_nb.mp (mem_inter.mp hN).1
        . rw [hvmap_C v (by omega)]; have hN := hvmap_N0 u (by omega) (by omega)
          have h0 : (⟨v.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hv0
          rw [h0, Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hN).1
        . rw [hvmap_C u (by omega)]; have hN := hvmap_N0 v (by omega) (by omega)
          have h0 : (⟨u.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hu0
          rw [h0]; exact mem_nb.mp (mem_inter.mp hN).1
        . rw [hvmap_C v (by omega)]; have hN := hvmap_N0 u (by omega) (by omega)
          have h0 : (⟨v.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hv0
          rw [h0, Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hN).1
        . rw [hvmap_C u (by omega)]; have hN := hvmap_N0 v (by omega) (by omega)
          have h0 : (⟨u.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hu0
          rw [h0]; exact mem_nb.mp (mem_inter.mp hN).1
        . rw [hvmap_C v (by omega)]; have hN := hvmap_N0 u (by omega) (by omega)
          have h0 : (⟨v.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hv0
          rw [h0, Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hN).1
      hrNo := fun u v huv => by
        rw [hmk_rNo, (hcyc_full u v (le_refl m)).2, hdiag 12 0 u v (le_refl 12)] at huv; simp only [get12, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at huv
        rcases huv with ⟨_, heq⟩ | ⟨hu, hv, _, _, hna⟩
        . have : u = v := Fin.ext heq; subst this
          exact fun h => mem_pair_ne (mem_sdiff.mp h).1 rfl
        . rw [hvmap_C u hu, hvmap_C v hv]; intro hr; exact hna ((hC'.2.2.2 ⟨u.val, hu⟩ ⟨v.val, hv⟩).mp hr)
      hrYes_sym := fun u v => by
        rw [hmk_rYes, tb12 (by omega) (by omega) u.isLt v.isLt, tb12 (by omega) (by omega) v.isLt u.isLt, tb12 (by omega) (by omega) u.isLt v.isLt, tb12 (by omega) (by omega) v.isLt u.isLt, tb12 (by omega) (by omega) u.isLt v.isLt, tb12 (by omega) (by omega) v.isLt u.isLt, tb12 (by omega) (by omega) u.isLt v.isLt, tb12 (by omega) (by omega) v.isLt u.isLt,
            (hcyc_full u v (le_refl m)).1, (hcyc_full v u (le_refl m)).1]
        have hswap : ∀ a b : Nat, (decide (u.val = a /\ v.val = b) || decide (u.val = b /\ v.val = a)) =
            (decide (v.val = a /\ u.val = b) || decide (v.val = b /\ u.val = a)) := fun a b => by
          rw [Bool.or_comm]; congr 1 <;> simp only [decide_eq_decide] <;> exact and_comm
        have hcycsym : decide (u.val < m /\ v.val < m /\ (u.val < m \/ v.val < m) /\ ((u.val + 1) % m = v.val \/ (v.val + 1) % m = u.val)) =
            decide (v.val < m /\ u.val < m /\ (v.val < m \/ u.val < m) /\ ((v.val + 1) % m = u.val \/ (u.val + 1) % m = v.val)) := by
          simp only [decide_eq_decide]
          exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, h4.symm⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, h4.symm⟩⟩
        simp only [get12, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or, hcycsym, hswap]
      hrNo_sym := fun u v => by
        rw [hmk_rNo, (hcyc_full u v (le_refl m)).2, (hcyc_full v u (le_refl m)).2, hdiag 12 0 u v (le_refl 12), hdiag 12 0 v u (le_refl 12)]
        have h1 : decide (u.val < 12 /\ u.val = v.val) = decide (v.val < 12 /\ v.val = u.val) := by simp only [decide_eq_decide]; exact ⟨fun ⟨_, h⟩ => ⟨v.isLt, h.symm⟩, fun ⟨_, h⟩ => ⟨u.isLt, h.symm⟩⟩
        have h2 : decide (u.val < m /\ v.val < m /\ u.val ≠ v.val /\ (u.val < m \/ v.val < m) /\ ¬((u.val + 1) % m = v.val \/ (v.val + 1) % m = u.val)) =
            decide (v.val < m /\ u.val < m /\ v.val ≠ u.val /\ (v.val < m \/ u.val < m) /\ ¬((v.val + 1) % m = u.val \/ (u.val + 1) % m = v.val)) := by
          simp only [decide_eq_decide]
          exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h3.symm, h4.symm, fun h => h5 h.symm⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h3.symm, h4.symm, fun h => h5 h.symm⟩⟩
        simp only [get12, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or, h1, h2]
      hrNo_diag := fun v => by rw [hmk_rNo, (hcyc_full v v (le_refl m)).2, hdiag 12 0 v v (le_refl 12)]; simp [v.isLt]
      huYes := fun v j hvj => by
        rw [hmk_uYes, hsu.1 v j] at hvj; simp only [get6, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hvj; obtain ⟨hvm, htb⟩ := hvj; rw [sigToU_testBit sig rot v.val m j.val j.isLt, beq_iff_eq] at htb
        have htb0 : (((sig >>> (6 * (5 - j.val))) &&& 0x3f).testBit ((v.val + rot) % m)) = false := by rw [← bzs, htb]; rfl
        have hs0 := hsig ⟨(v.val + rot) % m, Nat.mod_lt _ (by omega)⟩ j
        rw [htb0] at hs0; rw [hvmap_C v hvm]; exact Classical.not_not.mp (of_decide_eq_false hs0.symm)
      huNo := fun v j hvj => by
        rw [hmk_uNo, hsu.2.1 v j] at hvj; simp only [get6, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hvj; obtain ⟨hvm, htb⟩ := hvj; rw [sigToU_testBit sig rot v.val m j.val j.isLt, beq_eq_false_iff_ne] at htb
        have htb1 : (((sig >>> (6 * (5 - j.val))) &&& 0x3f).testBit ((v.val + rot) % m)) = true := by rw [← bzs]; exact bne_iff_ne.mpr htb
        have hs0 := hsig ⟨(v.val + rot) % m, Nat.mod_lt _ (by omega)⟩ j
        rw [htb1] at hs0; rw [hvmap_C v hvm]; exact of_decide_eq_true hs0.symm
      hrdLo := fun v => by
        rw [hmk_rdLo, hsu.2.2 v]
        split_ifs with hvm
        . rw [hvmap_C v hvm, hC'.2.2.1 ⟨v.val, hvm⟩]
        . simp [get3]
      hrdHi := fun v => by rw [hmk_rdHi, hall6 12 0 v (le_refl 12), if_pos v.isLt]; exact hr6 (vmap v)
      haMask := fun _ _ h => by simp [mkBase, get6] at h
      hrdHi_le6 := fun v => by rw [hmk_rdHi, hall6 12 0 v (le_refl 12), if_pos v.isLt]
      haNo := fun _ _ h => by simp [mkBase, get6] at h
      haForb := fun _ _ h => by simp [mkBase, get12] at h
      haForb_sym := fun _ _ => by simp [mkBase, get12]
      haMask_edge := fun _ _ h => by simp [mkBase, get6] at h
      haEdges_nodup := List.nodup_nil
      haNbr := fun _ _ h => by simp [mkBase, get12] at h
      haNbr_aMask := fun _ _ h => by simp [mkBase, get12] at h
      haNbr_sym := fun _ _ => by simp [mkBase, get12]
      hacCnt_eq := fun _ => by simp [mkBase, get3, get6, popc6]
      hcap8 := fun _ h => by simp [mkBase] at h
      haEdges := fun _ h => nomatch h
      hcyc_edge := fun k hk => by
        have hk1 : (k.val + 1) % m < m := Nat.mod_lt _ (by omega)
        rw [hvmap_C k hk, hvmap_C ⟨(k.val + 1) % m, by omega⟩ hk1]
        exact (hC'.2.2.2 ⟨k.val, hk⟩ ⟨(k.val + 1) % m, hk1⟩).mpr (Or.inl rfl)
      hcyc_rdeg := fun k hk => by rw [hvmap_C k hk]; exact hC'.2.2.1 ⟨k.val, hk⟩
      hcyc_out := by
        have hco := cycle_out_edges_eq hC'
        have hbij : ∑ w ∈ (univ : Finset (Fin 12)).filter (fun w => m ≤ w.val), ((univ : Finset (Fin 12)).filter fun k => k.val < m /\ ({vmap w, vmap k} : B) ∈ remaining M A).card =
            ∑ w ∈ Wset, (nb (remaining M A) w ∩ Cset).card := by
          refine sum_bij (fun w _ => vmap w) (fun w hw => hvmap_W w (mem_filter.mp hw).2)
            (fun _ _ _ _ h => vmap.injective h) ?_ ?_
          . intro x hx
            refine ⟨vmap.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩, vmap.apply_symm_apply x⟩
            by_contra! hlt
            have h1 : vmap (vmap.symm x) = f' ⟨(vmap.symm x).val, hlt⟩ := hvmap_C _ hlt; rw [vmap.apply_symm_apply] at h1; exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨_, mem_univ _, h1.symm⟩)
          . intro w _
            refine card_bij (fun k _ => vmap k) ?_ (fun _ _ _ _ h => vmap.injective h) ?_
            . intro k hk; obtain ⟨hkm, hr⟩ := (mem_filter.mp hk).2
              exact mem_inter.mpr ⟨mem_nb.mpr hr, by rw [hvmap_C k hkm]; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩
            . intro y hy; obtain ⟨hynb, hyC⟩ := mem_inter.mp hy; obtain ⟨k, _, rfl⟩ := mem_image.mp hyC
              refine ⟨⟨k.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, k.isLt, ?_⟩, hvmap_C ⟨k.val, by omega⟩ k.isLt⟩
              rw [hvmap_C ⟨k.val, by omega⟩ k.isLt]; exact mem_nb.mp hynb
        exact hbij.trans hco }
private lemma goTails6_mem {f : Ind6 -> List Ind6 -> Bool} : ∀ (L : List Ind6), goTails6 f L = true -> ∀ (i : Nat) (hi : i < L.length), f L[i] (L.drop (i + 1)) = true := by
  intro L; induction L with
  | nil => intro _ i hi; simp at hi
  | cons x xs ih =>
    intro h i hi; unfold goTails6 at h; rw [Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by simpa using hi)
private lemma exists_sorted_idx {α : Type*} (L : List α) (g : Fin 6 -> α) (hg : ∀ j : Fin 6, ∃ i : Fin L.length, g j = L[i.val]'i.isLt) : ∃ (σ : Fin 6 ≃ Fin 6) (idx : Fin 6 -> Fin L.length), (∀ a b : Fin 6, a.val < b.val -> (idx a).val ≤ (idx b).val) /\ (∀ k : Fin 6, g (σ k) = L[(idx k).val]'(idx k).isLt) := by
  let idxOf : Fin 6 -> Fin L.length := fun j => Classical.choose (hg j)
  have hidxOf : ∀ j : Fin 6, g j = L[(idxOf j).val]'(idxOf j).isLt := fun j => Classical.choose_spec (hg j)
  let vals : List (Fin 6) := [0, 1, 2, 3, 4, 5]; let sorted : List (Fin 6) := vals.mergeSort (fun a b => (idxOf a).val ≤ (idxOf b).val); have hperm : sorted.Perm vals := List.mergeSort_perm vals _; have hlen : sorted.length = 6 := hperm.length_eq
  have hnodup : sorted.Nodup := hperm.nodup_iff.mpr (by decide)
  have hpw : sorted.Pairwise (fun a b => decide ((idxOf a).val ≤ (idxOf b).val) = true) :=
    List.pairwise_mergeSort (le := fun a b => decide ((idxOf a).val ≤ (idxOf b).val)) (l := vals)
      (trans := fun _ _ _ h1 h2 => decide_eq_true (Nat.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (total := fun a b => by
        by_cases h : (idxOf a).val ≤ (idxOf b).val
        . exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
        . exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (by omega))))
  let f : Fin 6 -> Fin 6 := fun k => sorted[k.val]'(by omega)
  have hfinj : Function.Injective f := by intro a b hab; have h1 := (List.Nodup.getElem_inj_iff hnodup).mp hab; exact Fin.ext h1
  let σ : Fin 6 ≃ Fin 6 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  let idx : Fin 6 -> Fin L.length := fun k => idxOf (sorted[k.val]'(by omega))
  refine ⟨σ, idx, fun a b hab => ?_, fun k => ?_⟩
  . exact of_decide_eq_true (List.pairwise_iff_getElem.mp hpw a.val b.val (by omega) (by omega) hab)
  . exact hidxOf _
private lemma hasAnyRot_extract {M : S} {A : Assign} {c : Paint M 6}
    {m : Nat} (hm : 3 ≤ m /\ m ≤ 6)
    (cmap : Fin 6 ≃ I) (tree : SigTree) (rotFn : Nat -> Nat)
    (hrot_lt : ∀ x < 2 ^ m, rotFn x < 2 ^ m)
    (hrot_tb : ∀ x < 2 ^ m, ∀ k : Fin m, (rotFn x).testBit k.val = x.testBit ((k.val + 1) % m)) :
    ∀ (r : Nat) (f0 : Fin m -> V), IsChordlessCycle M A m f0 -> ∀ (z : Fin 6 -> Nat), (∀ j : Fin 6, z j < 2 ^ m) -> (∀ (k : Fin m) (j : Fin 6), (z j).testBit k.val = decide (cmap j ∉ used c A (f0 k))) -> hasAnyRot tree rotFn r (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = true -> ∃ (f' : Fin m -> V) (cmap' : Fin 6 ≃ I) (sig : Nat), IsChordlessCycle M A m f' /\ tree.has sig = true /\ ∀ (k : Fin m) (j : Fin 6),
            (((sig >>> (6 * (5 - j.val))) &&& 0x3f).testBit k.val) = decide (cmap' j ∉ used c A (f' k)) := by
  intro r; induction r with
  | zero => intro _ _ _ _ _ h; simp [hasAnyRot] at h
  | succ r ih =>
    intro f0 hC0 z hz_lt hz_tb hhas; unfold hasAnyRot at hhas
    rcases Bool.or_eq_true_iff.mp hhas with hhit | hnext
    . have h2m : 2 ^ m ≤ 64 := by obtain ⟨h3, h6⟩ := hm; interval_cases m <;> decide
      obtain ⟨σ, hσ⟩ := sort6Pack_exists_perm z (fun j => lt_of_lt_of_le (hz_lt j) h2m)
      refine ⟨f0, σ.trans cmap, sort6Pack (z 0) (z 1) (z 2) (z 3) (z 4) (z 5), hC0, hhit, fun k j => ?_⟩
      rw [hσ j]; exact hz_tb k (σ j)
    . let f1 : Fin m -> V := fun k => f0 ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      refine ih f1 (isChordlessCycle_rot (by omega) hC0 1) (fun j => rotFn (z j))
        (fun j => hrot_lt (z j) (hz_lt j)) (fun k j => ?_) hnext
      rw [hrot_tb (z j) (hz_lt j) k]; exact hz_tb ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩ j
private lemma indep3I_complete : ∀ x < 8, (∀ k : Fin 3, ¬ (x.testBit k.val = true /\ x.testBit ((k.val + 1) % 3) = true)) -> ∃ idx : Fin indep3I.length, indep3I[idx.val].mask = x /\ indep3I[idx.val].b0 = (if x.testBit 0 then 1 else 0) /\ indep3I[idx.val].b1 = (if x.testBit 1 then 1 else 0) /\ indep3I[idx.val].b2 = (if x.testBit 2 then 1 else 0) := by
  have hall : ∀ y : Fin 8, (∀ k : Fin 3, ¬ (y.val.testBit k.val = true /\ y.val.testBit ((k.val + 1) % 3) = true)) -> ∃ idx : Fin indep3I.length, indep3I[idx.val].mask = y.val /\ indep3I[idx.val].b0 = (if y.val.testBit 0 then 1 else 0) /\ indep3I[idx.val].b1 = (if y.val.testBit 1 then 1 else 0) /\ indep3I[idx.val].b2 = (if y.val.testBit 2 then 1 else 0) := by decide +kernel
  intro x hx h; exact hall ⟨x, hx⟩ h
private lemma indep4I_complete : ∀ x < 16, (∀ k : Fin 4, ¬ (x.testBit k.val = true /\ x.testBit ((k.val + 1) % 4) = true)) -> ∃ idx : Fin indep4I.length, indep4I[idx.val].mask = x /\ indep4I[idx.val].b0 = (if x.testBit 0 then 1 else 0) /\ indep4I[idx.val].b1 = (if x.testBit 1 then 1 else 0) /\ indep4I[idx.val].b2 = (if x.testBit 2 then 1 else 0) /\ indep4I[idx.val].b3 = (if x.testBit 3 then 1 else 0) := by
  have hall : ∀ y : Fin 16, (∀ k : Fin 4, ¬ (y.val.testBit k.val = true /\ y.val.testBit ((k.val + 1) % 4) = true)) -> ∃ idx : Fin indep4I.length, indep4I[idx.val].mask = y.val /\ indep4I[idx.val].b0 = (if y.val.testBit 0 then 1 else 0) /\ indep4I[idx.val].b1 = (if y.val.testBit 1 then 1 else 0) /\ indep4I[idx.val].b2 = (if y.val.testBit 2 then 1 else 0) /\ indep4I[idx.val].b3 = (if y.val.testBit 3 then 1 else 0) := by decide +kernel
  intro x hx h; exact hall ⟨x, hx⟩ h
private lemma indep5I_complete : ∀ x < 32, (∀ k : Fin 5, ¬ (x.testBit k.val = true /\ x.testBit ((k.val + 1) % 5) = true)) -> ∃ idx : Fin indep5I.length, indep5I[idx.val].mask = x /\ indep5I[idx.val].b0 = (if x.testBit 0 then 1 else 0) /\ indep5I[idx.val].b1 = (if x.testBit 1 then 1 else 0) /\ indep5I[idx.val].b2 = (if x.testBit 2 then 1 else 0) /\ indep5I[idx.val].b3 = (if x.testBit 3 then 1 else 0) /\ indep5I[idx.val].b4 = (if x.testBit 4 then 1 else 0) := by
  have hall : ∀ y : Fin 32, (∀ k : Fin 5, ¬ (y.val.testBit k.val = true /\ y.val.testBit ((k.val + 1) % 5) = true)) -> ∃ idx : Fin indep5I.length, indep5I[idx.val].mask = y.val /\ indep5I[idx.val].b0 = (if y.val.testBit 0 then 1 else 0) /\ indep5I[idx.val].b1 = (if y.val.testBit 1 then 1 else 0) /\ indep5I[idx.val].b2 = (if y.val.testBit 2 then 1 else 0) /\ indep5I[idx.val].b3 = (if y.val.testBit 3 then 1 else 0) /\
        indep5I[idx.val].b4 = (if y.val.testBit 4 then 1 else 0) := by decide +kernel
  intro x hx h; exact hall ⟨x, hx⟩ h
private lemma indep6I_complete : ∀ x < 64, (∀ k : Fin 6, ¬ (x.testBit k.val = true /\ x.testBit ((k.val + 1) % 6) = true)) -> ∃ idx : Fin indep6I.length, indep6I[idx.val].mask = x /\ indep6I[idx.val].b0 = (if x.testBit 0 then 1 else 0) /\ indep6I[idx.val].b1 = (if x.testBit 1 then 1 else 0) /\ indep6I[idx.val].b2 = (if x.testBit 2 then 1 else 0) /\ indep6I[idx.val].b3 = (if x.testBit 3 then 1 else 0) /\ indep6I[idx.val].b4 = (if x.testBit 4 then 1 else 0) /\
      indep6I[idx.val].b5 = (if x.testBit 5 then 1 else 0) := by
  have hall : ∀ y : Fin 64, (∀ k : Fin 6, ¬ (y.val.testBit k.val = true /\ y.val.testBit ((k.val + 1) % 6) = true)) -> ∃ idx : Fin indep6I.length, indep6I[idx.val].mask = y.val /\ indep6I[idx.val].b0 = (if y.val.testBit 0 then 1 else 0) /\ indep6I[idx.val].b1 = (if y.val.testBit 1 then 1 else 0) /\ indep6I[idx.val].b2 = (if y.val.testBit 2 then 1 else 0) /\ indep6I[idx.val].b3 = (if y.val.testBit 3 then 1 else 0) /\ indep6I[idx.val].b4 = (if y.val.testBit 4 then 1 else 0) /\
        indep6I[idx.val].b5 = (if y.val.testBit 5 then 1 else 0) := by decide +kernel
  intro x hx h; exact hall ⟨x, hx⟩ h
private lemma indep5I_mono : ∀ i j, i ≤ j -> (hi : i < indep5I.length) -> (hj : j < indep5I.length) -> indep5I[j].p ≤ indep5I[i].p := by
  have hall : ∀ a b : Fin indep5I.length, a.val ≤ b.val -> indep5I[b.val].p ≤ indep5I[a.val].p := by decide +kernel
  intro i j h hi hj; exact hall ⟨i, hi⟩ ⟨j, hj⟩ h
private lemma indep5I_wf : ∀ x ∈ indep5I, x.b0 ≤ 1 /\ x.b1 ≤ 1 /\ x.b2 ≤ 1 /\ x.b3 ≤ 1 /\ x.b4 ≤ 1 /\ x.b0 + x.b1 + x.b2 + x.b3 + x.b4 = x.p := by decide +kernel
private lemma indep6I_mono : ∀ i j, i ≤ j -> (hi : i < indep6I.length) -> (hj : j < indep6I.length) -> indep6I[j].p ≤ indep6I[i].p := by
  have hall : ∀ a b : Fin indep6I.length, a.val ≤ b.val -> indep6I[b.val].p ≤ indep6I[a.val].p := by decide +kernel
  intro i j h hi hj; exact hall ⟨i, hi⟩ ⟨j, hj⟩ h
private lemma indep6I_wf : ∀ x ∈ indep6I, x.b0 ≤ 1 /\ x.b1 ≤ 1 /\ x.b2 ≤ 1 /\ x.b3 ≤ 1 /\ x.b4 ≤ 1 /\ x.b5 ≤ 1 /\ x.b0 + x.b1 + x.b2 + x.b3 + x.b4 + x.b5 = x.p := by decide +kernel
private lemma indep3I_wf : ∀ x ∈ indep3I, x.b0 ≤ 1 /\ x.b1 ≤ 1 /\ x.b2 ≤ 1 := by decide +kernel
private lemma indep4I_wf : ∀ x ∈ indep4I, x.b0 ≤ 1 /\ x.b1 ≤ 1 /\ x.b2 ≤ 1 /\ x.b3 ≤ 1 := by decide +kernel
private lemma freeMask_props {L M : S} (hM : QuadCore L M) {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D -> phi M A ≤ phi M D)
    {m : Nat} (hm : 3 ≤ m /\ m ≤ 6) {f : Fin m -> V} (hC : IsChordlessCycle M A m f) :
    let z : Fin 6 -> Nat := fun j => ∑ k : Fin m, if j ∉ used c A (f k) then 2 ^ k.val else 0
    (∀ j : Fin 6, z j < 2 ^ m) /\
    (∀ (k : Fin m) (j : Fin 6), (z j).testBit k.val = decide (j ∉ used c A (f k))) /\
    (∀ (j : Fin 6) (k : Fin m), ¬ ((z j).testBit k.val = true /\ (z j).testBit ((k.val + 1) % m) = true)) /\
    (∀ k : Fin m, 2 ≤ (∑ j : Fin 6, if (z j).testBit k.val then 1 else 0) /\ (∑ j : Fin 6, if (z j).testBit k.val then 1 else 0) ≤ 5) := by
  intro z
  have htb : ∀ (k : Fin m) (j : Fin 6), (z j).testBit k.val = decide (j ∉ used c A (f k)) := by
    intro k j
    let S_j : Finset (Fin m) := univ.filter fun i => j ∉ used c A (f i)
    have hz_eq : z j = ∑ i ∈ S_j, 2 ^ i.val := by dsimp only [z, S_j]; rw [sum_filter]
    have hgen : ∀ (X : Finset (Fin m)) (t : Nat), (∑ i ∈ X, 2 ^ i.val).testBit t = decide (∃ i ∈ X, i.val = t) := by
      intro X; induction X using Finset.induction with
      | empty => intro t; simp
      | @insert a X ha ih =>
        intro t
        have hdisj : (∑ i ∈ X, 2 ^ i.val).testBit a.val = false := by rw [ih, decide_eq_false_iff_not]; rintro ⟨i, hiX, hia⟩; exact ha (Fin.ext hia ▸ hiX)
        have hadd_or : 2 ^ a.val + ∑ i ∈ X, 2 ^ i.val = 2 ^ a.val ||| ∑ i ∈ X, 2 ^ i.val := by
          set Sx := ∑ i ∈ X, 2 ^ i.val
          have hor_tb : (2 ^ a.val ||| Sx).testBit a.val = true := by rw [Nat.testBit_or, Nat.testBit_two_pow]; simp
          have hsub_eq : (2 ^ a.val ||| Sx) - 2 ^ a.val = Sx := by
            apply Nat.eq_of_testBit_eq; intro x
            rw [tbsp hor_tb x, Nat.testBit_or, Nat.testBit_two_pow]
            by_cases hx : x = a.val; subst hx; simp [hdisj]; simp [hx, Ne.symm hx]
          have hle_or : 2 ^ a.val ≤ 2 ^ a.val ||| Sx := by by_contra! hlt; have := Nat.testBit_lt_two_pow hlt; rw [this] at hor_tb; exact Bool.noConfusion hor_tb
          omega
        rw [sum_insert ha, hadd_or, Nat.testBit_or, Nat.testBit_two_pow, ih]
        by_cases hai : a.val = t; subst hai; simp; simp [hai]
    rw [hz_eq, hgen S_j k.val]
    by_cases hm' : j ∉ used c A (f k)
    . rw [decide_eq_true hm', decide_eq_true ⟨k, mem_filter.mpr ⟨mem_univ _, hm'⟩, rfl⟩]
    . rw [decide_eq_false hm', decide_eq_false]; rintro ⟨i, hi, heq⟩; have : i = k := Fin.ext heq; subst this; exact hm' (mem_filter.mp hi).2
  have hlt : ∀ j : Fin 6, z j < 2 ^ m := by
    intro j
    calc z j ≤ ∑ k : Fin m, 2 ^ k.val := sum_le_sum fun k _ => by by_cases h : j ∉ used c A (f k) <;> simp [h]
      _ < 2 ^ m := by have h3 := hm.1; have h6 := hm.2; clear z htb hC f; interval_cases m <;> decide
  have hind : ∀ (j : Fin 6) (k : Fin m), ¬ ((z j).testBit k.val = true /\ (z j).testBit ((k.val + 1) % m) = true) := by
    intro j k ⟨h1, h2⟩
    have hk1 : (k.val + 1) % m < m := Nat.mod_lt _ (by omega)
    rw [htb k j, decide_eq_true_eq] at h1; have h2' : (z j).testBit (⟨(k.val + 1) % m, hk1⟩ : Fin m).val = true := h2; rw [htb ⟨(k.val + 1) % m, hk1⟩ j, decide_eq_true_eq] at h2'
    have hed : ({f k, f ⟨(k.val + 1) % m, hk1⟩} : B) ∈ remaining M A :=
      (hC.2.2.2 k ⟨(k.val + 1) % m, hk1⟩).mpr (Or.inl rfl)
    exact disjoint_left.mp (free_disj_of_rem hA hmin hed)
      (mem_sdiff.mpr ⟨mem_univ j, h1⟩) (mem_sdiff.mpr ⟨mem_univ j, h2'⟩)
  have hdeg : ∀ k : Fin m, 2 ≤ (∑ j : Fin 6, if (z j).testBit k.val then 1 else 0) /\ (∑ j : Fin 6, if (z j).testBit k.val then 1 else 0) ≤ 5 := by
    intro k
    have heq : (∑ j : Fin 6, if (z j).testBit k.val then 1 else 0) = 6 - (used c A (f k)).card := by
      have h1 : (∑ j : Fin 6, if (z j).testBit k.val then 1 else 0) = (univ \ used c A (f k)).card := by rw [← sum_filter, card_eq_sum_ones]; congr 1; ext j; simp [htb k j]
      rw [h1, card_sdiff_of_subset (subset_univ _)]
      have : (univ : Finset I).card = 6 := by decide
      omega
    rw [heq]; have hle10 := rdeg_add_used_le_ten hM hc hA (f k); have hr6 := hC.2.2.1 k
    have hge2 : 2 ≤ (used c A (f k)).card := by
      have hk1 : (k.val + 1) % m < m := Nat.mod_lt _ (by omega)
      have hed : ({f k, f ⟨(k.val + 1) % m, hk1⟩} : B) ∈ remaining M A :=
        (hC.2.2.2 k ⟨(k.val + 1) % m, hk1⟩).mpr (Or.inl rfl)
      have hEqU : used c A (f k) ∪ used c A (f ⟨(k.val + 1) % m, hk1⟩) = univ := by
        apply eq_univ_of_forall; intro j; by_contra hnj; rw [mem_union, not_or] at hnj
        exact disjoint_left.mp (free_disj_of_rem hA hmin hed)
          (mem_sdiff.mpr ⟨mem_univ j, hnj.1⟩) (mem_sdiff.mpr ⟨mem_univ j, hnj.2⟩)
      have h6 : (used c A (f k) ∪ used c A (f ⟨(k.val + 1) % m, hk1⟩)).card = 6 := by rw [hEqU]; decide
      have hle10' := rdeg_add_used_le_ten hM hc hA (f ⟨(k.val + 1) % m, hk1⟩); have hr6' := hC.2.2.1 ⟨(k.val + 1) % m, hk1⟩; have hu := card_union_le (used c A (f k)) (used c A (f ⟨(k.val + 1) % m, hk1⟩)); omega
    omega
  exact ⟨hlt, htb, hind, hdeg⟩
private lemma cov3Aux_sound (tree : SigTree) : ∀ (rem : Nat) (L : List Ind6) (chosen : List Nat) (d0 d1 d2 : Nat), cov3Aux tree rem L chosen d0 d1 d2 = true -> (∀ x ∈ L, x.b0 ≤ 1 /\ x.b1 ≤ 1 /\ x.b2 ≤ 1) -> ∀ (pick : List Ind6) (hlen : pick.length = rem), (∃ (idx : Fin rem -> Fin L.length), (∀ a b : Fin rem, a.val < b.val -> (idx a).val ≤ (idx b).val) /\ (∀ k : Fin rem, pick[k.val]'(by omega) = L[(idx k).val]'(idx k).isLt)) ->
        (2 ≤ d0 + (pick.map Ind6.b0).sum /\ d0 + (pick.map Ind6.b0).sum ≤ 5 /\ 2 ≤ d1 + (pick.map Ind6.b1).sum /\ d1 + (pick.map Ind6.b1).sum ≤ 5 /\ 2 ≤ d2 + (pick.map Ind6.b2).sum /\ d2 + (pick.map Ind6.b2).sum ≤ 5) ->
        ∀ z0 z1 z2 z3 z4 z5, pick.reverse.map Ind6.mask ++ chosen = [z0, z1, z2, z3, z4, z5] -> hasAnyDm3 tree z0 z1 z2 z3 z4 z5 = true := by
  intro rem; induction rem with
  | zero =>
    intro L chosen d0 d1 d2 hcov _ pick hlen _ hdeg z0 z1 z2 z3 z4 z5 hch
    cases pick with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hch; subst hch; simp only [List.map_nil, List.sum_nil, add_zero] at hdeg; unfold cov3Aux at hcov
      have hcond : (decide (2 ≤ d0) && decide (d0 ≤ 5) && decide (2 ≤ d1) && decide (d1 ≤ 5) && decide (2 ≤ d2) && decide (d2 ≤ 5)) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨⟨hdeg.1, hdeg.2.1⟩, hdeg.2.2.1⟩, hdeg.2.2.2.1⟩, hdeg.2.2.2.2.1⟩, hdeg.2.2.2.2.2⟩
      rw [if_pos hcond] at hcov; exact hcov
  | succ rem ih =>
    intro L chosen d0 d1 d2 hcov hwf pick hlen ⟨idx, hidx_pw, hidx_get⟩ hdeg z0 z1 z2 z3 z4 z5 hch
    cases L with
    | nil => exact Fin.elim0 (idx ⟨0, Nat.zero_lt_succ rem⟩)
    | cons x0 rest0 =>
      cases pick with
      | nil => simp at hlen
      | cons p ps =>
        set i0 := (idx ⟨0, Nat.zero_lt_succ rem⟩).val; have hi0_lt : i0 < (x0 :: rest0).length := (idx ⟨0, Nat.zero_lt_succ rem⟩).isLt; have hp_eq : p = (x0 :: rest0)[i0]'hi0_lt := hidx_get ⟨0, Nat.zero_lt_succ rem⟩
        have hpick_le1 : ∀ q ∈ p :: ps, q.b0 ≤ 1 /\ q.b1 ≤ 1 /\ q.b2 ≤ 1 := fun q hq => by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
          rw [hidx_get ⟨k, by omega⟩]; exact hwf _ (List.getElem_mem _)
        have hsum_le : ∀ (bf : Ind6 -> Nat), (∀ q ∈ p :: ps, bf q ≤ 1) -> ((p :: ps).map bf).sum ≤ rem + 1 := fun bf hbf => by
          have : ∀ (xs : List Ind6), (∀ q ∈ xs, bf q ≤ 1) -> (xs.map bf).sum ≤ xs.length := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons a as iha => intro ha; simp only [List.map_cons, List.sum_cons, List.length_cons]; have := ha a (List.mem_cons_self ..); have := iha (fun q hq => ha q (List.mem_cons_of_mem _ hq)); omega
          simpa [hlen] using this (p :: ps) hbf
        have hs0 := hsum_le Ind6.b0 (fun q hq => (hpick_le1 q hq).1); have hs1 := hsum_le Ind6.b1 (fun q hq => (hpick_le1 q hq).2.1); have hs2 := hsum_le Ind6.b2 (fun q hq => (hpick_le1 q hq).2.2); unfold cov3Aux at hcov
        have hnot_prune : ¬ (decide (d0 > 5) || decide (d1 > 5) || decide (d2 > 5) || decide (d0 + rem + 1 < 2) || decide (d1 + rem + 1 < 2) || decide (d2 + rem + 1 < 2)) = true := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
        rw [if_neg hnot_prune] at hcov; have hgo := goTails6_mem (x0 :: rest0) hcov i0 hi0_lt; rw [← hp_eq] at hgo
        have hwf' : ∀ q ∈ p :: (x0 :: rest0).drop (i0 + 1), q.b0 ≤ 1 /\ q.b1 ≤ 1 /\ q.b2 ≤ 1 := by
          intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
          . exact hpick_le1 q (List.mem_cons_self ..)
          . exact hwf q (List.mem_of_mem_drop hq')
        have hdrop_len : (p :: (x0 :: rest0).drop (i0 + 1)).length = (x0 :: rest0).length - i0 := by simp [List.length_drop] at hi0_lt ⊢; omega
        let idx' : Fin rem -> Fin (p :: (x0 :: rest0).drop (i0 + 1)).length := fun k =>
          ⟨(idx ⟨k.val + 1, by omega⟩).val - i0, by have := (idx ⟨k.val + 1, by omega⟩).isLt; omega⟩
        have hpw' : ∀ a b : Fin rem, a.val < b.val -> (idx' a).val ≤ (idx' b).val := fun a b hab => by have := hidx_pw ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (by dsimp; omega); dsimp [idx']; omega
        have hget' : ∀ k : Fin rem, ps[k.val]'(by simp at hlen; omega) = (p :: (x0 :: rest0).drop (i0 + 1))[(idx' k).val]'(idx' k).isLt := fun k => by
          have hge : i0 ≤ (idx ⟨k.val + 1, by omega⟩).val := hidx_pw ⟨0, Nat.zero_lt_succ rem⟩ ⟨k.val + 1, by omega⟩ (by dsimp; omega)
          have hps_k : ps[k.val]'(by simp at hlen; omega) = (p :: ps)[k.val + 1]'(by omega) := rfl
          rw [hps_k, hidx_get ⟨k.val + 1, by omega⟩]
          by_cases heq : (idx ⟨k.val + 1, by omega⟩).val = i0
          . dsimp [idx']; simp [heq, hp_eq]
          . conv_rhs => rw [List.getElem_cons, dif_neg (by dsimp [idx']; omega), List.getElem_drop]
            congr 1; dsimp [idx']; omega
        refine ih (p :: (x0 :: rest0).drop (i0 + 1)) (p.mask :: chosen) (d0 + p.b0) (d1 + p.b1) (d2 + p.b2) hgo hwf'
          ps (by simp at hlen; omega) ⟨idx', hpw', hget'⟩ ?_ z0 z1 z2 z3 z4 z5 ?_
        . simp only [List.map_cons, List.sum_cons] at hdeg; omega
        . simpa [List.reverse_cons, List.map_append, List.append_assoc] using hch
private lemma cov4Aux_sound (tree : SigTree) : ∀ (rem : Nat) (L : List Ind6) (chosen : List Nat) (d0 d1 d2 d3 : Nat), cov4Aux tree rem L chosen d0 d1 d2 d3 = true -> (∀ x ∈ L, x.b0 ≤ 1 /\ x.b1 ≤ 1 /\ x.b2 ≤ 1 /\ x.b3 ≤ 1) -> ∀ (pick : List Ind6) (hlen : pick.length = rem), (∃ (idx : Fin rem -> Fin L.length), (∀ a b : Fin rem, a.val < b.val -> (idx a).val ≤ (idx b).val) /\ (∀ k : Fin rem, pick[k.val]'(by omega) = L[(idx k).val]'(idx k).isLt)) ->
        (2 ≤ d0 + (pick.map Ind6.b0).sum /\ d0 + (pick.map Ind6.b0).sum ≤ 5 /\ 2 ≤ d1 + (pick.map Ind6.b1).sum /\ d1 + (pick.map Ind6.b1).sum ≤ 5 /\ 2 ≤ d2 + (pick.map Ind6.b2).sum /\ d2 + (pick.map Ind6.b2).sum ≤ 5 /\ 2 ≤ d3 + (pick.map Ind6.b3).sum /\ d3 + (pick.map Ind6.b3).sum ≤ 5) ->
        ∀ z0 z1 z2 z3 z4 z5, pick.reverse.map Ind6.mask ++ chosen = [z0, z1, z2, z3, z4, z5] -> hasAnyDm4 tree z0 z1 z2 z3 z4 z5 = true := by
  intro rem; induction rem with
  | zero =>
    intro L chosen d0 d1 d2 d3 hcov _ pick hlen _ hdeg z0 z1 z2 z3 z4 z5 hch
    cases pick with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hch; subst hch; simp only [List.map_nil, List.sum_nil, add_zero] at hdeg; unfold cov4Aux at hcov
      have hcond : (decide (2 ≤ d0) && decide (d0 ≤ 5) && decide (2 ≤ d1) && decide (d1 ≤ 5) && decide (2 ≤ d2) && decide (d2 ≤ 5) && decide (2 ≤ d3) && decide (d3 ≤ 5)) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨⟨⟨⟨hdeg.1, hdeg.2.1⟩, hdeg.2.2.1⟩, hdeg.2.2.2.1⟩, hdeg.2.2.2.2.1⟩, hdeg.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2⟩
      rw [if_pos hcond] at hcov; exact hcov
  | succ rem ih =>
    intro L chosen d0 d1 d2 d3 hcov hwf pick hlen ⟨idx, hidx_pw, hidx_get⟩ hdeg z0 z1 z2 z3 z4 z5 hch
    cases L with
    | nil => exact Fin.elim0 (idx ⟨0, Nat.zero_lt_succ rem⟩)
    | cons x0 rest0 =>
      cases pick with
      | nil => simp at hlen
      | cons p ps =>
        set i0 := (idx ⟨0, Nat.zero_lt_succ rem⟩).val; have hi0_lt : i0 < (x0 :: rest0).length := (idx ⟨0, Nat.zero_lt_succ rem⟩).isLt; have hp_eq : p = (x0 :: rest0)[i0]'hi0_lt := hidx_get ⟨0, Nat.zero_lt_succ rem⟩
        have hpick_le1 : ∀ q ∈ p :: ps, q.b0 ≤ 1 /\ q.b1 ≤ 1 /\ q.b2 ≤ 1 /\ q.b3 ≤ 1 := fun q hq => by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
          rw [hidx_get ⟨k, by omega⟩]; exact hwf _ (List.getElem_mem _)
        have hsum_le : ∀ (bf : Ind6 -> Nat), (∀ q ∈ p :: ps, bf q ≤ 1) -> ((p :: ps).map bf).sum ≤ rem + 1 := fun bf hbf => by
          have : ∀ (xs : List Ind6), (∀ q ∈ xs, bf q ≤ 1) -> (xs.map bf).sum ≤ xs.length := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons a as iha => intro ha; simp only [List.map_cons, List.sum_cons, List.length_cons]; have := ha a (List.mem_cons_self ..); have := iha (fun q hq => ha q (List.mem_cons_of_mem _ hq)); omega
          simpa [hlen] using this (p :: ps) hbf
        have hs0 := hsum_le Ind6.b0 (fun q hq => (hpick_le1 q hq).1); have hs1 := hsum_le Ind6.b1 (fun q hq => (hpick_le1 q hq).2.1); have hs2 := hsum_le Ind6.b2 (fun q hq => (hpick_le1 q hq).2.2.1); have hs3 := hsum_le Ind6.b3 (fun q hq => (hpick_le1 q hq).2.2.2); unfold cov4Aux at hcov
        have hnot_prune : ¬ (decide (d0 > 5) || decide (d1 > 5) || decide (d2 > 5) || decide (d3 > 5) || decide (d0 + rem + 1 < 2) || decide (d1 + rem + 1 < 2) || decide (d2 + rem + 1 < 2) || decide (d3 + rem + 1 < 2)) = true := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
        rw [if_neg hnot_prune] at hcov; have hgo := goTails6_mem (x0 :: rest0) hcov i0 hi0_lt; rw [← hp_eq] at hgo
        have hwf' : ∀ q ∈ p :: (x0 :: rest0).drop (i0 + 1), q.b0 ≤ 1 /\ q.b1 ≤ 1 /\ q.b2 ≤ 1 /\ q.b3 ≤ 1 := by
          intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
          . exact hpick_le1 q (List.mem_cons_self ..)
          . exact hwf q (List.mem_of_mem_drop hq')
        have hdrop_len : (p :: (x0 :: rest0).drop (i0 + 1)).length = (x0 :: rest0).length - i0 := by simp [List.length_drop] at hi0_lt ⊢; omega
        let idx' : Fin rem -> Fin (p :: (x0 :: rest0).drop (i0 + 1)).length := fun k =>
          ⟨(idx ⟨k.val + 1, by omega⟩).val - i0, by have := (idx ⟨k.val + 1, by omega⟩).isLt; omega⟩
        have hpw' : ∀ a b : Fin rem, a.val < b.val -> (idx' a).val ≤ (idx' b).val := fun a b hab => by have := hidx_pw ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (by dsimp; omega); dsimp [idx']; omega
        have hget' : ∀ k : Fin rem, ps[k.val]'(by simp at hlen; omega) = (p :: (x0 :: rest0).drop (i0 + 1))[(idx' k).val]'(idx' k).isLt := fun k => by
          have hge : i0 ≤ (idx ⟨k.val + 1, by omega⟩).val := hidx_pw ⟨0, Nat.zero_lt_succ rem⟩ ⟨k.val + 1, by omega⟩ (by dsimp; omega)
          have hps_k : ps[k.val]'(by simp at hlen; omega) = (p :: ps)[k.val + 1]'(by omega) := rfl
          rw [hps_k, hidx_get ⟨k.val + 1, by omega⟩]
          by_cases heq : (idx ⟨k.val + 1, by omega⟩).val = i0
          . dsimp [idx']; simp [heq, hp_eq]
          . conv_rhs => rw [List.getElem_cons, dif_neg (by dsimp [idx']; omega), List.getElem_drop]
            congr 1; dsimp [idx']; omega
        refine ih (p :: (x0 :: rest0).drop (i0 + 1)) (p.mask :: chosen) (d0 + p.b0) (d1 + p.b1) (d2 + p.b2) (d3 + p.b3) hgo hwf'
          ps (by simp at hlen; omega) ⟨idx', hpw', hget'⟩ ?_ z0 z1 z2 z3 z4 z5 ?_
        . simp only [List.map_cons, List.sum_cons] at hdeg; omega
        . simpa [List.reverse_cons, List.map_append, List.append_assoc] using hch
private lemma cov5Aux_sound (tree : SigTree) : ∀ (rem : Nat) (L : List Ind6) (chosen : List Nat) (d0 d1 d2 d3 d4 : Nat), cov5Aux tree rem L chosen d0 d1 d2 d3 d4 = true -> (∀ i j, i ≤ j -> (hi : i < L.length) -> (hj : j < L.length) -> L[j].p ≤ L[i].p) -> (∀ x ∈ L, x.b0 ≤ 1 /\ x.b1 ≤ 1 /\ x.b2 ≤ 1 /\ x.b3 ≤ 1 /\ x.b4 ≤ 1 /\ x.b0 + x.b1 + x.b2 + x.b3 + x.b4 = x.p) -> ∀ (pick : List Ind6) (hlen : pick.length = rem), (∃ (idx : Fin rem -> Fin L.length),
          (∀ a b : Fin rem, a.val < b.val -> (idx a).val ≤ (idx b).val) /\
          ∀ k : Fin rem, pick[k.val]'(by omega) = L[(idx k).val]'(idx k).isLt) ->
        (2 ≤ d0 + (pick.map Ind6.b0).sum /\ d0 + (pick.map Ind6.b0).sum ≤ 5 /\ 2 ≤ d1 + (pick.map Ind6.b1).sum /\ d1 + (pick.map Ind6.b1).sum ≤ 5 /\ 2 ≤ d2 + (pick.map Ind6.b2).sum /\ d2 + (pick.map Ind6.b2).sum ≤ 5 /\ 2 ≤ d3 + (pick.map Ind6.b3).sum /\ d3 + (pick.map Ind6.b3).sum ≤ 5 /\ 2 ≤ d4 + (pick.map Ind6.b4).sum /\ d4 + (pick.map Ind6.b4).sum ≤ 5) ->
        ∀ z0 z1 z2 z3 z4 z5, pick.reverse.map Ind6.mask ++ chosen = [z0, z1, z2, z3, z4, z5] -> hasAnyDm5 tree z0 z1 z2 z3 z4 z5 = true := by
  intro rem
  induction rem with
  | zero =>
    intro L chosen d0 d1 d2 d3 d4 hcov _ _ pick hlen _ hdeg z0 z1 z2 z3 z4 z5 hch
    cases pick with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hch; subst hch; simp only [List.map_nil, List.sum_nil, add_zero] at hdeg; unfold cov5Aux at hcov
      have hcond : (decide (2 ≤ d0) && decide (d0 ≤ 5) && decide (2 ≤ d1) && decide (d1 ≤ 5) && decide (2 ≤ d2) && decide (d2 ≤ 5) && decide (2 ≤ d3) && decide (d3 ≤ 5) && decide (2 ≤ d4) && decide (d4 ≤ 5)) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdeg.1, hdeg.2.1⟩, hdeg.2.2.1⟩, hdeg.2.2.2.1⟩, hdeg.2.2.2.2.1⟩, hdeg.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.2⟩
      rw [if_pos hcond] at hcov; exact hcov
  | succ rem ih =>
    intro L chosen d0 d1 d2 d3 d4 hcov hmono hwf pick hlen ⟨idx, hidx_pw, hidx_get⟩ hdeg z0 z1 z2 z3 z4 z5 hch
    cases L with
    | nil => exact Fin.elim0 (idx ⟨0, Nat.zero_lt_succ rem⟩)
    | cons x0 rest0 =>
      cases pick with
      | nil => simp at hlen
      | cons p ps =>
        set i0 := (idx ⟨0, Nat.zero_lt_succ rem⟩).val; have hi0_lt : i0 < (x0 :: rest0).length := (idx ⟨0, Nat.zero_lt_succ rem⟩).isLt; have hp_eq : p = (x0 :: rest0)[i0]'hi0_lt := hidx_get ⟨0, Nat.zero_lt_succ rem⟩
        have hpick_le1 : ∀ q ∈ p :: ps, q.b0 ≤ 1 /\ q.b1 ≤ 1 /\ q.b2 ≤ 1 /\ q.b3 ≤ 1 /\ q.b4 ≤ 1 /\ q.b0 + q.b1 + q.b2 + q.b3 + q.b4 ≤ x0.p := by
          intro q hq; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
          have hkr : k < rem + 1 := by omega
          have hget := hidx_get ⟨k, hkr⟩; rw [hget]; have hkl := (idx ⟨k, hkr⟩).isLt; have hwq := hwf _ (List.getElem_mem hkl)
          have hpm : ((x0 :: rest0)[(idx ⟨k, hkr⟩).val]'hkl).p ≤ x0.p :=
            hmono 0 (idx ⟨k, hkr⟩).val (Nat.zero_le _) (by simp) hkl
          omega
        have hsum_le : ∀ (ls : List Ind6), (∀ q ∈ ls, q.b0 ≤ 1 /\ q.b1 ≤ 1 /\ q.b2 ≤ 1 /\ q.b3 ≤ 1 /\ q.b4 ≤ 1 /\ q.b0 + q.b1 + q.b2 + q.b3 + q.b4 ≤ x0.p) -> (ls.map Ind6.b0).sum ≤ ls.length /\ (ls.map Ind6.b1).sum ≤ ls.length /\ (ls.map Ind6.b2).sum ≤ ls.length /\ (ls.map Ind6.b3).sum ≤ ls.length /\ (ls.map Ind6.b4).sum ≤ ls.length /\ (ls.map Ind6.b0).sum + (ls.map Ind6.b1).sum + (ls.map Ind6.b2).sum + (ls.map Ind6.b3).sum + (ls.map Ind6.b4).sum ≤ x0.p * ls.length := by
          intro ls
          induction ls with
          | nil => intro _; simp
          | cons a as ihl =>
            intro ha; have h1 := ha a List.mem_cons_self; have h2 := ihl (fun q hq => ha q (List.mem_cons_of_mem _ hq)); simp only [List.map_cons, List.sum_cons, List.length_cons]
            refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
            nlinarith
        have hsl := hsum_le (p :: ps) hpick_le1; rw [hlen] at hsl
        have hnot_prune : (decide (d0 > 5) || decide (d1 > 5) || decide (d2 > 5) || decide (d3 > 5) || decide (d4 > 5) || decide (d0 + rem + 1 < 2) || decide (d1 + rem + 1 < 2) || decide (d2 + rem + 1 < 2) || decide (d3 + rem + 1 < 2) || decide (d4 + rem + 1 < 2) || decide ((2 - d0) + (2 - d1) + (2 - d2) + (2 - d3) + (2 - d4) > x0.p * (rem + 1))) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        unfold cov5Aux at hcov
        rw [if_neg (by rw [hnot_prune]; exact Bool.false_ne_true)] at hcov
        have hstep := goTails6_mem (x0 :: rest0) hcov i0 hi0_lt; rw [← List.drop_eq_getElem_cons hi0_lt] at hstep
        have hstep' : cov5Aux tree rem ((x0 :: rest0).drop i0) (p.mask :: chosen)
            (d0 + p.b0) (d1 + p.b1) (d2 + p.b2) (d3 + p.b3) (d4 + p.b4) = true := by
          rw [hp_eq]; exact hstep
        refine ih ((x0 :: rest0).drop i0) (p.mask :: chosen) (d0 + p.b0) (d1 + p.b1) (d2 + p.b2) (d3 + p.b3) (d4 + p.b4)
          hstep' ?_ ?_ ps (by simpa using hlen) ?_ ?_ z0 z1 z2 z3 z4 z5 ?_
        . intro a b hab ha hb; simp only [List.getElem_drop]
          exact hmono (i0 + a) (i0 + b) (by omega) (by rw [List.length_drop] at ha; omega) (by rw [List.length_drop] at hb; omega)
        . intro x hx; exact hwf x (List.mem_of_mem_drop hx)
        . refine ⟨fun k => ⟨(idx ⟨k.val + 1, by omega⟩).val - i0, by
              have hge : i0 ≤ (idx ⟨k.val + 1, by omega⟩).val :=
                hidx_pw ⟨0, Nat.zero_lt_succ rem⟩ ⟨k.val + 1, by omega⟩ (Nat.zero_lt_succ _)
              have hlt := (idx ⟨k.val + 1, by omega⟩).isLt
              rw [List.length_drop]; omega⟩, ?_, ?_⟩
          . intro a b hab
            have h1 := hidx_pw ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (Nat.add_lt_add_right hab 1)
            dsimp only; omega
          . intro k
            have hge : i0 ≤ (idx ⟨k.val + 1, by omega⟩).val :=
              hidx_pw ⟨0, Nat.zero_lt_succ rem⟩ ⟨k.val + 1, by omega⟩ (Nat.zero_lt_succ _)
            have hk := hidx_get ⟨k.val + 1, by omega⟩
            simp only [List.getElem_cons_succ] at hk; rw [hk]; simp only [List.getElem_drop]
            congr 1; omega
        . simp only [List.map_cons, List.sum_cons] at hdeg; omega
        . simpa [List.reverse_cons, List.append_assoc] using hch
private lemma cov6Aux_sound (tree : SigTree) : ∀ (rem : Nat) (L : List Ind6) (chosen : List Nat) (d0 d1 d2 d3 d4 d5 : Nat), cov6Aux tree rem L chosen d0 d1 d2 d3 d4 d5 = true -> (∀ i j, i ≤ j -> (hi : i < L.length) -> (hj : j < L.length) -> L[j].p ≤ L[i].p) -> (∀ x ∈ L, x.b0 ≤ 1 /\ x.b1 ≤ 1 /\ x.b2 ≤ 1 /\ x.b3 ≤ 1 /\ x.b4 ≤ 1 /\ x.b5 ≤ 1 /\ x.b0 + x.b1 + x.b2 + x.b3 + x.b4 + x.b5 = x.p) -> ∀ (pick : List Ind6) (hlen : pick.length = rem), (∃ (idx : Fin rem -> Fin L.length),
          (∀ a b : Fin rem, a.val < b.val -> (idx a).val ≤ (idx b).val) /\
          ∀ k : Fin rem, pick[k.val]'(by omega) = L[(idx k).val]'(idx k).isLt) ->
        (2 ≤ d0 + (pick.map Ind6.b0).sum /\ d0 + (pick.map Ind6.b0).sum ≤ 5 /\ 2 ≤ d1 + (pick.map Ind6.b1).sum /\ d1 + (pick.map Ind6.b1).sum ≤ 5 /\ 2 ≤ d2 + (pick.map Ind6.b2).sum /\ d2 + (pick.map Ind6.b2).sum ≤ 5 /\ 2 ≤ d3 + (pick.map Ind6.b3).sum /\ d3 + (pick.map Ind6.b3).sum ≤ 5 /\ 2 ≤ d4 + (pick.map Ind6.b4).sum /\ d4 + (pick.map Ind6.b4).sum ≤ 5 /\ 2 ≤ d5 + (pick.map Ind6.b5).sum /\ d5 + (pick.map Ind6.b5).sum ≤ 5) ->
        ∀ z0 z1 z2 z3 z4 z5, pick.reverse.map Ind6.mask ++ chosen = [z0, z1, z2, z3, z4, z5] -> hasAnyDm6 tree z0 z1 z2 z3 z4 z5 = true := by
  intro rem
  induction rem with
  | zero =>
    intro L chosen d0 d1 d2 d3 d4 d5 hcov _ _ pick hlen _ hdeg z0 z1 z2 z3 z4 z5 hch
    cases pick with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hch; subst hch; simp only [List.map_nil, List.sum_nil, add_zero] at hdeg; unfold cov6Aux at hcov
      have hcond : (decide (2 ≤ d0) && decide (d0 ≤ 5) && decide (2 ≤ d1) && decide (d1 ≤ 5) && decide (2 ≤ d2) && decide (d2 ≤ 5) && decide (2 ≤ d3) && decide (d3 ≤ 5) && decide (2 ≤ d4) && decide (d4 ≤ 5) && decide (2 ≤ d5) && decide (d5 ≤ 5)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdeg.1, hdeg.2.1⟩, hdeg.2.2.1⟩, hdeg.2.2.2.1⟩, hdeg.2.2.2.2.1⟩, hdeg.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.2.2.1⟩, hdeg.2.2.2.2.2.2.2.2.2.2.2⟩
      rw [if_pos hcond] at hcov; exact hcov
  | succ rem ih =>
    intro L chosen d0 d1 d2 d3 d4 d5 hcov hmono hwf pick hlen ⟨idx, hidx_pw, hidx_get⟩ hdeg z0 z1 z2 z3 z4 z5 hch
    cases L with
    | nil => exact Fin.elim0 (idx ⟨0, Nat.zero_lt_succ rem⟩)
    | cons x0 rest0 =>
      cases pick with
      | nil => simp at hlen
      | cons p ps =>
        set i0 := (idx ⟨0, Nat.zero_lt_succ rem⟩).val; have hi0_lt : i0 < (x0 :: rest0).length := (idx ⟨0, Nat.zero_lt_succ rem⟩).isLt; have hp_eq : p = (x0 :: rest0)[i0]'hi0_lt := hidx_get ⟨0, Nat.zero_lt_succ rem⟩
        have hpick_le1 : ∀ q ∈ p :: ps, q.b0 ≤ 1 /\ q.b1 ≤ 1 /\ q.b2 ≤ 1 /\ q.b3 ≤ 1 /\ q.b4 ≤ 1 /\ q.b5 ≤ 1 /\ q.b0 + q.b1 + q.b2 + q.b3 + q.b4 + q.b5 ≤ x0.p := by
          intro q hq; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
          have hkr : k < rem + 1 := by omega
          have hget := hidx_get ⟨k, hkr⟩; rw [hget]; have hkl := (idx ⟨k, hkr⟩).isLt; have hwq := hwf _ (List.getElem_mem hkl)
          have hpm : ((x0 :: rest0)[(idx ⟨k, hkr⟩).val]'hkl).p ≤ x0.p :=
            hmono 0 (idx ⟨k, hkr⟩).val (Nat.zero_le _) (by simp) hkl
          omega
        have hsum_le : ∀ (ls : List Ind6), (∀ q ∈ ls, q.b0 ≤ 1 /\ q.b1 ≤ 1 /\ q.b2 ≤ 1 /\ q.b3 ≤ 1 /\ q.b4 ≤ 1 /\ q.b5 ≤ 1 /\ q.b0 + q.b1 + q.b2 + q.b3 + q.b4 + q.b5 ≤ x0.p) -> (ls.map Ind6.b0).sum ≤ ls.length /\ (ls.map Ind6.b1).sum ≤ ls.length /\ (ls.map Ind6.b2).sum ≤ ls.length /\ (ls.map Ind6.b3).sum ≤ ls.length /\ (ls.map Ind6.b4).sum ≤ ls.length /\ (ls.map Ind6.b5).sum ≤ ls.length /\
            (ls.map Ind6.b0).sum + (ls.map Ind6.b1).sum + (ls.map Ind6.b2).sum + (ls.map Ind6.b3).sum + (ls.map Ind6.b4).sum + (ls.map Ind6.b5).sum ≤ x0.p * ls.length := by
          intro ls
          induction ls with
          | nil => intro _; simp
          | cons a as ihl =>
            intro ha; have h1 := ha a List.mem_cons_self; have h2 := ihl (fun q hq => ha q (List.mem_cons_of_mem _ hq)); simp only [List.map_cons, List.sum_cons, List.length_cons]
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
            nlinarith
        have hsl := hsum_le (p :: ps) hpick_le1; rw [hlen] at hsl
        have hnot_prune : (decide (d0 > 5) || decide (d1 > 5) || decide (d2 > 5) || decide (d3 > 5) || decide (d4 > 5) || decide (d5 > 5) || decide (d0 + rem + 1 < 2) || decide (d1 + rem + 1 < 2) || decide (d2 + rem + 1 < 2) || decide (d3 + rem + 1 < 2) || decide (d4 + rem + 1 < 2) || decide (d5 + rem + 1 < 2) || decide ((2 - d0) + (2 - d1) + (2 - d2) + (2 - d3) + (2 - d4) + (2 - d5) > x0.p * (rem + 1))) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        unfold cov6Aux at hcov
        rw [if_neg (by rw [hnot_prune]; exact Bool.false_ne_true)] at hcov
        have hstep := goTails6_mem (x0 :: rest0) hcov i0 hi0_lt; rw [← List.drop_eq_getElem_cons hi0_lt] at hstep
        have hstep' : cov6Aux tree rem ((x0 :: rest0).drop i0) (p.mask :: chosen)
            (d0 + p.b0) (d1 + p.b1) (d2 + p.b2) (d3 + p.b3) (d4 + p.b4) (d5 + p.b5) = true := by
          rw [hp_eq]; exact hstep
        refine ih ((x0 :: rest0).drop i0) (p.mask :: chosen) (d0 + p.b0) (d1 + p.b1) (d2 + p.b2) (d3 + p.b3) (d4 + p.b4) (d5 + p.b5)
          hstep' ?_ ?_ ps (by simpa using hlen) ?_ ?_ z0 z1 z2 z3 z4 z5 ?_
        . intro a b hab ha hb; simp only [List.getElem_drop]
          exact hmono (i0 + a) (i0 + b) (by omega) (by rw [List.length_drop] at ha; omega) (by rw [List.length_drop] at hb; omega)
        . intro x hx; exact hwf x (List.mem_of_mem_drop hx)
        . refine ⟨fun k => ⟨(idx ⟨k.val + 1, by omega⟩).val - i0, by
              have hge : i0 ≤ (idx ⟨k.val + 1, by omega⟩).val :=
                hidx_pw ⟨0, Nat.zero_lt_succ rem⟩ ⟨k.val + 1, by omega⟩ (Nat.zero_lt_succ _)
              have hlt := (idx ⟨k.val + 1, by omega⟩).isLt
              rw [List.length_drop]; omega⟩, ?_, ?_⟩
          . intro a b hab
            have h1 := hidx_pw ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (Nat.add_lt_add_right hab 1)
            dsimp only; omega
          . intro k
            have hge : i0 ≤ (idx ⟨k.val + 1, by omega⟩).val :=
              hidx_pw ⟨0, Nat.zero_lt_succ rem⟩ ⟨k.val + 1, by omega⟩ (Nat.zero_lt_succ _)
            have hk := hidx_get ⟨k.val + 1, by omega⟩
            simp only [List.getElem_cons_succ] at hk; rw [hk]; simp only [List.getElem_drop]
            congr 1; omega
        . simp only [List.map_cons, List.sum_cons] at hdeg
          simpa only [add_assoc] using hdeg
        . simpa [List.reverse_cons, List.append_assoc] using hch
private lemma no_c3_of_certs {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D -> phi2 M A ≤ phi2 M D)
    (hr6 : ∀ x, rdeg M A x ≤ 6)
    {certs3 : List PackedStream} (h3 : checkOrbits 3 orbits3 certs3 = true)
    {f : Fin 3 -> V} (hC : IsChordlessCycle M A 3 f) : False := by
  have hmin := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  obtain ⟨hz_lt, hz_tb, hz_ind, hz_deg⟩ := freeMask_props hM hc hA hmin ⟨by omega, by omega⟩ hC
  let z : Fin 6 -> Nat := fun j => ∑ k : Fin 3, if j ∉ used c A (f k) then 2 ^ k.val else 0
  have hmemI := fun j : Fin 6 => indep3I_complete (z j) (hz_lt j) (hz_ind j)
  let gI : Fin 6 -> Ind6 := fun j => indep3I[(Classical.choose (hmemI j)).val]'(Classical.choose (hmemI j)).isLt
  have hgI := fun j : Fin 6 => Classical.choose_spec (hmemI j)
  obtain ⟨σ, idx, hidx_pw, hidx_get⟩ := exists_sorted_idx indep3I gI (fun j => ⟨Classical.choose (hmemI j), rfl⟩); let pick : List Ind6 := [gI (σ 0), gI (σ 1), gI (σ 2), gI (σ 3), gI (σ 4), gI (σ 5)]
  let σr : Fin 6 ≃ I := (Equiv.mk (fun j : Fin 6 => (⟨5 - j.val, by omega⟩ : Fin 6)) (fun j : Fin 6 => ⟨5 - j.val, by omega⟩) (fun j => Fin.ext (by dsimp only; omega)) (fun j => Fin.ext (by dsimp only; omega))).trans σ
  have hsum_b : ∀ (bf : Ind6 -> Nat) (k : Fin 3), (∀ j : Fin 6, bf (gI j) = if (z j).testBit k.val then 1 else 0) -> (pick.map bf).sum = ∑ j : Fin 6, if (z j).testBit k.val then 1 else 0 := by
    intro bf k hbf
    have h1 : (pick.map bf).sum = ∑ i : Fin 6, bf (gI (σ i)) := by simp only [pick, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_six]; omega
    rw [h1, Equiv.sum_comp σ (fun j => bf (gI j))]; exact sum_congr rfl fun j _ => hbf j
  have hdm : hasAnyDm3 tree3Lit (z (σr 0)) (z (σr 1)) (z (σr 2)) (z (σr 3)) (z (σr 4)) (z (σr 5)) = true := by
    refine cov3Aux_sound tree3Lit 6 indep3I [] 0 0 0 cov3_ok indep3I_wf pick rfl
      ⟨idx, hidx_pw, fun k => by fin_cases k <;> exact hidx_get _⟩
      ?_ _ _ _ _ _ _ ?_
    . rw [zero_add, zero_add, zero_add, hsum_b Ind6.b0 0 (fun j => (hgI j).2.1), hsum_b Ind6.b1 1 (fun j => (hgI j).2.2.1), hsum_b Ind6.b2 2 (fun j => (hgI j).2.2.2)]; exact ⟨(hz_deg 0).1, (hz_deg 0).2, (hz_deg 1).1, (hz_deg 1).2, (hz_deg 2).1, (hz_deg 2).2⟩
    . have hmask : ∀ j : Fin 6, (gI j).mask = z j := fun j => (hgI j).1; simp only [pick, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.cons_append, hmask, σr, Equiv.trans_apply, Equiv.coe_fn_mk]; rfl
  unfold hasAnyDm3 at hdm
  have hhit : ∃ (f' : Fin 3 -> V) (cmap' : Fin 6 ≃ I) (sig : Nat), IsChordlessCycle M A 3 f' /\ tree3Lit.has sig = true /\ ∀ (k : Fin 3) (j : Fin 6), (((sig >>> (6 * (5 - j.val))) &&& 0x3f).testBit k.val) = decide (cmap' j ∉ used c A (f' k)) := by
    rcases Bool.or_eq_true_iff.mp hdm with h1 | h2
    . exact hasAnyRot_extract ⟨by omega, by omega⟩ σr tree3Lit rot1_3 (fun _ hx => rot1_3_lt hx) (fun _ hx k => testBit_rot1_3 hx k) 3 f hC
        (fun j => z (σr j)) (fun j => hz_lt (σr j)) (fun k j => hz_tb k (σr j)) h1
    . let frev : Fin 3 -> V := fun k => f ⟨2 - k.val, by omega⟩
      exact hasAnyRot_extract ⟨by omega, by omega⟩ σr tree3Lit rot1_3 (fun _ hx => rot1_3_lt hx) (fun _ hx k => testBit_rot1_3 hx k) 3 frev
        (isChordlessCycle_rev (by omega) hC) (fun j => rev_3 (z (σr j))) (fun j => rev_3_lt (hz_lt (σr j)))
        (fun k j => by rw [testBit_rev_3 (hz_lt (σr j)) k]; exact hz_tb ⟨2 - k.val, by omega⟩ (σr j)) h2
  obtain ⟨f', cmap', sig, hC', hhas, hsig⟩ := hhit; obtain ⟨rot, hmem⟩ := mem_orbits3_of_has hhas
  obtain ⟨vmap, hs⟩ := mkBase_sound hL hM hc hA hmin2 hr6 (fun h4 => by omega) ⟨by omega, by omega⟩ hC' cmap' hsig
  exact checkOrbits_sound h3 hmem hs
private lemma no_c4_of_certs {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D -> phi2 M A ≤ phi2 M D)
    (hr6 : ∀ x, rdeg M A x ≤ 6)
    (hno3 : ∀ g : Fin 3 -> V, ¬ IsChordlessCycle M A 3 g)
    {certs4Lo certs4Hi : List PackedStream}
    (h4Lo : checkOrbits 4 orbits4Lo certs4Lo = true)
    (h4Hi : checkStates c4HiLeaves certs4Hi = true)
    {f : Fin 4 -> V} (hC : IsChordlessCycle M A 4 f) : False := by
  have hmin := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  obtain ⟨hz_lt, hz_tb, hz_ind, hz_deg⟩ := freeMask_props hM hc hA hmin ⟨by omega, by omega⟩ hC
  let z : Fin 6 -> Nat := fun j => ∑ k : Fin 4, if j ∉ used c A (f k) then 2 ^ k.val else 0
  have hmemI := fun j : Fin 6 => indep4I_complete (z j) (hz_lt j) (hz_ind j)
  let gI : Fin 6 -> Ind6 := fun j => indep4I[(Classical.choose (hmemI j)).val]'(Classical.choose (hmemI j)).isLt
  have hgI := fun j : Fin 6 => Classical.choose_spec (hmemI j)
  obtain ⟨σ, idx, hidx_pw, hidx_get⟩ := exists_sorted_idx indep4I gI (fun j => ⟨Classical.choose (hmemI j), rfl⟩); let pick : List Ind6 := [gI (σ 0), gI (σ 1), gI (σ 2), gI (σ 3), gI (σ 4), gI (σ 5)]
  let σr : Fin 6 ≃ I := (Equiv.mk (fun j : Fin 6 => (⟨5 - j.val, by omega⟩ : Fin 6)) (fun j : Fin 6 => ⟨5 - j.val, by omega⟩) (fun j => Fin.ext (by dsimp only; omega)) (fun j => Fin.ext (by dsimp only; omega))).trans σ
  have hsum_b : ∀ (bf : Ind6 -> Nat) (k : Fin 4), (∀ j : Fin 6, bf (gI j) = if (z j).testBit k.val then 1 else 0) -> (pick.map bf).sum = ∑ j : Fin 6, if (z j).testBit k.val then 1 else 0 := by
    intro bf k hbf
    have h1 : (pick.map bf).sum = ∑ i : Fin 6, bf (gI (σ i)) := by simp only [pick, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_six]; omega
    rw [h1, Equiv.sum_comp σ (fun j => bf (gI j))]; exact sum_congr rfl fun j _ => hbf j
  have hdm : hasAnyDm4 tree4Lit (z (σr 0)) (z (σr 1)) (z (σr 2)) (z (σr 3)) (z (σr 4)) (z (σr 5)) = true := by
    refine cov4Aux_sound tree4Lit 6 indep4I [] 0 0 0 0 cov4_ok indep4I_wf pick rfl
      ⟨idx, hidx_pw, fun k => by fin_cases k <;> exact hidx_get _⟩
      ?_ _ _ _ _ _ _ ?_
    . rw [zero_add, zero_add, zero_add, zero_add, hsum_b Ind6.b0 0 (fun j => (hgI j).2.1), hsum_b Ind6.b1 1 (fun j => (hgI j).2.2.1), hsum_b Ind6.b2 2 (fun j => (hgI j).2.2.2.1), hsum_b Ind6.b3 3 (fun j => (hgI j).2.2.2.2)]; exact ⟨(hz_deg 0).1, (hz_deg 0).2, (hz_deg 1).1, (hz_deg 1).2, (hz_deg 2).1, (hz_deg 2).2, (hz_deg 3).1, (hz_deg 3).2⟩
    . have hmask : ∀ j : Fin 6, (gI j).mask = z j := fun j => (hgI j).1; simp only [pick, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.cons_append, hmask, σr, Equiv.trans_apply, Equiv.coe_fn_mk]; rfl
  unfold hasAnyDm4 at hdm
  have hhit : ∃ (f' : Fin 4 -> V) (cmap' : Fin 6 ≃ I) (sig : Nat), IsChordlessCycle M A 4 f' /\ tree4Lit.has sig = true /\ ∀ (k : Fin 4) (j : Fin 6), (((sig >>> (6 * (5 - j.val))) &&& 0x3f).testBit k.val) = decide (cmap' j ∉ used c A (f' k)) := by
    rcases Bool.or_eq_true_iff.mp hdm with h1 | h2
    . exact hasAnyRot_extract ⟨by omega, by omega⟩ σr tree4Lit rot1_4 (fun _ hx => rot1_4_lt hx) (fun _ hx k => testBit_rot1_4 hx k) 4 f hC
        (fun j => z (σr j)) (fun j => hz_lt (σr j)) (fun k j => hz_tb k (σr j)) h1
    . let frev : Fin 4 -> V := fun k => f ⟨3 - k.val, by omega⟩
      exact hasAnyRot_extract ⟨by omega, by omega⟩ σr tree4Lit rot1_4 (fun _ hx => rot1_4_lt hx) (fun _ hx k => testBit_rot1_4 hx k) 4 frev
        (isChordlessCycle_rev (by omega) hC) (fun j => rev_4 (z (σr j))) (fun j => rev_4_lt (hz_lt (σr j)))
        (fun k j => by rw [testBit_rev_4 (hz_lt (σr j)) k]; exact hz_tb ⟨3 - k.val, by omega⟩ (σr j)) h2
  obtain ⟨f', cmap', sig, hC', hhas, hsig⟩ := hhit
  rcases mem_orbits4_of_has hhas with rfl | ⟨rot, hmem⟩
  . obtain ⟨vmap, hs⟩ := mkBase_sound hL hM hc hA hmin2 hr6 (fun _ => hno3) ⟨by omega, by omega⟩ hC' cmap' (rot := 0) hsig
    have hleaf : ∀ t, (c4HiLeaves.any (. == t)) = true -> ∀ (vmap' : Fin 12 ≃ V) (cmap' : Fin 6 ≃ I) (A' : Assign), ¬ Snd hL hM hc 4 ⟨by omega, by omega⟩ vmap' cmap' A' t := by intro t ht vmap' cmap' A'; rw [List.any_eq_true] at ht; obtain ⟨u, hu, heq⟩ := ht; have htu : u = t := beq_iff_eq.mp heq; subst htu; exact checkStates_sound h4Hi u hu vmap' cmap' A'
    exact runStep_sound hleaf 200 vmap cmap' A (mkBase 4 orbit4HiSig 0) c4HiSplitScript [] hs c4HiSplit_check
  . obtain ⟨vmap, hs⟩ := mkBase_sound hL hM hc hA hmin2 hr6 (fun _ => hno3) ⟨by omega, by omega⟩ hC' cmap' hsig
    exact checkOrbits_sound h4Lo hmem hs
private lemma no_c5_of_certs {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D -> phi2 M A ≤ phi2 M D)
    (hr6 : ∀ x, rdeg M A x ≤ 6)
    (hno3 : ∀ g : Fin 3 -> V, ¬ IsChordlessCycle M A 3 g)
    {certs5 : List PackedStream} (h5 : checkOrbits 5 orbits5 certs5 = true)
    {f : Fin 5 -> V} (hC : IsChordlessCycle M A 5 f) : False := by
  have hmin := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  obtain ⟨hz_lt, hz_tb, hz_ind, hz_deg⟩ := freeMask_props hM hc hA hmin ⟨by omega, by omega⟩ hC
  let z : Fin 6 -> Nat := fun j => ∑ k : Fin 5, if j ∉ used c A (f k) then 2 ^ k.val else 0
  have hmemI := fun j : Fin 6 => indep5I_complete (z j) (hz_lt j) (hz_ind j)
  let gI : Fin 6 -> Ind6 := fun j => indep5I[(Classical.choose (hmemI j)).val]'(Classical.choose (hmemI j)).isLt
  have hgI := fun j : Fin 6 => Classical.choose_spec (hmemI j)
  obtain ⟨σ, idx, hidx_pw, hidx_get⟩ := exists_sorted_idx indep5I gI (fun j => ⟨Classical.choose (hmemI j), rfl⟩); let pick : List Ind6 := [gI (σ 0), gI (σ 1), gI (σ 2), gI (σ 3), gI (σ 4), gI (σ 5)]
  let σr : Fin 6 ≃ I := (Equiv.mk (fun j : Fin 6 => (⟨5 - j.val, by omega⟩ : Fin 6)) (fun j : Fin 6 => ⟨5 - j.val, by omega⟩) (fun j => Fin.ext (by dsimp only; omega)) (fun j => Fin.ext (by dsimp only; omega))).trans σ
  have hsum_b : ∀ (bf : Ind6 -> Nat) (k : Fin 5), (∀ j : Fin 6, bf (gI j) = if (z j).testBit k.val then 1 else 0) -> (pick.map bf).sum = ∑ j : Fin 6, if (z j).testBit k.val then 1 else 0 := by
    intro bf k hbf
    have h1 : (pick.map bf).sum = ∑ i : Fin 6, bf (gI (σ i)) := by simp only [pick, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_six]; omega
    rw [h1, Equiv.sum_comp σ (fun j => bf (gI j))]; exact sum_congr rfl fun j _ => hbf j
  have hdm : hasAnyDm5 tree5Lit (z (σr 0)) (z (σr 1)) (z (σr 2)) (z (σr 3)) (z (σr 4)) (z (σr 5)) = true := by
    refine cov5Aux_sound tree5Lit 6 indep5I [] 0 0 0 0 0 cov5_ok indep5I_mono indep5I_wf pick rfl
      ⟨idx, hidx_pw, fun k => by fin_cases k <;> exact hidx_get _⟩
      ?_ _ _ _ _ _ _ ?_
    . rw [zero_add, zero_add, zero_add, zero_add, zero_add, hsum_b Ind6.b0 0 (fun j => (hgI j).2.1), hsum_b Ind6.b1 1 (fun j => (hgI j).2.2.1), hsum_b Ind6.b2 2 (fun j => (hgI j).2.2.2.1), hsum_b Ind6.b3 3 (fun j => (hgI j).2.2.2.2.1), hsum_b Ind6.b4 4 (fun j => (hgI j).2.2.2.2.2)]; exact ⟨(hz_deg 0).1, (hz_deg 0).2, (hz_deg 1).1, (hz_deg 1).2, (hz_deg 2).1, (hz_deg 2).2, (hz_deg 3).1, (hz_deg 3).2, (hz_deg 4).1, (hz_deg 4).2⟩
    . have hmask : ∀ j : Fin 6, (gI j).mask = z j := fun j => (hgI j).1; simp only [pick, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.cons_append, hmask, σr, Equiv.trans_apply, Equiv.coe_fn_mk]; rfl
  unfold hasAnyDm5 at hdm
  have hhit : ∃ (f' : Fin 5 -> V) (cmap' : Fin 6 ≃ I) (sig : Nat), IsChordlessCycle M A 5 f' /\ tree5Lit.has sig = true /\ ∀ (k : Fin 5) (j : Fin 6), (((sig >>> (6 * (5 - j.val))) &&& 0x3f).testBit k.val) = decide (cmap' j ∉ used c A (f' k)) := by
    rcases Bool.or_eq_true_iff.mp hdm with h1 | h2
    . exact hasAnyRot_extract ⟨by omega, by omega⟩ σr tree5Lit rot1_5 (fun _ hx => rot1_5_lt hx) (fun _ hx k => testBit_rot1_5 hx k) 5 f hC
        (fun j => z (σr j)) (fun j => hz_lt (σr j)) (fun k j => hz_tb k (σr j)) h1
    . let frev : Fin 5 -> V := fun k => f ⟨4 - k.val, by omega⟩
      exact hasAnyRot_extract ⟨by omega, by omega⟩ σr tree5Lit rot1_5 (fun _ hx => rot1_5_lt hx) (fun _ hx k => testBit_rot1_5 hx k) 5 frev
        (isChordlessCycle_rev (by omega) hC) (fun j => rev_5 (z (σr j))) (fun j => rev_5_lt (hz_lt (σr j)))
        (fun k j => by rw [testBit_rev_5 (hz_lt (σr j)) k]; exact hz_tb ⟨4 - k.val, by omega⟩ (σr j)) h2
  obtain ⟨f', cmap', sig, hC', hhas, hsig⟩ := hhit; obtain ⟨rot, hmem⟩ := mem_orbits5_of_has hhas
  obtain ⟨vmap, hs⟩ := mkBase_sound hL hM hc hA hmin2 hr6 (fun _ => hno3) ⟨by omega, by omega⟩ hC' cmap' hsig
  exact checkOrbits_sound h5 hmem hs
private lemma no_c6_of_certs {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D -> phi2 M A ≤ phi2 M D)
    (hr6 : ∀ x, rdeg M A x ≤ 6)
    (hno3 : ∀ g : Fin 3 -> V, ¬ IsChordlessCycle M A 3 g)
    {certs6 : List PackedStream} (h6 : checkOrbits 6 orbits6 certs6 = true)
    {f : Fin 6 -> V} (hC : IsChordlessCycle M A 6 f) : False := by
  have hmin := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  obtain ⟨hz_lt, hz_tb, hz_ind, hz_deg⟩ := freeMask_props hM hc hA hmin ⟨by omega, by omega⟩ hC
  let z : Fin 6 -> Nat := fun j => ∑ k : Fin 6, if j ∉ used c A (f k) then 2 ^ k.val else 0
  have hmemI := fun j : Fin 6 => indep6I_complete (z j) (hz_lt j) (hz_ind j)
  let gI : Fin 6 -> Ind6 := fun j => indep6I[(Classical.choose (hmemI j)).val]'(Classical.choose (hmemI j)).isLt
  have hgI := fun j : Fin 6 => Classical.choose_spec (hmemI j)
  obtain ⟨σ, idx, hidx_pw, hidx_get⟩ := exists_sorted_idx indep6I gI (fun j => ⟨Classical.choose (hmemI j), rfl⟩); let pick : List Ind6 := [gI (σ 0), gI (σ 1), gI (σ 2), gI (σ 3), gI (σ 4), gI (σ 5)]
  let σr : Fin 6 ≃ I := (Equiv.mk (fun j : Fin 6 => (⟨5 - j.val, by omega⟩ : Fin 6)) (fun j : Fin 6 => ⟨5 - j.val, by omega⟩) (fun j => Fin.ext (by dsimp only; omega)) (fun j => Fin.ext (by dsimp only; omega))).trans σ
  have hsum_b : ∀ (bf : Ind6 -> Nat) (k : Fin 6), (∀ j : Fin 6, bf (gI j) = if (z j).testBit k.val then 1 else 0) -> (pick.map bf).sum = ∑ j : Fin 6, if (z j).testBit k.val then 1 else 0 := by
    intro bf k hbf
    have h1 : (pick.map bf).sum = ∑ i : Fin 6, bf (gI (σ i)) := by simp only [pick, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_six]; omega
    rw [h1, Equiv.sum_comp σ (fun j => bf (gI j))]; exact sum_congr rfl fun j _ => hbf j
  have hdm : hasAnyDm6 tree6Lit (z (σr 0)) (z (σr 1)) (z (σr 2)) (z (σr 3)) (z (σr 4)) (z (σr 5)) = true := by
    refine cov6Aux_sound tree6Lit 6 indep6I [] 0 0 0 0 0 0 cov6_ok indep6I_mono indep6I_wf pick rfl
      ⟨idx, hidx_pw, fun k => by fin_cases k <;> exact hidx_get _⟩
      ?_ _ _ _ _ _ _ ?_
    . rw [zero_add, zero_add, zero_add, zero_add, zero_add, zero_add, hsum_b Ind6.b0 0 (fun j => (hgI j).2.1), hsum_b Ind6.b1 1 (fun j => (hgI j).2.2.1), hsum_b Ind6.b2 2 (fun j => (hgI j).2.2.2.1), hsum_b Ind6.b3 3 (fun j => (hgI j).2.2.2.2.1), hsum_b Ind6.b4 4 (fun j => (hgI j).2.2.2.2.2.1), hsum_b Ind6.b5 5 (fun j => (hgI j).2.2.2.2.2.2)]
      exact ⟨(hz_deg 0).1, (hz_deg 0).2, (hz_deg 1).1, (hz_deg 1).2, (hz_deg 2).1, (hz_deg 2).2, (hz_deg 3).1, (hz_deg 3).2, (hz_deg 4).1, (hz_deg 4).2, (hz_deg 5).1, (hz_deg 5).2⟩
    . have hmask : ∀ j : Fin 6, (gI j).mask = z j := fun j => (hgI j).1; simp only [pick, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.cons_append, hmask, σr, Equiv.trans_apply, Equiv.coe_fn_mk]; rfl
  unfold hasAnyDm6 at hdm
  have hhit : ∃ (f' : Fin 6 -> V) (cmap' : Fin 6 ≃ I) (sig : Nat), IsChordlessCycle M A 6 f' /\ tree6Lit.has sig = true /\ ∀ (k : Fin 6) (j : Fin 6), (((sig >>> (6 * (5 - j.val))) &&& 0x3f).testBit k.val) = decide (cmap' j ∉ used c A (f' k)) := by
    rcases Bool.or_eq_true_iff.mp hdm with h1 | h2
    . exact hasAnyRot_extract ⟨by omega, by omega⟩ σr tree6Lit rot1_6 (fun _ hx => rot1_6_lt hx) (fun _ hx k => testBit_rot1_6 hx k) 6 f hC
        (fun j => z (σr j)) (fun j => hz_lt (σr j)) (fun k j => hz_tb k (σr j)) h1
    . let frev : Fin 6 -> V := fun k => f ⟨5 - k.val, by omega⟩
      exact hasAnyRot_extract ⟨by omega, by omega⟩ σr tree6Lit rot1_6 (fun _ hx => rot1_6_lt hx) (fun _ hx k => testBit_rot1_6 hx k) 6 frev
        (isChordlessCycle_rev (by omega) hC) (fun j => rev_6 (z (σr j))) (fun j => rev_6_lt (hz_lt (σr j)))
        (fun k j => by rw [testBit_rev_6 (hz_lt (σr j)) k]; exact hz_tb ⟨5 - k.val, by omega⟩ (σr j)) h2
  obtain ⟨f', cmap', sig, hC', hhas, hsig⟩ := hhit; obtain ⟨rot, hmem⟩ := mem_orbits6_of_has hhas
  obtain ⟨vmap, hs⟩ := mkBase_sound hL hM hc hA hmin2 hr6 (fun _ => hno3) ⟨by omega, by omega⟩ hC' cmap' hsig
  exact checkOrbits_sound h6 hmem hs
end E19K6Proof
namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
def H1 : Prop :=
  (∃ certs3 : List E19K6Cert.PackedStream, E19K6Cert.checkOrbits 3 E19K6Cert.orbits3 certs3 = true) /\
  (∃ certs5 : List E19K6Cert.PackedStream, E19K6Cert.checkOrbits 5 E19K6Cert.orbits5 certs5 = true) /\
  (∃ certs6 : List E19K6Cert.PackedStream, E19K6Cert.checkOrbits 6 E19K6Cert.orbits6 certs6 = true)
def H2 : Prop :=
  ∃ certs4Lo : List E19K6Cert.PackedStream, E19K6Cert.checkOrbits 4 E19K6Cert.orbits4Lo certs4Lo = true
def H3 : Prop :=
  ∃ certs4Hi : List E19K6Cert.PackedStream, E19K6Cert.checkStates E19K6Cert.c4HiLeaves certs4Hi = true
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  rintro ⟨⟨c3, h3⟩, ⟨c5, h5⟩, ⟨c6, h6⟩⟩ ⟨c4Lo, h4Lo⟩ ⟨c4Hi, h4Hi⟩ L M hL hM _htwo c hc _hbal A hA hmin2 hr6
  have hnc3 : ∀ f : Fin 3 -> V, ¬ IsChordlessCycle M A 3 f :=
    fun _ hC => E19K6Proof.no_c3_of_certs hL hM hc hA hmin2 hr6 h3 hC
  exact ⟨hnc3,
         fun _ hC => E19K6Proof.no_c4_of_certs hL hM hc hA hmin2 hr6 hnc3 h4Lo h4Hi hC,
         fun _ hC => E19K6Proof.no_c5_of_certs hL hM hc hA hmin2 hr6 hnc3 h5 hC,
         fun _ hC => E19K6Proof.no_c6_of_certs hL hM hc hA hmin2 hr6 hnc3 h6 hC⟩
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
