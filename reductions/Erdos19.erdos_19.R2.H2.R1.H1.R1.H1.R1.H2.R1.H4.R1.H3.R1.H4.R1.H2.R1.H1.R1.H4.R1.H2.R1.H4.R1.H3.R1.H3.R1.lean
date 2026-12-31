import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-! Reduction of P4.H4.R1.H3.R1.H3 (refuting all 54 overfull 5-critical subgraphs):
    34 graphs killed in 0 ops by alpha(H)=4; 20 surviving graphs split 4-way via O(1) pure replay certificates. -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree QuadFrame QuadCore
  QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi cblk csz balScore nb S5 e5 phi2 IsChordlessCycle cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

open private overfull54 edgeBlock graphOfEdges HasBipS5
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

namespace E19H3Refute
open Finset E19QuadTight E19H4Absorb7Pd9 E19H3Root
open scoped Classical

-- ============================================================
-- Section 1: Bitmask primitives & Pure O(1) Replay Checker
-- ============================================================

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

private def set3 (m v val : Nat) : Nat :=
  let sh := v * 3
  let cur := (m >>> sh) &&& 7
  (m - (cur <<< sh)) ||| ((val &&& 7) <<< sh)

private def or12 (m u v : Nat) : Nat := m ||| (1 <<< (u * 12 + v)) ||| (1 <<< (v * 12 + u))
private def or7  (m v mask : Nat) : Nat := m ||| ((mask &&& 0x7f) <<< (v * 7))

private def or12MaskGo (v mask : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | w + 1, acc => if (mask &&& (1 <<< w)) != 0 then or12MaskGo v mask w (or12 acc v w) else or12MaskGo v mask w acc

private def or12Mask (m v mask : Nat) : Nat := or12MaskGo v mask 12 m

private structure State where
  rYes   : Nat
  rNo    : Nat
  uYes   : Nat
  uNo    : Nat
  aMask  : Nat
  aNo    : Nat
  aNbr   : Nat
  rdLo   : Nat
  rdHi   : Nat
  acCnt  : Nat
  uLo    : Nat
  cap8   : Nat
  aEdges : List (Nat × Nat × Nat)

private def sumCap (s : State) (v : Nat) : Nat := if (s.cap8 &&& (1 <<< v)) != 0 then 9 else 10
private def pdMax  (s : State) (v : Nat) : Nat := if (s.cap8 &&& (1 <<< v)) != 0 then 8 else 9

private def addAEdge (s : State) (a b c : Nat) : Option State :=
  let rya := get12 s.rYes a; let ana := get12 s.aNbr a; let cb := 1 <<< c
  if a == b || ((rya ||| ana) &&& (1 <<< b)) != 0 then none
  else if (((get7 s.aMask a ||| get7 s.aNo a ||| get7 s.uNo a) &&& cb) != 0) ||
          (((get7 s.aMask b ||| get7 s.aNo b ||| get7 s.uNo b) &&& cb) != 0) then none
  else
    some { s with
      rNo := or12 s.rNo a b, aNbr := or12 s.aNbr a b,
      aMask := or7 (or7 s.aMask a cb) b cb, uYes := or7 (or7 s.uYes a cb) b cb,
      acCnt := set3 (set3 s.acCnt a (get3 s.acCnt a + 1)) b (get3 s.acCnt b + 1),
      aEdges := s.aEdges ++ [(a, b, c)] }

private def sameW (s : State) (a b : Nat) : Bool :=
  if a == b then true
  else if get3 s.acCnt a != 0 || get3 s.acCnt b != 0 then false
  else
    let m := (0xfff - ((1 <<< a) ||| (1 <<< b))) &&& 0xfff
    ((get12 s.rYes a &&& m) == (get12 s.rYes b &&& m)) &&
    ((get12 s.rNo a &&& m) == (get12 s.rNo b &&& m)) &&
    ((get12 s.aNbr a &&& m) == (get12 s.aNbr b &&& m)) &&
    ((get12 s.rYes a &&& (1 <<< b)) == 0) && ((get12 s.aNbr a &&& (1 <<< b)) == 0) &&
    (get7 s.uYes a == get7 s.uYes b) && (get7 s.uNo a == get7 s.uNo b) &&
    (get7 s.aMask a == get7 s.aMask b) && (get7 s.aNo a == get7 s.aNo b) &&
    (get3 s.rdLo a == get3 s.rdLo b) && (get3 s.rdHi a == get3 s.rdHi b) &&
    (get3 s.uLo a == get3 s.uLo b) && (((s.cap8 >>> a) &&& 1) == ((s.cap8 >>> b) &&& 1))

private def getEdge : List (Nat × Nat) → Nat → Option (Nat × Nat)
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: es, k + 1 => getEdge es k

private def getAE : List (Nat × Nat × Nat) → Nat → Option (Nat × Nat × Nat)
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: es, k + 1 => getAE es k

private def stepV (st : State) (v : Nat) : Option State :=
  if v >= 12 then some st else
  let ryv := get12 st.rYes v; let rnv := get12 st.rNo v
  let uyv := get7 st.uYes v;  let unv := get7 st.uNo v
  let amv := get7 st.aMask v; let anov := get7 st.aNo v
  let anbrv := get12 st.aNbr v
  if (ryv &&& rnv) != 0 || (uyv &&& unv) != 0 || (amv &&& (unv ||| anov)) != 0 || (anbrv &&& ryv) != 0 then none
  else
    let ry := popc12 ryv; let rn := popc12 rnv
    let uyRaw := popc7 uyv; let uy := max uyRaw (get3 st.uLo v)
    let un := popc7 unv; let tdLo := popc7 (uyv &&& anov)
    let sCap := sumCap st v; let pMax := pdMax st v
    let acv := get3 st.acCnt v; let nLo := max (get3 st.rdLo v) ry
    if 12 < rn || sCap < uy || pMax < acv || 11 < acv + 2 * tdLo then none
    else
      let nHi := min (get3 st.rdHi v) (min 5 (min (12 - rn) (min (sCap - uy) (min (pMax - acv) (11 - acv - 2 * tdLo)))))
      let avACnt := popc7 ((0x7f - (unv ||| amv ||| anov)) &&& 0x7f)
      if pMax < nLo || 7 < un || sCap < nLo || 11 < nLo then none
      else
        let acMax := min (pMax - nLo) (acv + avACnt)
        let uHi := min (7 - un) (min (sCap - nLo) ((11 - nLo + acMax) / 2))
        let needA := max acv (if 2 * uy + nLo > 11 then 2 * uy + nLo - 11 else 0)
        let pdLo := nLo + needA
        if nLo > nHi || uy > uHi || avACnt + acv < needA || pdLo > pMax || 11 < pdLo || uHi < needA then none
        else
          let st1 := { st with rdLo := set3 st.rdLo v nLo, rdHi := set3 st.rdHi v nHi }
          let st2 := if uyRaw == uHi then { st1 with uNo := or7 st1.uNo v ((0x7f - uyv) &&& 0x7f) } else st1
          let st3 := if nLo + acv == pMax then { st2 with aNo := or7 st2.aNo v ((0x7f - amv) &&& 0x7f) } else st2
          let st4 := if nLo == 12 - rn then { st3 with rYes := or12Mask st3.rYes v ((0xfff - rnv) &&& 0xfff) } else st3
          let st5 := if ry == nHi then { st4 with rNo := or12Mask st4.rNo v ((0xfff - ryv) &&& 0xfff) } else st4
          some st5

private def stepEdge (st : State) (a b : Nat) : Option State :=
  if a >= 12 || b >= 12 then some st else
  let uya := get7 st.uYes a; let uyb := get7 st.uYes b
  let una := get7 st.uNo a;  let unb := get7 st.uNo b
  let ov := popc7 (uya &&& uyb)
  let lim := sumCap st a + sumCap st b - 7
  let la := get3 st.rdLo a; let lb := get3 st.rdLo b
  if (una &&& unb) != 0 || ov + la + lb > lim then none
  else
    let ha := min (get3 st.rdHi a) (lim - ov - lb)
    let hb := min (get3 st.rdHi b) (lim - ov - la)
    some { st with uYes := or7 (or7 st.uYes a (uya ||| unb)) b (uyb ||| una),
                    rdHi := set3 (set3 st.rdHi a ha) b hb }

private def sumRUGo (st : State) : Nat → Nat → Nat
  | 0, acc => acc
  | v + 1, acc =>
    let nLo := max (get3 st.rdLo v) (popc12 (get12 st.rYes v))
    let uy := max (popc7 (get7 st.uYes v)) (get3 st.uLo v)
    sumRUGo st v (acc + nLo + uy)

private def sumPdGo (st : State) : Nat → Nat → Nat
  | 0, acc => acc
  | v + 1, acc =>
    let nLo := max (get3 st.rdLo v) (popc12 (get12 st.rYes v))
    let uy := max (popc7 (get7 st.uYes v)) (get3 st.uLo v)
    let needA := max (get3 st.acCnt v) (if 2 * uy + nLo > 11 then 2 * uy + nLo - 11 else 0)
    sumPdGo st v (acc + nLo + needA)

private def mkMustD9Go (st : State) : Nat → Nat → Nat
  | 0, m9 => m9
  | v + 1, m9 =>
    let nLo := max (get3 st.rdLo v) (popc12 (get12 st.rYes v))
    let uy := max (popc7 (get7 st.uYes v)) (get3 st.uLo v)
    let needA := max (get3 st.acCnt v) (if 2 * uy + nLo > 11 then 2 * uy + nLo - 11 else 0)
    let m9' := if nLo + uy >= 10 || nLo + needA >= 9 then m9 ||| (1 <<< v) else m9
    mkMustD9Go st v m9'

private def mkMustD9 (st : State) : Nat := mkMustD9Go st 12 0

private def checkSumFail (st : State) (r : Nat) : Bool :=
  if r == 0 then sumRUGo st 12 0 > 100
  else if r == 1 then sumPdGo st 12 0 > 72
  else if r == 2 then popc12 (mkMustD9 st) > 5
  else false

private def sa_mkMF (st : State) (c : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, mu, fb => (mu, fb)
  | v + 1, mu, fb =>
    sa_mkMF st c v
      (if (get7 st.uNo v &&& (1 <<< c)) != 0 then mu ||| (1 <<< v) else mu)
      (if (get7 st.uYes v &&& (1 <<< c)) != 0 then fb ||| (1 <<< v) else fb)

private def sa_bestI (fullM must forb : Nat) : List Nat → Bool → Nat → Bool × Nat
  | [], fnd, bc => (fnd, bc)
  | ind :: rest, fnd, bc =>
    if (ind &&& must) == must then
      let sz := popc12 (ind &&& (fullM - forb))
      sa_bestI fullM must forb rest true (if fnd then max bc sz else sz)
    else sa_bestI fullM must forb rest fnd bc

private def sa_evalC (n fullM : Nat) (inds : List Nat) (st : State) : Nat → Nat → Option (Nat × List (Nat × Nat × Nat))
  | 0, tot => some (tot, [])
  | c + 1, tot =>
    let (must, forb) := sa_mkMF st c n 0 0
    let (fnd, bc) := sa_bestI fullM must forb inds false 0
    if !fnd then none
    else match sa_evalC n fullM inds st c (tot + bc) with
      | none => none
      | some (t2, lst) => some (t2, (bc, must, forb) :: lst)

private def sa_sumRdOut (n : Nat) (st : State) : Nat → Nat → Nat → Nat × Nat
  | 0, sH, oRU => (sH, oRU)
  | v + 1, sH, oRU =>
    if v < n then sa_sumRdOut n st v (sH + get3 st.rdLo v) oRU
    else sa_sumRdOut n st v sH (oRU + get3 st.rdLo v + max (popc7 (get7 st.uYes v)) (get3 st.uLo v))

private def sa_scanI (fullM must forb minNeed : Nat) : List Nat → Bool → Nat → Nat → Bool × Nat × Nat
  | [], any, inter, uni => (any, inter, uni)
  | ind :: rs, any, inter, uni =>
    if (ind &&& must) == must then
      let av := ind &&& (fullM - forb); let sz := popc12 av
      if sz >= minNeed then sa_scanI fullM must forb minNeed rs true (if sz == minNeed then inter &&& av else 0) (uni ||| av)
      else sa_scanI fullM must forb minNeed rs any inter uni
    else sa_scanI fullM must forb minNeed rs any inter uni

private def sa_applyV (c newYes newNo : Nat) : Nat → State → State
  | 0, sx => sx
  | v + 1, sx =>
    let sx1 := if (newYes &&& (1 <<< v)) != 0 then { sx with uYes := or7 sx.uYes v (1 <<< c) } else sx
    let sx2 := if (newNo &&& (1 <<< v)) != 0 then { sx1 with uNo := or7 sx1.uNo v (1 <<< c) } else sx1
    sa_applyV c newYes newNo v sx2

private def sa_propC (n fullM slack : Nat) (inds : List Nat) : Nat → List (Nat × Nat × Nat) → State → Option State
  | _, [], s0 => some s0
  | c, (bc, must, forb) :: rest, s0 =>
    if bc <= slack then sa_propC n fullM slack inds (c - 1) rest s0
    else
      let minNeed := bc - slack
      let (any, inter, uni) := sa_scanI fullM must forb minNeed inds false fullM 0
      if !any then none
      else
        let newYes := (fullM - uni) &&& (fullM - forb)
        let newNo := inter &&& (fullM - must)
        sa_propC n fullM slack inds (c - 1) rest (sa_applyV c newYes newNo n s0)

private def stepAlpha (n : Nat) (inds : List Nat) (doProp : Bool) (st : State) : Option State :=
  let fullM := (1 <<< n) - 1
  match sa_evalC n fullM inds st 7 0 with
  | none => none
  | some (maxSumFreeH, infoC) =>
    let (sumRdH, outRU) := sa_sumRdOut n st 12 0 0
    if sumRdH + 7 * n + outRU > 100 + maxSumFreeH then none
    else if !doProp then some st
    else
      let slack := 100 + maxSumFreeH - (sumRdH + 7 * n + outRU)
      if slack > 2 then some st
      else sa_propC n fullM slack inds 6 infoC st

private def ceo_mkFc (st : State) (c : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | u + 1, acc => if (get7 st.uNo u &&& (1 <<< c)) != 0 then ceo_mkFc st c u (acc ||| (1 <<< u)) else ceo_mkFc st c u acc

private def ceo_maxRd (st : State) (mk : Nat) : Nat → Nat → Nat
  | 0, mx => mx
  | u + 1, mx => if (mk &&& (1 <<< u)) != 0 then ceo_maxRd st mk u (max mx (get3 st.rdLo u)) else ceo_maxRd st mk u mx

private def ceo_hasPartner (st : State) (v c fc ryv forbV unv rdHiv uFreeV maxRdU uFreeCnt : Nat) : Nat → Bool
  | 0 => false
  | w + 1 =>
    let okW :=
      if w == v || (forbV &&& (1 <<< w)) != 0 || ((get7 st.uNo w ||| get7 st.aMask w ||| get7 st.aNo w) &&& (1 <<< c)) != 0 then false
      else
        let ok1 :=
          if uFreeV == 0 then true
          else if get3 st.rdHi w + 1 < maxRdU || (unv &&& get7 st.uNo w) != 0 then false
          else
            let wFree := (get12 st.rYes w &&& fc) &&& (0xfff - (1 <<< v))
            if uFreeCnt >= 2 && wFree != 0 then false
            else if uFreeCnt == 1 && (wFree &&& (0xfff - uFreeV)) != 0 then false
            else true
        if !ok1 then false
        else
          let uFreeW := get12 st.rYes w &&& fc
          if uFreeW == 0 then true
          else if rdHiv + 1 < ceo_maxRd st uFreeW 12 0 || (unv &&& get7 st.uNo w) != 0 then false
          else
            let uFreeWCnt := popc12 uFreeW
            let vFree := (ryv &&& fc) &&& (0xfff - (1 <<< w))
            if uFreeWCnt >= 2 && vFree != 0 then false
            else if uFreeWCnt == 1 && (vFree &&& (0xfff - uFreeW)) != 0 then false
            else true
    okW || ceo_hasPartner st v c fc ryv forbV unv rdHiv uFreeV maxRdU uFreeCnt w

private def checkEagerOne (st : State) (v c : Nat) : Bool :=
  if v >= 12 || c >= 7 || ((get7 st.aMask v &&& (1 <<< c)) != 0) then false else
  let fc := ceo_mkFc st c 12 0
  let ryv := get12 st.rYes v; let forbV := ryv ||| get12 st.aNbr v
  let unv := get7 st.uNo v; let rdHiv := get3 st.rdHi v
  let uFreeV := ryv &&& fc
  let maxRdU := if uFreeV != 0 then ceo_maxRd st uFreeV 12 0 else 0
  let uFreeCnt := popc12 uFreeV
  !ceo_hasPartner st v c fc ryv forbV unv rdHiv uFreeV maxRdU uFreeCnt 12

private def sae_goZ (u v w c : Nat) : Nat → State → State
  | 0, s0 => s0
  | z + 1, s0 =>
    if z == u || z == v || z == w then sae_goZ u v w c z s0
    else
      let s1 := if (get12 s0.rYes w &&& (1 <<< z)) != 0 then { s0 with uYes := or7 s0.uYes z (1 <<< c) } else s0
      let s2 := if (get7 s1.uNo z &&& (1 <<< c)) != 0 then { s1 with rNo := or12 s1.rNo w z } else s1
      sae_goZ u v w c z s2

private def sae_mk5 (st : State) : Nat → Nat → Nat → Nat × Nat
  | 0, s5, p5 => (s5, p5)
  | i + 1, s5, p5 =>
    sae_mk5 st i
      (if get3 st.rdLo i == 5 then s5 ||| (1 <<< i) else s5)
      (if get3 st.rdHi i == 5 then p5 ||| (1 <<< i) else p5)

private def stepAE (st : State) (k dir u : Nat) : Option State :=
  match getAE st.aEdges k with
  | none => some st
  | some (ea, eb, c) =>
    let v := if dir == 0 then ea else eb; let w := if dir == 0 then eb else ea
    if u == v || u == w || (get12 st.rYes v &&& (1 <<< u)) == 0 || (get7 st.uNo u &&& (1 <<< c)) == 0 then some st
    else
      let ldu := get3 st.rdLo u
      let nlw := if ldu > 0 then max (get3 st.rdLo w) (ldu - 1) else get3 st.rdLo w
      let stA := { st with uYes := or7 (or7 st.uYes w (get7 st.uNo v)) v (get7 st.uNo w), rdLo := set3 st.rdLo w nlw }
      let stB := sae_goZ u v w c 12 stA
      if get3 stB.rdLo u == 5 && get3 stB.rdLo w < 5 then
        let (s5m, p5m) := sae_mk5 stB 12 0 0
        let d5u := popc12 (get12 stB.rYes u &&& s5m)
        let candW := (0xfff - get12 stB.rNo w) &&& p5m &&& (0xfff - ((1 <<< w) ||| (1 <<< u)))
        let d5wMax := min (get3 stB.rdHi w) (popc12 candW)
        let v5 := if get3 stB.rdHi v == 5 then 1 else 0
        if d5wMax + v5 < d5u then
          if get3 stB.rdHi w < 5 then none else some { stB with rdLo := set3 stB.rdLo w 5 }
        else some stB
      else some stB

private structure OpStream where
  words : List Nat
  cur : Nat
  slot : Nat
  rem : Nat

private def mkOS (cnt : Nat) (ws : List Nat) : OpStream := ⟨ws, 0, 0, cnt⟩

private def popOp (os : OpStream) : Option (Nat × OpStream) :=
  if os.rem == 0 then none
  else if os.slot > 0 then some (os.cur &&& 0xffff, ⟨os.words, os.cur >>> 16, os.slot - 1, os.rem - 1⟩)
  else match os.words with | [] => none | w :: rest => some (w &&& 0xffff, ⟨rest, w >>> 16, 2, os.rem - 1⟩)

private def forDown (f : Nat → OpStream → Bool × OpStream) : Nat → OpStream → Bool × OpStream
  | 0, o => (true, o)
  | k + 1, o => let (ok, o1) := f k o; if !ok then (false, o1) else forDown f k o1

private def forDownSeen (f : Nat → Nat → OpStream → Bool × Nat × OpStream) : Nat → Nat → OpStream → Bool × OpStream
  | 0, _, o => (true, o)
  | k + 1, seen, o => let (ok, seen1, o1) := f k seen o; if !ok then (false, o1) else forDownSeen f k seen1 o1

private def hasDupWGo (s : State) (seen ww : Nat) : Nat → Bool
  | 0 => false
  | u + 1 => (((seen &&& (1 <<< u)) != 0) && sameW s u ww) || hasDupWGo s seen ww u

private def hasDupW (s : State) (seen ww : Nat) : Bool := hasDupWGo s seen ww ww

private def runPure (n : Nat) (edges : List (Nat × Nat)) (inds : List Nat) : Nat → State → OpStream → Bool × OpStream
  | 0, _, os => (false, os)
  | f + 1, s, os =>
    match popOp os with
    | none => (false, os)
    | some (w, os1) =>
      let op := w &&& 0xf; let p := w >>> 4
      if op == 0 then
        match stepV s (p &&& 0xf) with | none => (true, os1) | some _ => (false, os1)
      else if op == 1 then
        match getEdge edges p with
        | none => (false, os1)
        | some (a, b) => match stepEdge s a b with | none => (true, os1) | some _ => (false, os1)
      else if op == 2 then
        (checkSumFail s (p &&& 7), os1)
      else if op == 3 then
        match stepAlpha n inds false s with | none => (true, os1) | some _ => (false, os1)
      else if op == 4 then
        match stepAE s (p >>> 5) ((p >>> 4) &&& 1) (p &&& 0xf) with | none => (true, os1) | some _ => (false, os1)
      else if op == 5 then
        match stepV s (p &&& 0xf) with | none => (true, os1) | some s' => runPure n edges inds f s' os1
      else if op == 6 then
        match getEdge edges p with
        | none => (false, os1)
        | some (a, b) => match stepEdge s a b with | none => (true, os1) | some s' => runPure n edges inds f s' os1
      else if op == 7 then
        let a := p &&& 0xf; let b := (p >>> 4) &&& 0xf; let c := (p >>> 8) &&& 0xf
        if a >= 12 || b >= 12 || c >= 12 || get3 s.rdLo a < 5 || get3 s.rdLo b < 5 || (get12 s.rYes a &&& (1 <<< b)) == 0 then (false, os1)
        else if (get12 s.rYes a &&& (1 <<< c)) != 0 && (get12 s.rYes b &&& (1 <<< c)) != 0 then
          if get3 s.rdLo c >= 5 then (true, os1)
          else runPure n edges inds f { s with rdHi := set3 s.rdHi c (min (get3 s.rdHi c) 4) } os1
        else if get3 s.rdLo c >= 5 && (get12 s.rYes a &&& (1 <<< c)) != 0 then
          runPure n edges inds f { s with rNo := or12 s.rNo b c } os1
        else if get3 s.rdLo c >= 5 && (get12 s.rYes b &&& (1 <<< c)) != 0 then
          runPure n edges inds f { s with rNo := or12 s.rNo a c } os1
        else (false, os1)
      else if op == 8 then
        let v := p &&& 0xf; let c := (p >>> 4) &&& 7
        if !checkEagerOne s v c then (false, os1)
        else runPure n edges inds f { s with aNo := or7 s.aNo v (1 <<< c) } os1
      else if op == 9 then
        match stepAE s (p >>> 5) ((p >>> 4) &&& 1) (p &&& 0xf) with | none => (true, os1) | some s' => runPure n edges inds f s' os1
      else if op == 10 then
        let m9 := mkMustD9 s
        if popc12 m9 == 5 then runPure n edges inds f { s with cap8 := s.cap8 ||| ((0xfff - m9) &&& 0xfff) } os1
        else (false, os1)
      else if op == 11 then
        match stepAlpha n inds true s with | none => (true, os1) | some s' => runPure n edges inds f s' os1
      else if op == 12 then
        let v := p &&& 0xf; let cmask := (p >>> 4) &&& 0x7f
        if v >= 12 then (false, os1) else
        let uy := max (popc7 (get7 s.uYes v)) (get3 s.uLo v)
        let need := if 2 * uy + get3 s.rdLo v > 11 then 2 * uy + get3 s.rdLo v - 11 else 0
        let acv := get3 s.acCnt v
        let av := (0x7f - (get7 s.uNo v ||| get7 s.aMask v ||| get7 s.aNo v)) &&& 0x7f
        if acv >= need || (cmask &&& av) != cmask then (false, os1)
        else if popc7 av < need - acv then (true, os1)
        else if popc7 cmask <= popc7 av - (need - acv) then (false, os1)
        else
          forDown (fun k o =>
            let c := 6 - k
            if (cmask &&& (1 <<< c)) == 0 then (true, o)
            else
              forDownSeen (fun j seen o0 =>
                let ww := 11 - j
                if ww == v || ((get12 s.rYes v ||| get12 s.aNbr v) &&& (1 <<< ww)) != 0 ||
                   ((get7 s.aMask ww ||| get7 s.aNo ww ||| get7 s.uNo ww) &&& (1 <<< c)) != 0 ||
                   hasDupW s seen ww then (true, seen, o0)
                else
                  let seen' := seen ||| (1 <<< ww)
                  match addAEdge s v ww c with
                  | none => (true, seen', o0)
                  | some t => let (ok, o1) := runPure n edges inds f t o0; (ok, seen', o1)) 12 0 o) 7 os1
      else if op == 13 then
        let v := p &&& 0xf; let c := (p >>> 4) &&& 7
        if v >= 12 || c >= 7 then (false, os1) else
        let (ok1, os2) := runPure n edges inds f { s with uYes := or7 s.uYes v (1 <<< c) } os1
        if !ok1 then (false, os2) else runPure n edges inds f { s with uNo := or7 s.uNo v (1 <<< c) } os2
      else (false, os1)

private def mkDiagGo : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => mkDiagGo i (acc ||| (1 <<< (i * 12 + i)))

private def mkS5Go (uMin : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, rd, ul => (rd, ul)
  | i + 1, rd, ul => mkS5Go uMin i (set3 rd i 5) (set3 ul i uMin)

private def mkHi5Go : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => mkHi5Go i (set3 acc i 5)

private def initState (s am v0 f0 : Nat) : State :=
  let uMin := 7 - popc7 f0
  let (rdLo0, uLo0) := mkS5Go uMin s 0 0
  { rYes := am, rNo := mkDiagGo 12 0, uYes := or7 0 v0 ((0x7f - f0) &&& 0x7f), uNo := or7 0 v0 f0,
     aMask := 0, aNo := 0, aNbr := 0, rdLo := rdLo0, rdHi := mkHi5Go 12 0, acCnt := 0, uLo := uLo0, cap8 := 0, aEdges := [] }

-- ============================================================
-- Section 2: Tables for all 54 overfull graphs (34 alpha=4 + 20 replay)
-- ============================================================
private def getGraph54 : Nat → Nat × Nat × Nat × List (Nat × Nat)
  | 0 => (7, 4, 0xf00f00f07307307c07c, [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)])
  | 1 => (9, 6, 0x2701b03c1470c70c71781b81b8, [(0, 3), (0, 4), (0, 5), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 8), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 8)])
  | 2 => (9, 6, 0x3601b02d1471870c71781b80f8, [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 8), (3, 6), (3, 7), (4, 7), (4, 8), (5, 6), (5, 8)])
  | 3 => (11, 8, 0x20741901e01f01f01f3e03e05e05e06e0, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 5), (2, 6), (2, 7), (2, 8), (2, 10), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (9, 10)])
  | 4 => (11, 8, 0x1b01702d01f01f11e6e05e03e06e07c0, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (4, 5), (4, 6), (4, 7), (4, 9), (4, 10), (5, 8)])
  | 5 => (11, 8, 0x3414a441a20f40f20f10f1f02f01f04f0, [(0, 4), (0, 5), (0, 6), (0, 7), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (5, 9), (6, 10), (7, 9), (8, 10), (9, 10)])
  | 6 => (11, 8, 0x3214d040e20f20f40f20f1f01f01f04f0, [(0, 4), (0, 5), (0, 6), (0, 7), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (5, 10), (6, 9), (7, 9), (8, 10), (9, 10)])
  | 7 => (11, 8, 0x33044548a10f20f40f40f1f02f01f02f0, [(0, 4), (0, 5), (0, 6), (0, 7), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 10), (5, 10), (6, 9), (7, 8), (8, 10), (9, 10)])
  | 8 => (11, 8, 0x36049140e20f40f40f20f1f01f01f02f0, [(0, 4), (0, 5), (0, 6), (0, 7), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (5, 10), (6, 10), (7, 9), (8, 10), (9, 10)])
  | 9 => (11, 8, 0x26149101e20f40f40f30e1f01f01f06e0, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 10), (6, 10), (7, 9), (9, 10)])
  | 10 => (11, 8, 0x2b0d103620f20f50d30e4f01f05d06e0, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 8), (4, 9), (5, 8), (5, 10), (6, 9), (7, 9)])
  | 11 => (11, 8, 0x2b0d103620f20f50e30d4f01f05e06d0, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 8), (4, 9), (5, 8), (5, 10), (6, 9), (7, 9)])
  | 12 => (11, 8, 0x270590b210f20f50e30d2f04f05e06d0, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 10), (6, 9), (7, 8)])
  | 13 => (11, 8, 0x3505a0a310f20f50d60e2f04f03d05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)])
  | 14 => (11, 8, 0x2709307820f10f50e30d1f04f06e06d0, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 10), (6, 8), (7, 9)])
  | 15 => (11, 8, 0x1709307820f10f10f70c1f04f06e06e0, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (4, 10), (5, 8), (6, 8), (7, 9)])
  | 16 => (11, 8, 0x21548307820f10f10f50e1f04f02f06e0, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 10), (5, 8), (6, 8), (7, 9), (9, 10)])
  | 17 => (11, 8, 0x6c03309310f40f60d30e4f04f03d03e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 8), (4, 9), (5, 9), (5, 10), (6, 10), (7, 8)])
  | 18 => (11, 8, 0x5c03309310f40f20f70c4f04f03e03e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 8), (4, 9), (4, 10), (5, 9), (6, 10), (7, 8)])
  | 19 => (11, 8, 0x25442309910f40f20f50e1f04f02f03e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 10), (5, 9), (6, 10), (7, 8), (9, 10)])
  | 20 => (11, 8, 0x26141c09310f40f40f30e2f02f01f05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 10), (6, 10), (7, 8), (9, 10)])
  | 21 => (11, 8, 0x20747009910f20f20f30e1f04f04f05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 9), (7, 8), (9, 10)])
  | 22 => (11, 8, 0x2164290d110f10f20f50e2f04f04f03e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 9), (6, 8), (7, 8), (9, 10)])
  | 23 => (11, 8, 0x2709a07120f10f50e30d2f04f06e05d0, [(0, 4), (0, 6), (0, 7), (0, 8), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 10), (6, 8), (7, 9)])
  | 24 => (11, 8, 0x3a0550a310f20f50d60e4f02f05d03e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)])
  | 25 => (11, 8, 0x23144c09310f20f40f50e2f02f01f05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 10), (6, 9), (7, 8), (9, 10)])
  | 26 => (11, 8, 0x29146401b40f20f20f50e1f02f01f05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 10), (5, 9), (6, 9), (7, 10), (9, 10)])
  | 27 => (11, 8, 0x20b4540b110f20f10f30e4f02f04f05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 8), (4, 9), (5, 8), (6, 9), (7, 8), (9, 10)])
  | 28 => (11, 8, 0x2134540a910f20f10f60e1f02f04f05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 8), (6, 9), (7, 8), (9, 10)])
  | 29 => (11, 8, 0x21340d0f010f10f10f50e2f02f04f06e0, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 8), (6, 8), (7, 8), (9, 10)])
  | 30 => (11, 8, 0x3302b0d410f10f60e50d2f01f06e06d0, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 9), (5, 10), (6, 8), (7, 8)])
  | 31 => (11, 8, 0x2701b0f010f10f50e30d2f04f06e06d0, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 10), (6, 8), (7, 8)])
  | 32 => (11, 8, 0x330470b810f20f50e50d1f02f06e06d0, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)])
  | 33 => (11, 8, 0x330590a610f20f50e60d2f01f05e06d0, [(0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)])
  | 34 => (11, 8, 0x330590a610f20f50d60e2f01f05d06e0, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)])
  | 35 => (11, 8, 0xd102e03340f40f30d50e2f02f03d05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 8), (5, 9), (6, 10), (7, 10)])
  | 36 => (11, 8, 0xd102e03340f40f30e50d2f02f03e05d0, [(0, 4), (0, 6), (0, 7), (0, 8), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 10), (5, 8), (5, 9), (6, 10), (7, 10)])
  | 37 => (11, 8, 0x330f000f20f20f60e60d1f01f05e05d0, [(0, 4), (0, 6), (0, 7), (0, 8), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 9), (5, 10), (6, 9), (7, 9)])
  | 38 => (11, 8, 0x3303c0c310f10f60d60e2f02f05d05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 6), (1, 7), (1, 8), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 9), (5, 10), (6, 8), (7, 8)])
  | 39 => (11, 8, 0x25141c0a310f40f10f60e2f02f01f05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 8), (6, 10), (7, 8), (9, 10)])
  | 40 => (11, 8, 0x3c0530a310f20f50d60e4f04f03d03e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 10), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)])
  | 41 => (11, 8, 0xe101b03540f40f50e30e2f01f02f07c0, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 10), (6, 10), (7, 10)])
  | 42 => (11, 8, 0x7109601b20f40f40f70c1f02f03e05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (4, 10), (5, 10), (6, 10), (7, 9)])
  | 43 => (11, 8, 0x27041908710f40f40f60e2f01f01f03e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 10), (6, 10), (7, 8), (9, 10)])
  | 44 => (11, 8, 0x330590a510f20f50e60e2f01f04f07c0, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 8), (5, 10), (6, 9), (7, 8)])
  | 45 => (11, 8, 0x2314190c610f10f40f60e2f01f01f06e0, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (4, 9), (4, 10), (5, 10), (6, 8), (7, 8), (9, 10)])
  | 46 => (11, 8, 0x23145108e10f20f40f60e1f01f01f06e0, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 10), (6, 9), (7, 8), (9, 10)])
  | 47 => (11, 8, 0x330330cc10f10f60d60e1f01f06d06e0, [(0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (1, 4), (1, 6), (1, 7), (1, 9), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 9), (5, 10), (6, 8), (7, 8)])
  | 48 => (11, 8, 0xb107100f40f20f60e60e1f01f01f07c0, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 9), (5, 10), (6, 9), (7, 10)])
  | 49 => (11, 8, 0x2134e001d20f20f20f50e1f01f04f05e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (4, 10), (5, 9), (6, 9), (7, 9), (9, 10)])
  | 50 => (11, 9, 0x703901f01f01f21e3e03e05e05e07c0, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (2, 5), (2, 6), (2, 7), (2, 8), (2, 10), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 9)])
  | 51 => (11, 9, 0x20c41301f01f01f01f3e05e05e03e03e0, [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 10), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (9, 10)])
  | 52 => (11, 9, 0x2901701f01f01f41e3e05e03e03e07c0, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 10)])
  | 53 => (11, 10, 0x2101f01f01f01f41e3e03e03e03e07c0, [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 10)])
  | _ => (0, 0, 0, [])

private def getInds20 : Nat → List Nat
  | 0 => [0x3,0xc,0x70]
  | 1 => [0x7,0x38,0x43,0x84,0xa0,0x118,0x1c0]
  | 2 => [0x7,0x38,0x42,0x50,0x84,0xa0,0x101,0x108,0x1c0]
  | 3 => [0x1f,0x101,0x206,0x3e0,0x418,0x5e0]
  | 4 => [0x1f,0x21,0x112,0x208,0x404,0x6e0,0x7c0]
  | 6 => [0x1f0,0x20f,0x301,0x320,0x40e,0x4d0]
  | 7 => [0xf0,0x105,0x170,0x20a,0x2b0,0x330,0x40f,0x4c0]
  | 8 => [0x101,0x1f0,0x20e,0x360,0x40f,0x490]
  | 21 => [0x11,0x20f,0x280,0x306,0x408,0x4f0,0x560]
  | 27 => [0xf,0x11,0x10e,0x20b,0x2a0,0x30a,0x4f0,0x504,0x540]
  | 29 => [0x11,0x10f,0x2f0,0x302,0x4e0,0x50c]
  | 31 => [0x12,0x21,0xf0,0x10f,0x2e0,0x304,0x4d0,0x508,0x6c0,0x700]
  | 37 => [0x12,0x21,0x1f0,0x20f,0x5c0,0x60c,0x700]
  | 43 => [0x11,0xf0,0x170,0x206,0x2e0,0x360,0x40f,0x480,0x508]
  | 48 => [0xf,0x31,0x1f0,0x380,0x540,0x60e,0x700]
  | 49 => [0xf0,0x20f,0x211,0x302,0x40c,0x5e0]
  | 50 => [0x1f,0x21,0x206,0x418,0x5e0,0x7c0]
  | 51 => [0x1f,0x20c,0x3e0,0x413,0x5e0]
  | 52 => [0x1f,0x21,0x208,0x3e0,0x416,0x7c0]
  | 53 => [0x1f,0x21,0x3e0,0x41e,0x7c0]
  | _ => []

private def getAut20 : Nat → List Nat × List (List Nat)
  | 0 => ([0], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [2, 3, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11]])
  | 1 => ([0, 2], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 4, 5, 0, 1, 2, 8, 7, 6, 9, 10, 11], [3, 4, 5, 1, 0, 2, 8, 7, 6, 9, 10, 11], [3, 4, 5, 0, 1, 2, 8, 7, 6, 9, 10, 11]])
  | 2 => ([0], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 0, 1, 5, 3, 4, 8, 6, 7, 9, 10, 11], [2, 1, 0, 5, 4, 3, 6, 8, 7, 9, 10, 11], [3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11], [5, 3, 4, 2, 0, 1, 8, 6, 7, 9, 10, 11], [5, 4, 3, 2, 1, 0, 6, 8, 7, 9, 10, 11]])
  | 3 => ([0, 1, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 4, 1, 2, 5, 6, 7, 8, 10, 9, 11], [0, 3, 4, 2, 1, 5, 6, 7, 8, 10, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]])
  | 4 => ([0, 1, 2, 5, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 3, 2, 4, 5, 6, 7, 8, 10, 9, 11], [0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]])
  | 6 => ([0, 1], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11], [5, 4, 6, 7, 1, 0, 2, 3, 9, 8, 10, 11], [5, 4, 6, 7, 1, 0, 2, 3, 9, 8, 10, 11], [5, 4, 6, 7, 2, 0, 1, 3, 9, 8, 10, 11], [5, 4, 6, 7, 2, 0, 3, 1, 9, 8, 10, 11]])
  | 7 => ([0, 4, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11], [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 2, 3, 0, 4, 5, 7, 6, 9, 8, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]])
  | 8 => ([0, 1, 4, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]])
  | 21 => ([0, 1, 3], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 5, 6, 7, 0, 1, 2, 3, 8, 10, 9, 11], [4, 5, 6, 7, 0, 1, 2, 3, 8, 10, 9, 11], [4, 5, 6, 7, 0, 2, 1, 3, 8, 10, 9, 11], [4, 5, 6, 7, 0, 1, 2, 3, 8, 10, 9, 11]])
  | 27 => ([0, 1, 2, 4, 5, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]])
  | 29 => ([0, 1, 2, 4, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]])
  | 31 => ([0, 2, 4, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]])
  | 37 => ([0, 2], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11], [4, 5, 6, 7, 0, 1, 2, 3, 9, 8, 10, 11], [5, 4, 6, 7, 1, 0, 2, 3, 9, 8, 10, 11], [4, 5, 6, 7, 0, 1, 2, 3, 9, 8, 10, 11], [4, 5, 6, 7, 0, 1, 3, 2, 9, 8, 10, 11]])
  | 43 => ([0, 1, 3, 4, 5, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]])
  | 48 => ([0, 1, 4, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]])
  | 49 => ([0, 1, 2, 4, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]])
  | 50 => ([0, 1, 3, 5, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]])
  | 51 => ([0, 2, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11], [1, 4, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]])
  | 52 => ([0, 1, 3, 5, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 4, 3, 1, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]])
  | 53 => ([0, 1], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10, 11], [5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11], [5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11], [5, 6, 7, 8, 9, 0, 2, 1, 3, 4, 10, 11], [5, 6, 7, 8, 9, 0, 2, 3, 1, 4, 10, 11], [5, 6, 7, 8, 9, 0, 2, 3, 4, 1, 10, 11]])
  | _ => ([], [])

private def alpha34Ids : List Nat := [5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 47]
private def gBucket0 : List Nat := [1, 6, 8, 43, 53]
private def gBucket1 : List Nat := [2, 3, 4, 27, 49]
private def gBucket2 : List Nat := [0, 29, 31, 48, 50]
private def gBucket3 : List Nat := [7, 21, 37, 51, 52]

private def checkStream20 (gi v0 f0 cnt : Nat) (ws : List Nat) : Bool :=
  let (n, s, am, edges) := getGraph54 gi
  let (ok, rem) := runPure n edges (getInds20 gi) 512 (initState s am v0 f0) (mkOS cnt ws)
  ok && rem.rem == 0

-- Kernel verification of graph tables!
private def buildAmOfEdges : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest => or12 (buildAmOfEdges rest) u v

private def checkEdgesValid (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest => (u < v) && (v < n) && !(rest.any fun p => p.1 == u && p.2 == v) && checkEdgesValid n rest

private def checkGraph54Table : Nat → Bool
  | 0 => true
  | gi + 1 =>
    let (n, s, am, es) := getGraph54 gi
    let ovOk := match overfull54[gi]? with
      | none => false
      | some (s0, es0) => (s0 == s) && (es0 == es)
    let degOk := (List.range s).all fun v =>
      (popc12 (get12 am v) == 5) && ((get12 am v &&& ((1 <<< s) - 1)) != 0)
    ovOk && (n <= 12) && (1 <= s) && (s <= n) && (am == buildAmOfEdges es) && checkEdgesValid n es && degOk && checkGraph54Table gi

set_option maxHeartbeats 0 in
private lemma t_graph54_table : checkGraph54Table 54 = true := by decide +kernel

private def isIndepMask (n am mask : Nat) : Bool :=
  (List.range n).all fun u => if (mask &&& (1 <<< u)) != 0 then (get12 am u &&& mask) == 0 else true

private def checkAlpha4Go (n am : Nat) : Nat → Bool
  | 0 => true
  | mask + 1 => (!isIndepMask n am mask || popc12 mask <= 4) && checkAlpha4Go n am mask

private def checkAlpha34 : Bool :=
  alpha34Ids.all fun gi =>
    let (n, _, am, es) := getGraph54 gi
    (n == 11) && (es.length == 26) && checkAlpha4Go 11 am 2048

set_option maxHeartbeats 0 in
private lemma t_alpha34 : checkAlpha34 = true := by decide +kernel

private def checkIndsCovGo (n am : Nat) (inds : List Nat) : Nat → Bool
  | 0 => true
  | mask + 1 =>
    (!isIndepMask n am mask || inds.any fun ind => (mask &&& ind) == mask) &&
    checkIndsCovGo n am inds mask

private def checkInds20 : Bool :=
  (gBucket0 ++ gBucket1 ++ gBucket2 ++ gBucket3).all fun gi =>
    let (n, _, am, _) := getGraph54 gi
    let inds := getInds20 gi
    (inds.all fun ind => ind < (1 <<< n)) && checkIndsCovGo n am inds (1 <<< n)

set_option maxHeartbeats 0 in
private lemma t_inds20 : checkInds20 = true := by decide +kernel

private def checkPerm12 (s am rep v : Nat) (p : List Nat) : Bool :=
  (p.length == 12) &&
  ((List.range 12).all fun i => p.getD i 99 < 12) &&
  ((List.range 12).all fun y => p.any fun x => x == y) &&
  (p.getD v 99 == rep) &&
  ((List.range s).all fun i => p.getD i 99 < s) &&
  ((List.range 12).all fun u => (List.range 12).all fun w =>
    ((get12 am u &&& (1 <<< w)) != 0) == ((get12 am (p.getD u 0) &&& (1 <<< (p.getD w 0))) != 0))

private def checkAuts20 : Bool :=
  (gBucket0 ++ gBucket1 ++ gBucket2 ++ gBucket3).all fun gi =>
    let (_, s, am, _) := getGraph54 gi
    let (reps, perms) := getAut20 gi
    (perms.length == s) &&
    ((List.range s).all fun v =>
      let p := perms.getD v []
      let rv := p.getD v 99
      (reps.any fun r => r == rv) && checkPerm12 s am rv v p)

set_option maxHeartbeats 0 in
private lemma t_auts20 : checkAuts20 = true := by decide +kernel

private lemma t_all54_covered : (List.range 54).all (fun gi => (alpha34Ids ++ gBucket0 ++ gBucket1 ++ gBucket2 ++ gBucket3).elem gi) = true := by decide +kernel

-- ============================================================
-- Section 3: Global Budgets & Bitmask Lemmas (reused from H3.R1.H1.R1)
-- ============================================================
private lemma pd_eq_pairDegree (M : S) (v : V) : pd M v = pairDegree M v := by
  unfold pd PairDegree Pairs pairDegree
  congr 1; ext e; simp [mem_filter, and_assoc]

private lemma td_le_largeDegree {L M : S} (hM : QuadCore L M) (v : V) :
    td M v ≤ largeDegree L v := by
  unfold td Triples largeDegree
  refine card_le_card fun b hb => ?_
  obtain ⟨hb1, hv⟩ := mem_filter.mp hb
  obtain ⟨hbM, hb3⟩ := mem_filter.mp hb1
  exact mem_filter.mpr ⟨QuadCore.subset hM hbM, hb3, hv⟩

private lemma largeDegree_le_five {L : S} (hL : QuadFrame L) (v : V) : largeDegree L v ≤ 5 := by
  have hb := QuadFrame.vertexBudget hL v
  omega

private lemma sum_largeDegree_eq {L : S} (hL : QuadFrame L) :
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

private lemma sum_quadDegree_eq {L : S} :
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

private lemma sum_pd_add_6m_6q_le_132 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (∑ v : V, pd M v) + 6 * (large L).card + 6 * (L.filter fun b => b.card = 4).card ≤ 132 := by
  have hsum : ∑ v : V, (pd M v + 2 * largeDegree L v + quadDegree L v) ≤ ∑ _v : V, 11 := by
    refine sum_le_sum fun v _ => ?_
    rw [pd_eq_pairDegree]
    exact QuadCore.vertexBudget hM v
  have h132 : ∑ _v : V, (11 : ℕ) = 132 := by decide
  rw [h132, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_largeDegree_eq hL, sum_quadDegree_eq] at hsum
  omega

private lemma sum_rdeg_add_used_le_132 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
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

private lemma sum_rdeg_eq_two_mul {M : S} {A : Assign} :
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

private lemma sum_ac_eq_two_mul {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) :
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

private lemma one_le_quad_card {L : S} (hL : QuadFrame L) :
    1 ≤ (L.filter fun b => b.card = 4).card := by
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  exact card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩

private lemma sum_rdeg_add_used_le_100 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) :
    (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) ≤ 100 := by
  have h1 := sum_rdeg_add_used_le_132 hL hM hc hA
  have hm := QuadFrame.enoughLarge hL
  have hq := one_le_quad_card hL
  omega

private lemma card_D9_le_five {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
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


private lemma sum_pd_le_72 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    ∑ v : V, pd M v ≤ 72 := by
  have h1 := sum_pd_add_6m_6q_le_132 hL hM
  have hm := QuadFrame.enoughLarge hL
  have hq := one_le_quad_card hL
  omega
private lemma testBit_sub_two_pow {m k : Nat} (hk : m.testBit k = true) (j : Nat) :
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

private lemma testBit_one_shiftLeft (k j : Nat) : (1 <<< k).testBit j = decide (k = j) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma bne_zero_and_shiftLeft (m k : Nat) : ((m &&& (1 <<< k)) != 0) = m.testBit k := by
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

private lemma testBit_clrBit (m k j : Nat) :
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

private lemma get12_lt (m v : Nat) : get12 m v < 4096 := by
  unfold get12
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private lemma get7_lt (m v : Nat) : get7 m v < 128 := by
  unfold get7
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private lemma get3_lt (m v : Nat) : get3 m v < 8 := by
  unfold get3
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private lemma testBit_get12 (m v j : Nat) :
    (get12 m v).testBit j = if j < 12 then m.testBit (v * 12 + j) else false := by
  unfold get12
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (0xfff : Nat).testBit j = decide (j < 12) := by
    change (2 ^ 12 - 1 : Nat).testBit j = decide (j < 12)
    rw [Nat.testBit_two_pow_sub_one]
  rw [hmask]
  split_ifs with h <;> simp [h]

private lemma testBit_get7 (m v j : Nat) :
    (get7 m v).testBit j = if j < 7 then m.testBit (v * 7 + j) else false := by
  unfold get7
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (0x7f : Nat).testBit j = decide (j < 7) := by
    change (2 ^ 7 - 1 : Nat).testBit j = decide (j < 7)
    rw [Nat.testBit_two_pow_sub_one]
  rw [hmask]
  split_ifs with h <;> simp [h]

private lemma testBit_get3 (m v j : Nat) :
    (get3 m v).testBit j = if j < 3 then m.testBit (v * 3 + j) else false := by
  unfold get3
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (7 : Nat).testBit j = decide (j < 3) := by
    change (2 ^ 3 - 1 : Nat).testBit j = decide (j < 3)
    rw [Nat.testBit_two_pow_sub_one]
  rw [hmask]
  split_ifs with h <;> simp [h]

private lemma testBit_or12 {m a b u v : Nat} (_ha : a < 12) (hb : b < 12) (_hu : u < 12) (hv : v < 12) :
    (get12 (or12 m a b) u).testBit v =
    ((get12 m u).testBit v || (decide (u = a ∧ v = b) || decide (u = b ∧ v = a))) := by
  rw [testBit_get12, testBit_get12, if_pos hv, if_pos hv]
  unfold or12
  rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
  have h1 : (a * 12 + b = u * 12 + v) ↔ (u = a ∧ v = b) := by omega
  have h2 : (b * 12 + a = u * 12 + v) ↔ (u = b ∧ v = a) := by omega
  simp only [h1, h2, Bool.or_assoc]


private lemma testBit_or7 {m a bits u j : Nat} (_ha : a < 12) (_hu : u < 12) (hj : j < 7) :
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


private lemma get3_set3 {m a val v : Nat} (_ha : a < 12) (_hv : v < 12) :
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

private lemma popc7_eq_card {m : Nat} (hm : m < 128) :
    popc7 m = ((univ : Finset (Fin 7)).filter fun j => m.testBit j.val = true).card := by
  have hall : ∀ x : Fin 128, popc7 x.val =
      ((univ : Finset (Fin 7)).filter fun j => x.val.testBit j.val = true).card := by
    decide +kernel
  exact hall ⟨m, hm⟩

private lemma popc12_split {m : Nat} (hm : m < 4096) :
    popc12 m = popc7 (m % 64) + popc7 (m / 64) := by
  have h1 : ∀ a : Fin 64, ∀ b : Fin 64,
      popc12 (a.val + 64 * b.val) = popc7 a.val + popc7 b.val := by
    decide +kernel
  have hq : m % 64 + 64 * (m / 64) = m := Nat.mod_add_div m 64
  have ha : m % 64 < 64 := Nat.mod_lt m (by omega)
  have hb : m / 64 < 64 := by omega
  have h := h1 ⟨m % 64, ha⟩ ⟨m / 64, hb⟩
  dsimp only at h
  rwa [hq] at h

private lemma popc12_eq_card {m : Nat} (hm : m < 4096) :
    popc12 m = ((univ : Finset (Fin 12)).filter fun j => m.testBit j.val = true).card := by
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

private lemma testBit_compl12 {m j : Nat} (hm : m < 4096) (hj : j < 12) :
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

private lemma testBit_compl7 {m j : Nat} (hm : m < 128) (hj : j < 7) :
    (0x7f - m).testBit j = !m.testBit j := by
  have hall : ∀ x : Fin 128, ∀ k : Fin 7, (0x7f - x.val).testBit k.val = !x.val.testBit k.val := by
    decide +kernel
  exact hall ⟨m, hm⟩ ⟨j, hj⟩

private lemma sub_lt_4096 (m : Nat) : 0xfff - m < 4096 := by omega
private lemma sub_lt_128 (m : Nat) : 0x7f - m < 128 := by omega
private lemma and_lt_4096 {a b : Nat} (hb : b < 4096) : (a &&& b) < 4096 :=
  lt_of_le_of_lt Nat.and_le_right hb
private lemma and_lt_128 {a b : Nat} (hb : b < 128) : (a &&& b) < 128 :=
  lt_of_le_of_lt Nat.and_le_right hb
private lemma or_lt_4096 {a b : Nat} (ha : a < 4096) (hb : b < 4096) : (a ||| b) < 4096 :=
  Nat.or_lt_two_pow (n := 12) ha hb
private lemma or_lt_128 {a b : Nat} (ha : a < 128) (hb : b < 128) : (a ||| b) < 128 :=
  Nat.or_lt_two_pow (n := 7) ha hb

-- ============================================================
-- Section 4: Graph table specs, 34-graph alpha=4 refutation, and Sound core
-- ============================================================

private lemma testBit_or12Mask {m v mask u w : Nat} (hv : v < 12) (hu : u < 12) (hw : w < 12) :
    (get12 (or12Mask m v mask) u).testBit w =
      ((get12 m u).testBit w || ((decide (u = v) && mask.testBit w) || (decide (w = v) && mask.testBit u))) := by
  have hgo : ∀ (k : Nat) (hk : k ≤ 12) (acc : Nat),
      (get12 (or12MaskGo v mask k acc) u).testBit w =
        ((get12 acc u).testBit w ||
          ((decide (u = v ∧ w < k) && mask.testBit w) || (decide (w = v ∧ u < k) && mask.testBit u))) := by
    intro k; induction k with
    | zero => intro _ acc; simp [or12MaskGo]
    | succ j ih =>
      intro hk acc
      unfold or12MaskGo
      split_ifs with hbit
      · rw [bne_zero_and_shiftLeft] at hbit
        rw [ih (by omega) (or12 acc v j), testBit_or12 hv (by omega : j < 12) hu hw]
        have hlt_iff : ∀ a : Nat, a ≠ j → (a < j + 1 ↔ a < j) := fun a ha => by omega
        by_cases huv : u = v <;> by_cases hwv : w = v <;> by_cases hwj : w = j <;> by_cases huj : u = j <;>
          simp_all [hlt_iff] <;> try omega
      · rw [bne_zero_and_shiftLeft, Bool.not_eq_true] at hbit
        rw [ih (by omega) acc]
        have hlt_iff : ∀ a : Nat, a ≠ j → (a < j + 1 ↔ a < j) := fun a ha => by omega
        by_cases huv : u = v <;> by_cases hwv : w = v <;> by_cases hwj : w = j <;> by_cases huj : u = j <;>
          simp_all [hlt_iff] <;> try omega
  have h12 := hgo 12 le_rfl m
  simpa [or12Mask, hu, hw] using h12

private lemma buildAmOfEdges_spec (es : List (Nat × Nat))
    (hvalid : ∀ p ∈ es, p.1 < 12 ∧ p.2 < 12) (u v : Fin 12) :
    (get12 (buildAmOfEdges es) u.val).testBit v.val = true ↔
      ({u, v} : B) ∈ graphOfEdges es := by
  induction es with
  | nil =>
    simp [buildAmOfEdges, get12, graphOfEdges]
  | cons p rest ih =>
    have hp := hvalid p (List.mem_cons_self ..)
    have hrest := ih (fun q hq => hvalid q (List.mem_cons_of_mem _ hq))
    simp only [buildAmOfEdges]
    rw [testBit_or12 hp.1 hp.2 u.isLt v.isLt, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, hrest]
    simp only [graphOfEdges, List.map_cons, List.toFinset_cons, mem_insert]
    have heb : edgeBlock p = ({⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩} : B) := by
      unfold edgeBlock; simp [hp.1, hp.2]
    rw [heb]
    constructor
    · rintro (hr | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr hr
      · left; rw [show u = ⟨p.1, hp.1⟩ from Fin.ext h1, show v = ⟨p.2, hp.2⟩ from Fin.ext h2]
      · left; rw [show u = ⟨p.2, hp.2⟩ from Fin.ext h1, show v = ⟨p.1, hp.1⟩ from Fin.ext h2, Finset.pair_comm]
    · rintro (heq | hr)
      · right
        have hu_in : u ∈ ({⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩} : B) := by rw [← heq]; simp
        have hv_in : v ∈ ({⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩} : B) := by rw [← heq]; simp
        have hp1_in : ⟨p.1, hp.1⟩ ∈ ({u, v} : B) := by rw [heq]; simp
        have hp2_in : ⟨p.2, hp.2⟩ ∈ ({u, v} : B) := by rw [heq]; simp
        simp only [mem_insert, mem_singleton, Fin.ext_iff] at hu_in hv_in hp1_in hp2_in
        rcases hu_in with hu1 | hu2
        · rcases hv_in with hv1 | hv2
          · exact Or.inl ⟨hu1, by omega⟩
          · exact Or.inl ⟨hu1, hv2⟩
        · rcases hv_in with hv1 | hv2
          · exact Or.inr ⟨hu2, hv1⟩
          · exact Or.inr ⟨hu2, by omega⟩
      · exact Or.inl hr

private lemma checkEdgesValid_spec {n : Nat} (hn : n ≤ 12) (es : List (Nat × Nat))
    (h : checkEdgesValid n es = true) :
    (∀ p ∈ es, p.1 < p.2 ∧ p.2 < n) ∧ (graphOfEdges es).card = es.length := by
  induction es with
  | nil => simp [graphOfEdges]
  | cons p rest ih =>
    simp only [checkEdgesValid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have ⟨⟨⟨h12, h2n⟩, hnot⟩, hrest⟩ := h
    have ⟨hr_b, hr_c⟩ := ih hrest
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨h12, h2n⟩
      · exact hr_b q hq'
    · simp only [graphOfEdges, List.map_cons, List.toFinset_cons, List.length_cons]
      have hnotin : edgeBlock p ∉ graphOfEdges rest := by
        intro hmem
        simp only [graphOfEdges, List.mem_toFinset, List.mem_map] at hmem
        rcases hmem with ⟨q, hq, hqe⟩
        have hqb := hr_b q hq
        have heb_p : edgeBlock p = ({⟨p.1, by omega⟩, ⟨p.2, by omega⟩} : B) := by unfold edgeBlock; simp [show p.1 < 12 by omega, show p.2 < 12 by omega]
        have heb_q : edgeBlock q = ({⟨q.1, by omega⟩, ⟨q.2, by omega⟩} : B) := by unfold edgeBlock; simp [show q.1 < 12 by omega, show q.2 < 12 by omega]
        rw [heb_p, heb_q] at hqe
        have hq1_in : ⟨q.1, by omega⟩ ∈ ({⟨p.1, by omega⟩, ⟨p.2, by omega⟩} : B) := by rw [← hqe]; simp
        have hq2_in : ⟨q.2, by omega⟩ ∈ ({⟨p.1, by omega⟩, ⟨p.2, by omega⟩} : B) := by rw [← hqe]; simp
        simp only [mem_insert, mem_singleton, Fin.ext_iff] at hq1_in hq2_in
        have heq_qp : q.1 = p.1 ∧ q.2 = p.2 := by omega
        have hany : rest.any (fun r => r.1 == p.1 && r.2 == p.2) = true :=
          List.any_eq_true.mpr ⟨q, hq, by simp [heq_qp.1, heq_qp.2]⟩
        rw [hany] at hnot; exact Bool.noConfusion hnot
      unfold graphOfEdges at hnotin hr_c
      rw [card_insert_of_notMem hnotin, hr_c]

private lemma graph54_table_spec {gi : Nat} (hgi : gi < 54) :
    let (n, s, am, es) := getGraph54 gi
    overfull54[gi]? = some (s, es) ∧ n ≤ 12 ∧ 1 ≤ s ∧ s ≤ n ∧
    am = buildAmOfEdges es ∧ checkEdgesValid n es = true ∧
    ∀ v < s, popc12 (get12 am v) = 5 ∧ (get12 am v &&& ((1 <<< s) - 1)) ≠ 0 := by
  have hgo : ∀ k : Nat, checkGraph54Table k = true → ∀ i < k,
      let (n, s, am, es) := getGraph54 i
      overfull54[i]? = some (s, es) ∧ n ≤ 12 ∧ 1 ≤ s ∧ s ≤ n ∧
      am = buildAmOfEdges es ∧ checkEdgesValid n es = true ∧
      ∀ v < s, popc12 (get12 am v) = 5 ∧ (get12 am v &&& ((1 <<< s) - 1)) ≠ 0 := by
    intro k; induction k with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro hok i hi
      simp only [checkGraph54Table, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      by_cases him : i = m
      · subst him
        obtain ⟨⟨⟨⟨⟨⟨hov, hn⟩, hs1⟩, hsn⟩, ham⟩, hev⟩, hdeg⟩ := hok.1
        dsimp only
        refine ⟨?_, hn, hs1, hsn, ham, hev, fun v hv => ?_⟩
        · cases hq : overfull54[i]? with
          | none => rw [hq] at hov; exact Bool.noConfusion hov
          | some p =>
            rw [hq] at hov; simp only [Bool.and_eq_true, beq_iff_eq] at hov
            rcases p with ⟨s0, es0⟩; dsimp only at hov; rw [hov.1, hov.2]
        · have hv' := List.all_eq_true.mp hdeg v (List.mem_range.mpr hv)
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hv'
          exact hv'
      · exact ih hok.2 i (by omega)
  exact hgo 54 t_graph54_table gi hgi

private lemma mask_of_finset_lt {n : Nat} (hn : n ≤ 12) (T : Finset V) (hT : ∀ u ∈ T, u.val < n) :
    let mk := ∑ u ∈ T, (1 <<< u.val)
    mk < (1 <<< n) ∧ (∀ u : V, mk.testBit u.val = true ↔ u ∈ T) ∧ popc12 mk = T.card := by
  have hsum : ∀ (k : Nat) (hk : k ≤ n),
      let mk := ∑ u ∈ T.filter (fun v : V => v.val < k), (1 <<< u.val)
      mk < 2 ^ k ∧ ∀ u : V, mk.testBit u.val = true ↔ (u ∈ T ∧ u.val < k) := by
    intro k; induction k with
    | zero =>
      intro _; simp
    | succ j ih =>
      intro hjk
      obtain ⟨hlt, htb⟩ := ih (by omega)
      set S0 := T.filter fun v : V => v.val < j
      set m0 := ∑ u ∈ S0, (1 <<< u.val)
      have hj12 : j < 12 := by omega
      let vj : V := ⟨j, hj12⟩
      by_cases hjT : vj ∈ T
      · have hfilt : T.filter (fun v : V => v.val < j + 1) = insert vj S0 := by
          ext v; simp only [S0, mem_filter, mem_insert, Fin.ext_iff, vj]; constructor
          · rintro ⟨hvT, hvlt⟩; by_cases hvj : v.val = j; exact Or.inl hvj; exact Or.inr ⟨hvT, by omega⟩
          · rintro (rfl | ⟨hvT, hvlt⟩); exact ⟨hjT, Nat.lt_succ_self _⟩; exact ⟨hvT, by omega⟩
        have hnot : vj ∉ S0 := by simp [S0, vj]
        dsimp only; rw [hfilt, sum_insert hnot, Nat.shiftLeft_eq, one_mul]
        have hp2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
        have hsum_lt : 2 ^ j + m0 < 2 ^ (j + 1) := by omega
        refine ⟨hsum_lt, fun u => ?_⟩
        rw [Nat.add_comm]
        have hbit : (m0 + 2 ^ j).testBit u.val = (m0.testBit u.val || decide (u.val = j)) := by
          by_cases hu : u.val < j
          · have hp : 2 ^ j = 2 ^ u.val * (2 * 2 ^ (j - u.val - 1)) := by
              rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hp,
                Nat.add_mul_div_left _ _ (Nat.two_pow_pos u.val),
                show (m0 / 2 ^ u.val + 2 * 2 ^ (j - u.val - 1)) % 2 = (m0 / 2 ^ u.val) % 2 by omega]
            simp [show u.val ≠ j by omega]
          · by_cases huj : u.val = j
            · rw [huj, Nat.testBit_eq_decide_div_mod_eq, show m0 + 2 ^ j = m0 + 2 ^ j * 1 by ring,
                  Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt]
              simp
            · have hlt2 : m0 + 2 ^ j < 2 ^ u.val :=
                lt_of_lt_of_le (by omega : m0 + 2 ^ j < 2 ^ (j + 1)) (Nat.pow_le_pow_right (by omega) (by omega))
              rw [Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))]
              simp [huj]
        rw [hbit, Bool.or_eq_true, decide_eq_true_eq, htb u]
        constructor
        · rintro (⟨huT, huj⟩ | huj)
          · exact ⟨huT, by omega⟩
          · exact ⟨by rwa [show u = vj from Fin.ext huj], by omega⟩
        · rintro ⟨huT, hult⟩
          by_cases huj : u.val = j
          · exact Or.inr huj
          · exact Or.inl ⟨huT, by omega⟩
      · have hfilt : T.filter (fun v : V => v.val < j + 1) = S0 := by
          ext v; simp only [S0, mem_filter]; constructor
          · rintro ⟨hvT, hvlt⟩
            have hne : v.val ≠ j := fun h => hjT (by rwa [show vj = v from Fin.ext h.symm])
            exact ⟨hvT, by omega⟩
          · rintro ⟨hvT, hvlt⟩; exact ⟨hvT, by omega⟩
        dsimp only; rw [hfilt]
        have hp2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
        refine ⟨by dsimp only [m0] at hlt; omega, fun u => ?_⟩
        rw [htb u]; constructor
        · rintro ⟨huT, huj⟩; exact ⟨huT, by omega⟩
        · rintro ⟨huT, hult⟩
          have hne : u.val ≠ j := fun h => hjT (by rwa [show vj = u from Fin.ext h.symm])
          exact ⟨huT, by omega⟩
  have hfeq : T.filter (fun v : V => v.val < n) = T := filter_true_of_mem fun u hu => hT u hu
  obtain ⟨hlt, htb⟩ := hsum n le_rfl
  rw [hfeq] at hlt htb
  dsimp only
  have hlt_sh : ∑ u ∈ T, (1 <<< u.val) < 1 <<< n := by rwa [Nat.shiftLeft_eq, one_mul]
  have hlt4096 : ∑ u ∈ T, (1 <<< u.val) < 4096 :=
    lt_of_lt_of_le hlt (show 2 ^ n ≤ 4096 from Nat.pow_le_pow_right (by omega) hn)
  refine ⟨hlt_sh, fun u => ?_, ?_⟩
  · rw [htb u]; exact ⟨fun h => h.1, fun h => ⟨h, hT u h⟩⟩
  · rw [popc12_eq_card hlt4096]
    congr 1; ext u; simp only [mem_filter, mem_univ, true_and, htb u]
    exact ⟨fun h => h.1, fun h => ⟨h, hT u h⟩⟩

private lemma refute_alpha4_sound {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D)
    {gi : Nat} (hgi54 : gi < 54) (hgi34 : gi ∈ alpha34Ids)
    (σ : Equiv.Perm V)
    (hemb : ∀ u v : V, ({u, v} : B) ∈ graphOfEdges (getGraph54 gi).2.2.2 → ({σ u, σ v} : B) ∈ remaining M A) :
    False := by
  have hmin : ∀ D, Valid c D → phi M A ≤ phi M D := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  have hgt := graph54_table_spec hgi54
  have ha34 := List.all_eq_true.mp t_alpha34 gi hgi34
  generalize hg_eq : getGraph54 gi = g at hgt ha34 hemb
  rcases g with ⟨n, s, am, es⟩
  dsimp only at hgt ha34 hemb
  simp only [Bool.and_eq_true, beq_iff_eq] at ha34
  obtain ⟨⟨hn11, hes26⟩, hchk⟩ := ha34
  subst hn11
  have hvalid_es := checkEdgesValid_spec (by omega : 11 ≤ 12) es hgt.2.2.2.2.2.1
  have hcard_es : (graphOfEdges es).card = 26 := hvalid_es.2.trans hes26
  have ham_spec : ∀ u v : V, (get12 am u.val).testBit v.val = true ↔ ({u, v} : B) ∈ graphOfEdges es := by
    rw [hgt.2.2.2.2.1]
    exact buildAmOfEdges_spec es (fun p hp => by have := hvalid_es.1 p hp; omega)
  have hchk_all : ∀ k : Nat, checkAlpha4Go 11 am k = true → ∀ mk < k, isIndepMask 11 am mk = true → popc12 mk ≤ 4 := by
    intro k; induction k with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro hok mk hmk hind
      simp only [checkAlpha4Go, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
      by_cases hmeq : mk = m
      · subst hmeq
        rcases hok.1 with hno | hle
        · rw [hind] at hno; exact Bool.noConfusion hno
        · exact hle
      · exact ih hok.2 mk (by omega) hind
  -- Every color j has at most 4 free vertices among {0..10}
  have hfree_le4 : ∀ j : I, (univ.filter fun u : V => u.val < 11 ∧ j ∉ used c A (σ u)).card ≤ 4 := by
    intro j
    let T := univ.filter fun u : V => u.val < 11 ∧ j ∉ used c A (σ u)
    have hT11 : ∀ u ∈ T, u.val < 11 := fun u hu => (mem_filter.mp hu).2.1
    obtain ⟨hmk_lt, hmk_tb, hmk_pc⟩ := mask_of_finset_lt (by omega : 11 ≤ 12) T hT11
    set mk := ∑ u ∈ T, (1 <<< u.val)
    have hind : isIndepMask 11 am mk = true := by
      unfold isIndepMask; rw [List.all_eq_true]
      intro u hu; rw [List.mem_range] at hu
      split_ifs with hbu
      · rw [bne_zero_and_shiftLeft] at hbu
        have huT : (⟨u, by omega⟩ : V) ∈ T := (hmk_tb ⟨u, by omega⟩).mp hbu
        rw [beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro w
        rw [Nat.zero_testBit, Nat.testBit_and]
        cases hw1 : (get12 am u).testBit w with
        | false => simp
        | true =>
          have hw12 : w < 12 := by
            by_contra hge
            have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get12 am u < 2 ^ 12 from get12_lt am u) (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ w)))
            rw [this] at hw1; exact Bool.noConfusion hw1
          cases hw2 : mk.testBit w with
          | false => simp
          | true =>
            exfalso
            have hwT : (⟨w, hw12⟩ : V) ∈ T := (hmk_tb ⟨w, hw12⟩).mp hw2
            have heG : ({⟨u, by omega⟩, ⟨w, hw12⟩} : B) ∈ graphOfEdges es := (ham_spec ⟨u, by omega⟩ ⟨w, hw12⟩).mp hw1
            have heR := hemb ⟨u, by omega⟩ ⟨w, hw12⟩ heG
            have hna := no_add hA hmin heR
            have hj_u := (mem_filter.mp huT).2.2
            have hj_w := (mem_filter.mp hwT).2.2
            have hmem : j ∈ used c A (σ ⟨u, by omega⟩) ∪ used c A (σ ⟨w, hw12⟩) := by rw [hna]; exact mem_univ j
            rcases mem_union.mp hmem with h1 | h2; exact hj_u h1; exact hj_w h2
      · rfl
    rw [← hmk_pc]; exact hchk_all 2048 hchk mk hmk_lt hind
  -- Sum |used(σ u)| over u < 11 >= 49
  have hsum_free : ∑ u ∈ univ.filter (fun u : V => u.val < 11), (7 - (used c A (σ u)).card) ≤ 28 := by
    have hpt : ∀ u : V, 7 - (used c A (σ u)).card = (univ.filter fun j : I => j ∉ used c A (σ u)).card := by
      intro u
      have hdisj : Disjoint (used c A (σ u)) (univ.filter fun j : I => j ∉ used c A (σ u)) := by
        rw [disjoint_left]; intro j h1 h2; exact (mem_filter.mp h2).2 h1
      have hun : used c A (σ u) ∪ (univ.filter fun j : I => j ∉ used c A (σ u)) = univ := by
        ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
      have hc7 : (used c A (σ u)).card + (univ.filter fun j : I => j ∉ used c A (σ u)).card = 7 := by
        rw [← card_union_of_disjoint hdisj, hun, card_univ, Fintype.card_fin]
      omega
    calc ∑ u ∈ univ.filter (fun u : V => u.val < 11), (7 - (used c A (σ u)).card)
        = ∑ u ∈ univ.filter (fun u : V => u.val < 11), ∑ j : I, if j ∉ used c A (σ u) then 1 else 0 := by
          refine sum_congr rfl fun u _ => ?_; rw [hpt u, ← sum_filter, card_eq_sum_ones]
      _ = ∑ j : I, ∑ u ∈ univ.filter (fun u : V => u.val < 11), if j ∉ used c A (σ u) then 1 else 0 := sum_comm
      _ = ∑ j : I, (univ.filter fun u : V => u.val < 11 ∧ j ∉ used c A (σ u)).card := by
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_filter, filter_filter, card_eq_sum_ones]
      _ ≤ ∑ _j : I, 4 := sum_le_sum fun j _ => hfree_le4 j
      _ = 28 := by decide
  have hcard11 : (univ.filter fun u : V => u.val < 11).card = 11 := by decide
  have hsum_used_ge : 49 ≤ ∑ u : V, (used c A (σ u)).card := by
    have hsub : ∑ u ∈ univ.filter (fun u : V => u.val < 11), (used c A (σ u)).card ≤ ∑ u : V, (used c A (σ u)).card :=
      sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hadd : ∑ u ∈ univ.filter (fun u : V => u.val < 11), ((used c A (σ u)).card + (7 - (used c A (σ u)).card)) = 77 := by
      have h7 : ∀ u : V, (used c A (σ u)).card + (7 - (used c A (σ u)).card) = 7 := fun u => by
        have := (card_le_univ (used c A (σ u))).trans_eq (Fintype.card_fin 7); omega
      rw [sum_congr rfl (fun u _ => h7 u), sum_const, hcard11]; decide
    rw [sum_add_distrib] at hadd; omega
  -- Sum rdeg >= 2 * 26 = 52
  have hrem_card : 26 ≤ (remaining M A).card := by
    let imgG := (graphOfEdges es).image fun e => e.image σ
    have hsubR : imgG ⊆ remaining M A := by
      intro e he
      rcases mem_image.mp he with ⟨a, ha, rfl⟩
      simp only [graphOfEdges, List.mem_toFinset, List.mem_map] at ha
      rcases ha with ⟨p, hp, rfl⟩
      have hpb := hvalid_es.1 p hp
      have heb : edgeBlock p = ({⟨p.1, by omega⟩, ⟨p.2, by omega⟩} : B) := by unfold edgeBlock; simp [show p.1 < 12 by omega, show p.2 < 12 by omega]
      rw [heb]
      have hmemG : ({⟨p.1, by omega⟩, ⟨p.2, by omega⟩} : B) ∈ graphOfEdges es := by
        rw [← heb]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simpa [image_insert, image_singleton] using hemb ⟨p.1, by omega⟩ ⟨p.2, by omega⟩ hmemG
    have hinj : Function.Injective (fun e : B => e.image σ) := fun e1 e2 he => by
      ext x; constructor
      · intro hx; dsimp only at he; have : σ x ∈ e2.image σ := by rw [← he]; exact mem_image_of_mem σ hx
        rcases mem_image.mp this with ⟨y, hy, hxy⟩; rwa [σ.injective hxy] at hy
      · intro hx; dsimp only at he; have : σ x ∈ e1.image σ := by rw [he]; exact mem_image_of_mem σ hx
        rcases mem_image.mp this with ⟨y, hy, hxy⟩; rwa [σ.injective hxy] at hy
    calc 26 = (graphOfEdges es).card := hcard_es.symm
      _ = imgG.card := (card_image_of_injective _ hinj).symm
      _ ≤ (remaining M A).card := card_le_card hsubR
  have hsum_rdeg : 52 ≤ ∑ u : V, rdeg M A (σ u) := by
    have hre : ∑ u : V, rdeg M A (σ u) = ∑ u : V, rdeg M A u := Equiv.sum_comp σ (rdeg M A)
    rw [hre, sum_rdeg_eq_two_mul]; omega
  have hsum_used : ∑ u : V, (used c A (σ u)).card = ∑ u : V, (used c A u).card :=
    Equiv.sum_comp σ (fun u => (used c A u).card)
  have hsum_rdeg_eq : ∑ u : V, rdeg M A (σ u) = ∑ u : V, rdeg M A u :=
    Equiv.sum_comp σ (rdeg M A)
  have h100 := sum_rdeg_add_used_le_100 hL hM hc hA
  omega

-- ============================================================
-- Section 5: Local vertex bounds & Sound invariant
-- ============================================================

private lemma rdeg_add_used_le_ten {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) (v : V) :
    rdeg M A v + (used c A v).card ≤ 10 := by
  have h1 := residual_split hA v
  have h2 := used_card hc hA v
  have h3 := d_bound_quad hM v
  have h4 := pd_le_nine hM v
  omega

private lemma rdeg_add_used_le_nine_of_pd_le_eight {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) {v : V} (hv : pd M v ≤ 8) :
    rdeg M A v + (used c A v).card ≤ 9 := by
  have h1 := residual_split hA v
  have h2 := used_card hc hA v
  have h3 := d_bound_quad hM v
  omega

private lemma pd_eq_nine_of_rdeg_add_used_ge_ten {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) {v : V}
    (hge : 10 ≤ rdeg M A v + (used c A v).card) : pd M v = 9 := by
  have hle9 := pd_le_nine hM v
  by_contra hne
  have := rdeg_add_used_le_nine_of_pd_le_eight hM hc hA (by omega : pd M v ≤ 8)
  omega

private lemma inter_used_add_rdeg_le_cap {L M : S} (_hM : QuadCore L M)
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

private lemma ac_ge_of_rdeg_used_pd9 {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) (v : V) :
    2 * (used c A v).card + rdeg M A v ≤ 11 + ac A v := by
  have h1 := residual_split hA v
  have h2 := used_card hc hA v
  have h3 := d_bound_quad hM v
  omega

private structure Sound {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    (vmap : Fin 12 ≃ V) (cmap : Fin 7 ≃ I) (A : Assign) (s : State) : Prop where
  hA : Valid c A
  hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D
  hr5 : ∀ x, rdeg M A x ≤ 5
  hbip : HasBipS5 (remaining M A)
  hrYes : ∀ u v : Fin 12, (get12 s.rYes u.val).testBit v.val = true → ({vmap u, vmap v} : B) ∈ remaining M A
  hrNo : ∀ u v : Fin 12, (get12 s.rNo u.val).testBit v.val = true → ({vmap u, vmap v} : B) ∉ remaining M A
  hrYes_sym : ∀ u v : Fin 12, (get12 s.rYes u.val).testBit v.val = (get12 s.rYes v.val).testBit u.val
  hrYes_irrefl : ∀ v : Fin 12, (get12 s.rYes v.val).testBit v.val = false
  hrNo_sym : ∀ u v : Fin 12, (get12 s.rNo u.val).testBit v.val = (get12 s.rNo v.val).testBit u.val
  hrNo_diag : ∀ v : Fin 12, (get12 s.rNo v.val).testBit v.val = true
  huYes : ∀ (v : Fin 12) (j : Fin 7), (get7 s.uYes v.val).testBit j.val = true → cmap j ∈ used c A (vmap v)
  huNo : ∀ (v : Fin 12) (j : Fin 7), (get7 s.uNo v.val).testBit j.val = true → cmap j ∉ used c A (vmap v)
  huLo : ∀ v : Fin 12, get3 s.uLo v.val ≤ (used c A (vmap v)).card
  hrdLo : ∀ v : Fin 12, get3 s.rdLo v.val ≤ rdeg M A (vmap v)
  hrdHi : ∀ v : Fin 12, rdeg M A (vmap v) ≤ get3 s.rdHi v.val
  hrdHi_le5 : ∀ v : Fin 12, get3 s.rdHi v.val ≤ 5
  haMask : ∀ (v : Fin 12) (j : Fin 7), (get7 s.aMask v.val).testBit j.val = true → cmap j ∈ pc A (vmap v)
  haMask_edge : ∀ (v : Fin 12) (j : Fin 7), (get7 s.aMask v.val).testBit j.val = true →
    ∃ u : Fin 12, (get7 s.aMask u.val).testBit j.val = true ∧ (({vmap v, vmap u} : B), cmap j) ∈ A
  haNo : ∀ (v : Fin 12) (j : Fin 7), (get7 s.aNo v.val).testBit j.val = true → cmap j ∉ pc A (vmap v)
  haNbr : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true → ({vmap u, vmap v} : B) ∈ A.image Prod.fst
  haNbr_aMask : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true →
    ∃ j : Fin 7, (get7 s.aMask u.val).testBit j.val = true ∧ (({vmap u, vmap v} : B), cmap j) ∈ A
  haNbr_sym : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = (get12 s.aNbr v.val).testBit u.val
  hacCnt_eq : ∀ v : Fin 12, get3 s.acCnt v.val = popc7 (get7 s.aMask v.val)
  hcap8 : ∀ v : Fin 12, s.cap8.testBit v.val = true → pd M (vmap v) ≤ 8
  haEdges : ∀ e ∈ s.aEdges, ∃ hu : e.1 < 12, ∃ hv : e.2.1 < 12, ∃ hc' : e.2.2 < 7,
    ({vmap ⟨e.1, hu⟩, vmap ⟨e.2.1, hv⟩}, cmap ⟨e.2.2, hc'⟩) ∈ A ∧
    (get12 s.aNbr e.1).testBit e.2.1 = true

private lemma Sound.hmin {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) : ∀ D, Valid c D → phi M A ≤ phi M D :=
  fun D hD => phi_le_of_phi2_le (hs.hmin2 D hD)

private lemma pc_card_eq_ac {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (v : V) :
    (pc A v).card = ac A v := by
  unfold pc
  exact card_image_of_injOn fun a ha b hb he => by
    by_contra hn
    exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
      (mem_filter.mp ha).2 (mem_filter.mp hb).2

private lemma Sound.hacCnt {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (v : Fin 12) :
    get3 s.acCnt v.val ≤ ac A (vmap v) := by
  rw [hs.hacCnt_eq v, popc7_eq_card (get7_lt s.aMask v.val), ← pc_card_eq_ac hs.hA (vmap v)]
  have hsub : (univ.filter fun j : Fin 7 => (get7 s.aMask v.val).testBit j.val = true).image cmap ⊆ pc A (vmap v) := by
    intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hs.haMask v j (mem_filter.mp hj).2
  calc _ = ((univ.filter fun j : Fin 7 => (get7 s.aMask v.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (pc A (vmap v)).card := card_le_card hsub

private lemma Sound.sumCap_bound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (v : Fin 12) :
    rdeg M A (vmap v) + (used c A (vmap v)).card ≤ sumCap s v.val := by
  unfold sumCap; rw [bne_zero_and_shiftLeft]; split_ifs with h
  · exact rdeg_add_used_le_nine_of_pd_le_eight hM hc hs.hA (hs.hcap8 v h)
  · exact rdeg_add_used_le_ten hM hc hs.hA (vmap v)

private lemma Sound.pdMax_bound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (v : Fin 12) :
    pd M (vmap v) ≤ pdMax s v.val := by
  unfold pdMax; rw [bne_zero_and_shiftLeft]; split_ifs with h
  · exact hs.hcap8 v h
  · exact pd_le_nine hM (vmap v)

private lemma Sound.ry_le_rdeg {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (a : Fin 12) :
    popc12 (get12 s.rYes a.val) ≤ rdeg M A (vmap a) := by
  rw [popc12_eq_card (get12_lt s.rYes a.val)]
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  rw [show rdeg M A (vmap a) = (nb (remaining M A) (vmap a)).card from (nb_card hrem2 (vmap a)).symm]
  have hsub : (univ.filter fun w : Fin 12 => (get12 s.rYes a.val).testBit w.val = true).image vmap ⊆
      nb (remaining M A) (vmap a) := by
    intro x hx; obtain ⟨w, hw, rfl⟩ := mem_image.mp hx; exact mem_nb.mpr (hs.hrYes a w (mem_filter.mp hw).2)
  calc _ = ((univ.filter fun w : Fin 12 => (get12 s.rYes a.val).testBit w.val = true).image vmap).card :=
        (card_image_of_injective _ vmap.injective).symm
    _ ≤ (nb (remaining M A) (vmap a)).card := card_le_card hsub

private lemma Sound.rdeg_le_twelve_sub_rn {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (a : Fin 12) :
    rdeg M A (vmap a) ≤ 12 - popc12 (get12 s.rNo a.val) := by
  rw [popc12_eq_card (get12_lt s.rNo a.val)]
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  rw [show rdeg M A (vmap a) = (nb (remaining M A) (vmap a)).card from (nb_card hrem2 (vmap a)).symm]
  let S_no := (univ.filter fun w : Fin 12 => (get12 s.rNo a.val).testBit w.val = true).image vmap
  have hdisj : Disjoint (nb (remaining M A) (vmap a)) S_no := by
    rw [disjoint_left]; intro x hxn hxno
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hxno; exact hs.hrNo a w (mem_filter.mp hw).2 (mem_nb.mp hxn)
  have hle12 : (nb (remaining M A) (vmap a)).card + S_no.card ≤ 12 := by
    rw [← card_union_of_disjoint hdisj]; exact (card_le_univ _).trans_eq (by decide)
  rw [card_image_of_injective _ vmap.injective] at hle12; omega

private lemma Sound.uy_le_used {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (a : Fin 12) :
    popc7 (get7 s.uYes a.val) ≤ (used c A (vmap a)).card := by
  rw [popc7_eq_card (get7_lt s.uYes a.val)]
  have hsub : (univ.filter fun j : Fin 7 => (get7 s.uYes a.val).testBit j.val = true).image cmap ⊆ used c A (vmap a) := by
    intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hs.huYes a j (mem_filter.mp hj).2
  calc _ = ((univ.filter fun j : Fin 7 => (get7 s.uYes a.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (used c A (vmap a)).card := card_le_card hsub

private lemma Sound.used_le_seven_sub_un {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (a : Fin 12) :
    (used c A (vmap a)).card ≤ 7 - popc7 (get7 s.uNo a.val) := by
  rw [popc7_eq_card (get7_lt s.uNo a.val)]
  let S_no := (univ.filter fun j : Fin 7 => (get7 s.uNo a.val).testBit j.val = true).image cmap
  have hdisj : Disjoint (used c A (vmap a)) S_no := by
    rw [disjoint_left]; intro col hcu hcno
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hcno; exact hs.huNo a j (mem_filter.mp hj).2 hcu
  have hle7 : (used c A (vmap a)).card + S_no.card ≤ 7 := by
    rw [← card_union_of_disjoint hdisj]; exact (card_le_univ _).trans_eq (by decide)
  rw [card_image_of_injective _ cmap.injective] at hle7; omega

private lemma Sound.inter_uYes_le {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (a b : Fin 12) :
    popc7 (get7 s.uYes a.val &&& get7 s.uYes b.val) ≤ (used c A (vmap a) ∩ used c A (vmap b)).card := by
  rw [popc7_eq_card (and_lt_128 (get7_lt s.uYes b.val))]
  have hsub : (univ.filter fun j : Fin 7 => (get7 s.uYes a.val &&& get7 s.uYes b.val).testBit j.val = true).image cmap ⊆
      used c A (vmap a) ∩ used c A (vmap b) := by
    intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol
    have htb := (mem_filter.mp hj).2; rw [Nat.testBit_and, Bool.and_eq_true] at htb
    exact mem_inter.mpr ⟨hs.huYes a j htb.1, hs.huYes b j htb.2⟩
  calc _ = ((univ.filter fun j : Fin 7 => (get7 s.uYes a.val &&& get7 s.uYes b.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (used c A (vmap a) ∩ used c A (vmap b)).card := card_le_card hsub

private lemma Sound.tdLo_le_td {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (v : Fin 12) :
    popc7 (get7 s.uYes v.val &&& get7 s.aNo v.val) ≤ td M (vmap v) := by
  rw [popc7_eq_card (and_lt_128 (get7_lt s.aNo v.val)), ← tc_card hc (vmap v)]
  have hsub : (univ.filter fun j : Fin 7 => (get7 s.uYes v.val &&& get7 s.aNo v.val).testBit j.val = true).image cmap ⊆
      tc c (vmap v) := by
    intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol
    have htb := (mem_filter.mp hj).2; rw [Nat.testBit_and, Bool.and_eq_true] at htb
    have hu := hs.huYes v j htb.1; have hna := hs.haNo v j htb.2
    rcases mem_union.mp hu with htc | hpc
    · exact htc
    · exact (hna hpc).elim
  calc _ = ((univ.filter fun j : Fin 7 => (get7 s.uYes v.val &&& get7 s.aNo v.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (tc c (vmap v)).card := card_le_card hsub

private lemma Sound.ac_le_acCnt_add_avACnt {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (v : Fin 12) :
    ac A (vmap v) ≤ get3 s.acCnt v.val +
      popc7 ((0x7f - (get7 s.uNo v.val ||| get7 s.aMask v.val ||| get7 s.aNo v.val)) &&& 0x7f) := by
  have hor_lt : (get7 s.uNo v.val ||| get7 s.aMask v.val ||| get7 s.aNo v.val) < 128 :=
    or_lt_128 (or_lt_128 (get7_lt _ _) (get7_lt _ _)) (get7_lt _ _)
  have hand_eq : (0x7f - (get7 s.uNo v.val ||| get7 s.aMask v.val ||| get7 s.aNo v.val)) &&& 0x7f =
      0x7f - (get7 s.uNo v.val ||| get7 s.aMask v.val ||| get7 s.aNo v.val) := by
    have : ∀ x : Fin 128, x.val &&& 0x7f = x.val := by decide
    exact this ⟨0x7f - (get7 s.uNo v.val ||| get7 s.aMask v.val ||| get7 s.aNo v.val), by omega⟩
  rw [← pc_card_eq_ac hs.hA (vmap v), hs.hacCnt_eq v, hand_eq,
      popc7_eq_card (get7_lt s.aMask v.val), popc7_eq_card (by omega : 0x7f - _ < 128)]
  let S1 := (univ.filter fun j : Fin 7 => (get7 s.aMask v.val).testBit j.val = true).image cmap
  let S2 := (univ.filter fun j : Fin 7 => (0x7f - (get7 s.uNo v.val ||| get7 s.aMask v.val ||| get7 s.aNo v.val)).testBit j.val = true).image cmap
  have hsub : pc A (vmap v) ⊆ S1 ∪ S2 := by
    intro col hcol
    let j : Fin 7 := cmap.symm col
    have hcj : cmap j = col := cmap.apply_symm_apply col
    by_cases hm : (get7 s.aMask v.val).testBit j.val = true
    · exact mem_union_left _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hm⟩, hcj⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, hcj⟩)
      rw [testBit_compl7 hor_lt j.isLt, Nat.testBit_or, Nat.testBit_or]
      have h1 : (get7 s.uNo v.val).testBit j.val = false := by
        cases hb : (get7 s.uNo v.val).testBit j.val
        · rfl
        · exfalso; exact hs.huNo v j hb (mem_union_right _ (hcj.symm ▸ hcol))
      have h2 : (get7 s.aMask v.val).testBit j.val = false := Bool.eq_false_iff.mpr hm
      have h3 : (get7 s.aNo v.val).testBit j.val = false := by
        cases hb : (get7 s.aNo v.val).testBit j.val
        · rfl
        · exfalso; exact hs.haNo v j hb (hcj.symm ▸ hcol)
      simp [h1, h2, h3]
  calc (pc A (vmap v)).card ≤ (S1 ∪ S2).card := card_le_card hsub
    _ ≤ S1.card + S2.card := card_union_le S1 S2
    _ = _ := by rw [card_image_of_injective _ cmap.injective, card_image_of_injective _ cmap.injective]

private lemma Sound.orRYes_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) {a b : Fin 12}
    (he : ({vmap a, vmap b} : B) ∈ remaining M A) :
    Sound hL hM hc vmap cmap A { s with rYes := or12 s.rYes a.val b.val } := by
  have hab : a ≠ b := fun h => mem_pair_ne (mem_sdiff.mp he).1 (congrArg vmap h)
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
      rw [h1]
    hrYes_irrefl := fun v => by
      rw [testBit_or12 a.isLt b.isLt v.isLt v.isLt, hs.hrYes_irrefl v]
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      simp [show ¬(v.val = a.val ∧ v.val = b.val) by omega, show ¬(v.val = b.val ∧ v.val = a.val) by omega] }

private lemma Sound.orRNo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) {a b : Fin 12}
    (he : ({vmap a, vmap b} : B) ∉ remaining M A) :
    Sound hL hM hc vmap cmap A { s with rNo := or12 s.rNo a.val b.val } := by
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

private lemma Sound.orUYes_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 7, bits.testBit j.val = true → cmap j ∈ used c A (vmap a)) :
    Sound hL hM hc vmap cmap A { s with uYes := or7 s.uYes a.val bits } := by
  refine { hs with
    huYes := fun v j hvj => by
      rw [testBit_or7 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      · rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        · exact hs.huYes v j h1
        · rw [show v = a from Fin.ext hva]; exact hbits j h2
      · exact hs.huYes v j hvj }

private lemma Sound.orUNo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 7, bits.testBit j.val = true → cmap j ∉ used c A (vmap a)) :
    Sound hL hM hc vmap cmap A { s with uNo := or7 s.uNo a.val bits } := by
  refine { hs with
    huNo := fun v j hvj => by
      rw [testBit_or7 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      · rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        · exact hs.huNo v j h1
        · rw [show v = a from Fin.ext hva]; exact hbits j h2
      · exact hs.huNo v j hvj }

private lemma Sound.orANo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 7, bits.testBit j.val = true → cmap j ∉ pc A (vmap a)) :
    Sound hL hM hc vmap cmap A { s with aNo := or7 s.aNo a.val bits } := by
  refine { hs with
    haNo := fun v j hvj => by
      rw [testBit_or7 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      · rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        · exact hs.haNo v j h1
        · rw [show v = a from Fin.ext hva]; exact hbits j h2
      · exact hs.haNo v j hvj }

private lemma Sound.setRdLo_raw {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) {a : Fin 12} {val : Nat}
    (hval : val ≤ rdeg M A (vmap a)) :
    Sound hL hM hc vmap cmap A { s with rdLo := set3 s.rdLo a.val val } := by
  have hval8 : val < 8 := by have := hs.hr5 (vmap a); omega
  have hand7 : val &&& 7 = val := by
    have : ∀ x : Fin 8, x.val &&& 7 = x.val := by decide
    exact this ⟨val, hval8⟩
  refine { hs with
    hrdLo := fun v => by
      rw [get3_set3 a.isLt v.isLt]; split_ifs with hva
      · rw [hand7, show v = a from Fin.ext hva]; exact hval
      · exact hs.hrdLo v }

private lemma Sound.setRdHi_raw {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) {a : Fin 12} {val : Nat} (hv5 : val ≤ 5)
    (hval : rdeg M A (vmap a) ≤ val) :
    Sound hL hM hc vmap cmap A { s with rdHi := set3 s.rdHi a.val val } := by
  have hand7 : val &&& 7 = val := by
    have : ∀ x : Fin 8, x.val &&& 7 = x.val := by decide
    exact this ⟨val, by omega⟩
  refine { hs with
    hrdHi := fun v => by
      rw [get3_set3 a.isLt v.isLt]; split_ifs with hva
      · rw [hand7, show v = a from Fin.ext hva]; exact hval
      · exact hs.hrdHi v
    hrdHi_le5 := fun v => by
      rw [get3_set3 a.isLt v.isLt]; split_ifs with hva
      · rw [hand7]; exact hv5
      · exact hs.hrdHi_le5 v }

-- ============================================================
-- Section 6: Soundness of stepV, stepEdge, checkSumFail, mkMustD9
-- ============================================================

private def amSub (am : Nat) (s : State) : Prop :=
  ∀ u v : Fin 12, (get12 am u.val).testBit v.val = true → (get12 s.rYes u.val).testBit v.val = true

set_option maxHeartbeats 1600000 in
private lemma stepV_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign}
    {am : Nat} {s : State} (hs : Sound hL hM hc vmap cmap A s) (ham : amSub am s) (v : Nat) :
    match stepV s v with
    | none => False
    | some s' => Sound hL hM hc vmap cmap A s' ∧ amSub am s' := by
  unfold stepV; dsimp only
  by_cases hv12 : v ≥ 12
  · rw [if_pos hv12]; exact ⟨hs, ham⟩
  rw [if_neg hv12]
  let vf : Fin 12 := ⟨v, by omega⟩
  have h1_ryrn : (get12 s.rYes v &&& get12 s.rNo v) = 0 := by
    apply Nat.eq_of_testBit_eq; intro w; rw [Nat.zero_testBit, Nat.testBit_and]
    cases h1 : (get12 s.rYes v).testBit w with
    | false => simp
    | true =>
      have hw12 : w < 12 := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get12 s.rYes v < 2 ^ 12 from get12_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ w)))
        rw [this] at h1; exact Bool.noConfusion h1
      cases h2 : (get12 s.rNo v).testBit w with
      | false => simp
      | true => exact (hs.hrNo vf ⟨w, hw12⟩ h2 (hs.hrYes vf ⟨w, hw12⟩ h1)).elim
  have h2_uyun : (get7 s.uYes v &&& get7 s.uNo v) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit, Nat.testBit_and]
    cases h1 : (get7 s.uYes v).testBit j with
    | false => simp
    | true =>
      have hj7 : j < 7 := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.uYes v < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ j)))
        rw [this] at h1; exact Bool.noConfusion h1
      cases h2 : (get7 s.uNo v).testBit j with
      | false => simp
      | true => exact (hs.huNo vf ⟨j, hj7⟩ h2 (hs.huYes vf ⟨j, hj7⟩ h1)).elim
  have h3_am : (get7 s.aMask v &&& (get7 s.uNo v ||| get7 s.aNo v)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_or]
    cases h1 : (get7 s.aMask v).testBit j with
    | false => simp
    | true =>
      have hj7 : j < 7 := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.aMask v < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ j)))
        rw [this] at h1; exact Bool.noConfusion h1
      have hpc := hs.haMask vf ⟨j, hj7⟩ h1
      have h2 : (get7 s.uNo v).testBit j = false := by
        cases hb : (get7 s.uNo v).testBit j; rfl; exact (hs.huNo vf ⟨j, hj7⟩ hb (mem_union_right _ hpc)).elim
      have h3 : (get7 s.aNo v).testBit j = false := by
        cases hb : (get7 s.aNo v).testBit j; rfl; exact (hs.haNo vf ⟨j, hj7⟩ hb hpc).elim
      simp [h2, h3]
  have h4_anbr : (get12 s.aNbr v &&& get12 s.rYes v) = 0 := by
    apply Nat.eq_of_testBit_eq; intro w; rw [Nat.zero_testBit, Nat.testBit_and]
    cases h1 : (get12 s.aNbr v).testBit w with
    | false => simp
    | true =>
      have hw12 : w < 12 := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get12 s.aNbr v < 2 ^ 12 from get12_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ w)))
        rw [this] at h1; exact Bool.noConfusion h1
      cases h2 : (get12 s.rYes v).testBit w with
      | false => simp
      | true => exact ((mem_sdiff.mp (hs.hrYes vf ⟨w, hw12⟩ h2)).2 (hs.haNbr vf ⟨w, hw12⟩ h1)).elim
  simp only [h1_ryrn, h2_uyun, h3_am, h4_anbr, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  -- Numerical bounds at vf!
  have hry := hs.ry_le_rdeg vf
  have hrn := hs.rdeg_le_twelve_sub_rn vf
  have hrn12 : popc12 (get12 s.rNo v) ≤ 12 := by
    rw [popc12_eq_card (get12_lt _ _)]; exact (card_le_univ _).trans_eq (by decide)
  have huyRaw := hs.uy_le_used vf
  have huLo := hs.huLo vf
  have hun := hs.used_le_seven_sub_un vf
  have hun7 : popc7 (get7 s.uNo v) ≤ 7 := by
    rw [popc7_eq_card (get7_lt _ _)]; exact (card_le_univ _).trans_eq (by decide)
  have htdLo := hs.tdLo_le_td vf
  have hsCap := hs.sumCap_bound vf
  have hpMax := hs.pdMax_bound vf
  have hac := hs.hacCnt vf
  have hacMax_av := hs.ac_le_acCnt_add_avACnt vf
  have hrdLo := hs.hrdLo vf
  have hrdHi := hs.hrdHi vf
  have hr5 := hs.hr5 (vmap vf)
  have hres := residual_split hs.hA (vmap vf)
  have huc := used_card hc hs.hA (vmap vf)
  have hd11 := d_bound hM (vmap vf)
  have hac_ge := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap vf)
  set ry := popc12 (get12 s.rYes v)
  set rn := popc12 (get12 s.rNo v)
  set uyRaw := popc7 (get7 s.uYes v)
  set uy := max uyRaw (get3 s.uLo v)
  set un := popc7 (get7 s.uNo v)
  set tdLo := popc7 (get7 s.uYes v &&& get7 s.aNo v)
  set sCap := sumCap s v
  set pMax := pdMax s v
  set acv := get3 s.acCnt v
  set nLo := max (get3 s.rdLo v) ry
  have huy_le : uy ≤ (used c A (vmap vf)).card := max_le huyRaw huLo
  have hnLo_le : nLo ≤ rdeg M A (vmap vf) := max_le hrdLo hry
  have hcond1 : ¬ (12 < rn || sCap < uy || pMax < acv || 11 < acv + 2 * tdLo) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  rw [if_neg hcond1]
  set nHi := min (get3 s.rdHi v) (min 5 (min (12 - rn) (min (sCap - uy) (min (pMax - acv) (11 - acv - 2 * tdLo)))))
  set avACnt := popc7 ((0x7f - (get7 s.uNo v ||| get7 s.aMask v ||| get7 s.aNo v)) &&& 0x7f)
  have hrdeg_le_nHi : rdeg M A (vmap vf) ≤ nHi := by
    dsimp only [nHi]
    have h1 : rdeg M A (vmap vf) ≤ get3 s.rdHi v := hrdHi
    have h2 : rdeg M A (vmap vf) ≤ 12 - rn := hrn
    have h3 : rdeg M A (vmap vf) ≤ sCap - uy := by omega
    have h4 : rdeg M A (vmap vf) ≤ pMax - acv := by omega
    have h5 : rdeg M A (vmap vf) ≤ 11 - acv - 2 * tdLo := by omega
    omega
  have hcond2 : ¬ (pMax < nLo || 7 < un || sCap < nLo || 11 < nLo) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  rw [if_neg hcond2]
  set acMax := min (pMax - nLo) (acv + avACnt)
  set uHi := min (7 - un) (min (sCap - nLo) ((11 - nLo + acMax) / 2))
  set needA := max acv (if 2 * uy + nLo > 11 then 2 * uy + nLo - 11 else 0)
  set pdLo := nLo + needA
  have hac_le_acMax : ac A (vmap vf) ≤ acMax := by dsimp only [acMax]; omega
  have hused_le_uHi : (used c A (vmap vf)).card ≤ uHi := by dsimp only [uHi]; omega
  have hneedA_le_ac : needA ≤ ac A (vmap vf) := by dsimp only [needA]; split_ifs <;> omega
  have hpdLo_le_pd : pdLo ≤ pd M (vmap vf) := by dsimp only [pdLo]; omega
  have hcond3 : ¬ (nLo > nHi || uy > uHi || avACnt + acv < needA || pdLo > pMax || 11 < pdLo || uHi < needA) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  rw [if_neg hcond3]
  -- Now verify st1 -> st2 -> st3 -> st4 -> st5!
  have hnHi5 : nHi ≤ 5 := by dsimp only [nHi]; omega
  have hs1 : Sound hL hM hc vmap cmap A { s with rdLo := set3 s.rdLo v nLo, rdHi := set3 s.rdHi v nHi } :=
    (hs.setRdLo_raw (a := vf) hnLo_le).setRdHi_raw (a := vf) hnHi5 hrdeg_le_nHi
  set st1 := { s with rdLo := set3 s.rdLo v nLo, rdHi := set3 s.rdHi v nHi }
  have hs2 : Sound hL hM hc vmap cmap A (if uyRaw == uHi then { st1 with uNo := or7 st1.uNo v ((0x7f - get7 s.uYes v) &&& 0x7f) } else st1) := by
    split_ifs with heq
    · have heq' : uyRaw = uHi := beq_iff_eq.mp heq
      refine hs1.orUNo_sound (a := vf) fun j hj => ?_
      have hand7 : (0x7f - get7 s.uYes v) &&& 0x7f = 0x7f - get7 s.uYes v := by
        have : ∀ x : Fin 128, x.val &&& 0x7f = x.val := by decide
        exact this ⟨0x7f - get7 s.uYes v, by have := get7_lt s.uYes v; omega⟩
      rw [hand7, testBit_compl7 (get7_lt s.uYes v) j.isLt, Bool.not_eq_true'] at hj
      intro hmem
      -- S_uy is a subset of used(vf) of equal cardinality -> S_uy = used(vf) -> contradiction!
      let S_uy := (univ.filter fun k : Fin 7 => (get7 s.uYes v).testBit k.val = true).image cmap
      have hsub : S_uy ⊆ used c A (vmap vf) := by
        intro col hcol; obtain ⟨k, hk, rfl⟩ := mem_image.mp hcol; exact hs.huYes vf k (mem_filter.mp hk).2
      have hcard_eq : S_uy.card = (used c A (vmap vf)).card := by
        have h1 : S_uy.card = uyRaw := by
          rw [card_image_of_injective _ cmap.injective, ← popc7_eq_card (get7_lt s.uYes v)]
        omega
      have hseq : S_uy = used c A (vmap vf) := eq_of_subset_of_card_le hsub (by omega)
      rw [← hseq] at hmem
      obtain ⟨k, hk, hkeq⟩ := mem_image.mp hmem
      have hkj := cmap.injective hkeq; subst hkj
      rw [(mem_filter.mp hk).2] at hj; exact Bool.noConfusion hj
    · exact hs1
  set st2 := if uyRaw == uHi then { st1 with uNo := or7 st1.uNo v ((0x7f - get7 s.uYes v) &&& 0x7f) } else st1
  have hs3 : Sound hL hM hc vmap cmap A (if nLo + acv == pMax then { st2 with aNo := or7 st2.aNo v ((0x7f - get7 s.aMask v) &&& 0x7f) } else st2) := by
    split_ifs with heq
    · have heq' : nLo + acv = pMax := beq_iff_eq.mp heq
      refine hs2.orANo_sound (a := vf) fun j hj => ?_
      have hand7 : (0x7f - get7 s.aMask v) &&& 0x7f = 0x7f - get7 s.aMask v := by
        have : ∀ x : Fin 128, x.val &&& 0x7f = x.val := by decide
        exact this ⟨0x7f - get7 s.aMask v, by have := get7_lt s.aMask v; omega⟩
      rw [hand7, testBit_compl7 (get7_lt s.aMask v) j.isLt, Bool.not_eq_true'] at hj
      intro hmem
      let S_am := (univ.filter fun k : Fin 7 => (get7 s.aMask v).testBit k.val = true).image cmap
      have hsub : S_am ⊆ pc A (vmap vf) := by
        intro col hcol; obtain ⟨k, hk, rfl⟩ := mem_image.mp hcol; exact hs.haMask vf k (mem_filter.mp hk).2
      have hcard_eq : S_am.card = (pc A (vmap vf)).card := by
        have h1 : S_am.card = acv := by
          rw [card_image_of_injective _ cmap.injective, ← popc7_eq_card (get7_lt s.aMask v), ← hs.hacCnt_eq vf]
        rw [pc_card_eq_ac hs.hA (vmap vf)]; omega
      have hseq : S_am = pc A (vmap vf) := eq_of_subset_of_card_le hsub (by omega)
      rw [← hseq] at hmem
      obtain ⟨k, hk, hkeq⟩ := mem_image.mp hmem
      have hkj := cmap.injective hkeq; subst hkj
      rw [(mem_filter.mp hk).2] at hj; exact Bool.noConfusion hj
    · exact hs2
  have hst3_ry : (if nLo + acv == pMax then { st2 with aNo := or7 st2.aNo v ((0x7f - get7 s.aMask v) &&& 0x7f) } else st2).rYes = s.rYes := by
    dsimp only [st2, st1]; split_ifs <;> rfl
  have hst3_rn : (if nLo + acv == pMax then { st2 with aNo := or7 st2.aNo v ((0x7f - get7 s.aMask v) &&& 0x7f) } else st2).rNo = s.rNo := by
    dsimp only [st2, st1]; split_ifs <;> rfl
  generalize hst3_eq : (if nLo + acv == pMax then { st2 with aNo := or7 st2.aNo v ((0x7f - get7 s.aMask v) &&& 0x7f) } else st2) = st3 at hs3 hst3_ry hst3_rn ⊢
  have ham3 : amSub am st3 := fun u w huw => by rw [hst3_ry]; exact ham u w huw
  have hst4 : Sound hL hM hc vmap cmap A (if nLo == 12 - rn then { st3 with rYes := or12Mask st3.rYes v ((0xfff - get12 s.rNo v) &&& 0xfff) } else st3) ∧
      amSub am (if nLo == 12 - rn then { st3 with rYes := or12Mask st3.rYes v ((0xfff - get12 s.rNo v) &&& 0xfff) } else st3) := by
    split_ifs with heq
    · have heq' : nLo = 12 - rn := beq_iff_eq.mp heq
      have hand12 : (0xfff - get12 s.rNo v) &&& 0xfff = 0xfff - get12 s.rNo v := by
        rw [show (0xfff : Nat) = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt (by have := get12_lt s.rNo v; omega)
      have hmem_rem : ∀ w : Fin 12, ((0xfff - get12 s.rNo v) &&& 0xfff).testBit w.val = true →
          ({vmap vf, vmap w} : B) ∈ remaining M A := by
        intro w hw
        rw [hand12, testBit_compl12 (get12_lt s.rNo v) w.isLt, Bool.not_eq_true'] at hw
        have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
        let S_no := (univ.filter fun u : Fin 12 => (get12 s.rNo v).testBit u.val = true).image vmap
        have hdisj : Disjoint (nb (remaining M A) (vmap vf)) S_no := by
          rw [disjoint_left]; intro x hx1 hx2
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hx2; exact hs.hrNo vf u (mem_filter.mp hu).2 (mem_nb.mp hx1)
        have hcard12 : (nb (remaining M A) (vmap vf) ∪ S_no).card = 12 := by
          rw [card_union_of_disjoint hdisj, nb_card hrem2 (vmap vf), card_image_of_injective _ vmap.injective,
              ← popc12_eq_card (get12_lt s.rNo v)]
          change rdeg M A (vmap vf) + rn = 12
          clear * - heq' hnLo_le hrn hrn12; omega
        have hun : nb (remaining M A) (vmap vf) ∪ S_no = univ := eq_univ_of_card _ (by simpa using hcard12)
        have hvw : vmap w ∈ nb (remaining M A) (vmap vf) ∪ S_no := by rw [hun]; exact mem_univ _
        rcases mem_union.mp hvw with hnb | hno
        · exact mem_nb.mp hnb
        · obtain ⟨u, hu, hueq⟩ := mem_image.mp hno
          have huw := vmap.injective hueq; subst huw
          rw [(mem_filter.mp hu).2] at hw; exact Bool.noConfusion hw
      refine ⟨{ hs3 with
        hrYes := fun u w huw => by
          rw [testBit_or12Mask vf.isLt u.isLt w.isLt] at huw
          rcases Bool.or_eq_true_iff.mp huw with h1 | h2
          · exact hs3.hrYes u w h1
          · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
            · rw [Bool.and_eq_true, decide_eq_true_eq] at h2a
              rw [show u = vf from Fin.ext h2a.1]; exact hmem_rem w h2a.2
            · rw [Bool.and_eq_true, decide_eq_true_eq] at h2b
              rw [show w = vf from Fin.ext h2b.1, Finset.pair_comm]; exact hmem_rem u h2b.2
        hrYes_sym := fun u w => by
          rw [testBit_or12Mask vf.isLt u.isLt w.isLt, testBit_or12Mask vf.isLt w.isLt u.isLt, hs3.hrYes_sym u w]
          rw [Bool.or_comm (x := decide (u.val = v) && _)]
        hrYes_irrefl := fun u => by
          rw [testBit_or12Mask vf.isLt u.isLt u.isLt, hs3.hrYes_irrefl u, Bool.false_or, Bool.or_self]
          by_cases huv : u.val = v
          · rw [huv, show decide (v = vf.val) = true from decide_eq_true rfl, Bool.true_and,
                hand12, testBit_compl12 (get12_lt s.rNo v) vf.isLt]
            have hdiag : (get12 s.rNo v).testBit v = true := hs.hrNo_diag vf
            rw [hdiag]; rfl
          · simp [show u.val ≠ vf.val from huv] },
        fun u w huw => by
          rw [testBit_or12Mask vf.isLt u.isLt w.isLt, ham3 u w huw, Bool.true_or]⟩
    · exact ⟨hs3, ham3⟩
  generalize hst4_eq : (if nLo == 12 - rn then { st3 with rYes := or12Mask st3.rYes v ((0xfff - get12 s.rNo v) &&& 0xfff) } else st3) = st4 at hst4 ⊢
  split_ifs with heq
  · have heq' : ry = nHi := beq_iff_eq.mp heq
    have hand12 : (0xfff - get12 s.rYes v) &&& 0xfff = 0xfff - get12 s.rYes v := by
      rw [show (0xfff : Nat) = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by have := get12_lt s.rYes v; omega)
    have hnot_rem : ∀ w : Fin 12, ((0xfff - get12 s.rYes v) &&& 0xfff).testBit w.val = true →
        ({vmap vf, vmap w} : B) ∉ remaining M A := by
      intro w hw hrem
      rw [hand12, testBit_compl12 (get12_lt s.rYes v) w.isLt, Bool.not_eq_true'] at hw
      have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
      let S_ry := (univ.filter fun u : Fin 12 => (get12 s.rYes v).testBit u.val = true).image vmap
      have hsub : S_ry ⊆ nb (remaining M A) (vmap vf) := by
        intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact mem_nb.mpr (hs.hrYes vf u (mem_filter.mp hu).2)
      have hcard_eq : S_ry.card = (nb (remaining M A) (vmap vf)).card := by
        rw [card_image_of_injective _ vmap.injective, ← popc12_eq_card (get12_lt s.rYes v), nb_card hrem2 (vmap vf)]
        change ry = rdeg M A (vmap vf)
        clear * - heq' hry hrdeg_le_nHi; omega
      have hseq : S_ry = nb (remaining M A) (vmap vf) := eq_of_subset_of_card_le hsub (by omega)
      have hmem : vmap w ∈ S_ry := hseq.symm ▸ mem_nb.mpr hrem
      obtain ⟨u, hu, hueq⟩ := mem_image.mp hmem
      have huw := vmap.injective hueq; subst huw
      rw [(mem_filter.mp hu).2] at hw; exact Bool.noConfusion hw
    refine ⟨{ hst4.1 with
      hrNo := fun u w huw => by
        rw [testBit_or12Mask vf.isLt u.isLt w.isLt] at huw
        rcases Bool.or_eq_true_iff.mp huw with h1 | h2
        · exact hst4.1.hrNo u w h1
        · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
          · rw [Bool.and_eq_true, decide_eq_true_eq] at h2a
            rw [show u = vf from Fin.ext h2a.1]; exact hnot_rem w h2a.2
          · rw [Bool.and_eq_true, decide_eq_true_eq] at h2b
            rw [show w = vf from Fin.ext h2b.1, Finset.pair_comm]; exact hnot_rem u h2b.2
      hrNo_sym := fun u w => by
        rw [testBit_or12Mask vf.isLt u.isLt w.isLt, testBit_or12Mask vf.isLt w.isLt u.isLt, hst4.1.hrNo_sym u w]
        rw [Bool.or_comm (x := decide (u.val = v) && _)]
      hrNo_diag := fun u => by
        rw [testBit_or12Mask vf.isLt u.isLt u.isLt, hst4.1.hrNo_diag u, Bool.true_or] },
      hst4.2⟩
  · exact hst4

private lemma stepEdge_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign}
    {am : Nat} {s : State} (hs : Sound hL hM hc vmap cmap A s) (ham : amSub am s)
    {a b : Nat} (ha12 : a < 12) (hb12 : b < 12)
    (he : ({vmap ⟨a, ha12⟩, vmap ⟨b, hb12⟩} : B) ∈ remaining M A) :
    match stepEdge s a b with
    | none => False
    | some s' => Sound hL hM hc vmap cmap A s' ∧ amSub am s' := by
  unfold stepEdge; dsimp only
  rw [if_neg (by simp; omega)]
  let af : Fin 12 := ⟨a, ha12⟩; let bf : Fin 12 := ⟨b, hb12⟩
  have hna := no_add hs.hA hs.hmin he
  have hdisj_un : (get7 s.uNo a &&& get7 s.uNo b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit, Nat.testBit_and]
    cases h1 : (get7 s.uNo a).testBit j with
    | false => simp
    | true =>
      have hj7 : j < 7 := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.uNo a < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ j)))
        rw [this] at h1; exact Bool.noConfusion h1
      cases h2 : (get7 s.uNo b).testBit j with
      | false => simp
      | true =>
        have hmem : cmap ⟨j, hj7⟩ ∈ used c A (vmap af) ∪ used c A (vmap bf) := by rw [hna]; exact mem_univ _
        rcases mem_union.mp hmem with ha' | hb'
        · exact (hs.huNo af ⟨j, hj7⟩ h1 ha').elim
        · exact (hs.huNo bf ⟨j, hj7⟩ h2 hb').elim
  have hov : popc7 (get7 s.uYes a &&& get7 s.uYes b) ≤ (used c A (vmap af) ∩ used c A (vmap bf)).card := hs.inter_uYes_le af bf
  have hcap : (used c A (vmap af) ∩ used c A (vmap bf)).card + rdeg M A (vmap af) + rdeg M A (vmap bf) ≤ sumCap s a + sumCap s b - 7 :=
    inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin he (hs.sumCap_bound af) (hs.sumCap_bound bf)
  have hla : get3 s.rdLo a ≤ rdeg M A (vmap af) := hs.hrdLo af
  have hlb : get3 s.rdLo b ≤ rdeg M A (vmap bf) := hs.hrdLo bf
  have hcap_ge_a : 9 ≤ sumCap s a := by unfold sumCap; split_ifs <;> omega
  have hcap_ge_b : 9 ≤ sumCap s b := by unfold sumCap; split_ifs <;> omega
  have hcond : ¬ ((get7 s.uNo a &&& get7 s.uNo b) != 0 ||
      popc7 (get7 s.uYes a &&& get7 s.uYes b) + get3 s.rdLo a + get3 s.rdLo b >
        sumCap s a + sumCap s b - 7) = true := by
    rw [hdisj_un]; simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq]; omega
  rw [if_neg hcond]
  have hs1 : Sound hL hM hc vmap cmap A { s with uYes := or7 (or7 s.uYes a (get7 s.uYes a ||| get7 s.uNo b)) b (get7 s.uYes b ||| get7 s.uNo a) } := by
    have h1 := hs.orUYes_sound (a := af) (bits := get7 s.uYes a ||| get7 s.uNo b) fun j hj => by
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with h1 | h2
      · exact hs.huYes af j h1
      · have hmem : cmap j ∈ used c A (vmap af) ∪ used c A (vmap bf) := by rw [hna]; exact mem_univ _
        rcases mem_union.mp hmem with ha' | hb'; exact ha'; exact (hs.huNo bf j h2 hb').elim
    exact h1.orUYes_sound (a := bf) (bits := get7 s.uYes b ||| get7 s.uNo a) fun j hj => by
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with h1 | h2
      · exact hs.huYes bf j h1
      · have hmem : cmap j ∈ used c A (vmap af) ∪ used c A (vmap bf) := by rw [hna]; exact mem_univ _
        rcases mem_union.mp hmem with ha' | hb'; exact (hs.huNo af j h2 ha').elim; exact hb'
  have hha5 : min (get3 s.rdHi a) (sumCap s a + sumCap s b - 7 - popc7 (get7 s.uYes a &&& get7 s.uYes b) - get3 s.rdLo b) ≤ 5 :=
    le_trans (Nat.min_le_left _ _) (hs.hrdHi_le5 af)
  have hhb5 : min (get3 s.rdHi b) (sumCap s a + sumCap s b - 7 - popc7 (get7 s.uYes a &&& get7 s.uYes b) - get3 s.rdLo a) ≤ 5 :=
    le_trans (Nat.min_le_left _ _) (hs.hrdHi_le5 bf)
  have hs2 := hs1.setRdHi_raw (a := af) hha5 (le_min (hs.hrdHi af) (by omega))
  have hs3 := hs2.setRdHi_raw (a := bf) hhb5 (le_min (hs.hrdHi bf) (by omega))
  exact ⟨hs3, ham⟩

private lemma mkMustD9_spec {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) :
    mkMustD9 s < 4096 ∧ ∀ v : Fin 12, (mkMustD9 s).testBit v.val = true → pd M (vmap v) = 9 := by
  have hgo : ∀ (k : Nat) (hk : k ≤ 12) (m9 : Nat), m9 < 4096 →
      (∀ v : Fin 12, m9.testBit v.val = true → pd M (vmap v) = 9) →
      mkMustD9Go s k m9 < 4096 ∧ ∀ v : Fin 12, (mkMustD9Go s k m9).testBit v.val = true → pd M (vmap v) = 9 := by
    intro k; induction k with
    | zero => intro _ m9 hlt hpd; exact ⟨hlt, hpd⟩
    | succ j ih =>
      intro hk m9 hlt hpd
      unfold mkMustD9Go; dsimp only
      set nLo := max (get3 s.rdLo j) (popc12 (get12 s.rYes j))
      set uy := max (popc7 (get7 s.uYes j)) (get3 s.uLo j)
      set needA := max (get3 s.acCnt j) (if 2 * uy + nLo > 11 then 2 * uy + nLo - 11 else 0)
      by_cases hcnd : (nLo + uy >= 10 || nLo + needA >= 9) = true
      · rw [if_pos hcnd]
        refine ih (by omega) _ (or_lt_4096 hlt (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j ≤ 11)).trans_lt (by decide))) fun v hv => ?_
        rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hv
        rcases hv with h1 | h2
        · exact hpd v h1
        · have hvj : v = ⟨j, by omega⟩ := Fin.ext h2.symm
          rw [hvj]
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcnd
          have hnLo : nLo ≤ rdeg M A (vmap ⟨j, by omega⟩) :=
            max_le (hs.hrdLo ⟨j, by omega⟩) (hs.ry_le_rdeg ⟨j, by omega⟩)
          have huy : uy ≤ (used c A (vmap ⟨j, by omega⟩)).card :=
            max_le (hs.uy_le_used ⟨j, by omega⟩) (hs.huLo ⟨j, by omega⟩)
          have hac : get3 s.acCnt j ≤ ac A (vmap ⟨j, by omega⟩) := hs.hacCnt ⟨j, by omega⟩
          have hac_ge := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap ⟨j, by omega⟩)
          have hres := residual_split hs.hA (vmap ⟨j, by omega⟩)
          have hle9 := pd_le_nine hM (vmap ⟨j, by omega⟩)
          rcases hcnd with h10 | h9
          · exact pd_eq_nine_of_rdeg_add_used_ge_ten hM hc hs.hA (by omega)
          · dsimp only [needA] at h9; split_ifs at h9 <;> omega
      · rw [if_neg hcnd]; exact ih (by omega) m9 hlt hpd
  exact hgo 12 le_rfl 0 (by omega) (fun _ h => by simp at h)

private lemma checkSumFail_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) {r : Nat} (hf : checkSumFail s r = true) : False := by
  unfold checkSumFail at hf
  by_cases hr0 : r = 0
  · subst hr0; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hf
    have hgo : ∀ (k : Nat) (hk : k ≤ 12) (acc : Nat),
        sumRUGo s k acc ≤ acc + ∑ v ∈ univ.filter (fun x : Fin 12 => x.val < k), (rdeg M A (vmap v) + (used c A (vmap v)).card) := by
      intro k; induction k with
      | zero => intro _ acc; simp [sumRUGo]
      | succ j ih =>
        intro hk acc; unfold sumRUGo; dsimp only
        have h1 := ih (by omega) (acc + max (get3 s.rdLo j) (popc12 (get12 s.rYes j)) + max (popc7 (get7 s.uYes j)) (get3 s.uLo j))
        have hjf : (⟨j, by omega⟩ : Fin 12) ∉ univ.filter (fun x : Fin 12 => x.val < j) := by simp
        have hfilt : univ.filter (fun x : Fin 12 => x.val < j + 1) = insert ⟨j, by omega⟩ (univ.filter fun x : Fin 12 => x.val < j) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hfilt, sum_insert hjf]
        have hnLo : max (get3 s.rdLo j) (popc12 (get12 s.rYes j)) ≤ rdeg M A (vmap ⟨j, by omega⟩) :=
          max_le (hs.hrdLo ⟨j, by omega⟩) (hs.ry_le_rdeg ⟨j, by omega⟩)
        have huy : max (popc7 (get7 s.uYes j)) (get3 s.uLo j) ≤ (used c A (vmap ⟨j, by omega⟩)).card :=
          max_le (hs.uy_le_used ⟨j, by omega⟩) (hs.huLo ⟨j, by omega⟩)
        omega
    have h12 := hgo 12 le_rfl 0
    have hfilt12 : univ.filter (fun x : Fin 12 => x.val < 12) = univ := filter_true_of_mem fun x _ => x.isLt
    rw [hfilt12, Nat.zero_add, sum_add_distrib, Equiv.sum_comp vmap (rdeg M A), Equiv.sum_comp vmap (fun x => (used c A x).card)] at h12
    have h100 := sum_rdeg_add_used_le_100 hL hM hc hs.hA
    omega
  · rw [if_neg (by simp [hr0])] at hf
    by_cases hr1 : r = 1
    · subst hr1; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hf
      have hgo : ∀ (k : Nat) (hk : k ≤ 12) (acc : Nat),
          sumPdGo s k acc ≤ acc + ∑ v ∈ univ.filter (fun x : Fin 12 => x.val < k), pd M (vmap v) := by
        intro k; induction k with
        | zero => intro _ acc; simp [sumPdGo]
        | succ j ih =>
          intro hk acc; unfold sumPdGo; dsimp only
          have h1 := ih (by omega) (acc + max (get3 s.rdLo j) (popc12 (get12 s.rYes j)) +
            max (get3 s.acCnt j) (if 2 * max (popc7 (get7 s.uYes j)) (get3 s.uLo j) + max (get3 s.rdLo j) (popc12 (get12 s.rYes j)) > 11 then
              2 * max (popc7 (get7 s.uYes j)) (get3 s.uLo j) + max (get3 s.rdLo j) (popc12 (get12 s.rYes j)) - 11 else 0))
          have hjf : (⟨j, by omega⟩ : Fin 12) ∉ univ.filter (fun x : Fin 12 => x.val < j) := by simp
          have hfilt : univ.filter (fun x : Fin 12 => x.val < j + 1) = insert ⟨j, by omega⟩ (univ.filter fun x : Fin 12 => x.val < j) := by
            ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
          rw [hfilt, sum_insert hjf]
          have hnLo : max (get3 s.rdLo j) (popc12 (get12 s.rYes j)) ≤ rdeg M A (vmap ⟨j, by omega⟩) :=
            max_le (hs.hrdLo ⟨j, by omega⟩) (hs.ry_le_rdeg ⟨j, by omega⟩)
          have huy : max (popc7 (get7 s.uYes j)) (get3 s.uLo j) ≤ (used c A (vmap ⟨j, by omega⟩)).card :=
            max_le (hs.uy_le_used ⟨j, by omega⟩) (hs.huLo ⟨j, by omega⟩)
          have hac : get3 s.acCnt j ≤ ac A (vmap ⟨j, by omega⟩) := hs.hacCnt ⟨j, by omega⟩
          have hac_ge := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap ⟨j, by omega⟩)
          have hres := residual_split hs.hA (vmap ⟨j, by omega⟩)
          have hpd : max (get3 s.rdLo j) (popc12 (get12 s.rYes j)) +
              max (get3 s.acCnt j) (if 2 * max (popc7 (get7 s.uYes j)) (get3 s.uLo j) + max (get3 s.rdLo j) (popc12 (get12 s.rYes j)) > 11 then
                2 * max (popc7 (get7 s.uYes j)) (get3 s.uLo j) + max (get3 s.rdLo j) (popc12 (get12 s.rYes j)) - 11 else 0) ≤
              pd M (vmap ⟨j, by omega⟩) := by split_ifs <;> omega
          omega
      have h12 := hgo 12 le_rfl 0
      have hfilt12 : univ.filter (fun x : Fin 12 => x.val < 12) = univ := filter_true_of_mem fun x _ => x.isLt
      rw [hfilt12, Nat.zero_add, Equiv.sum_comp vmap (pd M)] at h12
      have h72 := sum_pd_le_72 hL hM
      omega
    · rw [if_neg (by simp [hr1])] at hf
      by_cases hr2 : r = 2
      · subst hr2; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hf
        obtain ⟨hm9_lt, hm9_pd⟩ := mkMustD9_spec hs
        rw [popc12_eq_card hm9_lt] at hf
        let S9 := (univ.filter fun v : Fin 12 => (mkMustD9 s).testBit v.val = true).image vmap
        have hsub : S9 ⊆ univ.filter fun x : V => pd M x = 9 := by
          intro x hx; obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
          exact mem_filter.mpr ⟨mem_univ _, hm9_pd v (mem_filter.mp hv).2⟩
        have hcard : S9.card ≤ 5 := (card_le_card hsub).trans (card_D9_le_five hL hM)
        rw [card_image_of_injective _ vmap.injective] at hcard; omega
      · rw [if_neg (by simp [hr2])] at hf; exact Bool.noConfusion hf

private lemma mkMustD9_cap8_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) (h5 : popc12 (mkMustD9 s) = 5) :
    Sound hL hM hc vmap cmap A { s with cap8 := s.cap8 ||| ((0xfff - mkMustD9 s) &&& 0xfff) } := by
  obtain ⟨hm9_lt, hm9_pd⟩ := mkMustD9_spec hs
  have hand12 : (0xfff - mkMustD9 s) &&& 0xfff = 0xfff - mkMustD9 s := by
    rw [show (0xfff : Nat) = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  refine { hs with
    hcap8 := fun v hv => by
      rw [Nat.testBit_or, Bool.or_eq_true] at hv
      rcases hv with h1 | h2
      · exact hs.hcap8 v h1
      · rw [hand12, testBit_compl12 hm9_lt v.isLt, Bool.not_eq_true'] at h2
        have hle9 := pd_le_nine hM (vmap v)
        by_contra hgt
        have hv9 : pd M (vmap v) = 9 := by omega
        let S9 := (univ.filter fun u : Fin 12 => (mkMustD9 s).testBit u.val = true).image vmap
        have hsub : S9 ⊆ univ.filter fun x : V => pd M x = 9 := by
          intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
          exact mem_filter.mpr ⟨mem_univ _, hm9_pd u (mem_filter.mp hu).2⟩
        have hnot : vmap v ∉ S9 := by
          intro hmem; obtain ⟨u, hu, hueq⟩ := mem_image.mp hmem
          have huv := vmap.injective hueq; subst huv
          rw [(mem_filter.mp hu).2] at h2; exact Bool.noConfusion h2
        have h6 : (insert (vmap v) S9).card = 6 := by
          rw [card_insert_of_notMem hnot, card_image_of_injective _ vmap.injective, ← popc12_eq_card hm9_lt, h5]
        have hsub2 : insert (vmap v) S9 ⊆ univ.filter fun x : V => pd M x = 9 :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hv9⟩) hsub
        have hle5 := (card_le_card hsub2).trans (card_D9_le_five hL hM)
        omega }

-- ============================================================
-- Section 7: Soundness of stepAlpha, checkEagerOne, stepAE
-- ============================================================

private lemma testBit_sub_mask {n b j : Nat} (hn : n ≤ 12) (hb : b < 1 <<< n) (hj : j < n) :
    ((1 <<< n) - 1 - b).testBit j = !b.testBit j := by
  have h1 : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h1] at hb ⊢
  have hlt12 : 2 ^ n ≤ 4096 := Nat.pow_le_pow_right (by omega) hn
  have hlt12' : b < 4096 := lt_of_lt_of_le hb hlt12
  have hcompl12 := testBit_compl12 hlt12' (by omega : j < 12)
  have hdiff : (0xfff - b) = (2 ^ n - 1 - b) + (4096 - 2 ^ n) := by omega
  have hdiv : (4096 - 2 ^ n) = 2 ^ (j + 1) * (2 ^ (12 - (j + 1)) - 2 ^ (n - (j + 1))) := by
    have h1' : 4096 = 2 ^ (j + 1) * 2 ^ (12 - (j + 1)) := by
      rw [← Nat.pow_add, show (j + 1) + (12 - (j + 1)) = 12 by omega]
    have h2' : 2 ^ n = 2 ^ (j + 1) * 2 ^ (n - (j + 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.mul_sub_left_distrib, ← h1', ← h2']
  rw [← hcompl12, hdiff, hdiv, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpj : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
  rw [hpj, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  simp [Nat.add_mul_mod_self_left]

private lemma sa_mkMF_spec (st : State) (c n : Nat) :
    let (mu, fb) := sa_mkMF st c n 0 0
    mu < 1 <<< n ∧ fb < 1 <<< n ∧
    (∀ v < n, mu.testBit v = (get7 st.uNo v).testBit c) ∧
    (∀ v < n, fb.testBit v = (get7 st.uYes v).testBit c) := by
  have h1sh_eq : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
  have hgo : ∀ (k : Nat) (hk : k ≤ n) (mu fb : Nat),
      mu < 2 ^ n → fb < 2 ^ n →
      (∀ v, k ≤ v → v < n → mu.testBit v = (get7 st.uNo v).testBit c) →
      (∀ v, k ≤ v → v < n → fb.testBit v = (get7 st.uYes v).testBit c) →
      (∀ v < k, mu.testBit v = false) → (∀ v < k, fb.testBit v = false) →
      let p := sa_mkMF st c k mu fb
      p.1 < 2 ^ n ∧ p.2 < 2 ^ n ∧
      (∀ v < n, p.1.testBit v = (get7 st.uNo v).testBit c) ∧
      (∀ v < n, p.2.testBit v = (get7 st.uYes v).testBit c) := by
    intro k; induction k with
    | zero =>
      intro _ mu fb hmu hfb h1 h2 _ _
      exact ⟨hmu, hfb, fun v hv => h1 v (Nat.zero_le _) hv, fun v hv => h2 v (Nat.zero_le _) hv⟩
    | succ j ih =>
      intro hk mu fb hmu hfb h1 h2 hz1 hz2
      unfold sa_mkMF
      have h1j : 1 <<< j < 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
      refine ih (by omega) _ _ ?_ ?_ ?_ ?_ ?_ ?_
      · split_ifs; exact Nat.or_lt_two_pow hmu h1j; exact hmu
      · split_ifs; exact Nat.or_lt_two_pow hfb h1j; exact hfb
      · intro v hv1 hv2
        by_cases hvj : v = j
        · subst hvj
          split_ifs with hbit
          · rw [bne_zero_and_shiftLeft] at hbit; rw [Nat.testBit_or, testBit_one_shiftLeft]; simp [hbit]
          · rw [bne_zero_and_shiftLeft, Bool.not_eq_true] at hbit; rw [hz1 v (Nat.lt_succ_self v), hbit]
        · have hvgt : j + 1 ≤ v := by omega
          split_ifs
          · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : j ≠ v), Bool.or_false]; exact h1 v hvgt hv2
          · exact h1 v hvgt hv2
      · intro v hv1 hv2
        by_cases hvj : v = j
        · subst hvj
          split_ifs with hbit
          · rw [bne_zero_and_shiftLeft] at hbit; rw [Nat.testBit_or, testBit_one_shiftLeft]; simp [hbit]
          · rw [bne_zero_and_shiftLeft, Bool.not_eq_true] at hbit; rw [hz2 v (Nat.lt_succ_self v), hbit]
        · have hvgt : j + 1 ≤ v := by omega
          split_ifs
          · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : j ≠ v), Bool.or_false]; exact h2 v hvgt hv2
          · exact h2 v hvgt hv2
      · intro v hv
        split_ifs
        · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : j ≠ v), Bool.or_false]; exact hz1 v (by omega)
        · exact hz1 v (by omega)
      · intro v hv
        split_ifs
        · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : j ≠ v), Bool.or_false]; exact hz2 v (by omega)
        · exact hz2 v (by omega)
  have hres := hgo n le_rfl 0 0 (Nat.two_pow_pos n) (Nat.two_pow_pos n)
    (fun _ h1 h2 => by omega) (fun _ h1 h2 => by omega) (fun _ _ => by simp) (fun _ _ => by simp)
  simpa [h1sh_eq] using hres

private lemma mask_sub_iff {a b : Nat} : (a &&& b) = a ↔ ∀ j : Nat, a.testBit j = true → b.testBit j = true := by
  constructor
  · intro h j hj
    have := congrArg (fun x => x.testBit j) h
    rw [Nat.testBit_and, hj, Bool.true_and] at this; exact this
  · intro h; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
    cases ha : a.testBit j
    · simp
    · simp [h j ha]

private lemma popc12_le_of_sub {a b : Nat} (ha : a < 4096) (hb : b < 4096)
    (hsub : ∀ j : Nat, a.testBit j = true → b.testBit j = true) : popc12 a ≤ popc12 b := by
  rw [popc12_eq_card ha, popc12_eq_card hb]
  exact card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, hsub v.val (mem_filter.mp hv).2⟩

private lemma eq_of_sub_popc12_eq {a b : Nat} (ha : a < 4096) (hb : b < 4096)
    (hsub : ∀ j : Nat, a.testBit j = true → b.testBit j = true) (heq : popc12 a = popc12 b) : a = b := by
  rw [popc12_eq_card ha, popc12_eq_card hb] at heq
  have hS : (univ.filter fun v : Fin 12 => a.testBit v.val = true) = (univ.filter fun v : Fin 12 => b.testBit v.val = true) :=
    eq_of_subset_of_card_le (fun v hv => mem_filter.mpr ⟨mem_univ _, hsub v.val (mem_filter.mp hv).2⟩) (by omega)
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < 12
  · have hiff : a.testBit j = true ↔ b.testBit j = true := by
      have := Finset.ext_iff.mp hS ⟨j, hj⟩; simpa using this
    cases h1 : a.testBit j <;> cases h2 : b.testBit j <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show a < 2 ^ 12 from ha) (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ j))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show b < 2 ^ 12 from hb) (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ j)))]

private lemma sa_bestI_spec (fullM must forb : Nat) (inds : List Nat) (fnd0 : Bool) (bc0 : Nat) :
    let (fnd, bc) := sa_bestI fullM must forb inds fnd0 bc0
    (fnd = true ↔ fnd0 = true ∨ ∃ ind ∈ inds, (ind &&& must) = must) ∧
    (fnd0 = true → bc0 ≤ bc) ∧
    (∀ ind ∈ inds, (ind &&& must) = must → popc12 (ind &&& (fullM - forb)) ≤ bc) := by
  induction inds generalizing fnd0 bc0 with
  | nil =>
    simp [sa_bestI]
  | cons ind rest ih =>
    unfold sa_bestI
    by_cases hmu : (ind &&& must) = must
    · rw [if_pos (beq_iff_eq.mpr hmu)]
      obtain ⟨h1, h2, h3⟩ := ih true (if fnd0 then max bc0 (popc12 (ind &&& (fullM - forb))) else popc12 (ind &&& (fullM - forb)))
      refine ⟨by rw [h1]; simp; exact Or.inr (Or.inl hmu), fun hf => ?_, fun x hx hxm => ?_⟩
      · subst hf; exact le_trans (le_max_left _ _) (h2 rfl)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · have hle := h2 rfl
          cases fnd0
          · simpa using hle
          · simp only [↓reduceIte] at hle; exact le_trans (le_max_right _ _) hle
        · exact h3 x hx' hxm
    · rw [if_neg (by simp [hmu])]
      obtain ⟨h1, h2, h3⟩ := ih fnd0 bc0
      refine ⟨?_, h2, fun x hx hxm => ?_⟩
      · rw [h1]; constructor
        · rintro (h | ⟨x, hx, hxm⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hxm⟩
        · rintro (h | ⟨x, hx, hxm⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact (hmu hxm).elim
            · exact Or.inr ⟨x, hx', hxm⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact (hmu hxm).elim
        · exact h3 x hx' hxm

private lemma sa_scanI_spec (n must forb minNeed : Nat) (inds : List Nat)
    (any0 : Bool) (inter0 uni0 : Nat)
    (hi0 : inter0 ≤ (1 <<< n) - 1) (hu0 : uni0 < 1 <<< n) :
    let fullM := (1 <<< n) - 1
    let (any, inter, uni) := sa_scanI fullM must forb minNeed inds any0 inter0 uni0
    (any = true ↔ any0 = true ∨ ∃ ind ∈ inds, (ind &&& must) = must ∧ minNeed ≤ popc12 (ind &&& (fullM - forb))) ∧
    (∀ ind ∈ inds, (ind &&& must) = must → minNeed ≤ popc12 (ind &&& (fullM - forb)) →
      (∀ j : Nat, (ind &&& (fullM - forb)).testBit j = true → uni.testBit j = true) ∧
      (∀ j : Nat, inter.testBit j = true →
        popc12 (ind &&& (fullM - forb)) = minNeed ∧ (ind &&& (fullM - forb)).testBit j = true)) ∧
    uni < 1 <<< n ∧
    (∀ j : Nat, uni0.testBit j = true → uni.testBit j = true) ∧
    (∀ j : Nat, inter.testBit j = true → inter0.testBit j = true) := by
  have h1sh : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
  induction inds generalizing any0 inter0 uni0 with
  | nil =>
    simp [sa_scanI]
    exact hu0
  | cons ind rest ih =>
    dsimp only; unfold sa_scanI; dsimp only
    set fullM := (1 <<< n) - 1
    by_cases hmu : (ind &&& must) = must
    · rw [if_pos (beq_iff_eq.mpr hmu)]
      set av := ind &&& (fullM - forb)
      have hav_lt : av < 1 <<< n := by
        have h1 : av ≤ fullM - forb := Nat.and_le_right
        have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        dsimp only [fullM] at h1; omega
      by_cases hge : minNeed ≤ popc12 av
      · rw [if_pos hge]
        have hi1 : (if popc12 av == minNeed then inter0 &&& av else 0) ≤ fullM := by
          split_ifs; exact le_trans Nat.and_le_left hi0; exact Nat.zero_le _
        have hu1 : uni0 ||| av < 1 <<< n := by
          rw [h1sh] at hu0 hav_lt ⊢; exact Nat.or_lt_two_pow hu0 hav_lt
        obtain ⟨h1, h2, hult, humon, himon⟩ := ih true _ _ hi1 hu1
        refine ⟨by rw [h1]; simp; exact Or.inr (Or.inl ⟨hmu, hge⟩), fun x hx hxm hxge => ?_, hult,
          fun j hj => humon j (by rw [Nat.testBit_or, hj, Bool.true_or]),
          fun j hj => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · refine ⟨fun j hj => humon j (by rw [Nat.testBit_or, hj, Bool.or_true]), fun j hj => ?_⟩
            have h' := himon j hj
            split_ifs at h' with heq
            · rw [Nat.testBit_and, Bool.and_eq_true] at h'
              exact ⟨beq_iff_eq.mp heq, h'.2⟩
            · simp at h'
          · exact h2 x hx' hxm hxge
        · have h' := himon j hj
          split_ifs at h' with heq
          · rw [Nat.testBit_and, Bool.and_eq_true] at h'; exact h'.1
          · simp at h'
      · rw [if_neg (by simp [hge])]
        obtain ⟨h1, h2, hult, humon, himon⟩ := ih any0 inter0 uni0 hi0 hu0
        refine ⟨?_, fun x hx hxm hxge => ?_, hult, humon, himon⟩
        · rw [h1]; constructor
          · rintro (h | ⟨x, hx, hxm, hxge⟩)
            · exact Or.inl h
            · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hxm, hxge⟩
          · rintro (h | ⟨x, hx, hxm, hxge⟩)
            · exact Or.inl h
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact (hge hxge).elim
              · exact Or.inr ⟨x, hx', hxm, hxge⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact (hge hxge).elim
          · exact h2 x hx' hxm hxge
    · rw [if_neg (by simp [hmu])]
      obtain ⟨h1, h2, hult, humon, himon⟩ := ih any0 inter0 uni0 hi0 hu0
      refine ⟨?_, fun x hx hxm hxge => ?_, hult, humon, himon⟩
      · rw [h1]; constructor
        · rintro (h | ⟨x, hx, hxm, hxge⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hxm, hxge⟩
        · rintro (h | ⟨x, hx, hxm, hxge⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact (hmu hxm).elim
            · exact Or.inr ⟨x, hx', hxm, hxge⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact (hmu hxm).elim
        · exact h2 x hx' hxm hxge

private lemma stepAlpha_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign}
    {n am : Nat} {inds : List Nat} {s : State}
    (hn : n ≤ 12) (hinds_lt : ∀ ind ∈ inds, ind < 1 <<< n)
    (hinds_cov : ∀ mk < 1 <<< n, isIndepMask n am mk = true → ∃ ind ∈ inds, (mk &&& ind) = mk)
    (hs : Sound hL hM hc vmap cmap A s) (ham : amSub am s) (doProp : Bool) :
    match stepAlpha n inds doProp s with
    | none => False
    | some s' => Sound hL hM hc vmap cmap A s' ∧ amSub am s' := by
  unfold stepAlpha; dsimp only
  set fullM := (1 <<< n) - 1
  have h1sh_eq : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
  have hfull_lt : fullM < 4096 := by
    have : 2 ^ n ≤ 4096 := Nat.pow_le_pow_right (by omega) hn
    dsimp only [fullM]; omega
  have hreal_ind : ∀ j : Fin 7,
      let F := univ.filter fun v : Fin 12 => v.val < n ∧ cmap j ∉ used c A (vmap v)
      let fmk := ∑ v ∈ F, (1 <<< v.val)
      let (mu, fb) := sa_mkMF s j.val n 0 0
      ∃ ind ∈ inds, (ind &&& mu) = mu ∧
        (∀ v : Fin 12, fmk.testBit v.val = true → (ind &&& (fullM - fb)).testBit v.val = true) ∧
        F.card ≤ popc12 (ind &&& (fullM - fb)) ∧
        (popc12 (ind &&& (fullM - fb)) = F.card → ∀ v : Fin 12, (ind &&& (fullM - fb)).testBit v.val = true ↔ fmk.testBit v.val = true) := by
    intro j
    let F := univ.filter fun v : Fin 12 => v.val < n ∧ cmap j ∉ used c A (vmap v)
    obtain ⟨hfmk_lt, hfmk_tb, hfmk_pc⟩ := mask_of_finset_lt hn F (fun u hu => (mem_filter.mp hu).2.1)
    set fmk := ∑ v ∈ F, (1 <<< v.val)
    have hind_fmk : isIndepMask n am fmk = true := by
      unfold isIndepMask; rw [List.all_eq_true]
      intro u hu; rw [List.mem_range] at hu
      split_ifs with hbu
      · rw [bne_zero_and_shiftLeft] at hbu
        have huF : (⟨u, by omega⟩ : Fin 12) ∈ F := (hfmk_tb ⟨u, by omega⟩).mp hbu
        rw [beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro w
        rw [Nat.zero_testBit, Nat.testBit_and]
        cases hw1 : (get12 am u).testBit w with
        | false => simp
        | true =>
          have hw12 : w < 12 := by
            by_contra hge
            have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get12 am u < 2 ^ 12 from get12_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ w)))
            rw [this] at hw1; exact Bool.noConfusion hw1
          cases hw2 : fmk.testBit w with
          | false => simp
          | true =>
            exfalso
            have hwF : (⟨w, hw12⟩ : Fin 12) ∈ F := (hfmk_tb ⟨w, hw12⟩).mp hw2
            have heR := hs.hrYes ⟨u, by omega⟩ ⟨w, hw12⟩ (ham ⟨u, by omega⟩ ⟨w, hw12⟩ hw1)
            have hna := no_add hs.hA hs.hmin heR
            have hmem : cmap j ∈ used c A (vmap ⟨u, by omega⟩) ∪ used c A (vmap ⟨w, hw12⟩) := by rw [hna]; exact mem_univ _
            rcases mem_union.mp hmem with h1 | h2
            · exact (mem_filter.mp huF).2.2 h1
            · exact (mem_filter.mp hwF).2.2 h2
      · rfl
    obtain ⟨ind, hind_mem, hind_sub⟩ := hinds_cov fmk hfmk_lt hind_fmk
    have hmf := sa_mkMF_spec s j.val n
    generalize hmf_eq : sa_mkMF s j.val n 0 0 = mf at hmf ⊢
    rcases mf with ⟨mu, fb⟩; dsimp only at hmf ⊢
    have hmu_sub_fmk : ∀ v : Nat, mu.testBit v = true → fmk.testBit v = true := fun v hv => by
      have hvn : v < n := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show mu < 2 ^ n from h1sh_eq ▸ hmf.1) (Nat.pow_le_pow_right (by omega) (by omega : n ≤ v)))
        rw [this] at hv; exact Bool.noConfusion hv
      rw [hmf.2.2.1 v hvn] at hv
      exact (hfmk_tb ⟨v, by omega⟩).mpr (mem_filter.mpr ⟨mem_univ _, hvn, hs.huNo ⟨v, by omega⟩ j hv⟩)
    have hind_mu : (ind &&& mu) = mu := by
      rw [Nat.and_comm]; apply mask_sub_iff.mpr; intro v hv
      exact (mask_sub_iff.mp hind_sub) v (hmu_sub_fmk v hv)
    have hfmk_sub_av : ∀ v : Nat, fmk.testBit v = true → (ind &&& (fullM - fb)).testBit v = true := fun v hv => by
      have hvn : v < n := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show fmk < 2 ^ n from h1sh_eq ▸ hfmk_lt) (Nat.pow_le_pow_right (by omega) (by omega : n ≤ v)))
        rw [this] at hv; exact Bool.noConfusion hv
      rw [Nat.testBit_and, (mask_sub_iff.mp hind_sub) v hv, Bool.true_and, testBit_sub_mask hn hmf.2.1 hvn, Bool.not_eq_true']
      rw [hmf.2.2.2 v hvn]
      cases hb : (get7 s.uYes v).testBit j.val
      · rfl
      · exfalso; exact (mem_filter.mp ((hfmk_tb ⟨v, by omega⟩).mp hv)).2.2 (hs.huYes ⟨v, by omega⟩ j hb)
    have hfmk_lt4096 : fmk < 4096 := lt_of_lt_of_le hfmk_lt (by rw [h1sh_eq]; exact Nat.pow_le_pow_right (by omega) hn)
    have hav_lt4096 : ind &&& (fullM - fb) < 4096 := and_lt_4096 (by omega)
    refine ⟨ind, hind_mem, hind_mu, fun v hv => hfmk_sub_av v.val hv, ?_, ?_⟩
    · rw [← hfmk_pc]; exact popc12_le_of_sub hfmk_lt4096 hav_lt4096 hfmk_sub_av
    · intro heq v
      have heq_m := eq_of_sub_popc12_eq hfmk_lt4096 hav_lt4096 hfmk_sub_av (by rw [hfmk_pc, heq])
      dsimp only [fmk] at heq_m
      rw [heq_m]
  let freeCnt : Fin 7 → Nat := fun j => (univ.filter fun v : Fin 12 => v.val < n ∧ cmap j ∉ used c A (vmap v)).card
  have heval : ∀ (k : Nat) (hk : k ≤ 7) (tot : Nat),
      ∃ t2 lst, sa_evalC n fullM inds s k tot = some (t2, lst) ∧
        t2 = tot + ∑ j ∈ univ.filter (fun x : Fin 7 => x.val < k), (lst.getD (k - 1 - j.val) (0, 0, 0)).1 ∧
        lst.length = k ∧
        ∀ (j : Fin 7) (hjk : j.val < k),
          let e := lst.getD (k - 1 - j.val) (0, 0, 0)
          e.2 = sa_mkMF s j.val n 0 0 ∧ freeCnt j ≤ e.1 := by
    intro k; induction k with
    | zero => intro _ tot; refine ⟨tot, [], rfl, by simp, rfl, fun _ h => by omega⟩
    | succ m ih =>
      intro hm tot
      unfold sa_evalC; dsimp only
      have ⟨ind, hind_mem, hind_mu, _, hcard_le, _⟩ := hreal_ind ⟨m, by omega⟩
      generalize hmf_eq : sa_mkMF s m n 0 0 = mf at hind_mu hcard_le ⊢
      rcases mf with ⟨mu, fb⟩; dsimp only at hind_mu hcard_le ⊢
      obtain ⟨hfnd_iff, _, hbc_le⟩ := sa_bestI_spec fullM mu fb inds false 0
      generalize hbi_eq : sa_bestI fullM mu fb inds false 0 = bi at hfnd_iff hbc_le ⊢
      rcases bi with ⟨fnd, bc⟩; dsimp only at hfnd_iff hbc_le ⊢
      have hfnd_t : fnd = true := hfnd_iff.mpr (Or.inr ⟨ind, hind_mem, hind_mu⟩)
      rw [hfnd_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hbc_ge : freeCnt ⟨m, by omega⟩ ≤ bc := hcard_le.trans (hbc_le ind hind_mem hind_mu)
      obtain ⟨t2, lst, heq, ht2, hlen, hlst⟩ := ih (by omega) (tot + bc)
      rw [heq]
      refine ⟨t2, (bc, mu, fb) :: lst, rfl, ?_, by simp [hlen], fun j hjk => ?_⟩
      · have hfilt : univ.filter (fun x : Fin 7 => x.val < m + 1) =
            insert ⟨m, by omega⟩ (univ.filter fun x : Fin 7 => x.val < m) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hfilt, sum_insert (by simp)]
        have hsum_eq : ∑ x ∈ univ.filter (fun x : Fin 7 => x.val < m), (((bc, mu, fb) :: lst).getD (m - x.val) (0, 0, 0)).1 =
            ∑ x ∈ univ.filter (fun x : Fin 7 => x.val < m), (lst.getD (m - 1 - x.val) (0, 0, 0)).1 := by
          refine sum_congr rfl fun x hx => ?_
          have hxm : x.val < m := (mem_filter.mp hx).2
          have hsub : m - x.val = (m - 1 - x.val) + 1 := by omega
          rw [hsub]; rfl
        rw [show m + 1 - 1 - m = 0 by omega]
        simp only [List.getD_cons_zero]
        have hsum_eq' : ∑ x ∈ univ.filter (fun x : Fin 7 => x.val < m), (((bc, mu, fb) :: lst).getD (m + 1 - 1 - x.val) (0, 0, 0)).1 =
            ∑ x ∈ univ.filter (fun x : Fin 7 => x.val < m), (lst.getD (m - 1 - x.val) (0, 0, 0)).1 := by
          simpa using hsum_eq
        rw [hsum_eq']; omega
      · by_cases hjm : j.val = m
        · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hjm
          rw [hj_eq]
          have hidx : m + 1 - 1 - m = 0 := by omega
          rw [hidx]; simp only [List.getD_cons_zero]; exact ⟨hmf_eq.symm, hbc_ge⟩
        · have hjlt : j.val < m := by omega
          have hsub : m + 1 - 1 - j.val = (m - 1 - j.val) + 1 := by omega
          rw [hsub]; exact hlst j hjlt
  obtain ⟨maxSumFreeH, infoC, heval_eq, hmax_eq, hinfo_len, hinfo_spec⟩ := heval 7 le_rfl 0
  rw [heval_eq]
  have hsumRd : ∀ (k : Nat) (hk : k ≤ 12) (sH oRU : Nat),
      let p := sa_sumRdOut n s k sH oRU
      p.1 ≤ sH + ∑ v ∈ univ.filter (fun x : Fin 12 => x.val < k ∧ x.val < n), rdeg M A (vmap v) ∧
      p.2 ≤ oRU + ∑ v ∈ univ.filter (fun x : Fin 12 => x.val < k ∧ n ≤ x.val), (rdeg M A (vmap v) + (used c A (vmap v)).card) := by
    intro k; induction k with
    | zero => intro _ sH oRU; simp [sa_sumRdOut]
    | succ j ih =>
      intro hk sH oRU; unfold sa_sumRdOut; dsimp only
      split_ifs with hjn
      · have h1 := ih (by omega) (sH + get3 s.rdLo j) oRU
        have hjf : (⟨j, by omega⟩ : Fin 12) ∉ univ.filter (fun x : Fin 12 => x.val < j ∧ x.val < n) := by simp
        have hfilt1 : univ.filter (fun x : Fin 12 => x.val < j + 1 ∧ x.val < n) =
            insert ⟨j, by omega⟩ (univ.filter fun x : Fin 12 => x.val < j ∧ x.val < n) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        have hfilt2 : univ.filter (fun x : Fin 12 => x.val < j + 1 ∧ n ≤ x.val) =
            univ.filter (fun x : Fin 12 => x.val < j ∧ n ≤ x.val) := by
          ext x; simp only [mem_filter, mem_univ, true_and]; omega
        rw [hfilt1, sum_insert hjf, hfilt2]
        have hrd := hs.hrdLo ⟨j, by omega⟩
        dsimp only at h1 hrd ⊢
        exact ⟨by omega, h1.2⟩
      · have h1 := ih (by omega) sH (oRU + get3 s.rdLo j + max (popc7 (get7 s.uYes j)) (get3 s.uLo j))
        have hjf : (⟨j, by omega⟩ : Fin 12) ∉ univ.filter (fun x : Fin 12 => x.val < j ∧ n ≤ x.val) := by simp
        have hfilt1 : univ.filter (fun x : Fin 12 => x.val < j + 1 ∧ x.val < n) =
            univ.filter (fun x : Fin 12 => x.val < j ∧ x.val < n) := by
          ext x; simp only [mem_filter, mem_univ, true_and]; omega
        have hfilt2 : univ.filter (fun x : Fin 12 => x.val < j + 1 ∧ n ≤ x.val) =
            insert ⟨j, by omega⟩ (univ.filter fun x : Fin 12 => x.val < j ∧ n ≤ x.val) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hfilt1, hfilt2, sum_insert hjf]
        have hrd := hs.hrdLo ⟨j, by omega⟩
        have huy : max (popc7 (get7 s.uYes j)) (get3 s.uLo j) ≤ (used c A (vmap ⟨j, by omega⟩)).card :=
          max_le (hs.uy_le_used ⟨j, by omega⟩) (hs.huLo ⟨j, by omega⟩)
        dsimp only at h1 hrd huy ⊢
        exact ⟨h1.1, by omega⟩
  have hsr12 := hsumRd 12 le_rfl 0 0
  generalize hsr_eq : sa_sumRdOut n s 12 0 0 = sr at hsr12 ⊢
  rcases sr with ⟨sumRdH, outRU⟩; dsimp only at hsr12 ⊢
  have hfilt_in : univ.filter (fun x : Fin 12 => x.val < 12 ∧ x.val < n) = univ.filter (fun x : Fin 12 => x.val < n) := by
    ext x; simp [x.isLt]
  have hfilt_out : univ.filter (fun x : Fin 12 => x.val < 12 ∧ n ≤ x.val) = univ.filter (fun x : Fin 12 => n ≤ x.val) := by
    ext x; simp [x.isLt]
  rw [hfilt_in, Nat.zero_add, hfilt_out, Nat.zero_add] at hsr12
  have hcard_in : (univ.filter fun x : Fin 12 => x.val < n).card = n := by
    have hcf : (univ : Finset (Fin n)).card = n := by simp
    conv_rhs => rw [← hcf]
    refine card_bij (fun (x : Fin 12) hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin n)) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h)) (fun k _ => ⟨⟨k.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
  have hsum_free_eq : ∑ j : Fin 7, freeCnt j = ∑ v ∈ univ.filter (fun x : Fin 12 => x.val < n), (7 - (used c A (vmap v)).card) := by
    have hpt : ∀ v : Fin 12, 7 - (used c A (vmap v)).card = (univ.filter fun j : Fin 7 => cmap j ∉ used c A (vmap v)).card := fun v => by
      let S_u := (univ.filter fun j : Fin 7 => cmap j ∈ used c A (vmap v))
      let S_f := (univ.filter fun j : Fin 7 => cmap j ∉ used c A (vmap v))
      have hdisj : Disjoint S_u S_f := by rw [disjoint_left]; intro j h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hun : S_u ∪ S_f = univ := by ext j; simp only [S_u, S_f, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
      have hcu : S_u.card = (used c A (vmap v)).card := by
        rw [← card_image_of_injective S_u cmap.injective]; congr 1; ext col
        simp only [S_u, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hje⟩ => hje ▸ hj, fun hc' => ⟨cmap.symm col, by simpa using hc', cmap.apply_symm_apply col⟩⟩
      have h7 : S_u.card + S_f.card = 7 := by rw [← card_union_of_disjoint hdisj, hun, card_univ, Fintype.card_fin]
      change 7 - (used c A (vmap v)).card = S_f.card
      omega
    calc ∑ j : Fin 7, freeCnt j
        = ∑ j : Fin 7, ∑ v ∈ univ.filter (fun x : Fin 12 => x.val < n), if cmap j ∉ used c A (vmap v) then 1 else 0 := by
          refine sum_congr rfl fun j _ => ?_
          dsimp only [freeCnt]; rw [← sum_filter, filter_filter, card_eq_sum_ones]
      _ = ∑ v ∈ univ.filter (fun x : Fin 12 => x.val < n), ∑ j : Fin 7, if cmap j ∉ used c A (vmap v) then 1 else 0 := sum_comm
      _ = ∑ v ∈ univ.filter (fun x : Fin 12 => x.val < n), (7 - (used c A (vmap v)).card) := by
          refine sum_congr rfl fun v _ => ?_; rw [hpt v, ← sum_filter, card_eq_sum_ones]
  have h100_vmap : (∑ v : Fin 12, (rdeg M A (vmap v) + (used c A (vmap v)).card)) ≤ 100 := by
    rw [sum_add_distrib, Equiv.sum_comp vmap (rdeg M A), Equiv.sum_comp vmap (fun x => (used c A x).card)]
    exact sum_rdeg_add_used_le_100 hL hM hc hs.hA
  have hsplit_vmap : ∑ v : Fin 12, (rdeg M A (vmap v) + (used c A (vmap v)).card) =
      (∑ v ∈ univ.filter (fun x : Fin 12 => x.val < n), (rdeg M A (vmap v) + (used c A (vmap v)).card)) +
      (∑ v ∈ univ.filter (fun x : Fin 12 => n ≤ x.val), (rdeg M A (vmap v) + (used c A (vmap v)).card)) := by
    rw [← sum_union (by rw [disjoint_left]; intro x h1 h2; simp at h1 h2; omega)]
    congr 1; ext x; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; omega
  have h7n_eq : ∑ v ∈ univ.filter (fun x : Fin 12 => x.val < n), ((used c A (vmap v)).card + (7 - (used c A (vmap v)).card)) = 7 * n := by
    have h7 : ∀ v : Fin 12, (used c A (vmap v)).card + (7 - (used c A (vmap v)).card) = 7 := fun v => by
      have := (card_le_univ (used c A (vmap v))).trans_eq (Fintype.card_fin 7); omega
    rw [sum_congr rfl (fun v _ => h7 v), sum_const, hcard_in, smul_eq_mul, mul_comm]
  rw [sum_add_distrib] at h7n_eq
  have hreal_bound : sumRdH + 7 * n + outRU ≤ 100 + ∑ j : Fin 7, freeCnt j := by
    have h1 := hsr12.1; have h2 := hsr12.2
    rw [hsum_free_eq]
    have hsplit2 : ∑ v ∈ univ.filter (fun x : Fin 12 => x.val < n), (rdeg M A (vmap v) + (used c A (vmap v)).card) =
        (∑ v ∈ univ.filter (fun x : Fin 12 => x.val < n), rdeg M A (vmap v)) +
        (∑ v ∈ univ.filter (fun x : Fin 12 => x.val < n), (used c A (vmap v)).card) := sum_add_distrib
    omega
  have hfilt7 : univ.filter (fun x : Fin 7 => x.val < 7) = univ := filter_true_of_mem fun x _ => x.isLt
  rw [hfilt7, Nat.zero_add] at hmax_eq
  have hfree_le_max : ∑ j : Fin 7, freeCnt j ≤ maxSumFreeH := by
    rw [hmax_eq]
    exact sum_le_sum fun j _ => (hinfo_spec j j.isLt).2
  have hcond_gt : ¬ (sumRdH + 7 * n + outRU > 100 + maxSumFreeH) := by omega
  rw [if_neg hcond_gt]
  by_cases hdp : doProp = false
  · rw [hdp]; simp only [Bool.not_false, ↓reduceIte]; exact ⟨hs, ham⟩
  have hdp_t : doProp = true := Bool.eq_true_of_not_eq_false hdp
  rw [hdp_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  set slack := 100 + maxSumFreeH - (sumRdH + 7 * n + outRU)
  by_cases hsl : slack > 2
  · rw [if_pos hsl]; exact ⟨hs, ham⟩
  rw [if_neg hsl]
  have hslack_j : ∀ j : Fin 7, (infoC.getD (6 - j.val) (0, 0, 0)).1 - slack ≤ freeCnt j := by
    intro j
    have hrest : ∑ k ∈ univ.erase j, freeCnt k ≤ ∑ k ∈ univ.erase j, (infoC.getD (6 - k.val) (0, 0, 0)).1 :=
      sum_le_sum fun k _ => (hinfo_spec k k.isLt).2
    have hsum1 : ∑ k : Fin 7, freeCnt k = freeCnt j + ∑ k ∈ univ.erase j, freeCnt k :=
      (add_sum_erase univ freeCnt (mem_univ j)).symm
    have hsum2 : maxSumFreeH = (infoC.getD (6 - j.val) (0, 0, 0)).1 + ∑ k ∈ univ.erase j, (infoC.getD (6 - k.val) (0, 0, 0)).1 := by
      rw [hmax_eq]; exact (add_sum_erase univ (fun k : Fin 7 => (infoC.getD (6 - k.val) (0, 0, 0)).1) (mem_univ j)).symm
    omega
  have happlyV : ∀ (c0 : Fin 7) (newYes newNo : Nat) (k : Nat) (hk : k ≤ n) (sx : State),
      Sound hL hM hc vmap cmap A sx → amSub am sx →
      (∀ v : Fin 12, v.val < n → newYes.testBit v.val = true → cmap c0 ∈ used c A (vmap v)) →
      (∀ v : Fin 12, v.val < n → newNo.testBit v.val = true → cmap c0 ∉ used c A (vmap v)) →
      Sound hL hM hc vmap cmap A (sa_applyV c0.val newYes newNo k sx) ∧ amSub am (sa_applyV c0.val newYes newNo k sx) := by
    intro c0 newYes newNo k; induction k with
    | zero => intro _ sx hsx hamx _ _; exact ⟨hsx, hamx⟩
    | succ j ih =>
      intro hk sx hsx hamx hy hn'
      unfold sa_applyV; dsimp only
      have hsx1 : Sound hL hM hc vmap cmap A (if (newYes &&& (1 <<< j)) != 0 then { sx with uYes := or7 sx.uYes j (1 <<< c0.val) } else sx) := by
        split_ifs with hb
        · rw [bne_zero_and_shiftLeft] at hb
          exact hsx.orUYes_sound (a := ⟨j, by omega⟩) fun l hl => by
            rw [testBit_one_shiftLeft] at hl; rw [show l = c0 from Fin.ext (of_decide_eq_true hl).symm]
            exact hy ⟨j, by omega⟩ (by dsimp; omega) hb
        · exact hsx
      set sx1 := if (newYes &&& (1 <<< j)) != 0 then { sx with uYes := or7 sx.uYes j (1 <<< c0.val) } else sx
      have ham1 : amSub am sx1 := fun u w huw => by dsimp only [sx1]; split_ifs <;> exact hamx u w huw
      have hsx2 : Sound hL hM hc vmap cmap A (if (newNo &&& (1 <<< j)) != 0 then { sx1 with uNo := or7 sx1.uNo j (1 <<< c0.val) } else sx1) := by
        split_ifs with hb
        · rw [bne_zero_and_shiftLeft] at hb
          exact hsx1.orUNo_sound (a := ⟨j, by omega⟩) fun l hl => by
            rw [testBit_one_shiftLeft] at hl; rw [show l = c0 from Fin.ext (of_decide_eq_true hl).symm]
            exact hn' ⟨j, by omega⟩ (by dsimp; omega) hb
        · exact hsx1
      set sx2 := if (newNo &&& (1 <<< j)) != 0 then { sx1 with uNo := or7 sx1.uNo j (1 <<< c0.val) } else sx1
      have ham2 : amSub am sx2 := fun u w huw => by dsimp only [sx2]; split_ifs <;> exact ham1 u w huw
      exact ih (by omega) sx2 hsx2 ham2 hy hn'
  have hpropC : ∀ (k : Nat) (hk : k ≤ 7) (lst : List (Nat × Nat × Nat)) (s0 : State),
      lst.length = k →
      (∀ i < k, lst.getD i (0, 0, 0) = infoC.getD (7 - k + i) (0, 0, 0)) →
      Sound hL hM hc vmap cmap A s0 → amSub am s0 →
      match sa_propC n fullM slack inds (k - 1) lst s0 with
      | none => False
      | some s' => Sound hL hM hc vmap cmap A s' ∧ amSub am s' := by
    intro k; induction k with
    | zero =>
      intro _ lst s0 hlen _ hs0 ham0
      cases lst with | nil => exact ⟨hs0, ham0⟩ | cons _ _ => simp at hlen
    | succ m ih =>
      intro hm lst s0 hlen hget hs0 ham0
      cases lst with
      | nil => simp at hlen
      | cons hd rest =>
        rcases hd with ⟨bc, mu, fb⟩
        unfold sa_propC; dsimp only
        have hhd_eq : (bc, mu, fb) = infoC.getD (6 - m) (0, 0, 0) := by
          have := hget 0 (by omega); simpa [show 7 - (m + 1) + 0 = 6 - m by omega] using this
        have hrest_get : ∀ i < m, rest.getD i (0, 0, 0) = infoC.getD (7 - m + i) (0, 0, 0) := fun i hi => by
          have := hget (i + 1) (by omega)
          rw [show 7 - (m + 1) + (i + 1) = 7 - m + i by omega] at this
          simpa using this
        by_cases hbc : bc ≤ slack
        · rw [if_pos hbc]
          have hsub_m : m + 1 - 1 - 1 = m - 1 := by omega
          have := ih (by omega) rest s0 (by simp at hlen; omega) hrest_get hs0 ham0
          simpa [hsub_m] using this
        · rw [if_neg hbc]
          set minNeed := bc - slack
          have hinfo_m := hinfo_spec ⟨m, by omega⟩ (by omega)
          rw [show 7 - 1 - m = 6 - m by omega, ← hhd_eq] at hinfo_m
          have hsl_m := hslack_j ⟨m, by omega⟩
          rw [← hhd_eq] at hsl_m
          dsimp only at hinfo_m hsl_m
          obtain ⟨ind, hind_mem, hind_mu, hfmk_sub, hcard_le, heq_iff⟩ := hreal_ind ⟨m, by omega⟩
          rw [← hinfo_m.1] at hind_mu hfmk_sub hcard_le heq_iff
          dsimp only at hind_mu hfmk_sub hcard_le heq_iff
          have hmf_m := sa_mkMF_spec s m n
          rw [← hinfo_m.1] at hmf_m; dsimp only at hmf_m
          obtain ⟨hany_iff, hscan_ind, huni_lt, _, _⟩ := sa_scanI_spec n mu fb minNeed inds false fullM 0 le_rfl (by rw [h1sh_eq]; exact Nat.two_pow_pos n)
          generalize hsc_eq : sa_scanI fullM mu fb minNeed inds false fullM 0 = sc at hany_iff hscan_ind huni_lt ⊢
          rcases sc with ⟨any, inter, uni⟩; dsimp only at hany_iff hscan_ind huni_lt ⊢
          have hind_ge : minNeed ≤ popc12 (ind &&& (fullM - fb)) := le_trans hsl_m hcard_le
          have hany_t : any = true := hany_iff.mpr (Or.inr ⟨ind, hind_mem, hind_mu, hind_ge⟩)
          rw [hany_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have ⟨huni_cov, hinter_cov⟩ := hscan_ind ind hind_mem hind_mu hind_ge
          let F := univ.filter fun v : Fin 12 => v.val < n ∧ cmap ⟨m, by omega⟩ ∉ used c A (vmap v)
          obtain ⟨_, hfmk_tb, _⟩ := mask_of_finset_lt hn F (fun u hu => (mem_filter.mp hu).2.1)
          have ⟨hs1, ham1⟩ := happlyV ⟨m, by omega⟩ ((fullM - uni) &&& (fullM - fb)) (inter &&& (fullM - mu)) n le_rfl s0 hs0 ham0
            (fun v hvn hbit => by
              rw [Nat.testBit_and, Bool.and_eq_true, testBit_sub_mask hn huni_lt hvn, Bool.not_eq_true'] at hbit
              by_contra hnot
              have hvF : v ∈ F := mem_filter.mpr ⟨mem_univ _, hvn, hnot⟩
              have hv_av := hfmk_sub v ((hfmk_tb v).mpr hvF)
              have hv_uni := huni_cov v.val hv_av
              rw [hv_uni] at hbit; exact Bool.noConfusion hbit.1)
            (fun v hvn hbit => by
              rw [Nat.testBit_and, Bool.and_eq_true] at hbit
              have ⟨hsz_eq, hv_av⟩ := hinter_cov v.val hbit.1
              have hcard_eq : popc12 (ind &&& (fullM - fb)) = F.card := by
                have hc1 : F.card ≤ popc12 (ind &&& (fullM - fb)) := hcard_le
                have hc2 : minNeed ≤ F.card := hsl_m
                dsimp only [fullM, minNeed] at hc1 hc2 hsz_eq ⊢
                omega
              have hv_fmk := (heq_iff hcard_eq v).mp hv_av
              exact (mem_filter.mp ((hfmk_tb v).mp hv_fmk)).2.2)
          have hsub_m : m + 1 - 1 - 1 = m - 1 := by omega
          have := ih (by omega) rest _ (by simp at hlen; omega) hrest_get hs1 ham1
          simpa [hsub_m] using this
  have h7 := hpropC 7 le_rfl infoC s hinfo_len (fun i _ => by simp) hs ham
  simpa using h7

-- ============================================================
-- Soundness of checkEagerOne and stepAE
-- ============================================================

private lemma ceo_mkFc_spec (st : State) (c : Nat) :
    ceo_mkFc st c 12 0 < 4096 ∧ ∀ u : Fin 12, (ceo_mkFc st c 12 0).testBit u.val = (get7 st.uNo u.val).testBit c := by
  have hgo : ∀ (k : Nat) (hk : k ≤ 12) (acc : Nat), acc < 4096 →
      (∀ u : Fin 12, k ≤ u.val → acc.testBit u.val = (get7 st.uNo u.val).testBit c) →
      (∀ u : Fin 12, u.val < k → acc.testBit u.val = false) →
      ceo_mkFc st c k acc < 4096 ∧ ∀ u : Fin 12, (ceo_mkFc st c k acc).testBit u.val = (get7 st.uNo u.val).testBit c := by
    intro k; induction k with
    | zero => intro _ acc hlt h1 _; exact ⟨hlt, fun u => h1 u (Nat.zero_le _)⟩
    | succ j ih =>
      intro hk acc hlt h1 hz
      unfold ceo_mkFc
      have h1j : 1 <<< j < 4096 := by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j ≤ 11)).trans_lt (by decide)
      split_ifs with hbit
      · refine ih (by omega) (acc ||| (1 <<< j)) (or_lt_4096 hlt h1j) (fun u hu => ?_) (fun u hu => ?_)
        · by_cases huj : u.val = j
          · rw [bne_zero_and_shiftLeft] at hbit; rw [Nat.testBit_or, testBit_one_shiftLeft, huj]; simp [hbit]
          · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : j ≠ u.val), Bool.or_false]; exact h1 u (by omega)
        · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : j ≠ u.val), Bool.or_false]; exact hz u (by omega)
      · refine ih (by omega) acc hlt (fun u hu => ?_) (fun u hu => ?_)
        · by_cases huj : u.val = j
          · rw [bne_zero_and_shiftLeft, Bool.not_eq_true] at hbit; rw [hz u (by omega), huj, hbit]
          · exact h1 u (by omega)
        · exact hz u (by omega)
  exact hgo 12 le_rfl 0 (by omega) (fun u h => by have := u.isLt; omega) (fun _ _ => by simp)

private lemma ceo_maxRd_spec (st : State) (mk : Nat) :
    ∀ (k : Nat) (hk : k ≤ 12) (mx : Nat),
      (mx ≤ ceo_maxRd st mk k mx) ∧
      ((∀ u : Fin 12, u.val < k → mk.testBit u.val = true → get3 st.rdLo u.val ≤ ceo_maxRd st mk k mx)) ∧
      (ceo_maxRd st mk k mx = mx ∨ ∃ u : Fin 12, u.val < k ∧ mk.testBit u.val = true ∧ ceo_maxRd st mk k mx = get3 st.rdLo u.val) := by
  intro k; induction k with
  | zero => intro _ mx; exact ⟨le_rfl, fun _ h => by omega, Or.inl rfl⟩
  | succ j ih =>
    intro hk mx; unfold ceo_maxRd; split_ifs with hbit
    · rw [bne_zero_and_shiftLeft] at hbit
      obtain ⟨h1, h2, h3⟩ := ih (by omega) (max mx (get3 st.rdLo j))
      refine ⟨le_trans (le_max_left _ _) h1, fun u hu hmu => ?_, ?_⟩
      · by_cases huj : u.val = j
        · rw [huj]; exact le_trans (le_max_right _ _) h1
        · exact h2 u (by omega) hmu
      · rcases h3 with heq | ⟨u, hu, hmu, heq⟩
        · rw [heq]
          by_cases hle : get3 st.rdLo j ≤ mx
          · left; exact max_eq_left hle
          · right; exact ⟨⟨j, by omega⟩, Nat.lt_succ_self j, hbit, max_eq_right (by omega)⟩
        · right; exact ⟨u, by omega, hmu, heq⟩
    · rw [bne_zero_and_shiftLeft, Bool.not_eq_true] at hbit
      obtain ⟨h1, h2, h3⟩ := ih (by omega) mx
      refine ⟨h1, fun u hu hmu => ?_, ?_⟩
      · by_cases huj : u.val = j
        · rw [huj, hbit] at hmu; exact Bool.noConfusion hmu
        · exact h2 u (by omega) hmu
      · rcases h3 with heq | ⟨u, hu, hmu, heq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨u, by omega, hmu, heq⟩

private lemma checkEagerOne_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign}
    {s : State} (hs : Sound hL hM hc vmap cmap A s) {v col : Nat}
    (hok : checkEagerOne s v col = true) :
    ∃ hv : v < 12, ∃ hc' : col < 7, cmap ⟨col, hc'⟩ ∉ pc A (vmap ⟨v, hv⟩) := by
  unfold checkEagerOne at hok; dsimp only at hok
  by_cases hbad : (v >= 12 || col >= 7 || ((get7 s.aMask v &&& (1 <<< col)) != 0)) = true
  · rw [if_pos hbad] at hok; exact Bool.noConfusion hok
  rw [if_neg hbad] at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_le, not_not] at hbad
  obtain ⟨⟨hv12, hc7⟩, ham_zero⟩ := hbad
  have ham_f : (get7 s.aMask v).testBit col = false := by
    have := bne_zero_and_shiftLeft (get7 s.aMask v) col; rw [ham_zero, bne_self_eq_false] at this; exact this.symm
  refine ⟨hv12, hc7, fun hpc => ?_⟩
  let vf : Fin 12 := ⟨v, hv12⟩; let cf : Fin 7 := ⟨col, hc7⟩
  obtain ⟨e, heA, hve, hec⟩ := mem_pc.mp hpc
  obtain ⟨x, hxv, hex⟩ := ends (pair2 (hs.hA.1 e heA).1) hve
  let wf : Fin 12 := vmap.symm x
  have hvwA : (({vmap vf, vmap wf} : B), cmap cf) ∈ A := by
    have heq : e = ({vmap vf, vmap wf}, cmap cf) := Prod.ext (by rw [hex, vmap.apply_symm_apply]) hec
    rw [← heq]; exact heA
  have hvw_ne : wf ≠ vf := fun h => hxv (by rw [← vmap.apply_symm_apply x]; exact congrArg vmap h)
  have hfc := ceo_mkFc_spec s col
  set fc := ceo_mkFc s col 12 0
  set ryv := get12 s.rYes v; set forbV := ryv ||| get12 s.aNbr v
  set unv := get7 s.uNo v; set rdHiv := get3 s.rdHi v
  set uFreeV := ryv &&& fc
  set maxRdU := if uFreeV != 0 then ceo_maxRd s uFreeV 12 0 else 0
  set uFreeCnt := popc12 uFreeV
  rw [Bool.not_eq_true'] at hok
  -- Extract okW = false for wf from ceo_hasPartner ... 12 = false!
  have hnoW : ∀ k : Nat, ceo_hasPartner s v col fc ryv forbV unv rdHiv uFreeV maxRdU uFreeCnt k = false →
      wf.val < k → False := by
    intro k; induction k with
    | zero => intro _ h; omega
    | succ j ih =>
      intro hf hlt
      unfold ceo_hasPartner at hf; dsimp only at hf
      rw [Bool.or_eq_false_iff] at hf
      by_cases hwj : wf.val = j
      · have hwf_eq : wf = ⟨j, by omega⟩ := Fin.ext hwj
        have hbadW := hf.1
        -- Show every rejection condition is FALSE for wf!
        have hc_not_forb : (forbV &&& (1 <<< j)) = 0 := by
          have htb : forbV.testBit j = false := by
            cases hb : forbV.testBit j; rfl
            exfalso; rw [Nat.testBit_or, Bool.or_eq_true] at hb
            rcases hb with hry | han
            · exact (mem_sdiff.mp (hs.hrYes vf wf (hwj.symm ▸ hry))).2 (mem_image.mpr ⟨_, hvwA, rfl⟩)
            · obtain ⟨k', hk'm, hk'A⟩ := hs.haNbr_aMask vf wf (hwj.symm ▸ han)
              by_cases hkc : k' = cf
              · subst hkc; rw [hk'm] at ham_f; exact Bool.noConfusion ham_f
              · have hne_e : (({vmap vf, vmap wf} : B), cmap k') ≠ (({vmap vf, vmap wf} : B), cmap cf) :=
                  fun h => hkc (cmap.injective (congrArg Prod.snd h))
                exact (hs.hA.2 _ hk'A _ hvwA hne_e).1 rfl
          have := bne_zero_and_shiftLeft forbV j
          rw [htb] at this; exact of_not_not (by simpa [bne_iff_ne] using this)
        have hc_not_w : ((get7 s.uNo j ||| get7 s.aMask j ||| get7 s.aNo j) &&& (1 <<< col)) = 0 := by
          have htb : (get7 s.uNo j ||| get7 s.aMask j ||| get7 s.aNo j).testBit col = false := by
            rw [Nat.testBit_or, Nat.testBit_or]
            have hpc_w : cmap cf ∈ pc A (vmap wf) := mem_pc.mpr ⟨_, hvwA, by simp, rfl⟩
            have h1 : (get7 s.uNo j).testBit col = false := by
              cases hb : (get7 s.uNo j).testBit col; rfl
              exact (hs.huNo wf cf (hwj.symm ▸ hb) (mem_union_right _ hpc_w)).elim
            have h2 : (get7 s.aMask j).testBit col = false := by
              cases hb : (get7 s.aMask j).testBit col; rfl
              obtain ⟨u, hum, huA⟩ := hs.haMask_edge wf cf (hwj.symm ▸ hb)
              have hu_eq : vmap u = vmap vf := by
                by_contra hne
                have hne_pair : ({vmap wf, vmap u} : B) ≠ ({vmap vf, vmap wf} : B) := by
                  intro h; have : vmap u ∈ ({vmap vf, vmap wf} : B) := h ▸ by simp
                  simp only [mem_insert, mem_singleton] at this
                  rcases this with h1' | h2'; exact hne h1'
                  exact mem_pair_ne (hs.hA.1 _ huA).1 h2'.symm
                have hne_e : (({vmap wf, vmap u} : B), cmap cf) ≠ (({vmap vf, vmap wf} : B), cmap cf) :=
                  fun h => hne_pair (congrArg Prod.fst h)
                exact disjoint_left.mp ((hs.hA.2 _ huA _ hvwA hne_e).2 rfl) (by simp : vmap wf ∈ _) (by simp)
              have huf : u = vf := vmap.injective hu_eq; subst huf
              rw [hum] at ham_f; exact Bool.noConfusion ham_f
            have h3 : (get7 s.aNo j).testBit col = false := by
              cases hb : (get7 s.aNo j).testBit col; rfl
              exact (hs.haNo wf cf (hwj.symm ▸ hb) hpc_w).elim
            simp [h1, h2, h3]
          have := bne_zero_and_shiftLeft (get7 s.uNo j ||| get7 s.aMask j ||| get7 s.aNo j) col
          rw [htb] at this; exact of_not_not (by simpa [bne_iff_ne] using this)
        -- Helper: for any dir (a, b) with ({vmap a, vmap b}, cmap cf) ∈ A, check the uFreeA conditions!
        have hcheck_dir : ∀ (a b : Fin 12) (hAB : (({vmap a, vmap b} : B), cmap cf) ∈ A),
            let uFreeA := get12 s.rYes a.val &&& fc
            uFreeA = 0 ∨
            (¬ (get3 s.rdHi b.val + 1 < ceo_maxRd s uFreeA 12 0) ∧
             (get7 s.uNo a.val &&& get7 s.uNo b.val) = 0 ∧
             let bFree := (get12 s.rYes b.val &&& fc) &&& (0xfff - (1 <<< a.val))
             (popc12 uFreeA ≥ 2 → bFree = 0) ∧
             (popc12 uFreeA = 1 → (bFree &&& (0xfff - uFreeA)) = 0)) := by
          intro a b hAB
          set uFreeA := get12 s.rYes a.val &&& fc
          by_cases hz : uFreeA = 0
          · exact Or.inl hz
          · right
            have hex_u : ∃ u : Fin 12, uFreeA.testBit u.val = true := by
              by_contra hnone; push Not at hnone
              have hu0 : uFreeA = 0 := Nat.eq_of_testBit_eq fun k => by
                rw [Nat.zero_testBit]
                by_cases hk : k < 12
                · exact Bool.eq_false_iff.mpr (hnone ⟨k, hk⟩)
                · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show uFreeA < 2 ^ 12 from and_lt_4096 hfc.1) (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ k)))
              exact hz hu0
            obtain ⟨u0, hu0⟩ := hex_u
            have hu_prop : ∀ u : Fin 12, uFreeA.testBit u.val = true →
                ({vmap a, vmap u} : B) ∈ remaining M A ∧ cmap cf ∉ used c A (vmap u) := fun u hu => by
              rw [Nat.testBit_and, Bool.and_eq_true, hfc.2 u] at hu
              exact ⟨hs.hrYes a u hu.1, hs.huNo u cf hu.2⟩
            refine ⟨?_, ?_, ?_, ?_⟩
            · have hmx := (ceo_maxRd_spec s uFreeA 12 le_rfl 0).2.2
              rcases hmx with h0 | ⟨u, _, hmu, hmeq⟩
              · omega
              · rw [hmeq]
                have ⟨he, hfu⟩ := hu_prop u hmu
                have hge := (swap_rdeg_ge hs.hA hs.hmin (Finset.pair_comm (vmap a) (vmap u) ▸ he) hAB hfu).2
                have hlo := hs.hrdLo u; have hhi := hs.hrdHi b; omega
            · apply Nat.eq_of_testBit_eq; intro l; rw [Nat.zero_testBit, Nat.testBit_and]
              cases h1 : (get7 s.uNo a.val).testBit l with
              | false => simp
              | true =>
                have hl7 : l < 7 := by
                  by_contra hge
                  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.uNo a.val < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ l)))
                  rw [this] at h1; exact Bool.noConfusion h1
                cases h2 : (get7 s.uNo b.val).testBit l with
                | false => simp
                | true =>
                  exfalso
                  have ⟨he, hfu⟩ := hu_prop u0 hu0
                  have hun := recolor_used_univ hs.hA hs.hmin (Finset.pair_comm (vmap a) (vmap u0) ▸ he) hAB hfu
                  have hmem : cmap ⟨l, hl7⟩ ∈ used c A (vmap a) ∪ used c A (vmap b) := by rw [hun]; exact mem_univ _
                  rcases mem_union.mp hmem with ha' | hb'
                  · exact hs.huNo a ⟨l, hl7⟩ h1 ha'
                  · exact hs.huNo b ⟨l, hl7⟩ h2 hb'
            · intro hge2
              apply Nat.eq_of_testBit_eq; intro z; rw [Nat.zero_testBit]
              by_cases hz12 : z < 12
              · cases hzb : (((get12 s.rYes b.val &&& fc) &&& (0xfff - (1 <<< a.val))).testBit z) with
                | false => rfl
                | true =>
                  exfalso
                  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, hfc.2 ⟨z, hz12⟩] at hzb
                  have hbzR := hs.hrYes b ⟨z, hz12⟩ hzb.1.1
                  have hfz := hs.huNo ⟨z, hz12⟩ cf hzb.1.2
                  -- Since popc12 uFreeA >= 2, there is some u ∈ uFreeA with u ≠ z!
                  have hcard : 2 ≤ (univ.filter fun u : Fin 12 => uFreeA.testBit u.val = true).card := by
                    rw [← popc12_eq_card (and_lt_4096 hfc.1)]; exact hge2
                  have hex_ne : ∃ u : Fin 12, uFreeA.testBit u.val = true ∧ u ≠ ⟨z, hz12⟩ := by
                    by_contra hall; push Not at hall
                    have hsub : (univ.filter fun u : Fin 12 => uFreeA.testBit u.val = true) ⊆ {⟨z, hz12⟩} :=
                      fun u hu => mem_singleton.mpr (hall u (mem_filter.mp hu).2)
                    have := (card_le_card hsub).trans_eq (card_singleton _); omega
                  obtain ⟨u, hmu, hunz⟩ := hex_ne
                  have ⟨he, hfu⟩ := hu_prop u hmu
                  exact hfz (no_two_add_after_drop hs.hA hs.hmin hAB he hfu hbzR (fun h => hunz (vmap.injective h.symm)))
              · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show ((get12 s.rYes b.val &&& fc) &&& (0xfff - (1 <<< a.val))) < 2 ^ 12 from and_lt_4096 (sub_lt_4096 _)) (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ z)))
            · intro heq1
              apply Nat.eq_of_testBit_eq; intro z; rw [Nat.zero_testBit]
              by_cases hz12 : z < 12
              · cases hzb : ((((get12 s.rYes b.val &&& fc) &&& (0xfff - (1 <<< a.val))) &&& (0xfff - uFreeA)).testBit z) with
                | false => rfl
                | true =>
                  exfalso
                  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                      testBit_compl12 (and_lt_4096 hfc.1) hz12, Bool.not_eq_true', hfc.2 ⟨z, hz12⟩] at hzb
                  have hbzR := hs.hrYes b ⟨z, hz12⟩ hzb.1.1.1
                  have hfz := hs.huNo ⟨z, hz12⟩ cf hzb.1.1.2
                  have hne_zu0 : (⟨z, hz12⟩ : Fin 12) ≠ u0 := fun h => by rw [← h, hzb.2] at hu0; exact Bool.noConfusion hu0
                  have ⟨he, hfu⟩ := hu_prop u0 hu0
                  exact hfz (no_two_add_after_drop hs.hA hs.hmin hAB he hfu hbzR (fun h => hne_zu0 (vmap.injective h)))
              · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show (((get12 s.rYes b.val &&& fc) &&& (0xfff - (1 <<< a.val))) &&& (0xfff - uFreeA)) < 2 ^ 12 from and_lt_4096 (sub_lt_4096 _)) (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ z)))
        have hd1 := hcheck_dir vf wf hvwA
        have hd2 := hcheck_dir wf vf (Finset.pair_comm (vmap vf) (vmap wf) ▸ hvwA)
        have hjne : j ≠ v := fun h => hvw_ne (Fin.ext (hwj.trans h))
        rw [if_neg (by simp [hjne, hc_not_forb, hc_not_w])] at hbadW
        have hok1_t : (if uFreeV == 0 then true
            else if get3 s.rdHi j + 1 < maxRdU || (unv &&& get7 s.uNo j) != 0 then false
            else let wFree := (get12 s.rYes j &&& fc) &&& (0xfff - (1 <<< v))
              if uFreeCnt >= 2 && wFree != 0 then false
              else if uFreeCnt == 1 && (wFree &&& (0xfff - uFreeV)) != 0 then false
              else true) = true := by
          rcases hd1 with hz | ⟨hrd, hun, hg2, he1⟩
          · rw [if_pos (beq_iff_eq.mpr hz)]
          · by_cases hz : uFreeV = 0
            · rw [if_pos (beq_iff_eq.mpr hz)]
            · rw [if_neg (by simp [hz])]
              have hmr : maxRdU = ceo_maxRd s uFreeV 12 0 := by dsimp only [maxRdU]; rw [if_pos (by simp [hz])]
              have hrd' : ¬ get3 s.rdHi j + 1 < maxRdU := by rw [hmr, ← hwj]; exact hrd
              have hun' : (unv &&& get7 s.uNo j) = 0 := by rw [← hwj]; exact hun
              have hg2' : uFreeCnt ≥ 2 → ((get12 s.rYes j &&& fc) &&& (0xfff - (1 <<< v))) = 0 := by rw [← hwj]; exact hg2
              have he1' : uFreeCnt = 1 → (((get12 s.rYes j &&& fc) &&& (0xfff - (1 <<< v))) &&& (0xfff - uFreeV)) = 0 := by rw [← hwj]; exact he1
              rw [if_neg (by simp [hrd', hun'])]
              by_cases h2 : uFreeCnt ≥ 2
              · simp [h2, hg2' h2]
              · rw [if_neg (by simp [h2])]
                by_cases h1 : uFreeCnt = 1
                · simp [h1, he1' h1]
                · simp [h1]
        rw [hok1_t] at hbadW; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbadW
        rcases hd2 with hz | ⟨hrd, hun, hg2, he1⟩
        · rw [hwj] at hz; rw [if_pos (beq_iff_eq.mpr hz)] at hbadW; exact Bool.noConfusion hbadW
        · by_cases hz : (get12 s.rYes j &&& fc) = 0
          · rw [if_pos (beq_iff_eq.mpr hz)] at hbadW; exact Bool.noConfusion hbadW
          · rw [if_neg (by simp [hz])] at hbadW
            have hrd' : ¬ rdHiv + 1 < ceo_maxRd s (get12 s.rYes j &&& fc) 12 0 := by rw [← hwj]; exact hrd
            have hun' : (unv &&& get7 s.uNo j) = 0 := by rw [Nat.and_comm, ← hwj]; exact hun
            have hg2' : popc12 (get12 s.rYes j &&& fc) ≥ 2 → ((ryv &&& fc) &&& (0xfff - (1 <<< j))) = 0 := by rw [← hwj]; exact hg2
            have he1' : popc12 (get12 s.rYes j &&& fc) = 1 → (((ryv &&& fc) &&& (0xfff - (1 <<< j))) &&& (0xfff - (get12 s.rYes j &&& fc))) = 0 := by rw [← hwj]; exact he1
            rw [if_neg (by simp [hrd', hun'])] at hbadW
            by_cases h2 : popc12 (get12 s.rYes j &&& fc) ≥ 2
            · simp [h2, hg2' h2] at hbadW
            · rw [if_neg (by simp [h2])] at hbadW
              by_cases h1 : popc12 (get12 s.rYes j &&& fc) = 1
              · simp [h1, he1' h1] at hbadW
              · simp [h1] at hbadW
      · exact ih hf.2 (by omega)
  exact hnoW 12 hok wf.isLt

private lemma getAE_mem {es : List (Nat × Nat × Nat)} {k : Nat} {e : Nat × Nat × Nat}
    (h : getAE es k = some e) : e ∈ es := by
  induction es generalizing k with
  | nil => exact nomatch h
  | cons hd tl ih =>
    cases k with
    | zero => exact Option.some.inj h ▸ List.mem_cons_self ..
    | succ m => exact List.mem_cons_of_mem _ (ih h)

private lemma stepAE_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign}
    {am : Nat} {s : State} (hs : Sound hL hM hc vmap cmap A s) (ham : amSub am s) (k dir u : Nat) :
    match stepAE s k dir u with
    | none => False
    | some s' => Sound hL hM hc vmap cmap A s' ∧ amSub am s' := by
  unfold stepAE; dsimp only
  cases hget : getAE s.aEdges k with
  | none => exact ⟨hs, ham⟩
  | some e =>
    rcases e with ⟨ea, eb, col⟩
    obtain ⟨hea, heb, hcol, hAe, _⟩ := hs.haEdges (ea, eb, col) (getAE_mem hget)
    dsimp only at hea heb hcol hAe ⊢
    set v := if dir == 0 then ea else eb
    set w := if dir == 0 then eb else ea
    have hv12 : v < 12 := by dsimp only [v]; split_ifs <;> assumption
    have hw12 : w < 12 := by dsimp only [w]; split_ifs <;> assumption
    let vf : Fin 12 := ⟨v, hv12⟩; let wf : Fin 12 := ⟨w, hw12⟩; let cf : Fin 7 := ⟨col, hcol⟩
    have hAvw : (({vmap vf, vmap wf} : B), cmap cf) ∈ A := by
      dsimp only [vf, wf, v, w]; split_ifs
      · exact hAe
      · exact Finset.pair_comm (vmap ⟨ea, hea⟩) (vmap ⟨eb, heb⟩) ▸ hAe
    by_cases hskip : (u == v || u == w || (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0) = true
    · rw [if_pos hskip]; exact ⟨hs, ham⟩
    rw [if_neg hskip]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hskip
    obtain ⟨⟨⟨huv, huw⟩, hry_ne⟩, hun_ne⟩ := hskip
    have hry_t : (get12 s.rYes v).testBit u = true := by
      have := bne_zero_and_shiftLeft (get12 s.rYes v) u
      rw [← this]; simp [hry_ne]
    have hu12 : u < 12 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get12 s.rYes v < 2 ^ 12 from get12_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ u)))
      rw [this] at hry_t; exact Bool.noConfusion hry_t
    let uf : Fin 12 := ⟨u, hu12⟩
    have hun_t : (get7 s.uNo u).testBit col = true := by
      have := bne_zero_and_shiftLeft (get7 s.uNo u) col
      rw [← this]; simp [hun_ne]
    have hvuR : ({vmap vf, vmap uf} : B) ∈ remaining M A := hs.hrYes vf uf hry_t
    have hfu : cmap cf ∉ used c A (vmap uf) := hs.huNo uf cf hun_t
    have hswap_ge := (swap_rdeg_ge hs.hA hs.hmin (Finset.pair_comm (vmap vf) (vmap uf) ▸ hvuR) hAvw hfu).2
    have hrec_un := recolor_used_univ hs.hA hs.hmin (Finset.pair_comm (vmap vf) (vmap uf) ▸ hvuR) hAvw hfu
    -- Soundness of stA
    have hsA : Sound hL hM hc vmap cmap A
        { s with uYes := or7 (or7 s.uYes w (get7 s.uNo v)) v (get7 s.uNo w),
                 rdLo := set3 s.rdLo w (if get3 s.rdLo u > 0 then max (get3 s.rdLo w) (get3 s.rdLo u - 1) else get3 s.rdLo w) } := by
      have h1 := hs.orUYes_sound (a := wf) (bits := get7 s.uNo v) fun j hj => by
        have hmem : cmap j ∈ used c A (vmap vf) ∪ used c A (vmap wf) := by rw [hrec_un]; exact mem_univ _
        rcases mem_union.mp hmem with hv' | hw'; exact (hs.huNo vf j hj hv').elim; exact hw'
      have h2 := h1.orUYes_sound (a := vf) (bits := get7 s.uNo w) fun j hj => by
        have hmem : cmap j ∈ used c A (vmap vf) ∪ used c A (vmap wf) := by rw [hrec_un]; exact mem_univ _
        rcases mem_union.mp hmem with hv' | hw'; exact hv'; exact (hs.huNo wf j hj hw').elim
      exact h2.setRdLo_raw (a := wf) (by
        have hlu : get3 s.rdLo u ≤ rdeg M A (vmap uf) := hs.hrdLo uf
        have hlw : get3 s.rdLo w ≤ rdeg M A (vmap wf) := hs.hrdLo wf
        split_ifs <;> omega)
    set stA := { s with uYes := or7 (or7 s.uYes w (get7 s.uNo v)) v (get7 s.uNo w),
                        rdLo := set3 s.rdLo w (if get3 s.rdLo u > 0 then max (get3 s.rdLo w) (get3 s.rdLo u - 1) else get3 s.rdLo w) }
    have hamA : amSub am stA := ham
    -- Soundness of sae_goZ
    have hgoZ : ∀ (z : Nat) (hz : z ≤ 12) (s0 : State),
        Sound hL hM hc vmap cmap A s0 → amSub am s0 →
        Sound hL hM hc vmap cmap A (sae_goZ u v w col z s0) ∧ amSub am (sae_goZ u v w col z s0) := by
      intro z; induction z with
      | zero => intro _ s0 hs0 ham0; exact ⟨hs0, ham0⟩
      | succ j ih =>
        intro hz s0 hs0 ham0; unfold sae_goZ; dsimp only
        by_cases hskipz : (j == u || j == v || j == w) = true
        · rw [if_pos hskipz]; exact ih (by omega) s0 hs0 ham0
        · rw [if_neg hskipz]
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hskipz
          have hjne_u : (⟨j, by omega⟩ : Fin 12) ≠ uf := fun h => hskipz.1.1 (congrArg Fin.val h)
          have hstep1 : ∀ (s1 : State), Sound hL hM hc vmap cmap A s1 → amSub am s1 →
              Sound hL hM hc vmap cmap A (sae_goZ u v w col j (if (get7 s1.uNo j &&& (1 <<< col)) != 0 then { s1 with rNo := or12 s1.rNo w j } else s1)) ∧
              amSub am (sae_goZ u v w col j (if (get7 s1.uNo j &&& (1 <<< col)) != 0 then { s1 with rNo := or12 s1.rNo w j } else s1)) := fun s1 hs1 ham1 => by
            by_cases hbu : ((get7 s1.uNo j &&& (1 <<< col)) != 0) = true
            · rw [if_pos hbu]
              rw [bne_zero_and_shiftLeft] at hbu
              exact ih (by omega) _ (hs1.orRNo_sound (a := wf) (b := ⟨j, by omega⟩) fun hrem =>
                hs1.huNo ⟨j, by omega⟩ cf hbu (no_two_add_after_drop hs.hA hs.hmin hAvw hvuR hfu hrem
                  (fun h => hjne_u (vmap.injective h)))) ham1
            · rw [if_neg hbu]; exact ih (by omega) s1 hs1 ham1
          by_cases hbw : ((get12 s0.rYes w &&& (1 <<< j)) != 0) = true
          · rw [if_pos hbw]
            rw [bne_zero_and_shiftLeft] at hbw
            exact hstep1 _ (hs0.orUYes_sound (a := ⟨j, by omega⟩) fun l hl => by
              rw [testBit_one_shiftLeft] at hl; rw [show l = cf from Fin.ext (of_decide_eq_true hl).symm]
              exact no_two_add_after_drop hs.hA hs.hmin hAvw hvuR hfu (hs0.hrYes wf ⟨j, by omega⟩ hbw)
                (fun h => hjne_u (vmap.injective h))) ham0
          · rw [if_neg hbw]; exact hstep1 s0 hs0 ham0
    obtain ⟨hsB, hamB⟩ := hgoZ 12 le_rfl stA hsA hamA
    set stB := sae_goZ u v w col 12 stA
    by_cases h54 : (get3 stB.rdLo u == 5 && get3 stB.rdLo w < 5) = true
    · rw [if_pos h54]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h54
      have hru5 : rdeg M A (vmap uf) = 5 := by have := hsB.hrdLo uf; have := hsB.hr5 (vmap uf); dsimp only [uf] at *; omega
      -- Compute sae_mk5 spec!
      have hmk5 : ∀ (k : Nat) (hk : k ≤ 12) (s5 p5 : Nat),
          s5 < 4096 → p5 < 4096 →
          (∀ i : Fin 12, k ≤ i.val → s5.testBit i.val = decide (get3 stB.rdLo i.val = 5)) →
          (∀ i : Fin 12, k ≤ i.val → p5.testBit i.val = decide (get3 stB.rdHi i.val = 5)) →
          (∀ i : Fin 12, i.val < k → s5.testBit i.val = false) →
          (∀ i : Fin 12, i.val < k → p5.testBit i.val = false) →
          let p := sae_mk5 stB k s5 p5
          p.1 < 4096 ∧ p.2 < 4096 ∧
          (∀ i : Fin 12, p.1.testBit i.val = decide (get3 stB.rdLo i.val = 5)) ∧
          (∀ i : Fin 12, p.2.testBit i.val = decide (get3 stB.rdHi i.val = 5)) := by
        intro k; induction k with
        | zero => intro _ s5 p5 h1 h2 h3 h4 _ _; exact ⟨h1, h2, fun i => h3 i (Nat.zero_le _), fun i => h4 i (Nat.zero_le _)⟩
        | succ j ih =>
          intro hk s5 p5 h1 h2 h3 h4 hz1 hz2; unfold sae_mk5
          have h1j : 1 <<< j < 4096 := by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j ≤ 11)).trans_lt (by decide)
          refine ih (by omega) _ _ (by split_ifs; exact or_lt_4096 h1 h1j; exact h1) (by split_ifs; exact or_lt_4096 h2 h1j; exact h2) ?_ ?_ ?_ ?_
          · intro i hi; by_cases hij : i.val = j
            · split_ifs with h5'
              · rw [Nat.testBit_or, testBit_one_shiftLeft, hij]; simp [beq_iff_eq.mp h5']
              · rw [hz1 i (by omega), hij]; simp [show get3 stB.rdLo j ≠ 5 by simpa using h5']
            · split_ifs
              · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : j ≠ i.val), Bool.or_false]; exact h3 i (by omega)
              · exact h3 i (by omega)
          · intro i hi; by_cases hij : i.val = j
            · split_ifs with h5'
              · rw [Nat.testBit_or, testBit_one_shiftLeft, hij]; simp [beq_iff_eq.mp h5']
              · rw [hz2 i (by omega), hij]; simp [show get3 stB.rdHi j ≠ 5 by simpa using h5']
            · split_ifs
              · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : j ≠ i.val), Bool.or_false]; exact h4 i (by omega)
              · exact h4 i (by omega)
          · intro i hi; split_ifs
            · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : j ≠ i.val), Bool.or_false]; exact hz1 i (by omega)
            · exact hz1 i (by omega)
          · intro i hi; split_ifs
            · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : j ≠ i.val), Bool.or_false]; exact hz2 i (by omega)
            · exact hz2 i (by omega)
      have hm5 := hmk5 12 le_rfl 0 0 (by omega) (by omega) (fun i h => by have := i.isLt; omega) (fun i h => by have := i.isLt; omega) (fun _ _ => by simp) (fun _ _ => by simp)
      generalize hm5_eq : sae_mk5 stB 12 0 0 = mp at hm5 ⊢
      rcases mp with ⟨s5m, p5m⟩; dsimp only at hm5 ⊢
      set d5u := popc12 (get12 stB.rYes u &&& s5m)
      set candW := (0xfff - get12 stB.rNo w) &&& p5m &&& (0xfff - ((1 <<< w) ||| (1 <<< u)))
      set d5wMax := min (get3 stB.rdHi w) (popc12 candW)
      set v5 := if get3 stB.rdHi v == 5 then 1 else 0
      by_cases hlt : d5wMax + v5 < d5u
      · rw [if_pos hlt]
        -- Prove rdeg M A (vmap wf) = 5 by contradiction using phi2_swap_54!
        have hrw5 : rdeg M A (vmap wf) = 5 := by
          have hrw_le5 := hsB.hr5 (vmap wf)
          by_contra hne
          have hrw4 : rdeg M A (vmap wf) ≤ 4 := by omega
          obtain ⟨_, hDv, hphi_eq, _, he5_eq⟩ := phi2_swap_54 hs.hA hs.hmin2 hs.hr5 hAvw hvuR hfu hru5 hrw4
          have he5_le : e5 M A ≤ e5 M _ := e5_le_of_phi2_le (hs.hmin2 _ hDv) hphi_eq.symm
          have hd5_ineq : (nb (remaining M A) (vmap uf) ∩ S5 M A).card ≤
              ((nb (remaining M A) (vmap wf) ∩ S5 M A).erase (vmap uf)).card + (if rdeg M A (vmap vf) = 5 then 1 else 0) := by omega
          have hd5u_le : d5u ≤ (nb (remaining M A) (vmap uf) ∩ S5 M A).card := by
            rw [show d5u = popc12 (get12 stB.rYes u &&& s5m) from rfl, popc12_eq_card (and_lt_4096 hm5.1)]
            have hsub : (univ.filter fun x : Fin 12 => (get12 stB.rYes u &&& s5m).testBit x.val = true).image vmap ⊆
                nb (remaining M A) (vmap uf) ∩ S5 M A := by
              intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
              have htb := (mem_filter.mp hx).2; rw [Nat.testBit_and, Bool.and_eq_true, hm5.2.2.1 x, decide_eq_true_eq] at htb
              have hx5 : rdeg M A (vmap x) = 5 := by have := hsB.hrdLo x; have := hsB.hr5 (vmap x); omega
              exact mem_inter.mpr ⟨mem_nb.mpr (hsB.hrYes uf x htb.1), mem_filter.mpr ⟨mem_univ _, hx5⟩⟩
            calc _ = ((univ.filter fun x : Fin 12 => (get12 stB.rYes u &&& s5m).testBit x.val = true).image vmap).card :=
                  (card_image_of_injective _ vmap.injective).symm
              _ ≤ _ := card_le_card hsub
          have hd5w_le : ((nb (remaining M A) (vmap wf) ∩ S5 M A).erase (vmap uf)).card ≤ d5wMax := by
            refine le_min ?_ ?_
            · have h1 : ((nb (remaining M A) (vmap wf) ∩ S5 M A).erase (vmap uf)).card ≤ (nb (remaining M A) (vmap wf)).card :=
                card_le_card ((erase_subset _ _).trans inter_subset_left)
              have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
              rw [nb_card hrem2 (vmap wf)] at h1; exact h1.trans (hsB.hrdHi wf)
            · rw [popc12_eq_card (and_lt_4096 (sub_lt_4096 _))]
              have hsub : ((nb (remaining M A) (vmap wf) ∩ S5 M A).erase (vmap uf)) ⊆
                  (univ.filter fun x : Fin 12 => candW.testBit x.val = true).image vmap := by
                intro y hy
                have ⟨hy_ne_u, hy_int⟩ := mem_erase.mp hy
                have ⟨hy_nb, hy_s5⟩ := mem_inter.mp hy_int
                let x := vmap.symm y
                have hxy : vmap x = y := vmap.apply_symm_apply y
                refine mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, hxy⟩
                have hrem : ({vmap wf, vmap x} : B) ∈ remaining M A := hxy.symm ▸ mem_nb.mp hy_nb
                have hx5 : rdeg M A (vmap x) = 5 := hxy.symm ▸ (mem_filter.mp hy_s5).2
                have hxw : x ≠ wf := fun h => mem_pair_ne (mem_sdiff.mp hrem).1 (congrArg vmap h.symm)
                have hxu : x ≠ uf := fun h => hy_ne_u (hxy ▸ congrArg vmap h)
                have hrno_f : (get12 stB.rNo w).testBit x.val = false := by
                  cases hb : (get12 stB.rNo w).testBit x.val; rfl; exact (hsB.hrNo wf x hb hrem).elim
                have hhi5 : get3 stB.rdHi x.val = 5 := by
                  have h1 := hsB.hrdHi x; have h2 := hsB.hrdHi_le5 x; omega
                have hwu_lt : ((1 <<< w) ||| (1 <<< u)) < 4096 :=
                  or_lt_4096 (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : w ≤ 11)).trans_lt (by decide))
                    (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : u ≤ 11)).trans_lt (by decide))
                rw [Nat.testBit_and, Nat.testBit_and, testBit_compl12 (get12_lt _ _) x.isLt, hrno_f,
                    hm5.2.2.2 x, hhi5, testBit_compl12 hwu_lt x.isLt, Nat.testBit_or,
                    testBit_one_shiftLeft, testBit_one_shiftLeft]
                have h1 : w ≠ x.val := fun h => hxw (Fin.ext h.symm)
                have h2 : u ≠ x.val := fun h => hxu (Fin.ext h.symm)
                simp [h1, h2]
              calc _ ≤ ((univ.filter fun x : Fin 12 => candW.testBit x.val = true).image vmap).card := card_le_card hsub
                _ = (univ.filter fun x : Fin 12 => candW.testBit x.val = true).card := card_image_of_injective _ vmap.injective
          have hv5_le : (if rdeg M A (vmap vf) = 5 then 1 else 0) ≤ v5 := by
            dsimp only [v5]; split_ifs with hv5' hhi5'
            · exact le_rfl
            · exfalso
              have h1 : rdeg M A (vmap vf) ≤ get3 stB.rdHi v := hsB.hrdHi vf
              have h2 : get3 stB.rdHi v ≤ 5 := hsB.hrdHi_le5 vf
              have hne5 : get3 stB.rdHi v ≠ 5 := by simpa using hhi5'
              omega
            · omega
            · exact le_rfl
          omega
        by_cases hhiw : get3 stB.rdHi w < 5
        · rw [if_pos hhiw]; have := hsB.hrdHi wf; dsimp only [wf] at *; omega
        · rw [if_neg hhiw]; exact ⟨hsB.setRdLo_raw (a := wf) (by omega), hamB⟩
      · rw [if_neg hlt]; exact ⟨hsB, hamB⟩
    · rw [if_neg h54]; exact ⟨hsB, hamB⟩

-- ============================================================
-- Section 8: addAEdge, swap_sameW, runPure_sound, initState_sound, main
-- ============================================================

private lemma popc7_or_bit {m j : Nat} (hm : m < 128) (hj : j < 7) (h0 : m.testBit j = false) :
    popc7 (m ||| (1 <<< j)) = popc7 m + 1 := by
  have hall : ∀ (x : Fin 128) (k : Fin 7), x.val.testBit k.val = false →
      popc7 (x.val ||| (1 <<< k.val)) = popc7 x.val + 1 := by
    decide +kernel
  exact hall ⟨m, hm⟩ ⟨j, hj⟩ h0

private lemma addAEdge_rYes {s : State} {a b c : Nat} {t : State}
    (h : addAEdge s a b c = some t) : t.rYes = s.rYes := by
  unfold addAEdge at h; dsimp only at h
  split_ifs at h
  rw [← Option.some.inj h]

private lemma Sound.addAEdge_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) {a b : Fin 12} {j : Fin 7}
    (hAab : (({vmap a, vmap b} : B), cmap j) ∈ A) {ns : State}
    (hadd : addAEdge s a.val b.val j.val = some ns) :
    Sound hL hM hc vmap cmap A ns := by
  unfold addAEdge at hadd; dsimp only at hadd
  split_ifs at hadd with hbad1 hbad2
  have hns : ns = { s with
      rNo := or12 s.rNo a.val b.val
      aNbr := or12 s.aNbr a.val b.val
      aMask := or7 (or7 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)
      uYes := or7 (or7 s.uYes a.val (1 <<< j.val)) b.val (1 <<< j.val)
      acCnt := set3 (set3 s.acCnt a.val (get3 s.acCnt a.val + 1)) b.val (get3 s.acCnt b.val + 1)
      aEdges := s.aEdges ++ [(a.val, b.val, j.val)] } := (Option.some.inj hadd).symm
  rw [hns]
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hbad1 hbad2
  have hab_ne : a.val ≠ b.val := hbad1.1
  have hab : a ≠ b := fun h => hab_ne (congrArg Fin.val h)
  have hama_f : (get7 s.aMask a.val).testBit j.val = false := by
    have := bne_zero_and_shiftLeft (get7 s.aMask a.val ||| get7 s.aNo a.val ||| get7 s.uNo a.val) j.val
    rw [hbad2.1, bne_self_eq_false, Nat.testBit_or, Nat.testBit_or] at this
    cases hb : (get7 s.aMask a.val).testBit j.val; rfl; simp [hb] at this
  have hamb_f : (get7 s.aMask b.val).testBit j.val = false := by
    have := bne_zero_and_shiftLeft (get7 s.aMask b.val ||| get7 s.aNo b.val ||| get7 s.uNo b.val) j.val
    rw [hbad2.2, bne_self_eq_false, Nat.testBit_or, Nat.testBit_or] at this
    cases hb : (get7 s.aMask b.val).testBit j.val; rfl; simp [hb] at this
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
      rw [popc7_eq_card (or_lt_128 (get7_lt _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 6)).trans_lt (by decide)))]
      exact (card_le_univ _).trans_eq (by decide)
    rw [popc7_or_bit (get7_lt _ _) j.isLt hama_f] at h2; omega
  have hacb_lt7 : get3 s.acCnt b.val < 7 := by
    have h1 := hs.hacCnt_eq b
    have h2 : popc7 (get7 s.aMask b.val ||| (1 <<< j.val)) ≤ 7 := by
      rw [popc7_eq_card (or_lt_128 (get7_lt _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 6)).trans_lt (by decide)))]
      exact (card_le_univ _).trans_eq (by decide)
    rw [popc7_or_bit (get7_lt _ _) j.isLt hamb_f] at h2; omega
  have hs_rn := hs.orRNo_sound hnot_rem
  have hs_uy1 := hs.orUYes_sound (a := a) (bits := 1 <<< j.val) fun k hk => by
    rw [testBit_one_shiftLeft] at hk; rw [show k = j from Fin.ext (of_decide_eq_true hk).symm]
    exact mem_union_right _ hpc_a
  have hs_uy2 := hs_uy1.orUYes_sound (a := b) (bits := 1 <<< j.val) fun k hk => by
    rw [testBit_one_shiftLeft] at hk; rw [show k = j from Fin.ext (of_decide_eq_true hk).symm]
    exact mem_union_right _ hpc_b
  refine { hs with
    hrNo := hs_rn.hrNo, hrNo_sym := hs_rn.hrNo_sym, hrNo_diag := hs_rn.hrNo_diag, huYes := hs_uy2.huYes
    haMask := fun v k hvk => by
      rw [testBit_or7 b.isLt v.isLt k.isLt] at hvk
      split_ifs at hvk with hvb
      · rw [testBit_or7 a.isLt v.isLt k.isLt, if_neg (fun h => hab (Fin.ext (h.symm.trans hvb)))] at hvk
        rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
        · exact hs.haMask v k h1
        · rw [testBit_one_shiftLeft] at h2; rw [show v = b from Fin.ext hvb, show k = j from Fin.ext (of_decide_eq_true h2).symm]; exact hpc_b
      · rw [testBit_or7 a.isLt v.isLt k.isLt] at hvk
        split_ifs at hvk with hva
        · rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
          · exact hs.haMask v k h1
          · rw [testBit_one_shiftLeft] at h2; rw [show v = a from Fin.ext hva, show k = j from Fin.ext (of_decide_eq_true h2).symm]; exact hpc_a
        · exact hs.haMask v k hvk
    haMask_edge := fun v k hvk => by
      have hgrow : ∀ (u : Fin 12) (l : Fin 7), (get7 s.aMask u.val).testBit l.val = true →
          (get7 (or7 (or7 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)) u.val).testBit l.val = true := fun u l hul => by
        rw [testBit_or7 b.isLt u.isLt l.isLt]; split_ifs <;> rw [testBit_or7 a.isLt u.isLt l.isLt] <;> split_ifs <;> simp [hul]
      rw [testBit_or7 b.isLt v.isLt k.isLt] at hvk
      split_ifs at hvk with hvb
      · have hve : v = b := Fin.ext hvb; subst hve
        rw [testBit_or7 a.isLt v.isLt k.isLt, if_neg (fun h => hab_ne h.symm)] at hvk
        rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
        · obtain ⟨u, huk, huA⟩ := hs.haMask_edge v k h1; exact ⟨u, hgrow u k huk, huA⟩
        · rw [testBit_one_shiftLeft] at h2; have hke : k = j := Fin.ext (of_decide_eq_true h2).symm; subst hke
          refine ⟨a, ?_, Finset.pair_comm (vmap v) (vmap a) ▸ hAab⟩
          rw [testBit_or7 v.isLt a.isLt k.isLt, if_neg hab_ne, testBit_or7 a.isLt a.isLt k.isLt, if_pos rfl, testBit_one_shiftLeft]; simp
      · rw [testBit_or7 a.isLt v.isLt k.isLt] at hvk
        split_ifs at hvk with hva
        · have hve : v = a := Fin.ext hva; subst hve
          rcases Bool.or_eq_true_iff.mp hvk with h1 | h2
          · obtain ⟨u, huk, huA⟩ := hs.haMask_edge v k h1; exact ⟨u, hgrow u k huk, huA⟩
          · rw [testBit_one_shiftLeft] at h2; have hke : k = j := Fin.ext (of_decide_eq_true h2).symm; subst hke
            refine ⟨b, ?_, hAab⟩; rw [testBit_or7 b.isLt b.isLt k.isLt, if_pos rfl, testBit_one_shiftLeft]; simp
        · obtain ⟨u, huk, huA⟩ := hs.haMask_edge v k hvk; exact ⟨u, hgrow u k huk, huA⟩
    haNbr := fun u v huv => by
      rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      · exact hs.haNbr u v h1
      · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a; rw [show u = a from Fin.ext h1, show v = b from Fin.ext h2]; exact mem_image.mpr ⟨_, hAab, rfl⟩
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b; rw [show u = b from Fin.ext h1, show v = a from Fin.ext h2, Finset.pair_comm]; exact mem_image.mpr ⟨_, hAab, rfl⟩
    haNbr_aMask := fun u v huv => by
      rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      · obtain ⟨k, hkm, hkA⟩ := hs.haNbr_aMask u v h1
        refine ⟨k, ?_, hkA⟩
        rw [testBit_or7 b.isLt u.isLt k.isLt]; split_ifs <;> rw [testBit_or7 a.isLt u.isLt k.isLt] <;> split_ifs <;> simp [hkm]
      · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a; rw [show u = a from Fin.ext h1, show v = b from Fin.ext h2]
          refine ⟨j, ?_, hAab⟩
          rw [testBit_or7 b.isLt a.isLt j.isLt, if_neg hab_ne, testBit_or7 a.isLt a.isLt j.isLt, if_pos rfl, testBit_one_shiftLeft]; simp
        · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b; rw [show u = b from Fin.ext h1, show v = a from Fin.ext h2]
          refine ⟨j, ?_, Finset.pair_comm (vmap b) (vmap a) ▸ hAab⟩
          rw [testBit_or7 b.isLt b.isLt j.isLt, if_pos rfl, testBit_one_shiftLeft]; simp
    haNbr_sym := fun u v => by
      rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt, testBit_or12 a.isLt b.isLt v.isLt u.isLt, hs.haNbr_sym u v]
      have h1 : (decide (u.val = a.val ∧ v.val = b.val) || decide (u.val = b.val ∧ v.val = a.val)) =
          (decide (v.val = a.val ∧ u.val = b.val) || decide (v.val = b.val ∧ u.val = a.val)) := by
        rw [Bool.or_comm]; congr 1 <;> simp only [decide_eq_decide] <;> exact and_comm
      rw [h1]
    hacCnt_eq := fun v => by
      rw [get3_set3 b.isLt v.isLt]; split_ifs with hvb
      · have hv_eq : v = b := Fin.ext hvb; subst hv_eq
        rw [hand7 _ (by omega), hs.hacCnt_eq v]
        have hmeq : get7 (or7 (or7 s.aMask a.val (1 <<< j.val)) v.val (1 <<< j.val)) v.val = get7 s.aMask v.val ||| (1 <<< j.val) := by
          apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < 7
          · rw [testBit_or7 v.isLt v.isLt hk, if_pos rfl, testBit_or7 a.isLt v.isLt hk, if_neg (fun h => hab_ne h.symm), Nat.testBit_or]
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 _ _ < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ k))),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.aMask v.val ||| (1 <<< j.val) < 2 ^ 7 from
                  or_lt_128 (get7_lt _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 6)).trans_lt (by decide))) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ k)))]
        rw [hmeq, popc7_or_bit (get7_lt _ _) j.isLt hamb_f]
      · rw [get3_set3 a.isLt v.isLt]; split_ifs with hva
        · have hv_eq : v = a := Fin.ext hva; subst hv_eq
          rw [hand7 _ (by omega), hs.hacCnt_eq v]
          have hmeq : get7 (or7 (or7 s.aMask v.val (1 <<< j.val)) b.val (1 <<< j.val)) v.val = get7 s.aMask v.val ||| (1 <<< j.val) := by
            apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < 7
            · rw [testBit_or7 b.isLt v.isLt hk, if_neg hvb, testBit_or7 v.isLt v.isLt hk, if_pos rfl, Nat.testBit_or]
            · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 _ _ < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ k))),
                  Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 s.aMask v.val ||| (1 <<< j.val) < 2 ^ 7 from
                    or_lt_128 (get7_lt _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 6)).trans_lt (by decide))) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ k)))]
          rw [hmeq, popc7_or_bit (get7_lt _ _) j.isLt hama_f]
        · have hmeq : get7 (or7 (or7 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)) v.val = get7 s.aMask v.val := by
            apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < 7
            · rw [testBit_or7 b.isLt v.isLt hk, if_neg hvb, testBit_or7 a.isLt v.isLt hk, if_neg hva]
            · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 _ _ < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ k))),
                  Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 _ _ < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ k)))]
          rw [hmeq, hs.hacCnt_eq v]
    haEdges := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨hu, hv, hc', hmem, hnb⟩ := hs.haEdges e h1
        exact ⟨hu, hv, hc', hmem, by rw [testBit_or12 a.isLt b.isLt hu hv, hnb, Bool.true_or]⟩
      · rcases List.mem_singleton.mp h2 with rfl
        exact ⟨a.isLt, b.isLt, j.isLt, hAab, by rw [testBit_or12 a.isLt b.isLt a.isLt b.isLt]; simp⟩ }

private lemma Sound.swap_sameW {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I} {A : Assign} {s : State}
    (hs : Sound hL hM hc vmap cmap A s) {a b : Fin 12}
    (hsame : sameW s a.val b.val = true) :
    Sound hL hM hc ((Equiv.swap a b).trans vmap) cmap A s := by
  by_cases hab : a = b
  · subst hab; simpa using hs
  unfold sameW at hsame
  rw [if_neg (by simp [show a.val ≠ b.val from fun h => hab (Fin.ext h)])] at hsame
  by_cases hac : get3 s.acCnt a.val ≠ 0 ∨ get3 s.acCnt b.val ≠ 0
  · have : (get3 s.acCnt a.val != 0 || get3 s.acCnt b.val != 0) = true := by rcases hac with h | h <;> simp [h]
    rw [if_pos this] at hsame; exact Bool.noConfusion hsame
  push Not at hac
  rw [if_neg (by simp [hac.1, hac.2])] at hsame
  dsimp only at hsame
  simp only [Bool.and_eq_true, beq_iff_eq] at hsame
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hryM, hrnM⟩, hanM⟩, hry_ab⟩, han_ab⟩, huyE⟩, hunE⟩, hamaE⟩, hanoE⟩, hrlE⟩, hrhE⟩, hulE⟩, hcapE⟩ := hsame
  have hama0 : ∀ v : Fin 12, get3 s.acCnt v.val = 0 → get7 s.aMask v.val = 0 := fun v hv => by
    have hpc : popc7 (get7 s.aMask v.val) = 0 := by rw [← hs.hacCnt_eq v, hv]
    rw [popc7_eq_card (get7_lt _ _), card_eq_zero, eq_empty_iff_forall_notMem] at hpc
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.zero_testBit]
    by_cases hk : k < 7
    · exact Bool.eq_false_iff.mpr fun ht => hpc ⟨k, hk⟩ (mem_filter.mpr ⟨mem_univ _, ht⟩)
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show get7 _ _ < 2 ^ 7 from get7_lt _ _) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ k)))
  have hama_a := hama0 a hac.1; have hama_b := hama0 b hac.2
  have haNbr_zero : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true → u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b := by
    intro u v huv
    have hne : ∀ x : Fin 12, get7 s.aMask x.val = 0 → ∀ y : Fin 12, (get12 s.aNbr x.val).testBit y.val = true → False := fun x hx y hxy => by
      obtain ⟨j, hjm, _⟩ := hs.haNbr_aMask x y hxy; rw [hx, Nat.zero_testBit] at hjm; exact Bool.noConfusion hjm
    exact ⟨fun h => hne a hama_a v (by rw [← h]; exact huv), fun h => hne b hama_b v (by rw [← h]; exact huv),
      fun h => hne a hama_a u (by rw [← h, ← hs.haNbr_sym]; exact huv), fun h => hne b hama_b u (by rw [← h, ← hs.haNbr_sym]; exact huv)⟩
  let σ : Fin 12 ≃ Fin 12 := Equiv.swap a b
  have hmask_tb : ∀ w : Fin 12, w ≠ a → w ≠ b → ((0xfff - ((1 <<< a.val) ||| (1 <<< b.val))) &&& 0xfff).testBit w.val = true := by
    intro w hwa hwb
    have hab_lt : ((1 <<< a.val) ||| (1 <<< b.val)) < 4096 :=
      or_lt_4096 (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : a.val ≤ 11)).trans_lt (by decide))
        (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : b.val ≤ 11)).trans_lt (by decide))
    have hand12 : (0xfff - ((1 <<< a.val) ||| (1 <<< b.val))) &&& 0xfff = 0xfff - ((1 <<< a.val) ||| (1 <<< b.val)) := by
      rw [show (0xfff : Nat) = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hand12, testBit_compl12 hab_lt w.isLt, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
    simp [show a.val ≠ w.val from fun h => hwa (Fin.ext h.symm), show b.val ≠ w.val from fun h => hwb (Fin.ext h.symm)]
  have hrow_eq : ∀ (mat : Nat),
      (∀ u v : Fin 12, (get12 mat u.val).testBit v.val = (get12 mat v.val).testBit u.val) →
      ((get12 mat a.val &&& ((0xfff - ((1 <<< a.val) ||| (1 <<< b.val))) &&& 0xfff)) =
       (get12 mat b.val &&& ((0xfff - ((1 <<< a.val) ||| (1 <<< b.val))) &&& 0xfff))) →
      (get12 mat a.val).testBit a.val = (get12 mat b.val).testBit b.val →
      ∀ u v : Fin 12, (get12 mat u.val).testBit v.val = (get12 mat (σ u).val).testBit (σ v).val := by
    intro mat hsym hM hD u v
    have hMtb : ∀ w : Fin 12, w ≠ a → w ≠ b → (get12 mat a.val).testBit w.val = (get12 mat b.val).testBit w.val := fun w hwa hwb => by
      have := congrArg (fun n => n.testBit w.val) hM
      rw [Nat.testBit_and (get12 mat a.val), Nat.testBit_and (get12 mat b.val), hmask_tb w hwa hwb, Bool.and_true, Bool.and_true] at this; exact this
    by_cases hua : u = a
    · rw [hua]; simp only [σ, Equiv.swap_apply_left]
      by_cases hva : v = a
      · rw [hva]; simp only [Equiv.swap_apply_left]; exact hD
      · by_cases hvb : v = b
        · rw [hvb]; simp only [Equiv.swap_apply_right]; exact hsym a b
        · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]; exact hMtb v hva hvb
    · by_cases hub : u = b
      · rw [hub]; simp only [σ, Equiv.swap_apply_right]
        by_cases hva : v = a
        · rw [hva]; simp only [Equiv.swap_apply_left]; exact hsym b a
        · by_cases hvb : v = b
          · rw [hvb]; simp only [Equiv.swap_apply_right]; exact hD.symm
          · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]; exact (hMtb v hva hvb).symm
      · rw [show σ u = u from Equiv.swap_apply_of_ne_of_ne hua hub]
        by_cases hva : v = a
        · rw [hva]; simp only [σ, Equiv.swap_apply_left]; rw [hsym u a, hsym u b]; exact hMtb u hua hub
        · by_cases hvb : v = b
          · rw [hvb]; simp only [σ, Equiv.swap_apply_right]; rw [hsym u b, hsym u a]; exact (hMtb u hua hub).symm
          · rw [show σ v = v from Equiv.swap_apply_of_ne_of_ne hva hvb]
  have hry_inv := hrow_eq s.rYes hs.hrYes_sym hryM (by rw [hs.hrYes_irrefl a, hs.hrYes_irrefl b])
  have hrn_inv := hrow_eq s.rNo hs.hrNo_sym hrnM (by rw [hs.hrNo_diag a, hs.hrNo_diag b])
  have hfn_inv : ∀ (f : Fin 12 → Nat), f a = f b → ∀ v : Fin 12, f v = f (σ v) := fun f hfab v => by
    by_cases hva : v = a; subst hva; simp [σ, hfab]
    by_cases hvb : v = b; subst hvb; simp [σ, hfab]
    simp [σ, Equiv.swap_apply_of_ne_of_ne hva hvb]
  have hcap_tb : s.cap8.testBit a.val = s.cap8.testBit b.val := by
    have := congrArg (fun n => n.testBit 0) hcapE; simpa [Nat.testBit_and, Nat.testBit_shiftRight] using this
  refine
    { hA := hs.hA, hmin2 := hs.hmin2, hr5 := hs.hr5, hbip := hs.hbip
      hrYes := fun u v huv => by rw [hry_inv u v] at huv; exact hs.hrYes (σ u) (σ v) huv
      hrNo := fun u v huv => by rw [hrn_inv u v] at huv; exact hs.hrNo (σ u) (σ v) huv
      hrYes_sym := hs.hrYes_sym, hrYes_irrefl := hs.hrYes_irrefl, hrNo_sym := hs.hrNo_sym, hrNo_diag := hs.hrNo_diag
      huYes := fun v j hvj => by rw [hfn_inv (fun x => get7 s.uYes x.val) huyE v] at hvj; exact hs.huYes (σ v) j hvj
      huNo := fun v j hvj => by rw [hfn_inv (fun x => get7 s.uNo x.val) hunE v] at hvj; exact hs.huNo (σ v) j hvj
      huLo := fun v => by rw [hfn_inv (fun x => get3 s.uLo x.val) hulE v]; exact hs.huLo (σ v)
      hrdLo := fun v => by rw [hfn_inv (fun x => get3 s.rdLo x.val) hrlE v]; exact hs.hrdLo (σ v)
      hrdHi := fun v => by rw [hfn_inv (fun x => get3 s.rdHi x.val) hrhE v]; exact hs.hrdHi (σ v)
      hrdHi_le5 := hs.hrdHi_le5
      haMask := fun v j hvj => by rw [hfn_inv (fun x => get7 s.aMask x.val) hamaE v] at hvj; exact hs.haMask (σ v) j hvj
      haMask_edge := fun v j hvj => by
        have hne_v : v ≠ a ∧ v ≠ b := ⟨fun h => by subst h; rw [hama_a, Nat.zero_testBit] at hvj; exact Bool.noConfusion hvj,
          fun h => by subst h; rw [hama_b, Nat.zero_testBit] at hvj; exact Bool.noConfusion hvj⟩
        obtain ⟨u, huj, hmem⟩ := hs.haMask_edge v j hvj
        have hne_u : u ≠ a ∧ u ≠ b := ⟨fun h => by subst h; rw [hama_a, Nat.zero_testBit] at huj; exact Bool.noConfusion huj,
          fun h => by subst h; rw [hama_b, Nat.zero_testBit] at huj; exact Bool.noConfusion huj⟩
        refine ⟨u, huj, ?_⟩; change (({vmap (σ v), vmap (σ u)} : B), cmap j) ∈ A
        rw [Equiv.swap_apply_of_ne_of_ne hne_v.1 hne_v.2, Equiv.swap_apply_of_ne_of_ne hne_u.1 hne_u.2]; exact hmem
      haNo := fun v j hvj => by rw [hfn_inv (fun x => get7 s.aNo x.val) hanoE v] at hvj; exact hs.haNo (σ v) j hvj
      haNbr := fun u v huv => by
        obtain ⟨hua, hub, hva, hvb⟩ := haNbr_zero u v huv
        change ({vmap (σ u), vmap (σ v)} : B) ∈ A.image Prod.fst
        rw [Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_of_ne_of_ne hva hvb]; exact hs.haNbr u v huv
      haNbr_aMask := fun u v huv => by
        obtain ⟨hua, hub, hva, hvb⟩ := haNbr_zero u v huv
        obtain ⟨j, hjm, hjA⟩ := hs.haNbr_aMask u v huv
        refine ⟨j, hjm, ?_⟩; change (({vmap (σ u), vmap (σ v)} : B), cmap j) ∈ A
        rw [Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_of_ne_of_ne hva hvb]; exact hjA
      haNbr_sym := hs.haNbr_sym, hacCnt_eq := hs.hacCnt_eq
      hcap8 := fun v hv => by
        have hv' : s.cap8.testBit (σ v).val = true := by
          by_cases hva : v = a; subst hva; simp [σ, ← hcap_tb, hv]
          by_cases hvb : v = b; subst hvb; simp [σ, hcap_tb, hv]
          rwa [show σ v = v from Equiv.swap_apply_of_ne_of_ne hva hvb]
        exact hs.hcap8 (σ v) hv'
      haEdges := fun e he => by
        obtain ⟨hu, hv, hc', hmem, hnb⟩ := hs.haEdges e he
        obtain ⟨hua, hub, hva, hvb⟩ := haNbr_zero ⟨e.1, hu⟩ ⟨e.2.1, hv⟩ hnb
        refine ⟨hu, hv, hc', ?_, hnb⟩
        change ({vmap (σ ⟨e.1, hu⟩), vmap (σ ⟨e.2.1, hv⟩)}, cmap ⟨e.2.2, hc'⟩) ∈ A
        rw [Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_of_ne_of_ne hva hvb]; exact hmem }

private lemma hasDupW_true_exists {s : State} {seen ww : Nat} (h : hasDupW s seen ww = true) :
    ∃ u < ww, seen.testBit u = true ∧ sameW s u ww = true := by
  have hgo : ∀ k : Nat, hasDupWGo s seen ww k = true → ∃ u < k, seen.testBit u = true ∧ sameW s u ww = true := by
    intro k; induction k with
    | zero => intro hf; exact Bool.noConfusion hf
    | succ j ih =>
      intro ht; unfold hasDupWGo at ht
      rcases Bool.or_eq_true_iff.mp ht with h1 | h2
      · rw [Bool.and_eq_true, bne_zero_and_shiftLeft] at h1
        exact ⟨j, Nat.lt_succ_self j, h1.1, h1.2⟩
      · obtain ⟨u, hu, h1, h2'⟩ := ih h2; exact ⟨u, by omega, h1, h2'⟩
  exact hgo ww h

private lemma forDown_sound {f : Nat → OpStream → Bool × OpStream} {k : Nat} {o : OpStream}
    (h : (forDown f k o).1 = true) : ∀ i < k, ∃ oi, (f i oi).1 = true := by
  induction k generalizing o with
  | zero => intro _ hi; omega
  | succ m ih =>
    unfold forDown at h; dsimp only at h
    cases hf : (f m o).1 with
    | false => rw [hf] at h; simp at h
    | true =>
      rw [hf] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      intro i hi
      by_cases him : i = m
      · subst him; exact ⟨o, hf⟩
      · exact ih h i (by omega)

private lemma forDownSeen_sound {f : Nat → Nat → OpStream → Bool × Nat × OpStream} {k : Nat} {seen0 : Nat} {o0 : OpStream}
    (h : (forDownSeen f k seen0 o0).1 = true)
    (hseen : ∀ j seen o, (f j seen o).1 = true →
      (∀ u : Nat, seen.testBit u = true → (f j seen o).2.1.testBit u = true)) :
    ∀ j < k, ∃ seen o, (f j seen o).1 = true ∧
      (∀ u : Nat, seen0.testBit u = true → seen.testBit u = true) ∧
      (∀ j' : Nat, j < j' → j' < k → ∃ seen' o', (f j' seen' o').1 = true ∧
        ∀ u : Nat, (f j' seen' o').2.1.testBit u = true → seen.testBit u = true) := by
  induction k generalizing seen0 o0 with
  | zero => intro _ hj; omega
  | succ m ih =>
    unfold forDownSeen at h; dsimp only at h
    cases hf : (f m seen0 o0).1 with
    | false => rw [hf] at h; simp at h
    | true =>
      rw [hf] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      intro j hj
      by_cases hjm : j = m
      · subst hjm
        exact ⟨seen0, o0, hf, fun _ h => h, fun _ h1 h2 => by omega⟩
      · obtain ⟨seen, o, hfj, hmon_m, hprev⟩ := ih h j (by omega)
        refine ⟨seen, o, hfj, fun u hu => hmon_m u (hseen m seen0 o0 hf u hu), fun j' hj1 hj2 => ?_⟩
        by_cases hj'm : j' = m
        · subst hj'm; exact ⟨seen0, o0, hf, hmon_m⟩
        · exact hprev j' hj1 (by omega)

private lemma getEdge_mem {es : List (Nat × Nat)} {k : Nat} {e : Nat × Nat} (h : getEdge es k = some e) : e ∈ es := by
  induction es generalizing k with
  | nil => exact nomatch h
  | cons hd tl ih =>
    cases k with
    | zero => exact Option.some.inj h ▸ List.mem_cons_self ..
    | succ m => exact List.mem_cons_of_mem _ (ih h)

-- Main soundness theorem for runPure!
set_option maxHeartbeats 1600000 in
private lemma runPure_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 7} {hc : Proper c} {A : Assign}
    {n am : Nat} {edges : List (Nat × Nat)} {inds : List Nat}
    (hn : n ≤ 12)
    (hedges_valid : ∀ p ∈ edges, p.1 < 12 ∧ p.2 < 12 ∧ (get12 am p.1).testBit p.2 = true)
    (hinds_lt : ∀ ind ∈ inds, ind < 1 <<< n)
    (hinds_cov : ∀ mk < 1 <<< n, isIndepMask n am mk = true → ∃ ind ∈ inds, (mk &&& ind) = mk)
    (fuel : Nat) :
    ∀ {s : State} {os : OpStream},
      (runPure n edges inds fuel s os).1 = true →
      amSub am s →
      ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 7 ≃ I),
        Sound hL hM hc vmap cmap A s → False := by
  induction fuel with
  | zero => intro s os h; simp [runPure] at h
  | succ f ih =>
    intro s os hok ham vmap cmap hs
    unfold runPure at hok; dsimp only at hok
    cases hpop : popOp os with
    | none => rw [hpop] at hok; simp at hok
    | some po =>
      rw [hpop] at hok; rcases po with ⟨w, os1⟩; dsimp only at hok
      set op := w &&& 0xf; set p := w >>> 4
      -- op = 0: FAIL_V
      by_cases h0 : op = 0
      · rw [if_pos (beq_iff_eq.mpr h0)] at hok
        have hsv := stepV_sound hs ham (p &&& 0xf)
        cases hst : stepV s (p &&& 0xf) with
        | none => rw [hst] at hsv; exact hsv
        | some s' => rw [hst] at hok; exact Bool.noConfusion hok
      rw [if_neg (by simp [h0])] at hok
      -- op = 1: FAIL_EDGE
      by_cases h1 : op = 1
      · rw [if_pos (beq_iff_eq.mpr h1)] at hok
        cases hge : getEdge edges p with
        | none => rw [hge] at hok; exact Bool.noConfusion hok
        | some ab =>
          rw [hge] at hok; rcases ab with ⟨a, b⟩; dsimp only at hok
          obtain ⟨ha12, hb12, hab_am⟩ := hedges_valid (a, b) (getEdge_mem hge)
          have hse := stepEdge_sound hs ham ha12 hb12 (hs.hrYes ⟨a, ha12⟩ ⟨b, hb12⟩ (ham ⟨a, ha12⟩ ⟨b, hb12⟩ hab_am))
          cases hst : stepEdge s a b with
          | none => rw [hst] at hse; exact hse
          | some s' => rw [hst] at hok; exact Bool.noConfusion hok
      rw [if_neg (by simp [h1])] at hok
      -- op = 2: FAIL_SUM
      by_cases h2 : op = 2
      · rw [if_pos (beq_iff_eq.mpr h2)] at hok
        exact checkSumFail_sound hs hok
      rw [if_neg (by simp [h2])] at hok
      -- op = 3: FAIL_ALPHA
      by_cases h3 : op = 3
      · rw [if_pos (beq_iff_eq.mpr h3)] at hok
        have hsa := stepAlpha_sound hn hinds_lt hinds_cov hs ham false
        cases hst : stepAlpha n inds false s with
        | none => rw [hst] at hsa; exact hsa
        | some s' => rw [hst] at hok; exact Bool.noConfusion hok
      rw [if_neg (by simp [h3])] at hok
      -- op = 4: FAIL_AE
      by_cases h4 : op = 4
      · rw [if_pos (beq_iff_eq.mpr h4)] at hok
        have hae := stepAE_sound hs ham (p >>> 5) ((p >>> 4) &&& 1) (p &&& 0xf)
        cases hst : stepAE s (p >>> 5) ((p >>> 4) &&& 1) (p &&& 0xf) with
        | none => rw [hst] at hae; exact hae
        | some s' => rw [hst] at hok; exact Bool.noConfusion hok
      rw [if_neg (by simp [h4])] at hok
      -- op = 5: DED_V
      by_cases h5 : op = 5
      · rw [if_pos (beq_iff_eq.mpr h5)] at hok
        have hsv := stepV_sound hs ham (p &&& 0xf)
        cases hst : stepV s (p &&& 0xf) with
        | none => rw [hst] at hsv; exact hsv
        | some s' =>
          rw [hst] at hsv hok
          exact ih hok hsv.2 vmap cmap hsv.1
      rw [if_neg (by simp [h5])] at hok
      -- op = 6: DED_EDGE
      by_cases h6 : op = 6
      · rw [if_pos (beq_iff_eq.mpr h6)] at hok
        cases hge : getEdge edges p with
        | none => rw [hge] at hok; exact Bool.noConfusion hok
        | some ab =>
          rw [hge] at hok; rcases ab with ⟨a, b⟩; dsimp only at hok
          obtain ⟨ha12, hb12, hab_am⟩ := hedges_valid (a, b) (getEdge_mem hge)
          have hse := stepEdge_sound hs ham ha12 hb12 (hs.hrYes ⟨a, ha12⟩ ⟨b, hb12⟩ (ham ⟨a, ha12⟩ ⟨b, hb12⟩ hab_am))
          cases hst : stepEdge s a b with
          | none => rw [hst] at hse; exact hse
          | some s' => rw [hst] at hse hok; exact ih hok hse.2 vmap cmap hse.1
      rw [if_neg (by simp [h6])] at hok
      -- op = 7: DED_C3 (from HasBipS5!)
      by_cases h7 : op = 7
      · rw [if_pos (beq_iff_eq.mpr h7)] at hok
        set a := p &&& 0xf; set b := (p >>> 4) &&& 0xf; set d := (p >>> 8) &&& 0xf
        by_cases hbad7 : (a >= 12 || b >= 12 || d >= 12 || get3 s.rdLo a < 5 || get3 s.rdLo b < 5 || (get12 s.rYes a &&& (1 <<< b)) == 0) = true
        · rw [if_pos hbad7] at hok; exact Bool.noConfusion hok
        rw [if_neg hbad7] at hok
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le, not_lt] at hbad7
        obtain ⟨⟨⟨⟨⟨ha12, hb12⟩, hd12⟩, hra5⟩, hrb5⟩, hrab⟩ := hbad7
        let af : Fin 12 := ⟨a, ha12⟩; let bf : Fin 12 := ⟨b, hb12⟩; let df : Fin 12 := ⟨d, hd12⟩
        have habR : ({vmap af, vmap bf} : B) ∈ remaining M A :=
          hs.hrYes af bf (by have := bne_zero_and_shiftLeft (get12 s.rYes a) b; rw [← this]; simp [hrab])
        have ha5 : rdeg M A (vmap af) = 5 := by have := hs.hrdLo af; have := hs.hr5 (vmap af); dsimp only [af] at *; omega
        have hb5 : rdeg M A (vmap bf) = 5 := by have := hs.hrdLo bf; have := hs.hr5 (vmap bf); dsimp only [bf] at *; omega
        obtain ⟨side, hside⟩ := hs.hbip
        have hno_tri : rdeg M A (vmap df) = 5 → ({vmap af, vmap df} : B) ∈ remaining M A → ({vmap bf, vmap df} : B) ∈ remaining M A → False := by
          intro hd5 hadR hbdR
          have h1 := hside (vmap af) (vmap bf) ha5 hb5 habR
          have h2 := hside (vmap af) (vmap df) ha5 hd5 hadR
          have h3 := hside (vmap bf) (vmap df) hb5 hd5 hbdR
          cases hsa : side (vmap af) <;> cases hsb : side (vmap bf) <;> cases hsd : side (vmap df) <;> simp_all
        by_cases hboth : ((get12 s.rYes a &&& (1 <<< d)) != 0 && (get12 s.rYes b &&& (1 <<< d)) != 0) = true
        · rw [if_pos hboth] at hok
          rw [Bool.and_eq_true, bne_zero_and_shiftLeft, bne_zero_and_shiftLeft] at hboth
          have hadR := hs.hrYes af df hboth.1; have hbdR := hs.hrYes bf df hboth.2
          have hd_le4 : rdeg M A (vmap df) ≤ 4 := by
            have := hs.hr5 (vmap df); by_contra hgt; exact hno_tri (by omega) hadR hbdR
          by_cases hd5' : get3 s.rdLo d ≥ 5
          · have := hs.hrdLo df; dsimp only [df] at *; omega
          · rw [if_neg hd5'] at hok
            exact ih hok ham vmap cmap (hs.setRdHi_raw (a := df) (by omega) (le_min (hs.hrdHi df) hd_le4))
        · rw [if_neg hboth] at hok
          by_cases had : (get3 s.rdLo d >= 5 && (get12 s.rYes a &&& (1 <<< d)) != 0) = true
          · rw [if_pos had] at hok
            rw [Bool.and_eq_true, decide_eq_true_eq, bne_zero_and_shiftLeft] at had
            have hd5 : rdeg M A (vmap df) = 5 := by have := hs.hrdLo df; have := hs.hr5 (vmap df); dsimp only [df] at *; omega
            exact ih hok ham vmap cmap (hs.orRNo_sound (a := bf) (b := df) fun hbdR => hno_tri hd5 (hs.hrYes af df had.2) hbdR)
          · rw [if_neg had] at hok
            by_cases hbd : (get3 s.rdLo d >= 5 && (get12 s.rYes b &&& (1 <<< d)) != 0) = true
            · rw [if_pos hbd] at hok
              rw [Bool.and_eq_true, decide_eq_true_eq, bne_zero_and_shiftLeft] at hbd
              have hd5 : rdeg M A (vmap df) = 5 := by have := hs.hrdLo df; have := hs.hr5 (vmap df); dsimp only [df] at *; omega
              exact ih hok ham vmap cmap (hs.orRNo_sound (a := af) (b := df) fun hadR => hno_tri hd5 hadR (hs.hrYes bf df hbd.2))
            · rw [if_neg hbd] at hok; exact Bool.noConfusion hok
      rw [if_neg (by simp [h7])] at hok
      -- op = 8: DED_EAGER
      by_cases h8 : op = 8
      · rw [if_pos (beq_iff_eq.mpr h8)] at hok
        set v := p &&& 0xf; set col := (p >>> 4) &&& 7
        cases hce : checkEagerOne s v col with
        | false => rw [hce] at hok; simp at hok
        | true =>
          rw [hce] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          obtain ⟨hv12, hc7, hnot_pc⟩ := checkEagerOne_sound hs hce
          exact ih hok ham vmap cmap (hs.orANo_sound (a := ⟨v, hv12⟩) fun l hl => by
            rw [testBit_one_shiftLeft] at hl; rw [show l = ⟨col, hc7⟩ from Fin.ext (of_decide_eq_true hl).symm]; exact hnot_pc)
      rw [if_neg (by simp [h8])] at hok
      -- op = 9: DED_AE
      by_cases h9 : op = 9
      · rw [if_pos (beq_iff_eq.mpr h9)] at hok
        have hae := stepAE_sound hs ham (p >>> 5) ((p >>> 4) &&& 1) (p &&& 0xf)
        cases hst : stepAE s (p >>> 5) ((p >>> 4) &&& 1) (p &&& 0xf) with
        | none => rw [hst] at hae; exact hae
        | some s' => rw [hst] at hae hok; exact ih hok hae.2 vmap cmap hae.1
      rw [if_neg (by simp [h9])] at hok
      -- op = 10: DED_CAP8
      by_cases h10 : op = 10
      · rw [if_pos (beq_iff_eq.mpr h10)] at hok
        by_cases h5' : popc12 (mkMustD9 s) = 5
        · rw [if_pos (beq_iff_eq.mpr h5')] at hok
          exact ih hok ham vmap cmap (mkMustD9_cap8_sound hs h5')
        · rw [if_neg (by simp [h5'])] at hok; exact Bool.noConfusion hok
      rw [if_neg (by simp [h10])] at hok
      -- op = 11: DED_ALPHA
      by_cases h11 : op = 11
      · rw [if_pos (beq_iff_eq.mpr h11)] at hok
        have hsa := stepAlpha_sound hn hinds_lt hinds_cov hs ham true
        cases hst : stepAlpha n inds true s with
        | none => rw [hst] at hsa; exact hsa
        | some s' => rw [hst] at hsa hok; exact ih hok hsa.2 vmap cmap hsa.1
      rw [if_neg (by simp [h11])] at hok
      -- op = 12: BR_A (branch on A-edge from v in color cmask, with sameW dedup!)
      by_cases h12 : op = 12
      · rw [if_pos (beq_iff_eq.mpr h12)] at hok
        set v := p &&& 0xf; set cmask := (p >>> 4) &&& 0x7f
        by_cases hv12 : v >= 12
        · rw [if_pos hv12] at hok; exact Bool.noConfusion hok
        rw [if_neg hv12] at hok
        let vf : Fin 12 := ⟨v, by omega⟩
        set uy := max (popc7 (get7 s.uYes v)) (get3 s.uLo v)
        set need := if 2 * uy + get3 s.rdLo v > 11 then 2 * uy + get3 s.rdLo v - 11 else 0
        set acv := get3 s.acCnt v
        set av := (0x7f - (get7 s.uNo v ||| get7 s.aMask v ||| get7 s.aNo v)) &&& 0x7f
        by_cases hbad12 : (acv >= need || (cmask &&& av) != cmask) = true
        · rw [if_pos hbad12] at hok; exact Bool.noConfusion hok
        rw [if_neg hbad12] at hok
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_le, not_not] at hbad12
        obtain ⟨hac_lt, hcm_sub⟩ := hbad12
        have hneed_le_ac : need ≤ ac A (vmap vf) := by
          have huy_le : uy ≤ (used c A (vmap vf)).card := max_le (hs.uy_le_used vf) (hs.huLo vf)
          have hrd_le : get3 s.rdLo v ≤ rdeg M A (vmap vf) := hs.hrdLo vf
          have hac_ge := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap vf)
          dsimp only [need]; split_ifs <;> omega
        have hav_ge : need - acv ≤ popc7 av := by
          have := hs.ac_le_acCnt_add_avACnt vf; dsimp only [av, acv, vf] at *; omega
        by_cases hlt_av : popc7 av < need - acv
        · omega
        rw [if_neg hlt_av] at hok
        by_cases hle_cm : popc7 cmask ≤ popc7 av - (need - acv)
        · rw [if_pos hle_cm] at hok; exact Bool.noConfusion hok
        rw [if_neg hle_cm] at hok
        -- Pigeonhole on av: there are >= need - acv real A-colors in av, and |cmask| + (need - acv) > |av|,
        -- so some real A-color cf of vf lies in cmask!
        have hcm_lt128 : cmask < 128 := and_lt_128 (by decide)
        have hav_lt128 : av < 128 := and_lt_128 (by decide)
        have hor_lt128 : (get7 s.uNo v ||| get7 s.aMask v ||| get7 s.aNo v) < 128 :=
          or_lt_128 (or_lt_128 (get7_lt _ _) (get7_lt _ _)) (get7_lt _ _)
        have hand_av : av = 0x7f - (get7 s.uNo v ||| get7 s.aMask v ||| get7 s.aNo v) := by
          have : ∀ x : Fin 128, x.val &&& 0x7f = x.val := by decide
          exact this ⟨0x7f - (get7 s.uNo v ||| get7 s.aMask v ||| get7 s.aNo v), by omega⟩
        let S_av : Finset (Fin 7) := univ.filter fun j => av.testBit j.val = true
        let S_cm : Finset (Fin 7) := univ.filter fun j => cmask.testBit j.val = true
        let S_real : Finset (Fin 7) := univ.filter fun j => cmap j ∈ pc A (vmap vf) ∧ (get7 s.aMask v).testBit j.val = false
        have hcm_sub_av : S_cm ⊆ S_av := fun j hj =>
          mem_filter.mpr ⟨mem_univ _, (mask_sub_iff.mp hcm_sub) j.val (mem_filter.mp hj).2⟩
        have hreal_sub_av : S_real ⊆ S_av := fun j hj => by
          rcases mem_filter.mp hj with ⟨_, hpc, hm_f⟩
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [hand_av, testBit_compl7 hor_lt128 j.isLt, Nat.testBit_or, Nat.testBit_or]
          have h1 : (get7 s.uNo v).testBit j.val = false := by
            cases hb : (get7 s.uNo v).testBit j.val; rfl; exact (hs.huNo vf j hb (mem_union_right _ hpc)).elim
          have h3 : (get7 s.aNo v).testBit j.val = false := by
            cases hb : (get7 s.aNo v).testBit j.val; rfl; exact (hs.haNo vf j hb hpc).elim
          simp [h1, hm_f, h3]
        have hreal_card : need - acv ≤ S_real.card := by
          let S_known : Finset (Fin 7) := univ.filter fun j => (get7 s.aMask v).testBit j.val = true
          have hsub_all : (univ.filter fun j : Fin 7 => cmap j ∈ pc A (vmap vf)) ⊆ S_known ∪ S_real := by
            intro j hj; by_cases hm : (get7 s.aMask v).testBit j.val = true
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hm⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2, Bool.eq_false_iff.mpr hm⟩)
          have hca : (univ.filter fun j : Fin 7 => cmap j ∈ pc A (vmap vf)).card = ac A (vmap vf) := by
            rw [← pc_card_eq_ac hs.hA (vmap vf), ← card_image_of_injective _ cmap.injective]
            congr 1; ext col; simp only [mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨j, hj, hje⟩ => hje ▸ hj, fun hc' => ⟨cmap.symm col, by simpa using hc', cmap.apply_symm_apply col⟩⟩
          have hck : S_known.card = acv := by rw [← popc7_eq_card (get7_lt _ _), ← hs.hacCnt_eq vf]
          have hle := (card_le_card hsub_all).trans (card_union_le S_known S_real)
          omega
        have hex_col : (S_cm ∩ S_real).Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          have hdj : Disjoint S_cm S_real := disjoint_iff_inter_eq_empty.mpr hemp
          have hle := card_le_card (union_subset hcm_sub_av hreal_sub_av)
          rw [card_union_of_disjoint hdj, ← popc7_eq_card hcm_lt128, ← popc7_eq_card hav_lt128] at hle
          omega
        obtain ⟨cf, hcf_int⟩ := hex_col
        obtain ⟨hcf_cm, hcf_real⟩ := mem_inter.mp hcf_int
        have hcf_cm_bit : cmask.testBit cf.val = true := (mem_filter.mp hcf_cm).2
        have ⟨hcf_pc, hcf_am_f⟩ := (mem_filter.mp hcf_real).2
        -- Get the partner vertex wf of vf in color cf!
        obtain ⟨e, heA, hve, hec⟩ := mem_pc.mp hcf_pc
        obtain ⟨x, hxv, hex⟩ := ends (pair2 (hs.hA.1 e heA).1) hve
        let wf : Fin 12 := vmap.symm x
        have hvwA : (({vmap vf, vmap wf} : B), cmap cf) ∈ A := by
          have heq : e = ({vmap vf, vmap wf}, cmap cf) := Prod.ext (by rw [hex, vmap.apply_symm_apply]) hec
          rw [← heq]; exact heA
        have hvw_ne : wf ≠ vf := fun h => hxv (by rw [← vmap.apply_symm_apply x]; exact congrArg vmap h)
        -- Extract the inner forDownSeen result for k = 6 - cf.val!
        obtain ⟨ok_o, hinner⟩ := forDown_sound hok (6 - cf.val) (by omega)
        have h6sub : 6 - (6 - cf.val) = cf.val := by omega
        rw [h6sub] at hinner
        have hcm_nz : ((cmask &&& (1 <<< cf.val)) == 0) = false := by
          have := bne_zero_and_shiftLeft cmask cf.val; rw [hcf_cm_bit] at this; simp_all
        rw [hcm_nz] at hinner; simp only [Bool.false_eq_true, ↓reduceIte] at hinner
        -- Now run the 15-line forDownSeen invariant!
        have h3_v : ((get7 s.aMask v ||| get7 s.aNo v ||| get7 s.uNo v) &&& (1 <<< cf.val)) = 0 := by
          have htb_av : av.testBit cf.val = true := (mem_filter.mp (hcm_sub_av hcf_cm)).2
          rw [hand_av, testBit_compl7 hor_lt128 cf.isLt, Bool.not_eq_true', Nat.testBit_or, Nat.testBit_or] at htb_av
          have htb_or : (get7 s.aMask v ||| get7 s.aNo v ||| get7 s.uNo v).testBit cf.val = false := by
            rw [Nat.testBit_or, Nat.testBit_or]
            cases h_u : (get7 s.uNo v).testBit cf.val <;> cases h_m : (get7 s.aMask v).testBit cf.val <;>
              cases h_a : (get7 s.aNo v).testBit cf.val <;> simp_all
          have := bne_zero_and_shiftLeft (get7 s.aMask v ||| get7 s.aNo v ||| get7 s.uNo v) cf.val
          rw [htb_or] at this; exact of_not_not (by simpa [bne_iff_ne] using this)
        let Ran (u : Nat) : Prop := ∃ t o1, addAEdge s v u cf.val = some t ∧ (runPure n edges inds f t o1).1 = true
        have hfds : ∀ (k : Nat) (hk : k ≤ 12) (seen0 : Nat) (o0 : OpStream),
            (forDownSeen (fun j seen o0 =>
              let ww := 11 - j
              if ww == v || ((get12 s.rYes v ||| get12 s.aNbr v) &&& (1 <<< ww)) != 0 ||
                 ((get7 s.aMask ww ||| get7 s.aNo ww ||| get7 s.uNo ww) &&& (1 <<< cf.val)) != 0 ||
                 hasDupW s seen ww then (true, seen, o0)
              else
                let seen' := seen ||| (1 <<< ww)
                match addAEdge s v ww cf.val with
                | none => (true, seen', o0)
                | some t => let (ok, o1) := runPure n edges inds f t o0; (ok, seen', o1)) k seen0 o0).1 = true →
            (∀ u : Nat, seen0.testBit u = true → u < 12 - k ∧ Ran u) →
            ∀ w' : Nat, 12 - k ≤ w' → w' < 12 →
              w' ≠ v →
              ((get12 s.rYes v ||| get12 s.aNbr v) &&& (1 <<< w')) = 0 →
              ((get7 s.aMask w' ||| get7 s.aNo w' ||| get7 s.uNo w') &&& (1 <<< cf.val)) = 0 →
              Ran w' ∨ ∃ u < w', sameW s u w' = true ∧ Ran u := by
          intro k; induction k with
          | zero => intro _ _ _ _ _ w' h1 h2; omega
          | succ m ih =>
            intro hk seen0 o0 hrun hinv w' hw1 hw2 hnev h1w h2w
            unfold forDownSeen at hrun; dsimp only at hrun
            set ww := 11 - m
            have hww_eq : ww = 12 - (m + 1) := by dsimp only [ww]; omega
            by_cases hsk : (ww == v || ((get12 s.rYes v ||| get12 s.aNbr v) &&& (1 <<< ww)) != 0 ||
                ((get7 s.aMask ww ||| get7 s.aNo ww ||| get7 s.uNo ww) &&& (1 <<< cf.val)) != 0 ||
                hasDupW s seen0 ww) = true
            · rw [if_pos hsk] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
              by_cases hweq : w' = ww
              · subst hweq
                simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hsk
                have hdup : hasDupW s seen0 ww = true := by
                  rcases hsk with ((h1' | h2') | h3') | h4'
                  · exact (hnev h1').elim
                  · exact (h2' h1w).elim
                  · exact (h3' h2w).elim
                  · exact h4'
                obtain ⟨u, hu_lt, hu_seen, hsame⟩ := hasDupW_true_exists hdup
                exact Or.inr ⟨u, hu_lt, hsame, (hinv u hu_seen).2⟩
              · exact ih (by omega) seen0 o0 hrun (fun u hu => ⟨by have := (hinv u hu).1; omega, (hinv u hu).2⟩) w' (by omega) hw2 hnev h1w h2w
            · rw [if_neg hsk] at hrun
              simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_not] at hsk
              have hadd_ww : ∃ t, addAEdge s v ww cf.val = some t := by
                unfold addAEdge; dsimp only
                rw [if_neg (by simp [Ne.symm hsk.1.1.1, hsk.1.1.2]), if_neg (by simp [h3_v, hsk.1.2])]
                exact ⟨_, rfl⟩
              obtain ⟨t, ht⟩ := hadd_ww
              rw [ht] at hrun; dsimp only at hrun
              cases hok_t : (runPure n edges inds f t o0).1 with
              | false => rw [hok_t] at hrun; simp at hrun
              | true =>
                rw [hok_t] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
                have hran_ww : Ran ww := ⟨t, o0, ht, hok_t⟩
                by_cases hweq : w' = ww
                · subst hweq; exact Or.inl hran_ww
                · refine ih (by omega) (seen0 ||| (1 <<< ww)) _ hrun (fun u hu => ?_) w' (by omega) hw2 hnev h1w h2w
                  rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hu
                  rcases hu with hu0 | huw
                  · exact ⟨by have := (hinv u hu0).1; omega, (hinv u hu0).2⟩
                  · subst huw; exact ⟨by omega, hran_ww⟩
        have h1' : ((get12 s.rYes v ||| get12 s.aNbr v) &&& (1 <<< wf.val)) = 0 := by
          have htb : (get12 s.rYes v ||| get12 s.aNbr v).testBit wf.val = false := by
            rw [Nat.testBit_or]
            have ha : (get12 s.rYes v).testBit wf.val = false := by
              cases hb : (get12 s.rYes v).testBit wf.val; rfl
              exact ((mem_sdiff.mp (hs.hrYes vf wf hb)).2 (mem_image.mpr ⟨_, hvwA, rfl⟩)).elim
            have hb' : (get12 s.aNbr v).testBit wf.val = false := by
              cases hb : (get12 s.aNbr v).testBit wf.val; rfl
              obtain ⟨k', hk'm, hk'A⟩ := hs.haNbr_aMask vf wf hb
              by_cases hkc : k' = cf
              · subst hkc; rw [hk'm] at hcf_am_f; exact Bool.noConfusion hcf_am_f
              · exact ((hs.hA.2 _ hk'A _ hvwA (fun h => hkc (cmap.injective (congrArg Prod.snd h)))).1 rfl).elim
            simp [ha, hb']
          have := bne_zero_and_shiftLeft (get12 s.rYes v ||| get12 s.aNbr v) wf.val
          rw [htb] at this; exact of_not_not (by simpa [bne_iff_ne] using this)
        have h2' : ((get7 s.aMask wf.val ||| get7 s.aNo wf.val ||| get7 s.uNo wf.val) &&& (1 <<< cf.val)) = 0 := by
          have hpc_w : cmap cf ∈ pc A (vmap wf) := mem_pc.mpr ⟨_, hvwA, by simp, rfl⟩
          have htb : (get7 s.aMask wf.val ||| get7 s.aNo wf.val ||| get7 s.uNo wf.val).testBit cf.val = false := by
            rw [Nat.testBit_or, Nat.testBit_or]
            have h2a : (get7 s.aMask wf.val).testBit cf.val = false := by
              cases hb : (get7 s.aMask wf.val).testBit cf.val; rfl
              obtain ⟨u, hum, huA⟩ := hs.haMask_edge wf cf hb
              have hu_eq : vmap u = vmap vf := by
                by_contra hne_u
                have hne_p : ({vmap wf, vmap u} : B) ≠ ({vmap vf, vmap wf} : B) := by
                  intro h; have : vmap u ∈ ({vmap vf, vmap wf} : B) := h ▸ by simp
                  simp only [mem_insert, mem_singleton] at this
                  rcases this with h1a | h2a; exact hne_u h1a; exact mem_pair_ne (hs.hA.1 _ huA).1 h2a.symm
                exact disjoint_left.mp ((hs.hA.2 _ huA _ hvwA (fun h => hne_p (congrArg Prod.fst h))).2 rfl) (by simp : vmap wf ∈ _) (by simp)
              have huf : u = vf := vmap.injective hu_eq; subst huf
              rw [hum] at hcf_am_f; exact Bool.noConfusion hcf_am_f
            have h2b : (get7 s.aNo wf.val).testBit cf.val = false := by
              cases hb : (get7 s.aNo wf.val).testBit cf.val; rfl; exact (hs.haNo wf cf hb hpc_w).elim
            have h2c : (get7 s.uNo wf.val).testBit cf.val = false := by
              cases hb : (get7 s.uNo wf.val).testBit cf.val; rfl; exact (hs.huNo wf cf hb (mem_union_right _ hpc_w)).elim
            simp [h2a, h2b, h2c]
          have := bne_zero_and_shiftLeft (get7 s.aMask wf.val ||| get7 s.aNo wf.val ||| get7 s.uNo wf.val) cf.val
          rw [htb] at this; exact of_not_not (by simpa [bne_iff_ne] using this)
        have hres := hfds 12 le_rfl 0 ok_o hinner (fun _ h => by simp at h) wf.val (by omega) wf.isLt
          (fun h => hvw_ne (Fin.ext h)) h1' h2'
        rcases hres with ⟨t, o1, hadd_eq, hrun_t⟩ | ⟨u, hu_lt, hsame_u, t, o1, hadd_u, hrun_t⟩
        · have ham_t : amSub am t := fun x y hxy => by rw [addAEdge_rYes hadd_eq]; exact ham x y hxy
          exact ih hrun_t ham_t vmap cmap (hs.addAEdge_sound hvwA hadd_eq)
        · have hu12 : u < 12 := by omega
          let uf : Fin 12 := ⟨u, hu12⟩
          have huv_ne : uf ≠ vf := by
            intro heq; have hvu : u = v := congrArg Fin.val heq
            rw [hvu] at hadd_u; unfold addAEdge at hadd_u; simp at hadd_u
          have hs' := hs.swap_sameW (a := uf) (b := wf) hsame_u
          let vmap' : Fin 12 ≃ V := (Equiv.swap uf wf).trans vmap
          have hvwA' : (({vmap' vf, vmap' uf} : B), cmap cf) ∈ A := by
            have hfv : vmap' vf = vmap vf := by
              dsimp only [vmap']; rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne huv_ne.symm hvw_ne.symm]
            have hfu : vmap' uf = vmap wf := by
              dsimp only [vmap']; rw [Equiv.trans_apply, Equiv.swap_apply_left]
            rw [hfv, hfu]; exact hvwA
          have ham_t : amSub am t := fun x y hxy => by rw [addAEdge_rYes hadd_u]; exact ham x y hxy
          exact ih hrun_t ham_t vmap' cmap (hs'.addAEdge_sound hvwA' hadd_u)
      rw [if_neg (by simp [h12])] at hok
      -- op = 13: SPLIT_U
      by_cases h13 : op = 13
      · rw [if_pos (beq_iff_eq.mpr h13)] at hok
        set v := p &&& 0xf; set col := (p >>> 4) &&& 7
        by_cases hbad13 : (v >= 12 || col >= 7) = true
        · rw [if_pos hbad13] at hok; exact Bool.noConfusion hok
        rw [if_neg hbad13] at hok
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad13
        let vf : Fin 12 := ⟨v, hbad13.1⟩; let cf : Fin 7 := ⟨col, hbad13.2⟩
        cases hok1 : (runPure n edges inds f { s with uYes := or7 s.uYes v (1 <<< col) } os1).1 with
        | false => rw [hok1] at hok; simp at hok
        | true =>
          rw [hok1] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hmem : cmap cf ∈ used c A (vmap vf)
          · exact ih hok1 ham vmap cmap (hs.orUYes_sound (a := vf) fun l hl => by
              rw [testBit_one_shiftLeft] at hl; rw [show l = cf from Fin.ext (of_decide_eq_true hl).symm]; exact hmem)
          · exact ih hok ham vmap cmap (hs.orUNo_sound (a := vf) fun l hl => by
              rw [testBit_one_shiftLeft] at hl; rw [show l = cf from Fin.ext (of_decide_eq_true hl).symm]; exact hmem)
      rw [if_neg (by simp [h13])] at hok
      exact Bool.noConfusion hok

-- ============================================================
-- Section 9: initState_sound, aut/color relabelling, refute_graph20, main
-- ============================================================

private lemma mkDiagGo_spec :
    ∀ (k : Nat) (hk : k ≤ 12) (acc : Nat),
      (∀ u v : Fin 12, k ≤ u.val → (get12 acc u.val).testBit v.val = decide (u.val = v.val)) →
      (∀ u v : Fin 12, u.val < k → (get12 acc u.val).testBit v.val = false) →
      ∀ u v : Fin 12, (get12 (mkDiagGo k acc) u.val).testBit v.val = decide (u.val = v.val) := by
  intro k; induction k with
  | zero => intro _ acc h1 _ u v; exact h1 u v (Nat.zero_le _)
  | succ j ih =>
    intro hk acc h1 h2
    unfold mkDiagGo
    refine ih (by omega) _ (fun u v hu => ?_) (fun u v hu => ?_)
    · simp only [testBit_get12, v.isLt, ↓reduceIte]
      rw [Nat.testBit_or, testBit_one_shiftLeft]
      have hacc : acc.testBit (u.val * 12 + v.val) = (get12 acc u.val).testBit v.val := by simp [testBit_get12, v.isLt]
      rw [hacc]
      by_cases huj : u.val = j
      · rw [h2 u v (by omega), Bool.false_or, huj]
        have : j * 12 + j = j * 12 + v.val ↔ j = v.val := by omega
        simp [this]
      · rw [h1 u v (by omega)]
        have : j * 12 + j ≠ u.val * 12 + v.val := by
          have := u.isLt; have := v.isLt; omega
        simp [this]
    · simp only [testBit_get12, v.isLt, ↓reduceIte]
      rw [Nat.testBit_or, testBit_one_shiftLeft]
      have hacc : acc.testBit (u.val * 12 + v.val) = (get12 acc u.val).testBit v.val := by simp [testBit_get12, v.isLt]
      rw [hacc, h2 u v (by omega)]
      have : j * 12 + j ≠ u.val * 12 + v.val := by
        have := u.isLt; have := v.isLt; omega
      simp [this]

private lemma mkS5Go_spec (uMin : Nat) (hu8 : uMin < 8) :
    ∀ (k : Nat) (hk : k ≤ 12) (rd ul : Nat),
      (∀ v : Fin 12, get3 rd v.val = if k ≤ v.val ∧ v.val < 0 then 5 else get3 rd v.val) →
      (∀ v : Fin 12, k ≤ v.val → get3 rd v.val = get3 rd v.val) →
      let p := mkS5Go uMin k rd ul
      (∀ v : Fin 12, get3 p.1 v.val = if v.val < k then 5 else get3 rd v.val) ∧
      (∀ v : Fin 12, get3 p.2 v.val = if v.val < k then uMin else get3 ul v.val) := by
  have hand7_5 : 5 &&& 7 = 5 := by decide
  have hand7_u : uMin &&& 7 = uMin := by
    have : ∀ x : Fin 8, x.val &&& 7 = x.val := by decide
    exact this ⟨uMin, hu8⟩
  intro k; induction k with
  | zero => intro _ rd ul _ _; simp [mkS5Go]
  | succ j ih =>
    intro hk rd ul _ _
    unfold mkS5Go
    obtain ⟨h1, h2⟩ := ih (by omega) (set3 rd j 5) (set3 ul j uMin) (fun _ => by simp) (fun _ _ => rfl)
    refine ⟨fun v => ?_, fun v => ?_⟩
    · rw [h1 v]
      by_cases hvj : v.val < j
      · rw [if_pos hvj, if_pos (by omega)]
      · rw [if_neg hvj, get3_set3 (by omega : j < 12) v.isLt]
        by_cases hveq : v.val = j
        · rw [if_pos hveq, if_pos (by omega), hand7_5]
        · rw [if_neg hveq, if_neg (by omega)]
    · rw [h2 v]
      by_cases hvj : v.val < j
      · rw [if_pos hvj, if_pos (by omega)]
      · rw [if_neg hvj, get3_set3 (by omega : j < 12) v.isLt]
        by_cases hveq : v.val = j
        · rw [if_pos hveq, if_pos (by omega), hand7_u]
        · rw [if_neg hveq, if_neg (by omega)]

private lemma mkHi5Go_spec :
    ∀ (k : Nat) (hk : k ≤ 12) (acc : Nat),
      (∀ v : Fin 12, k ≤ v.val → get3 acc v.val = 5) →
      ∀ v : Fin 12, get3 (mkHi5Go k acc) v.val = 5 := by
  have hand7_5 : 5 &&& 7 = 5 := by decide
  intro k; induction k with
  | zero => intro _ acc h v; exact h v (Nat.zero_le _)
  | succ j ih =>
    intro hk acc h
    unfold mkHi5Go
    refine ih (by omega) (set3 acc j 5) fun v hv => ?_
    rw [get3_set3 (by omega : j < 12) v.isLt]
    by_cases hvj : v.val = j
    · rw [if_pos hvj, hand7_5]
    · rw [if_neg hvj]; exact h v (by omega)

private lemma perm_of_checkPerm12 {s am rep v : Nat} {p : List Nat}
    (hs12 : s ≤ 12) (hchk : checkPerm12 s am rep v p = true) :
    ∃ π : Equiv.Perm (Fin 12),
      (∀ i : Fin 12, (π i).val = p.getD i.val 99) ∧
      (∀ (hv : v < 12), (π ⟨v, hv⟩).val = rep) ∧
      (∀ i : Fin 12, i.val < s → (π i).val < s) ∧
      (∀ u w : Fin 12, (get12 am u.val).testBit w.val = (get12 am (π u).val).testBit (π w).val) := by
  unfold checkPerm12 at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.any_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hlen, hlt12⟩, hsurj⟩, hrep⟩, hs_pres⟩, hadj⟩ := hchk
  let f : Fin 12 → Fin 12 := fun i => ⟨p.getD i.val 99, hlt12 i.val i.isLt⟩
  have hf_surj : Function.Surjective f := fun y => by
    obtain ⟨x, hx_mem, hxy⟩ := hsurj y.val y.isLt
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hx_mem
    have hi12 : i < 12 := by omega
    refine ⟨⟨i, hi12⟩, Fin.ext ?_⟩
    dsimp only [f]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some, hi_eq, hxy]
  let π : Equiv.Perm (Fin 12) := Equiv.ofBijective f (Finite.injective_iff_surjective.mpr hf_surj |> fun hinj => ⟨hinj, hf_surj⟩)
  have hπ_val : ∀ i : Fin 12, (π i).val = p.getD i.val 99 := fun _ => rfl
  have hget0 : ∀ i : Fin 12, p.getD i.val 0 = p.getD i.val 99 := fun i => by
    have hi : i.val < p.length := by omega
    simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨π, hπ_val, fun hv => hrep, fun i hi => hs_pres i.val hi, fun u w => ?_⟩
  have h1 := hadj u.val u.isLt w.val w.isLt
  rw [bne_zero_and_shiftLeft, bne_zero_and_shiftLeft, hget0 u, hget0 w] at h1
  exact h1

private lemma checkIndsCovGo_spec {n am : Nat} {inds : List Nat} :
    ∀ k : Nat, checkIndsCovGo n am inds k = true →
      ∀ mk < k, isIndepMask n am mk = true → ∃ ind ∈ inds, (mk &&& ind) = mk := by
  intro k; induction k with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro h mk hmk hind
    simp only [checkIndsCovGo, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at h
    by_cases hmeq : mk = m
    · subst hmeq
      rcases h.1 with hno | hex
      · rw [hind] at hno; exact Bool.noConfusion hno
      · exact hex
    · exact ih h.2 mk (by omega) hind

private def GraphRefuted (gi : Nat) : Prop :=
  ∀ v0 ∈ (getAut20 gi).1, ∀ f0 ∈ ([31, 15, 7, 3] : List Nat),
    ∃ cnt ws, checkStream20 gi v0 f0 cnt ws = true

private lemma refute_graph20 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D)
    (hr5 : ∀ v, rdeg M A v ≤ 5) (hbip : HasBipS5 (remaining M A))
    {gi : Nat} (hgi54 : gi < 54) (hgi20 : gi ∈ gBucket0 ++ gBucket1 ++ gBucket2 ++ gBucket3)
    (href : GraphRefuted gi)
    (σ : Equiv.Perm V)
    (hemb : ∀ u v : V, ({u, v} : B) ∈ graphOfEdges (getGraph54 gi).2.2.2 → ({σ u, σ v} : B) ∈ remaining M A) :
    False := by
  have hmin : ∀ D, Valid c D → phi M A ≤ phi M D := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  have hgt := graph54_table_spec hgi54
  have hinds_ok := List.all_eq_true.mp t_inds20 gi hgi20
  have hauts_ok := List.all_eq_true.mp t_auts20 gi hgi20
  have href' := href
  unfold GraphRefuted checkStream20 at href'
  generalize hg_eq : getGraph54 gi = g at hgt hinds_ok hauts_ok href' hemb
  rcases g with ⟨n, s, am, es⟩; dsimp only at hgt hinds_ok hauts_ok href' hemb
  obtain ⟨_, hn12, hs1, hsn, ham_eq, hev, hdeg_s⟩ := hgt
  have hvalid_es := checkEdgesValid_spec hn12 es hev
  have ham_iff : ∀ u v : Fin 12, (get12 am u.val).testBit v.val = true ↔ ({u, v} : B) ∈ graphOfEdges es := by
    rw [ham_eq]; exact buildAmOfEdges_spec es (fun p hp => by have := hvalid_es.1 p hp; omega)
  have ham_sym : ∀ u v : Fin 12, (get12 am u.val).testBit v.val = (get12 am v.val).testBit u.val := fun u v => by
    cases h1 : (get12 am u.val).testBit v.val <;> cases h2 : (get12 am v.val).testBit u.val <;> try rfl
    · have := (ham_iff v u).mp h2; rw [Finset.pair_comm] at this
      have := (ham_iff u v).mpr this; rw [h1] at this; exact Bool.noConfusion this
    · have := (ham_iff u v).mp h1; rw [Finset.pair_comm] at this
      have := (ham_iff v u).mpr this; rw [h2] at this; exact Bool.noConfusion this
  have ham_irrefl : ∀ v : Fin 12, (get12 am v.val).testBit v.val = false := fun v => by
    cases h1 : (get12 am v.val).testBit v.val; rfl
    exfalso; have hmem := (ham_iff v v).mp h1
    simp only [graphOfEdges, List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨p, hp, hpe⟩
    have hpb := hvalid_es.1 p hp
    have heb : edgeBlock p = ({⟨p.1, by omega⟩, ⟨p.2, by omega⟩} : B) := by unfold edgeBlock; simp [show p.1 < 12 by omega, show p.2 < 12 by omega]
    rw [heb] at hpe
    have h1' : ⟨p.1, by omega⟩ ∈ ({v, v} : B) := hpe ▸ by simp
    have h2' : ⟨p.2, by omega⟩ ∈ ({v, v} : B) := hpe ▸ by simp
    simp only [mem_insert, mem_singleton, or_self, Fin.ext_iff] at h1' h2'; omega
  -- Every v < s has rdeg M A (σ v) = 5!
  have hrdeg_s5 : ∀ v : Fin 12, v.val < s → rdeg M A (σ v) = 5 := fun v hv => by
    have h5 := (hdeg_s v.val hv).1
    have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
    have hle5 : 5 ≤ rdeg M A (σ v) := by
      rw [← h5, popc12_eq_card (get12_lt am v.val), show rdeg M A (σ v) = (nb (remaining M A) (σ v)).card from (nb_card hrem2 (σ v)).symm]
      have hsub : (univ.filter fun w : Fin 12 => (get12 am v.val).testBit w.val = true).image σ ⊆ nb (remaining M A) (σ v) := by
        intro y hy; obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
        exact mem_nb.mpr (hemb v w ((ham_iff v w).mp (mem_filter.mp hw).2))
      calc _ = ((univ.filter fun w : Fin 12 => (get12 am v.val).testBit w.val = true).image σ).card :=
            (card_image_of_injective _ σ.injective).symm
        _ ≤ _ := card_le_card hsub
    have hge5 := hr5 (σ v); omega
  -- Choose vmax ∈ {0..s-1} minimizing (used c A (σ v)).card!
  let S_s : Finset (Fin 12) := univ.filter fun v : Fin 12 => v.val < s
  have hSs_ne : S_s.Nonempty := ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩⟩
  obtain ⟨vmax, hvmax_mem, hvmax_min⟩ := Finset.exists_min_image S_s (fun v => (used c A (σ v)).card) hSs_ne
  have hvmax_s : vmax.val < s := (mem_filter.mp hvmax_mem).2
  set uMin := (used c A (σ vmax)).card
  have huMin_ge2 : 2 ≤ uMin := by
    -- Pick a neighbor w < s of vmax in am!
    have hnz := (hdeg_s vmax.val hvmax_s).2
    have hex_w : ∃ w : Fin 12, w.val < s ∧ (get12 am vmax.val).testBit w.val = true := by
      by_contra hnone; push Not at hnone
      apply hnz; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.zero_testBit, Nat.testBit_and]
      by_cases hks : k < s
      · rw [Bool.eq_false_iff.mpr (hnone ⟨k, by omega⟩ hks)]; simp
      · have hlt : (1 <<< s) - 1 < 2 ^ k := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos) (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow hlt]; simp
    obtain ⟨w, hws, hvw⟩ := hex_w
    have hrem := hemb vmax w ((ham_iff vmax w).mp hvw)
    have hna := no_add hA hmin hrem
    have h7 : (used c A (σ vmax) ∪ used c A (σ w)).card = 7 := by rw [hna, card_univ, Fintype.card_fin]
    have hle_u := card_union_le (used c A (σ vmax)) (used c A (σ w))
    have hw10 := rdeg_add_used_le_ten hM hc hA (σ w)
    have hw5 := hrdeg_s5 w hws
    omega
  have huMin_le5 : uMin ≤ 5 := by
    have hv10 := rdeg_add_used_le_ten hM hc hA (σ vmax)
    have hv5 := hrdeg_s5 vmax hvmax_s
    omega
  set kFree := 7 - uMin
  set f0 := (1 <<< kFree) - 1
  have hf0_mem : f0 ∈ ([31, 15, 7, 3] : List Nat) := by
    have hk : kFree = 5 ∨ kFree = 4 ∨ kFree = 3 ∨ kFree = 2 := by omega
    rcases hk with h | h | h | h <;> simp [f0, h]
  have hpop_f0 : popc7 f0 = kFree := by
    have hk : kFree = 5 ∨ kFree = 4 ∨ kFree = 3 ∨ kFree = 2 := by omega
    rcases hk with h | h | h | h <;> simp [f0, h] <;> decide
  have hf0_lt128 : f0 < 128 := by
    have hk : kFree = 5 ∨ kFree = 4 ∨ kFree = 3 ∨ kFree = 2 := by omega
    rcases hk with h | h | h | h <;> simp [f0, h]
  have hf0_tb : ∀ j : Fin 7, f0.testBit j.val = decide (j.val < kFree) := by
    have hk : kFree = 5 ∨ kFree = 4 ∨ kFree = 3 ∨ kFree = 2 := by omega
    rcases hk with h | h | h | h <;> simp only [f0, h] <;> decide
  -- Apply automorphism from t_auts20 to map vmax to v0 ∈ reps!
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.any_eq_true] at hauts_ok
  obtain ⟨_, haut_v⟩ := hauts_ok
  have ⟨⟨v0_r, hv0_mem, hv0_eq⟩, hperm_ok⟩ := haut_v vmax.val hvmax_s
  set v0 := ((getAut20 gi).2.getD vmax.val []).getD vmax.val 99
  have hv0_in_reps : v0 ∈ (getAut20 gi).1 := hv0_eq ▸ hv0_mem
  obtain ⟨π_aut, hπ_val, hπ_vmax, hπ_s, hπ_adj⟩ := perm_of_checkPerm12 (by omega : s ≤ 12) hperm_ok
  have hv0_lt_s : v0 < s := by
    have := hπ_s vmax hvmax_s; rw [hπ_vmax vmax.isLt] at this; exact this
  have hv0_lt12 : v0 < 12 := by omega
  let vmap : Fin 12 ≃ V := π_aut.symm.trans σ
  have hvmap_v0 : vmap ⟨v0, hv0_lt12⟩ = σ vmax := by
    dsimp only [vmap]; rw [Equiv.trans_apply]
    have h1 : π_aut vmax = ⟨v0, hv0_lt12⟩ := Fin.ext (hπ_vmax vmax.isLt)
    rw [← h1, Equiv.symm_apply_apply]
  have hπ_symm_s : ∀ i : Fin 12, i.val < s → (π_aut.symm i).val < s := fun i hi => by
    -- π_aut maps S_s into S_s injectively, hence bijectively on S_s!
    have hsub : S_s.image π_aut ⊆ S_s := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _, hπ_s x (mem_filter.mp hx).2⟩
    have heq : S_s.image π_aut = S_s := eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ π_aut.injective])
    have hi_in : i ∈ S_s.image π_aut := heq.symm ▸ mem_filter.mpr ⟨mem_univ _, hi⟩
    obtain ⟨x, hx, hxi⟩ := mem_image.mp hi_in
    have hxeq : π_aut.symm i = x := by rw [← hxi, Equiv.symm_apply_apply]
    rw [hxeq]; exact (mem_filter.mp hx).2
  -- Build color permutation cmap : Fin 7 ≃ I with cmap j ∉ used(σ vmax) ↔ j < kFree!
  let F_free : Finset I := univ.filter fun col => col ∉ used c A (σ vmax)
  let F_used : Finset I := univ.filter fun col => col ∈ used c A (σ vmax)
  have hcard_Fu : F_used.card = uMin := by
    dsimp only [F_used]; rw [filter_mem_eq_inter, univ_inter]
  have hcard_Ff : F_free.card = kFree := by
    have hdj : Disjoint F_free F_used := by rw [disjoint_left]; intro x h1 h2; exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hun : F_free ∪ F_used = univ := by ext x; simp only [F_free, F_used, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact (em _).symm
    have h7 : F_free.card + F_used.card = 7 := by rw [← card_union_of_disjoint hdj, hun, card_univ, Fintype.card_fin]
    omega
  have hcard_L : Fintype.card {j : Fin 7 // j.val < kFree} = Fintype.card {col : I // col ∈ F_free} := by
    rw [Fintype.card_coe, hcard_Ff, Fintype.card_subtype]
    have hcf : (univ : Finset (Fin kFree)).card = kFree := by simp
    conv_rhs => rw [← hcf]
    refine card_bij (fun (j : Fin 7) hj => (⟨j.val, (mem_filter.mp hj).2⟩ : Fin kFree)) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := kFree)) h)) (fun k _ => ⟨⟨k.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
  have hcard_R : Fintype.card {j : Fin 7 // ¬ j.val < kFree} = Fintype.card {col : I // col ∉ F_free} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard_Ff]
    have hL : Fintype.card {j : Fin 7 // j.val < kFree} = kFree := by rw [hcard_L, Fintype.card_coe, hcard_Ff]
    omega
  let eL := Fintype.equivOfCardEq hcard_L
  let eR := Fintype.equivOfCardEq hcard_R
  let cmap : Fin 7 ≃ I :=
    (Equiv.sumCompl (fun j : Fin 7 => j.val < kFree)).symm.trans
      ((Equiv.sumCongr eL eR).trans (Equiv.sumCompl (fun col : I => col ∈ F_free)))
  have hcmap_iff : ∀ j : Fin 7, cmap j ∉ used c A (σ vmax) ↔ j.val < kFree := fun j => by
    dsimp only [cmap]
    by_cases hlt : j.val < kFree
    · have h1 : (Equiv.sumCompl (fun j : Fin 7 => j.val < kFree)).symm j = Sum.inl ⟨j, hlt⟩ := by
        apply (Equiv.sumCompl _).injective; simp
      rw [Equiv.trans_apply, h1, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
      simp only [Equiv.sumCompl_apply_inl, hlt, iff_true]
      exact (mem_filter.mp (eL ⟨j, hlt⟩).property).2
    · have h1 : (Equiv.sumCompl (fun j : Fin 7 => j.val < kFree)).symm j = Sum.inr ⟨j, hlt⟩ := by
        apply (Equiv.sumCompl _).injective; simp
      rw [Equiv.trans_apply, h1, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
      simp only [Equiv.sumCompl_apply_inr, hlt, iff_false, not_not]
      have hnot := (eR ⟨j, hlt⟩).property
      simp only [F_free, mem_filter, mem_univ, true_and, not_not] at hnot
      exact hnot
  -- Obtain the verified certificate stream from GraphRefuted gi!
  obtain ⟨cnt, ws, hchk_s⟩ := href' v0 hv0_in_reps f0 hf0_mem
  simp only [Bool.and_eq_true] at hchk_s
  -- Prove initState s am v0 f0 is Sound!
  have hs0 : Sound hL hM hc vmap cmap A (initState s am v0 f0) := by
    unfold initState; dsimp only
    have huMin_eq : 7 - popc7 f0 = uMin := by rw [hpop_f0]; omega
    obtain ⟨hs5_rd, hs5_ul⟩ := mkS5Go_spec (7 - popc7 f0) (by omega) s (by omega) 0 0 (fun _ => by simp) (fun _ _ => rfl)
    have hdiag := mkDiagGo_spec 12 le_rfl 0 (fun u _ h => by have := u.isLt; omega) (fun _ _ _ => by simp [get12])
    have hhi5 := mkHi5Go_spec 12 le_rfl 0 (fun v h => by have := v.isLt; omega)
    have hinv_adj : ∀ u w : Fin 12, (get12 am u.val).testBit w.val = true → ({vmap u, vmap w} : B) ∈ remaining M A := fun u w huw => by
      have h1 := hπ_adj (π_aut.symm u) (π_aut.symm w)
      simp only [Equiv.apply_symm_apply] at h1
      rw [← h1] at huw
      exact hemb (π_aut.symm u) (π_aut.symm w) ((ham_iff _ _).mp huw)
    refine
      { hA := hA, hmin2 := hmin2, hr5 := hr5, hbip := hbip
        hrYes := hinv_adj
        hrNo := fun u w huw hrem => by
          rw [hdiag u w, decide_eq_true_eq] at huw
          exact mem_pair_ne (mem_sdiff.mp hrem).1 (congrArg vmap (Fin.ext huw))
        hrYes_sym := ham_sym
        hrYes_irrefl := ham_irrefl
        hrNo_sym := fun u w => by rw [hdiag u w, hdiag w u]; simp only [decide_eq_decide]; exact eq_comm
        hrNo_diag := fun v => by rw [hdiag v v]; simp
        huYes := fun v j hvj => by
          rw [testBit_or7 hv0_lt12 v.isLt j.isLt] at hvj
          split_ifs at hvj with hv0
          · simp only [get7, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or] at hvj
            have hand7 : (0x7f - f0) &&& 0x7f = 0x7f - f0 := by
              have : ∀ x : Fin 128, x.val &&& 0x7f = x.val := by decide
              exact this ⟨0x7f - f0, by omega⟩
            rw [hand7, testBit_compl7 hf0_lt128 j.isLt, hf0_tb j, Bool.not_eq_true', decide_eq_false_iff_not] at hvj
            rw [show v = ⟨v0, hv0_lt12⟩ from Fin.ext hv0, hvmap_v0]
            by_contra hnot; exact hvj ((hcmap_iff j).mp hnot)
          · simp [get7] at hvj
        huNo := fun v j hvj => by
          rw [testBit_or7 hv0_lt12 v.isLt j.isLt] at hvj
          split_ifs at hvj with hv0
          · simp only [get7, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_testBit, Bool.false_or] at hvj
            rw [hf0_tb j, decide_eq_true_eq] at hvj
            rw [show v = ⟨v0, hv0_lt12⟩ from Fin.ext hv0, hvmap_v0]
            exact (hcmap_iff j).mpr hvj
          · simp [get7] at hvj
        huLo := fun v => by
          rw [hs5_ul v]; split_ifs with hvs
          · rw [huMin_eq]
            exact hvmax_min (π_aut.symm v) (mem_filter.mpr ⟨mem_univ _, hπ_symm_s v hvs⟩)
          · simp [get3]
        hrdLo := fun v => by
          rw [hs5_rd v]; split_ifs with hvs
          · exact (hrdeg_s5 (π_aut.symm v) (hπ_symm_s v hvs)).ge
          · simp [get3]
        hrdHi := fun v => by rw [hhi5 v]; exact hr5 (vmap v)
        hrdHi_le5 := fun v => by rw [hhi5 v]
        haMask := fun _ _ h => by simp [get7] at h
        haMask_edge := fun _ _ h => by simp [get7] at h
        haNo := fun _ _ h => by simp [get7] at h
        haNbr := fun _ _ h => by simp [get12] at h
        haNbr_aMask := fun _ _ h => by simp [get12] at h
        haNbr_sym := fun _ _ => by simp [get12]
        hacCnt_eq := fun _ => by simp [get3, get7]; decide
        hcap8 := fun _ h => by simp at h
        haEdges := fun _ h => nomatch h }
  -- Apply runPure_sound!
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hinds_ok
  exact runPure_sound hn12
    (fun p hp => by
      have hpb := hvalid_es.1 p hp
      refine ⟨by omega, by omega, (ham_iff ⟨p.1, by omega⟩ ⟨p.2, by omega⟩).mpr ?_⟩
      have heb : edgeBlock p = ({⟨p.1, by omega⟩, ⟨p.2, by omega⟩} : B) := by unfold edgeBlock; simp [show p.1 < 12 by omega, show p.2 < 12 by omega]
      rw [← heb]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    hinds_ok.1 (checkIndsCovGo_spec (1 <<< n) hinds_ok.2)
    512 hchk_s.1 (fun _ _ h => h) vmap cmap hs0

private abbrev H1_prop : Prop := ∀ gi ∈ gBucket0, GraphRefuted gi
private abbrev H2_prop : Prop := ∀ gi ∈ gBucket1, GraphRefuted gi
private abbrev H3_prop : Prop := ∀ gi ∈ gBucket2, GraphRefuted gi
private abbrev H4_prop : Prop := ∀ gi ∈ gBucket3, GraphRefuted gi

private lemma refute_all54 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D)
    (hr5 : ∀ v, rdeg M A v ≤ 5) (hbip : HasBipS5 (remaining M A))
    (h1 : H1_prop) (h2 : H2_prop) (h3 : H3_prop) (h4 : H4_prop)
    {g : Nat × List (Nat × Nat)} (hg : g ∈ overfull54) (σ : Equiv.Perm V)
    (hemb : ∀ u v : V, ({u, v} : B) ∈ graphOfEdges g.2 → ({σ u, σ v} : B) ∈ remaining M A) :
    False := by
  obtain ⟨gi, hgi_len, hgi_eq⟩ := List.mem_iff_getElem.mp hg
  have hgi54 : gi < 54 := by
    have hlen54 : overfull54.length = 54 := by decide
    omega
  have hgt := graph54_table_spec hgi54
  have hgeq : g.2 = (getGraph54 gi).2.2.2 := by
    have h1' : overfull54[gi]? = some g := by rw [List.getElem?_eq_getElem hgi_len, hgi_eq]
    rcases hg_eq : getGraph54 gi with ⟨n, s, am, es⟩
    rw [hg_eq] at hgt; dsimp only at hgt ⊢
    have h2' := hgt.1
    rw [h1'] at h2'; exact congrArg Prod.snd (Option.some.inj h2')
  rw [hgeq] at hemb
  have hcov := List.all_eq_true.mp t_all54_covered gi (List.mem_range.mpr hgi54)
  have hmem := List.mem_of_elem_eq_true hcov
  simp only [List.mem_append] at hmem
  rcases hmem with (((ha34 | hb0) | hb1) | hb2) | hb3
  · exact refute_alpha4_sound hL hM hc hA hmin2 hgi54 ha34 σ hemb
  · exact refute_graph20 hL hM hc hA hmin2 hr5 hbip hgi54 (by simp [hb0]) (h1 gi hb0) σ hemb
  · exact refute_graph20 hL hM hc hA hmin2 hr5 hbip hgi54 (by simp [hb1]) (h2 gi hb1) σ hemb
  · exact refute_graph20 hL hM hc hA hmin2 hr5 hbip hgi54 (by simp [hb2]) (h3 gi hb2) σ hemb
  · exact refute_graph20 hL hM hc hA hmin2 hr5 hbip hgi54 (by simp [hb3]) (h4 gi hb3) σ hemb

end E19H3Refute

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1

def H1 : Prop := E19H3Refute.H1_prop
def H2 : Prop := E19H3Refute.H2_prop
def H3 : Prop := E19H3Refute.H3_prop
def H4 : Prop := E19H3Refute.H4_prop

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 L M hL hM _ _ c hc _ _ A hA hmin2 hr5 hbip g hg σ hemb
  exact E19H3Refute.refute_all54 hL hM hc hA hmin2 hr5 hbip h1 h2 h3 h4 hg σ hemb

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
