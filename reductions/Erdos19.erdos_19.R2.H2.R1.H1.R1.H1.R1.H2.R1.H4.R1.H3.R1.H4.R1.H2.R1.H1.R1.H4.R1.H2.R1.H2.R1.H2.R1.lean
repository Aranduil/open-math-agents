import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

/-! Micro-step certificate checker, soundness proof, and 266-pattern symmetry reduction for chordless C_4 with max pair degree at most eight. -/

open private QuadFrame QuadCore CanAbsorb
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi cblk csz balScore nb S5 e5 phi2 IsChordlessCycle
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

/- Executable O(1) micro-step certificate checker for chordless C_4 refutation in S_5. -/

namespace E19C4Micro

private def popc7 (x : Nat) : Nat :=
  let a := (x &&& 0x55) + ((x >>> 1) &&& 0x55)
  let b := (a &&& 0x33) + ((a >>> 2) &&& 0x33)
  (b &&& 0x0f) + (b >>> 4)

private def popc12 (x : Nat) : Nat :=
  let a := (x &&& 0x555) + ((x >>> 1) &&& 0x555)
  let b := (a &&& 0x333) + ((a >>> 2) &&& 0x333)
  let c := (b &&& 0x0f0f) + ((b >>> 4) &&& 0x0f0f)
  (c &&& 0x00ff) + (c >>> 8)

private structure State where
  rYes   : Nat
  rNo    : Nat
  uYes   : Nat
  uNo    : Nat
  rdLo   : Nat
  rdHi   : Nat
  aMask  : Nat
  aNbr   : Nat
  acCnt  : Nat
  must5  : Nat
  can5   : Nat
  aEdges : List (Nat × Nat × Nat)

private def get12 (m v : Nat) : Nat := (m >>> (v * 12)) &&& 0xfff
private def get7  (m v : Nat) : Nat := (m >>> (v * 7)) &&& 0x7f
private def get3  (m v : Nat) : Nat := (m >>> (v * 3)) &&& 7
private def set3  (m v val : Nat) : Nat :=
  let sh := v * 3
  let cur := (m >>> sh) &&& 7
  (m - (cur <<< sh)) ||| ((val &&& 7) <<< sh)

private def or12 (m u v : Nat) : Nat :=
  m ||| (1 <<< (u * 12 + v)) ||| (1 <<< (v * 12 + u))

private def clr12 (m u v : Nat) : Nat :=
  let b1 := 1 <<< (u * 12 + v)
  let b2 := 1 <<< (v * 12 + u)
  let m1 := if (m &&& b1) != 0 then m - b1 else m
  if (m1 &&& b2) != 0 then m1 - b2 else m1

private def or7 (m v bits : Nat) : Nat := m ||| ((bits &&& 0x7f) <<< (v * 7))
private def clr7bit (m v c : Nat) : Nat :=
  let b := 1 <<< (v * 7 + c)
  if (m &&& b) != 0 then m - b else m

private def setRdLo (s : State) (v val : Nat) : State :=
  let old := get3 s.rdLo v
  if val > old then
    { s with rdLo := set3 s.rdLo v val, must5 := if val == 5 then s.must5 ||| (1 <<< v) else s.must5 }
  else s

private def setRdHi (s : State) (v val : Nat) : State :=
  let old := get3 s.rdHi v
  if val < old then
    { s with rdHi := set3 s.rdHi v val,
             can5 := if val < 5 && (s.can5 &&& (1 <<< v)) != 0 then s.can5 - (1 <<< v) else s.can5 }
  else s

private def orMaskRYes (rYes : Nat) (v mask : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc =>
      let acc' := if (mask &&& (1 <<< i)) != 0 then or12 acc v i else acc
      go i acc'
  go 12 rYes

private def mkNoCMask (uNo col : Nat) : Nat :=
  let bit := 1 <<< col
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | u + 1, acc =>
      if (get7 uNo u &&& bit) != 0 then go u (acc ||| (1 <<< u)) else go u acc
  go 12 0

private def mkNoAMask (aMask col : Nat) : Nat :=
  let bit := 1 <<< col
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | u + 1, acc =>
      if (get7 aMask u &&& bit) != 0 then go u (acc ||| (1 <<< u)) else go u acc
  go 12 0

private def chkDirFast (s : State) (v w rv rw noC rhw : Nat) : Bool :=
  let trig := rv &&& noC
  if trig == 0 then true
  else if (get7 s.uNo v &&& get7 s.uNo w) != 0 then false
  else
    let rwNoC := rw &&& noC
    let v5 := if (s.can5 &&& (1 <<< v)) != 0 then 1 else 0
    let vm5 := (s.must5 &&& (1 <<< v)) != 0
    let wCand := (0xfff - get12 s.rNo w) &&& s.can5
    let rwRvM5 := rw &&& rv &&& s.must5
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | u + 1, rem =>
        if rem == 0 then true
        else
          let uBit := 1 <<< u
          if (rem &&& uBit) != 0 then
            let rlu := get3 s.rdLo u
            if rlu > 0 && rhw + 1 < rlu then false
            else if (rwNoC &&& (0xfff - uBit)) != 0 then false
            else
              let okPhi2 :=
                if (s.must5 &&& uBit) != 0 && rhw < 5 then
                  let d5u := popc12 (get12 s.rYes u &&& s.must5)
                  let c5w := wCand &&& (0xfff - uBit)
                  if popc12 c5w + v5 < d5u then false
                  else if vm5 && (rwRvM5 &&& (0xfff - uBit)) != 0 then false
                  else true
                else true
              if !okPhi2 then false
              else go u (rem - uBit)
          else go u rem
    go 12 trig

private def applyDirFast (s : State) (v w rv noC : Nat) : State :=
  let trig := rv &&& noC
  if trig == 0 then s
  else
    let s1 := { s with uYes := or7 (or7 s.uYes w (get7 s.uNo v)) v (get7 s.uNo w) }
    let rec go : Nat → Nat → State → State
      | 0, _, st => st
      | u + 1, rem, st =>
        if rem == 0 then st
        else
          let uBit := 1 <<< u
          if (rem &&& uBit) != 0 then
            let rlu := get3 st.rdLo u
            let st' := if rlu > 0 then setRdLo st w (rlu - 1) else st
            go u (rem - uBit) st'
          else go u rem st
    go 12 trig s1

private def addAEdgeHoisted (s : State) (a b c rva aca rha noC : Nat) : Option State :=
  let rvb := get12 s.rYes b
  let rdb := max (get3 s.rdLo b) (popc12 rvb)
  let acb := get3 s.acCnt b
  if acb + rdb + 1 > 8 then none
  else
    let uyb := popc7 (get7 s.uYes b ||| (1 <<< c))
    if uyb + rdb > 9 then none
    else
      let rhb := min (get3 s.rdHi b) (min (8 - acb - 1) (9 - uyb))
      if rdb > rhb then none
      else if !chkDirFast s a b rva rvb noC rhb || !chkDirFast s b a rvb rva noC rha then none
      else
        let s1 : State := { s with
          rNo := or12 s.rNo a b
          uYes := or7 (or7 s.uYes a (1 <<< c)) b (1 <<< c)
          aMask := or7 (or7 s.aMask a (1 <<< c)) b (1 <<< c)
          aNbr := or12 s.aNbr a b
          acCnt := set3 (set3 s.acCnt a (aca + 1)) b (acb + 1)
          aEdges := s.aEdges ++ [(a, b, c)]
        }
        let s2 := setRdHi (setRdHi s1 a rha) b rhb
        let s3 := applyDirFast (applyDirFast s2 a b rva noC) b a rvb noC
        some s3

private def getAEdge (es : List (Nat × Nat × Nat)) (k : Nat) : Option (Nat × Nat × Nat) :=
  match es.drop k with
  | e :: _ => some e
  | [] => none

private def updAEdge (newE : Nat × Nat × Nat) : List (Nat × Nat × Nat) → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | _ :: rest, 0 => newE :: rest
  | x :: rest, j + 1 => x :: updAEdge newE rest j

private def applySwapTie (s : State) (k dir u : Nat) : Option State :=
  match getAEdge s.aEdges k with
  | none => none
  | some (eu, ev, c) =>
    let v := if dir == 0 then eu else ev
    let w := if dir == 0 then ev else eu
    if (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< c)) == 0 then none
    else if (s.must5 &&& (1 <<< u)) == 0 || (s.must5 &&& (1 <<< v)) == 0 || (s.can5 &&& (1 <<< w)) != 0 || get3 s.rdLo w < 4 then none
    else
      let d5u_lo := popc12 (get12 s.rYes u &&& s.must5)
      let d5u_hi := popc12 ((0xfff - get12 s.rNo u) &&& s.can5)
      let cand5w := ((0xfff - get12 s.rNo w) &&& s.can5) &&& (0xfff - (1 <<< u))
      if d5u_lo != d5u_hi || popc12 cand5w + 1 != d5u_lo then none
      else
        some { s with
          rYes := or12 (clr12 s.rYes v u) v w
          rNo  := or12 (clr12 s.rNo v w) v u
          rdLo := set3 (set3 s.rdLo u 4) w 5
          rdHi := set3 (set3 s.rdHi u 4) w 5
          must5 := (if (s.must5 &&& (1 <<< u)) != 0 then s.must5 - (1 <<< u) else s.must5) ||| (1 <<< w)
          can5  := (if (s.can5 &&& (1 <<< u)) != 0 then s.can5 - (1 <<< u) else s.can5) ||| (1 <<< w)
          uNo  := or7 (clr7bit s.uNo u c) w (1 <<< c)
          uYes := or7 (clr7bit s.uYes w c) u (1 <<< c)
          aMask := or7 (clr7bit s.aMask w c) u (1 <<< c)
          aNbr := or12 (clr12 s.aNbr v w) v u
          acCnt := set3 (set3 s.acCnt w (get3 s.acCnt w - 1)) u (get3 s.acCnt u + 1)
          aEdges := updAEdge (v, u, c) s.aEdges k
        }

private def runLoopW (step : State → List Nat → Option (List Nat)) (s : State)
    (a col rva aca rha noC candW : Nat) :
    Nat → List Nat → Option (List Nat)
  | 0, ts => some ts
  | rem + 1, ts =>
    let w := 11 - rem
    if (candW &&& (1 <<< w)) == 0 then runLoopW step s a col rva aca rha noC candW rem ts
    else
      match addAEdgeHoisted s a w col rva aca rha noC with
      | none => runLoopW step s a col rva aca rha noC candW rem ts
      | some t =>
        match step t ts with
        | none => none
        | some ts' => runLoopW step s a col rva aca rha noC candW rem ts'

private def runLoopC (step : State → List Nat → Option (List Nat)) (s : State) (a b avail : Nat) :
    Nat → List Nat → Option (List Nat)
  | 0, ts => some ts
  | rem + 1, ts =>
    let col := 6 - rem
    if (b &&& (1 <<< col)) != 0 && (avail &&& (1 <<< col)) != 0 then
      let rva := get12 s.rYes a
      let rda := max (get3 s.rdLo a) (popc12 rva)
      let aca := get3 s.acCnt a
      if aca + rda + 1 > 8 then runLoopC step s a b avail rem ts
      else
        let uya := popc7 (get7 s.uYes a ||| (1 <<< col))
        if uya + rda > 9 then runLoopC step s a b avail rem ts
        else
          let rha := min (get3 s.rdHi a) (min (8 - aca - 1) (9 - uya))
          if rda > rha then runLoopC step s a b avail rem ts
          else
            let noC := mkNoCMask s.uNo col
            let noA := mkNoAMask s.aMask col
            let forb := get12 s.aNbr a ||| rva ||| (1 <<< a) ||| noC ||| noA
            let candW := 0xfff - forb
            match runLoopW step s a col rva aca rha noC candW 12 ts with
            | none => none
            | some ts' => runLoopC step s a b avail rem ts'
    else runLoopC step s a b avail rem ts

private def setAll5 (w c5w : Nat) : Nat → State → State
  | 0, st => st
  | x + 1, st =>
    if (c5w &&& (1 <<< x)) != 0 then
      setAll5 w c5w x (setRdLo { st with rYes := or12 st.rYes w x } x 5)
    else setAll5 w c5w x st

private def runStep (fuel : Nat) (s : State) (toks : List Nat) (forces : List (Nat × Nat)) : Option (List Nat) :=
  match fuel, toks with
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tok :: rest =>
    let kind := tok &&& 15
    match kind with
    | 0 => -- OP_DEAD_V
      let a := (tok >>> 4) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a)
      let rn := popc12 (get12 s.rNo a)
      let uy := popc7 (get7 s.uYes a)
      let un := popc7 (get7 s.uNo a)
      let rdL := max (get3 s.rdLo a) ry
      let rdH := min (get3 s.rdHi a) (min 5 (min (12 - rn) (min (9 - uy) (8 - get3 s.acCnt a))))
      let uHi := min (7 - un) (9 - rdL)
      if (get12 s.rYes a &&& get12 s.rNo a) != 0 || (get7 s.uYes a &&& get7 s.uNo a) != 0 || rdL > rdH || uy > uHi then some rest else none
    | 1 => -- OP_DEAD_C3
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      let c := (tok >>> 12) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 5 && get3 s.rdLo b == 5 && get3 s.rdLo c == 5 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0 && (get12 s.rYes b &&& (1 <<< c)) != 0
      then some rest else none
    | 2 => -- OP_DEAD_PAIR
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      if (get12 s.rYes a &&& (1 <<< b)) != 0 &&
         popc7 (get7 s.uYes a &&& get7 s.uYes b) + get3 s.rdLo a + get3 s.rdLo b > 11
      then some rest else none
    | 3 => -- OP_DEAD_PHI2
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      if u >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else if (s.must5 &&& (1 <<< u)) == 0 || (s.can5 &&& (1 <<< w)) != 0 then none
        else
          let d5u := popc12 (get12 s.rYes u &&& s.must5)
          let v5 := if (s.can5 &&& (1 <<< v)) != 0 then 1 else 0
          let c5w := ((0xfff - get12 s.rNo w) &&& s.can5) &&& (0xfff - (1 <<< u))
          if popc12 c5w + v5 < d5u then some rest
          else if (s.must5 &&& (1 <<< v)) != 0 && ((get12 s.rYes w &&& get12 s.rYes v &&& s.must5) &&& (0xfff - (1 <<< u))) != 0 then some rest
          else none
    | 4 => -- OP_V_UPD
      let a := (tok >>> 4) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a)
      let rn := popc12 (get12 s.rNo a)
      let uy := popc7 (get7 s.uYes a)
      let un := popc7 (get7 s.uNo a)
      let s1 := setRdLo s a ry
      let rh := min (get3 s1.rdHi a) (min 5 (min (12 - rn) (min (9 - uy) (8 - get3 s1.acCnt a))))
      let s2 := setRdHi s1 a rh
      let uHi := min (7 - un) (9 - get3 s2.rdLo a)
      let s3 := if uy == uHi then { s2 with uNo := or7 s2.uNo a (0x7f - get7 s2.uYes a) } else s2
      let s4 := if get3 s3.rdLo a == 12 - rn then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3
      let s5 := if ry == get3 s4.rdHi a then { s4 with rNo := orMaskRYes s4.rNo a (0xfff - get12 s4.rYes a) } else s4
      runStep fuel s5 rest forces
    | 5 => -- OP_C3
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      let c := (tok >>> 12) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 5 && get3 s.rdLo b == 5 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0 && (get12 s.rYes b &&& (1 <<< c)) != 0
      then runStep fuel (setRdHi s c 4) rest forces else none
    | 6 => -- OP_PAIR_Y
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      if (get12 s.rYes a &&& (1 <<< b)) == 0 then none
      else
        let ov := popc7 (get7 s.uYes a &&& get7 s.uYes b)
        let s1 := { s with uYes := or7 (or7 s.uYes a (get7 s.uNo b)) b (get7 s.uNo a) }
        let hu := 11 - ov - get3 s1.rdLo b
        let hv := 11 - ov - get3 s1.rdLo a
        runStep fuel (setRdHi (setRdHi s1 a hu) b hv) rest forces
    | 7 => -- OP_PAIR_N
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      let ov := popc7 (get7 s.uYes a &&& get7 s.uYes b)
      if (get7 s.uNo a &&& get7 s.uNo b) != 0 || ov + get3 s.rdLo a + get3 s.rdLo b > 11 then
        runStep fuel { s with rNo := or12 s.rNo a b } rest forces
      else none
    | 8 => -- OP_A_TRIG
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      if u >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else
          let rlu := get3 s.rdLo u
          let s1 := if rlu > 0 then setRdLo s w (rlu - 1) else s
          let s2 := { s1 with uYes := or7 (or7 s1.uYes w (get7 s1.uNo v)) v (get7 s1.uNo w) }
          let s3 :=
            if (s2.must5 &&& (1 <<< u)) != 0 && (s2.can5 &&& (1 <<< w)) == 0 then
              let d5u := popc12 (get12 s2.rYes u &&& s2.must5)
              let v5 := if (s2.can5 &&& (1 <<< v)) != 0 then 1 else 0
              let c5w := ((0xfff - get12 s2.rNo w) &&& s2.can5) &&& (0xfff - (1 <<< u))
              let s2a := if popc12 c5w + v5 == d5u then setAll5 w c5w 12 s2 else s2
              if (s2a.must5 &&& (1 <<< v)) != 0 then
                let bad := (get12 s2a.rYes v &&& s2a.must5) &&& (0xfff - (1 <<< u))
                { s2a with rNo := orMaskRYes s2a.rNo w bad }
              else s2a
            else s2
          runStep fuel s3 rest forces
    | 9 => -- OP_L3
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      let z := (tok >>> 12) &&& 15
      if u >= 12 || z >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if z == u || z == v || z == w then none
        else if (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else
          let cond1 := (get12 s.rYes w &&& (1 <<< z)) != 0
          let cond2 := (get7 s.uNo z &&& (1 <<< col)) != 0
          if !cond1 && !cond2 then none
          else
            let s1 := if cond1 then { s with uYes := or7 s.uYes z (1 <<< col) } else s
            let s2 := if cond2 then { s1 with rNo := or12 s1.rNo w z } else s1
            runStep fuel s2 rest forces
    | 10 => -- OP_SPLIT_R
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      match runStep fuel { s with rYes := or12 s.rYes a b } rest forces with
      | none => none
      | some r1 => runStep fuel { s with rNo := or12 s.rNo a b } r1 forces
    | 11 => -- OP_SPLIT_U
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 7 then none else
      match runStep fuel { s with uNo := or7 s.uNo a (1 <<< b) } rest forces with
      | none => none
      | some r1 => runStep fuel { s with uYes := or7 s.uYes a (1 <<< b) } r1 forces
    | 12 => -- OP_SPLIT_IS5
      let a := (tok >>> 4) &&& 15
      if a >= 12 then none else
      match runStep fuel (setRdLo s a 5) rest forces with
      | none => none
      | some r1 => runStep fuel (setRdHi s a 4) r1 forces
    | 13 => -- OP_SPLIT_A
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 127
      if a >= 12 then none else
      let avail := 0x7f &&& (0x7f - (get7 s.uNo a ||| get7 s.aMask a))
      match forces with
      | (fv, fc) :: frest =>
        if a == fv && b == (1 <<< fc) && (avail &&& b) != 0 then
          runLoopC (fun t ts => runStep fuel t ts frest) s a b avail 7 rest
        else none
      | [] =>
        let need := 2 * popc7 (get7 s.uYes a) + get3 s.rdLo a
        let rem := need - 11 - get3 s.acCnt a
        if need > 11 + get3 s.acCnt a && popc7 (avail &&& (0x7f - b)) < rem then
          runLoopC (fun t ts => runStep fuel t ts []) s a b avail 7 rest
        else none
    | 14 => -- OP_SWAP_TIE
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      if u >= 12 || !forces.isEmpty then none else
      match applySwapTie s k dir u with
      | none => none
      | some D => runStep fuel D rest []
    | _ => none

private def unpackChunk : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, w, acc => (w &&& 0xffff) :: unpackChunk k (w >>> 16) acc

private def unpackStream : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | rem, w :: ws =>
    let k := min 16 rem
    unpackChunk k w (unpackStream (rem - k) ws)

private def mkBase (sub a2m b1m b3m : Nat) : State :=
  let rec diag : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc => diag i (acc ||| (1 <<< (i * 12 + i)))
  let rNo0 := or12 (or12 (diag 12 0) 0 2) 1 3
  let rYes0 := or12 (or12 (or12 (or12 0 0 1) 1 2) 2 3) 0 3
  let rYes1 := orMaskRYes (orMaskRYes (orMaskRYes (orMaskRYes rYes0 0 0x70) 2 a2m) 1 b1m) 3 b3m
  let uNo0 := or7 (or7 0 0 112) 2 112
  let uYes0 := or7 (or7 0 0 15) 2 15
  let (uNo1, uYes1) := match sub with
    | 0 => (or7 (or7 uNo0 1 15) 3 15, uYes0)
    | 1 => (or7 (or7 uNo0 1 15) 3 7, or7 uYes0 3 120)
    | 2 => (or7 (or7 uNo0 3 15) 1 7, or7 uYes0 1 120)
    | 3 => (or7 (or7 uNo0 1 7) 3 11, or7 (or7 uYes0 1 120) 3 116)
    | _ => (or7 (or7 uNo0 1 7) 3 7, or7 (or7 uYes0 1 120) 3 120)
  let rdLo0 := set3 (set3 (set3 (set3 0 0 5) 1 5) 2 5) 3 5
  let rec all5 : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc => all5 i (set3 acc i 5)
  { rYes := rYes1, rNo := rNo0, uYes := uYes1, uNo := uNo1,
    rdLo := rdLo0, rdHi := all5 12 0, aMask := 0, aNbr := 0, acCnt := 0,
    must5 := 0xf, can5 := 0xfff, aEdges := [] }

private abbrev PackedStream := Nat × List Nat
private abbrev SubCert := Nat × List PackedStream
private abbrev PatCert := List SubCert -- length 5, one per sub in 0..4

private def forcesFor (sub : Nat) : List (List (Nat × Nat)) :=
  match sub with
  | 0 => [[(0, 0), (0, 1)]]
  | 1 => [[(0, 0), (3, 4)]]
  | 2 => [[(0, 0), (1, 4)]]
  | 3 => [[(1, 4)]]
  | _ => [[(0, 0), (1, 4), (2, 0), (3, 4)],
          [(0, 0), (1, 4), (2, 0), (3, 5)],
          [(0, 0), (1, 4), (2, 1), (3, 4)],
          [(0, 0), (1, 4), (2, 1), (3, 5)]]

private def checkStream (s : State) (forces : List (Nat × Nat)) (ps : PackedStream) : Bool :=
  let ts := unpackStream ps.1 ps.2
  match runStep ts.length s ts forces with
  | some [] => true
  | _ => false

private def checkSub (a2m b1m b3m sub : Nat) (sc : SubCert) : Bool :=
  let s := mkBase sub a2m b1m b3m
  if sc.1 == 0 then
    match sc.2 with
    | [ps] => checkStream s [] ps
    | _ => false
  else
    let fs := forcesFor sub
    sc.2.length == fs.length && (fs.zip sc.2).all fun (f, ps) => checkStream s f ps

private def checkPat (pat : Nat × Nat × Nat) (pc : PatCert) : Bool :=
  let (a2m, b1m, b3m) := pat
  match pc with
  | [s0, s1, s2, s3, s4] =>
    checkSub a2m b1m b3m 0 s0 &&
    checkSub a2m b1m b3m 1 s1 &&
    checkSub a2m b1m b3m 2 s2 &&
    checkSub a2m b1m b3m 3 s3 &&
    checkSub a2m b1m b3m 4 s4
  | _ => false

private def checkBatch (pats : List (Nat × Nat × Nat)) (certs : List PatCert) : Bool :=
  pats.length == certs.length && (pats.zip certs).all fun (p, c) => checkPat p c

private def patsLo : List (Nat × Nat × Nat) := [(112, 896, 3088), (112, 896, 1072), (112, 896, 112), (112, 400, 1568), (112, 400, 608), (112, 896, 3200), (112, 896, 1168), (112, 896, 176), (112, 400, 672), (112, 400, 224), (112, 400, 1552), (112, 400, 560), (112, 400, 112), (112, 176, 336), (112, 896, 1408), (112, 896, 400), (112, 400, 416), (112, 400, 656), (112, 400, 176), (112, 176, 208), (112, 176, 304), (112, 176, 112), (112, 896, 896), (112, 400, 400), (112, 176, 176), (112, 112, 112), (176, 1792, 2240), (176, 896, 3136), (176, 1792, 2192), (176, 896, 3088), (176, 1792, 208), (176, 896, 1104), (176, 448, 1552), (176, 1792, 2096), (176, 1792, 176), (176, 896, 1072), (176, 896, 112), (176, 448, 560), (176, 784, 3104), (176, 784, 1184), (176, 784, 224), (176, 400, 608), (176, 1792, 2432), (176, 896, 3200), (176, 1792, 448), (176, 896, 1344), (176, 896, 1216), (176, 1792, 2320), (176, 1792, 400), (176, 896, 1296), (176, 896, 1168), (176, 896, 336), (176, 896, 208), (176, 448, 784), (176, 448, 656), (176, 1792, 304), (176, 896, 304), (176, 896, 176), (176, 448, 304), (176, 448, 176), (176, 784, 1312), (176, 784, 416), (176, 400, 672), (176, 400, 352), (176, 400, 224), (176, 784, 3088), (176, 784, 1168), (176, 784, 208), (176, 400, 592), (176, 784, 1072), (176, 784, 176), (176, 400, 560), (176, 400, 112), (176, 208, 304), (176, 1792, 2816), (176, 1792, 896), (176, 896, 1408), (176, 896, 832)]
private def patsHi : List (Nat × Nat × Nat) := [(176, 896, 448), (176, 448, 704), (176, 1792, 784), (176, 896, 784), (176, 896, 400), (176, 448, 400), (176, 448, 208), (176, 784, 800), (176, 400, 416), (176, 208, 224), (176, 784, 1296), (176, 784, 400), (176, 400, 656), (176, 400, 336), (176, 400, 208), (176, 784, 304), (176, 400, 304), (176, 400, 176), (176, 208, 176), (176, 304, 560), (176, 304, 176), (176, 176, 112), (176, 1792, 1792), (176, 896, 896), (176, 448, 448), (176, 784, 784), (176, 400, 400), (176, 208, 208), (176, 304, 304), (176, 176, 176), (400, 3584, 416), (400, 1664, 2336), (400, 896, 3104), (400, 1664, 352), (400, 896, 1120), (400, 672, 1344), (400, 3584, 400), (400, 1664, 2320), (400, 896, 3088), (400, 3584, 176), (400, 1664, 2096), (400, 1664, 304), (400, 896, 1072), (400, 1664, 112), (400, 896, 112), (400, 672, 3088), (400, 672, 1296), (400, 416, 1552), (400, 672, 336), (400, 416, 592), (400, 3584, 896), (400, 1664, 2816), (400, 1664, 2432), (400, 3584, 672), (400, 1664, 2592), (400, 1664, 800), (400, 896, 1568), (400, 1664, 2208), (400, 1664, 416), (400, 896, 1184), (400, 896, 608), (400, 1664, 224), (400, 896, 224), (400, 672, 832), (400, 672, 1216), (400, 672, 448), (400, 3584, 656), (400, 1664, 2576), (400, 1664, 784), (400, 896, 1552), (400, 1664, 2192), (400, 1664, 400), (400, 896, 1168), (400, 1664, 560), (400, 896, 560), (400, 1664, 176), (400, 896, 176), (400, 672, 1552), (400, 672, 784), (400, 672, 1168), (400, 672, 400), (400, 416, 656), (400, 672, 208), (400, 416, 208), (400, 224, 656), (400, 224, 400), (400, 1552, 2192), (400, 1552, 400), (400, 656, 1296), (400, 1552, 176), (400, 656, 1072), (400, 656, 304), (400, 400, 560), (400, 400, 112), (400, 176, 336), (400, 3584, 1664), (400, 1664, 1792), (400, 1664, 2688), (400, 1664, 896), (400, 896, 1408), (400, 1664, 1568), (400, 1664, 672), (400, 896, 672), (400, 896, 416), (400, 672, 704), (400, 416, 448), (400, 672, 1184), (400, 672, 416), (400, 416, 224), (400, 3584, 1552), (400, 1664, 1552), (400, 1664, 656), (400, 896, 656), (400, 896, 400), (400, 672, 656), (400, 416, 400), (400, 672, 176), (400, 416, 176), (400, 1552, 2576), (400, 1552, 656), (400, 656, 784), (400, 656, 1168), (400, 656, 400), (400, 656, 560), (400, 656, 176), (400, 400, 176), (400, 176, 208), (400, 3584, 3584), (400, 1664, 1664), (400, 896, 896), (400, 672, 672), (400, 416, 416), (400, 1552, 1552), (400, 656, 656), (400, 400, 400), (400, 176, 176), (896, 3200, 784), (896, 1408, 2576), (896, 896, 3088), (896, 3200, 304), (896, 1408, 2096), (896, 1408, 560), (896, 896, 1072), (896, 896, 112), (896, 1168, 2336), (896, 1168, 800), (896, 400, 608), (896, 3200, 1792), (896, 3200, 896), (896, 1408, 2688), (896, 3200, 1296), (896, 1408, 3088), (896, 1408, 1552), (896, 3200, 400), (896, 1408, 2192), (896, 1408, 656), (896, 896, 1168), (896, 1408, 1072), (896, 3200, 176), (896, 1408, 176), (896, 896, 176), (896, 1168, 1312), (896, 1168, 2208), (896, 1168, 416), (896, 400, 672), (896, 1168, 224), (896, 400, 224), (896, 3200, 3328), (896, 3200, 1408), (896, 1408, 1664), (896, 1408, 2432), (896, 1408, 896), (896, 3200, 3088), (896, 3200, 1168), (896, 1408, 1168), (896, 1408, 400), (896, 896, 400), (896, 1168, 1184), (896, 400, 416), (896, 1168, 2192), (896, 1168, 400), (896, 400, 656), (896, 400, 176), (896, 3200, 3200), (896, 1408, 1408), (896, 896, 896), (896, 1168, 1168), (896, 400, 400)]
private def allPats : List (Nat × Nat × Nat) := patsLo ++ patsHi

end E19C4Micro


namespace E19H4Absorb7Pd8
open Finset E19QuadTight E19C4Micro
open scoped Classical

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

lemma testBit_clr12 {m a b u v : Nat} (_ha : a < 12) (hb : b < 12) (_hu : u < 12) (hv : v < 12) :
    (get12 (clr12 m a b) u).testBit v =
    if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then false else (get12 m u).testBit v := by
  rw [testBit_get12, testBit_get12, if_pos hv, if_pos hv]
  unfold clr12
  rw [testBit_clrBit, testBit_clrBit]
  have h1 : (u * 12 + v = a * 12 + b) ↔ (u = a ∧ v = b) := by omega
  have h2 : (u * 12 + v = b * 12 + a) ↔ (u = b ∧ v = a) := by omega
  split_ifs <;> tauto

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

lemma testBit_clr7bit {m a c u j : Nat} (_ha : a < 12) (hc : c < 7) (_hu : u < 12) (hj : j < 7) :
    (get7 (clr7bit m a c) u).testBit j =
    if u = a ∧ j = c then false else (get7 m u).testBit j := by
  rw [testBit_get7, testBit_get7, if_pos hj, if_pos hj]
  unfold clr7bit
  rw [testBit_clrBit]
  have h1 : (u * 7 + j = a * 7 + c) ↔ (u = a ∧ j = c) := by omega
  split_ifs <;> tauto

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
    E19C4Micro.popc7 m = ((univ : Finset (Fin 7)).filter fun j => m.testBit j.val = true).card := by
  have hall : ∀ x : Fin 128, E19C4Micro.popc7 x.val =
      ((univ : Finset (Fin 7)).filter fun j => x.val.testBit j.val = true).card := by
    decide +kernel
  exact hall ⟨m, hm⟩

lemma popc12_split {m : Nat} (hm : m < 4096) :
    E19C4Micro.popc12 m = E19C4Micro.popc7 (m % 64) + E19C4Micro.popc7 (m / 64) := by
  have h1 : ∀ a : Fin 64, ∀ b : Fin 64,
      E19C4Micro.popc12 (a.val + 64 * b.val) = E19C4Micro.popc7 a.val + E19C4Micro.popc7 b.val := by
    decide +kernel
  have hq : m % 64 + 64 * (m / 64) = m := Nat.mod_add_div m 64
  have ha : m % 64 < 64 := Nat.mod_lt m (by omega)
  have hb : m / 64 < 64 := by omega
  have h := h1 ⟨m % 64, ha⟩ ⟨m / 64, hb⟩
  dsimp only at h
  rwa [hq] at h

lemma popc12_eq_card {m : Nat} (hm : m < 4096) :
    E19C4Micro.popc12 m = ((univ : Finset (Fin 12)).filter fun j => m.testBit j.val = true).card := by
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

lemma testBit_mkNoCMask (uNo col : Nat) (_hc : col < 7) (u : Nat) :
    (mkNoCMask uNo col).testBit u = if u < 12 then (get7 uNo u).testBit col else false := by
  unfold mkNoCMask
  suffices h : ∀ (n : Nat) (_hn : n ≤ 12) (acc : Nat),
      (mkNoCMask.go uNo (1 <<< col) n acc).testBit u =
      (acc.testBit u || (decide (u < n) && (get7 uNo u).testBit col)) by
    have h12 := h 12 (le_refl 12) 0
    simp only [Nat.zero_testBit, Bool.false_or] at h12
    change (mkNoCMask.go uNo (1 <<< col) 12 0).testBit u = _
    rw [h12]; split_ifs with hu <;> simp [hu]
  intro n
  induction n with
  | zero => intro _ acc; simp [mkNoCMask.go]
  | succ n ih =>
    intro hn acc
    unfold mkNoCMask.go
    rw [bne_zero_and_shiftLeft]
    by_cases hm : (get7 uNo n).testBit col = true
    · simp only [hm, ↓reduceIte]
      rw [ih (by omega), Nat.testBit_or, testBit_one_shiftLeft]
      by_cases hun : u = n
      · subst hun; simp [hm]
      · have hlt : (u < n) ↔ (u < n + 1) := by omega
        have hne : n ≠ u := Ne.symm hun
        simp [hlt, hne]
    · have hmf : (get7 uNo n).testBit col = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      rw [ih (by omega)]
      by_cases hun : u = n
      · subst hun; simp [hmf]
      · have hlt : (u < n) ↔ (u < n + 1) := by omega
        simp [hlt]

lemma testBit_mkNoAMask (aMask col : Nat) (hc : col < 7) (u : Nat) :
    (mkNoAMask aMask col).testBit u = if u < 12 then (get7 aMask u).testBit col else false :=
  testBit_mkNoCMask aMask col hc u

lemma mkNoCMask_lt (uNo col : Nat) (hc : col < 7) : mkNoCMask uNo col < 4096 := by
  by_contra! hge
  have hex : ∃ k ≥ 12, (mkNoCMask uNo col).testBit k = true := by
    have hne : mkNoCMask uNo col / 4096 ≠ 0 := by omega
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
    refine ⟨j + 12, by omega, ?_⟩
    change (mkNoCMask uNo col / 2 ^ 12).testBit j = true at hj
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm] at hj
    exact hj
  obtain ⟨k, hk12, hkt⟩ := hex
  rw [testBit_mkNoCMask uNo col hc k, if_neg (by omega)] at hkt
  exact Bool.noConfusion hkt

lemma mkNoAMask_lt (aMask col : Nat) (hc : col < 7) : mkNoAMask aMask col < 4096 :=
  mkNoCMask_lt aMask col hc



private structure Sound {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c)
    (vmap : Fin 12 ≃ V) (cmap : Fin 7 ≃ I) (A : Assign) (s : State) : Prop where
  hA : Valid c A
  hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D
  hr5 : ∀ x, rdeg M A x ≤ 5
  hrYes : ∀ u v : Fin 12, (get12 s.rYes u.val).testBit v.val = true →
    ({vmap u, vmap v} : B) ∈ remaining M A
  hrNo : ∀ u v : Fin 12, (get12 s.rNo u.val).testBit v.val = true →
    ({vmap u, vmap v} : B) ∉ remaining M A
  huYes : ∀ v : Fin 12, ∀ j : Fin 7, (get7 s.uYes v.val).testBit j.val = true →
    cmap j ∈ used c A (vmap v)
  huNo : ∀ v : Fin 12, ∀ j : Fin 7, (get7 s.uNo v.val).testBit j.val = true →
    cmap j ∉ used c A (vmap v)
  hrdLo : ∀ v : Fin 12, get3 s.rdLo v.val ≤ rdeg M A (vmap v)
  hrdHi : ∀ v : Fin 12, rdeg M A (vmap v) ≤ get3 s.rdHi v.val
  hm5_lt : s.must5 < 4096
  hc5_lt : s.can5 < 4096
  hmust5 : ∀ v : Fin 12, s.must5.testBit v.val = true → rdeg M A (vmap v) = 5
  hcan5 : ∀ v : Fin 12, rdeg M A (vmap v) = 5 → s.can5.testBit v.val = true
  haEdges_wf : ∀ e ∈ s.aEdges, e.1 < 12 ∧ e.2.1 < 12 ∧ e.2.2 < 7 ∧ e.1 ≠ e.2.1
  haEdges_mem : ∀ e (he : e ∈ s.aEdges),
    (({vmap ⟨e.1, (haEdges_wf e he).1⟩, vmap ⟨e.2.1, (haEdges_wf e he).2.1⟩} : B),
      cmap ⟨e.2.2, (haEdges_wf e he).2.2.1⟩) ∈ A
  haEdges_nodup : s.aEdges.Pairwise fun e1 e2 => ({e1.1, e1.2.1} : Finset Nat) ≠ {e2.1, e2.2.1}
  haMask : ∀ v : Fin 12, ∀ j : Fin 7, (get7 s.aMask v.val).testBit j.val = true ↔
    ∃ e ∈ s.aEdges, (e.1 = v.val ∨ e.2.1 = v.val) ∧ e.2.2 = j.val
  haNbr : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true ↔
    ∃ e ∈ s.aEdges, (e.1 = u.val ∧ e.2.1 = v.val) ∨ (e.1 = v.val ∧ e.2.1 = u.val)
  hacCnt : ∀ v : Fin 12, get3 s.acCnt v.val =
    (s.aEdges.filter fun e => e.1 = v.val ∨ e.2.1 = v.val).length

section Helpers

variable {L M : S} {hM : QuadCore L M} {hd : ∀ v, pd M v ≤ 8}
  {c : Paint M 7} {hc : Proper c} {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I}
  {A : Assign} {s : State}

private lemma pairwise_ne_of_mem {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {l : List α} (hp : l.Pairwise R)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  induction hp with
  | nil => cases ha
  | @cons x xs hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · exact hx _ hb'
    · exact hsym _ _ (hx _ ha')
    · exact ih ha' hb'

private lemma pair_nat_eq_of_vmap_eq {vmap : Fin 12 ≃ V} {a1 a2 b1 b2 : Fin 12}
    (hB : ({vmap a1, vmap a2} : B) = {vmap b1, vmap b2}) :
    ({a1.val, a2.val} : Finset Nat) = {b1.val, b2.val} := by
  ext z; simp only [mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · have hm : vmap a1 ∈ ({vmap b1, vmap b2} : B) := by rw [← hB]; simp
      simpa [Fin.ext_iff] using hm
    · have hm : vmap a2 ∈ ({vmap b1, vmap b2} : B) := by rw [← hB]; simp
      simpa [Fin.ext_iff] using hm
  · rintro (rfl | rfl)
    · have hm : vmap b1 ∈ ({vmap a1, vmap a2} : B) := by rw [hB]; simp
      simpa [Fin.ext_iff] using hm
    · have hm : vmap b2 ∈ ({vmap a1, vmap a2} : B) := by rw [hB]; simp
      simpa [Fin.ext_iff] using hm

lemma Sound.hmin (hs : Sound hM hd hc vmap cmap A s) :
    ∀ D, Valid c D → phi M A ≤ phi M D :=
  fun D hD => phi_le_of_phi2_le (hs.hmin2 D hD)

lemma Sound.ry_le_rdeg (hs : Sound hM hd hc vmap cmap A s) (v : Fin 12) :
    E19C4Micro.popc12 (get12 s.rYes v.val) ≤ rdeg M A (vmap v) := by
  rw [popc12_eq_card (get12_lt _ _)]
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  unfold rdeg
  rw [← nb_card hrem2 (vmap v)]
  refine card_le_card_of_injOn (fun u => vmap u) ?_ (fun a _ b _ h => vmap.injective h)
  intro u hu
  exact mem_nb.mpr (hs.hrYes v u (mem_filter.mp (mem_coe.mp hu)).2)

lemma Sound.rdeg_le_sub_rn (hs : Sound hM hd hc vmap cmap A s) (v : Fin 12) :
    rdeg M A (vmap v) ≤ 12 - E19C4Micro.popc12 (get12 s.rNo v.val) := by
  rw [popc12_eq_card (get12_lt _ _)]
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  unfold rdeg
  rw [← nb_card hrem2 (vmap v)]
  let R := (univ : Finset (Fin 12)).filter fun u => ({vmap v, vmap u} : B) ∈ remaining M A
  let N := (univ : Finset (Fin 12)).filter fun u => (get12 s.rNo v.val).testBit u.val = true
  have hRcard : R.card = (nb (remaining M A) (vmap v)).card := by
    refine card_bij (fun u _ => vmap u) ?_ (fun a _ b _ h => vmap.injective h) ?_
    · intro u hu; exact mem_nb.mpr (mem_filter.mp hu).2
    · intro y hy; exact ⟨vmap.symm y, mem_filter.mpr ⟨mem_univ _, by simpa using mem_nb.mp hy⟩, vmap.apply_symm_apply y⟩
  have hdisj : Disjoint R N := by
    rw [disjoint_left]; intro u huR huN
    exact hs.hrNo v u (mem_filter.mp huN).2 (mem_filter.mp huR).2
  have hle12 : (R ∪ N).card ≤ 12 := (card_le_card (subset_univ _)).trans (by simp)
  rw [card_union_of_disjoint hdisj, hRcard] at hle12
  change (nb (remaining M A) (vmap v)).card ≤ 12 - N.card
  omega

lemma Sound.uy_le_used (hs : Sound hM hd hc vmap cmap A s) (v : Fin 12) :
    E19C4Micro.popc7 (get7 s.uYes v.val) ≤ (used c A (vmap v)).card := by
  rw [popc7_eq_card (get7_lt _ _)]
  refine card_le_card_of_injOn (fun j => cmap j) ?_ (fun a _ b _ h => cmap.injective h)
  intro j hj
  exact hs.huYes v j (mem_filter.mp (mem_coe.mp hj)).2

lemma Sound.used_le_sub_un (hs : Sound hM hd hc vmap cmap A s) (v : Fin 12) :
    (used c A (vmap v)).card ≤ 7 - E19C4Micro.popc7 (get7 s.uNo v.val) := by
  rw [popc7_eq_card (get7_lt _ _)]
  let U := (univ : Finset (Fin 7)).filter fun j => cmap j ∈ used c A (vmap v)
  let N := (univ : Finset (Fin 7)).filter fun j => (get7 s.uNo v.val).testBit j.val = true
  have hUcard : U.card = (used c A (vmap v)).card := by
    refine card_bij (fun j _ => cmap j) ?_ (fun a _ b _ h => cmap.injective h) ?_
    · intro j hj; exact (mem_filter.mp hj).2
    · intro i hi; exact ⟨cmap.symm i, mem_filter.mpr ⟨mem_univ _, by simpa using hi⟩, cmap.apply_symm_apply i⟩
  have hdisj : Disjoint U N := by
    rw [disjoint_left]; intro j hjU hjN
    exact hs.huNo v j (mem_filter.mp hjN).2 (mem_filter.mp hjU).2
  have hle7 : (U ∪ N).card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
  rw [card_union_of_disjoint hdisj, hUcard] at hle7
  change (used c A (vmap v)).card ≤ 7 - N.card
  omega

lemma Sound.acCnt_le_ac (hs : Sound hM hd hc vmap cmap A s) (v : Fin 12) :
    get3 s.acCnt v.val ≤ ac A (vmap v) := by
  rw [hs.hacCnt v]
  let L := s.aEdges.filter fun e => e.1 = v.val ∨ e.2.1 = v.val
  have hnod : L.Pairwise fun e1 e2 => ({e1.1, e1.2.1} : Finset Nat) ≠ {e2.1, e2.2.1} :=
    hs.haEdges_nodup.filter _
  have hnodL : L.Nodup := hnod.imp fun h heq => h (by rw [heq])
  -- Map each e ∈ L to its corresponding entry in ai A (vmap v)
  let toE (e : Nat × Nat × Nat) : Entry :=
    if h : e ∈ s.aEdges then
      (({vmap ⟨e.1, (hs.haEdges_wf e h).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e h).2.1⟩} : B),
       cmap ⟨e.2.2, (hs.haEdges_wf e h).2.2.1⟩)
    else (∅, 0)
  have hcard : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodL).symm
  rw [hcard]
  refine card_le_card_of_injOn toE ?_ ?_
  · intro e he
    have heL : e ∈ L := List.mem_toFinset.mp (mem_coe.mp he)
    obtain ⟨heS, hev⟩ := List.mem_filter.mp heL
    simp only [toE, heS, ↓reduceDIte]
    refine mem_filter.mpr ⟨hs.haEdges_mem e heS, ?_⟩
    simp only [mem_insert, mem_singleton]
    rcases (show e.1 = v.val ∨ e.2.1 = v.val by simpa using hev) with h1 | h2
    · left; congr 1; exact Fin.ext h1.symm
    · right; congr 1; exact Fin.ext h2.symm
  · intro e1 he1 e2 he2 heq
    have h1L : e1 ∈ L := List.mem_toFinset.mp (mem_coe.mp he1)
    have h2L : e2 ∈ L := List.mem_toFinset.mp (mem_coe.mp he2)
    have h1S : e1 ∈ s.aEdges := (List.mem_filter.mp h1L).1
    have h2S : e2 ∈ s.aEdges := (List.mem_filter.mp h2L).1
    by_contra hne
    have hneq_pair : ({e1.1, e1.2.1} : Finset Nat) ≠ {e2.1, e2.2.1} :=
      pairwise_ne_of_mem (fun _ _ h => Ne.symm h) hnod h1L h2L hne
    simp only [toE, h1S, h2S, ↓reduceDIte] at heq
    exact hneq_pair (pair_nat_eq_of_vmap_eq (a1 := ⟨e1.1, (hs.haEdges_wf e1 h1S).1⟩)
      (a2 := ⟨e1.2.1, (hs.haEdges_wf e1 h1S).2.1⟩)
      (b1 := ⟨e2.1, (hs.haEdges_wf e2 h2S).1⟩)
      (b2 := ⟨e2.2.1, (hs.haEdges_wf e2 h2S).2.1⟩) (congrArg Prod.fst heq))

lemma Sound.setRdLo_sound (hs : Sound hM hd hc vmap cmap A s)
    {v : Fin 12} {val : Nat} (hval : val ≤ rdeg M A (vmap v)) :
    Sound hM hd hc vmap cmap A (setRdLo s v.val val) := by
  unfold setRdLo
  dsimp only
  by_cases hgt : val > get3 s.rdLo v.val
  · rw [if_pos hgt]
    have hval5 : val ≤ 5 := hval.trans (hs.hr5 (vmap v))
    have hand : val &&& 7 = val := by
      have : ∀ x : Fin 6, x.val &&& 7 = x.val := by decide
      exact this ⟨val, by omega⟩
    refine
      { hs with
        hrdLo := fun x => by
          rw [get3_set3 v.isLt x.isLt]
          split_ifs with hxv
          · rw [hand, show x = v from Fin.ext hxv]; exact hval
          · exact hs.hrdLo x
        hm5_lt := by
          dsimp only
          split_ifs
          · exact or_lt_4096 hs.hm5_lt (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) v.isLt)
          · exact hs.hm5_lt
        hmust5 := fun x hx => by
          dsimp only at hx
          split_ifs at hx with h5
          · rw [Nat.testBit_or, testBit_one_shiftLeft] at hx
            rcases Bool.or_eq_true_iff.mp hx with h1 | h2
            · exact hs.hmust5 x h1
            · have hvx : v = x := Fin.ext (of_decide_eq_true h2)
              subst hvx
              have h5' : val = 5 := by simpa using h5
              have hr5 := hs.hr5 (vmap v)
              omega
          · exact hs.hmust5 x hx }
  · rw [if_neg hgt]; exact hs

lemma Sound.setRdHi_sound (hs : Sound hM hd hc vmap cmap A s)
    {v : Fin 12} {val : Nat} (hval : rdeg M A (vmap v) ≤ val) :
    Sound hM hd hc vmap cmap A (setRdHi s v.val val) := by
  unfold setRdHi
  dsimp only
  by_cases hlt : val < get3 s.rdHi v.val
  · rw [if_pos hlt]
    have hval7 : val < 8 := lt_of_lt_of_le hlt (Nat.le_of_lt (get3_lt _ _))
    have hand : val &&& 7 = val := by
      have : ∀ x : Fin 8, x.val &&& 7 = x.val := by decide
      exact this ⟨val, hval7⟩
    refine
      { hs with
        hrdHi := fun x => by
          rw [get3_set3 v.isLt x.isLt]
          split_ifs with hxv
          · rw [hand, show x = v from Fin.ext hxv]; exact hval
          · exact hs.hrdHi x
        hc5_lt := by
          dsimp only
          split_ifs
          · exact lt_of_le_of_lt (Nat.sub_le _ _) hs.hc5_lt
          · exact hs.hc5_lt
        hcan5 := fun x hx => by
          dsimp only
          by_cases h5 : val < 5
          · have hxv : x ≠ v := fun h => by subst h; omega
            have hclr : (if (decide (val < 5) && (s.can5 &&& (1 <<< v.val)) != 0) = true then s.can5 - (1 <<< v.val) else s.can5) =
                (if (s.can5 &&& (1 <<< v.val)) != 0 then s.can5 - (1 <<< v.val) else s.can5) := by
              simp [h5]
            rw [hclr, testBit_clrBit, if_neg (fun h => hxv (Fin.ext h))]
            exact hs.hcan5 x hx
          · have hcond : (decide (val < 5) && (s.can5 &&& (1 <<< v.val)) != 0) = false := by
              simp [h5]
            rw [if_neg (by simp [hcond])]
            exact hs.hcan5 x hx }
  · rw [if_neg hlt]; exact hs

lemma Sound.d5_bounds (hs : Sound hM hd hc vmap cmap A s) (u : Fin 12) :
    E19C4Micro.popc12 (get12 s.rYes u.val &&& s.must5) ≤ (nb (remaining M A) (vmap u) ∩ S5 M A).card ∧
    (nb (remaining M A) (vmap u) ∩ S5 M A).card ≤
      E19C4Micro.popc12 ((0xfff - get12 s.rNo u.val) &&& s.can5) := by
  constructor
  · rw [popc12_eq_card (and_lt_4096 hs.hm5_lt)]
    refine card_le_card_of_injOn (fun x => vmap x) ?_ (fun a _ b _ h => vmap.injective h)
    intro x hx
    have htb := (mem_filter.mp (mem_coe.mp hx)).2
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    exact mem_inter.mpr ⟨mem_nb.mpr (hs.hrYes u x htb.1), mem_filter.mpr ⟨mem_univ _, hs.hmust5 x htb.2⟩⟩
  · rw [popc12_eq_card (and_lt_4096 hs.hc5_lt)]
    refine card_le_card_of_injOn (fun y => vmap.symm y) ?_ (fun a _ b _ h => vmap.symm.injective h)
    intro y hy
    obtain ⟨hyR, hyS⟩ := mem_inter.mp (mem_coe.mp hy)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_compl12 (get12_lt _ _) (vmap.symm y).isLt]
    refine ⟨?_, hs.hcan5 (vmap.symm y) (by simpa using (mem_filter.mp hyS).2)⟩
    rw [Bool.not_eq_true']
    by_contra h
    have ht : (get12 s.rNo u.val).testBit (vmap.symm y).val = true := Bool.eq_true_of_not_eq_false h
    exact hs.hrNo u (vmap.symm y) ht (by simpa using mem_nb.mp hyR)

lemma Sound.c5w_upper (hs : Sound hM hd hc vmap cmap A s) (w u : Fin 12) :
    ((nb (remaining M A) (vmap w) ∩ S5 M A).erase (vmap u)).card ≤
      E19C4Micro.popc12 (((0xfff - get12 s.rNo w.val) &&& s.can5) &&& (0xfff - (1 <<< u.val))) := by
  rw [popc12_eq_card (and_lt_4096 (sub_lt_4096 _))]
  refine card_le_card_of_injOn (fun y => vmap.symm y) ?_ (fun a _ b _ h => vmap.symm.injective h)
  intro y hy
  obtain ⟨hyu, hyI⟩ := mem_erase.mp (mem_coe.mp hy)
  obtain ⟨hyR, hyS⟩ := mem_inter.mp hyI
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      testBit_compl12 (get12_lt _ _) (vmap.symm y).isLt,
      testBit_compl12 (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) u.isLt) (vmap.symm y).isLt,
      testBit_one_shiftLeft]
  refine ⟨⟨?_, hs.hcan5 (vmap.symm y) (by simpa using (mem_filter.mp hyS).2)⟩, ?_⟩
  · rw [Bool.not_eq_true']
    by_contra h
    exact hs.hrNo w (vmap.symm y) (Bool.eq_true_of_not_eq_false h) (by simpa using mem_nb.mp hyR)
  · simp [show u.val ≠ (vmap.symm y).val from fun he => hyu (by rw [← vmap.apply_symm_apply y, ← Fin.ext he])]

-- Soundness of chkDirFast: if ({vmap v, vmap w}, cmap col) ∈ A, then chkDirFast MUST return true!
lemma Sound.chkDirFast_true (hs : Sound hM hd hc vmap cmap A s)
    {v w : Fin 12} {col : Fin 7} {rhw : Nat}
    (hp : (({vmap v, vmap w} : B), cmap col) ∈ A)
    (hrhw : rdeg M A (vmap w) ≤ rhw) :
    chkDirFast s v.val w.val (get12 s.rYes v.val) (get12 s.rYes w.val) (mkNoCMask s.uNo col.val) rhw = true := by
  unfold chkDirFast
  let noC := mkNoCMask s.uNo col.val
  let rv := get12 s.rYes v.val
  let rw_m := get12 s.rYes w.val
  let trig := rv &&& noC
  have htrig_bit : ∀ u : Fin 12, trig.testBit u.val = true →
      ({vmap v, vmap u} : B) ∈ remaining M A ∧ cmap col ∉ used c A (vmap u) := by
    intro u hu
    rw [Nat.testBit_and, Bool.and_eq_true] at hu
    have hno := hu.2
    rw [testBit_mkNoCMask s.uNo col.val col.isLt u.val, if_pos u.isLt] at hno
    exact ⟨hs.hrYes v u hu.1, hs.huNo u col hno⟩
  dsimp only
  by_cases htz : trig == 0
  · rw [if_pos (by simpa [trig, rv, noC] using htz)]
  · rw [if_neg (by simpa [trig, rv, noC] using htz)]
    -- Since trig ≠ 0, there exists some u0 < 12 with trig.testBit u0 = true!
    have hex_u : ∃ u0 : Fin 12, trig.testBit u0.val = true := by
      have hne : trig ≠ 0 := by simpa using htz
      obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero hne
      have hk12 : k < 12 := by
        by_contra! hge
        have hlt : trig < 4096 := and_lt_4096 (mkNoCMask_lt s.uNo col.val col.isLt)
        have hf : trig.testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
        rw [hf] at hk; exact Bool.noConfusion hk
      exact ⟨⟨k, hk12⟩, hk⟩
    obtain ⟨u0, hu0⟩ := hex_u
    obtain ⟨hvu0R, hcu0⟩ := htrig_bit u0 hu0
    -- By recolor_used_univ, used v ∪ used w = univ, so uNo v &&& uNo w = 0!
    have hdisj_un : (get7 s.uNo v.val &&& get7 s.uNo w.val) == 0 := by
      rw [beq_iff_eq]
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hj : j < 7
      · by_contra hne
        have ht : ((get7 s.uNo v.val).testBit j && (get7 s.uNo w.val).testBit j) = true :=
          Bool.eq_true_of_not_eq_false hne
        rw [Bool.and_eq_true] at ht
        have hun := recolor_used_univ hs.hA hs.hmin (by simpa [pair_comm] using hvu0R) hp hcu0
        have hm : cmap ⟨j, hj⟩ ∈ used c A (vmap v) ∪ used c A (vmap w) := hun ▸ mem_univ _
        rcases mem_union.mp hm with h1 | h2
        · exact hs.huNo v ⟨j, hj⟩ ht.1 h1
        · exact hs.huNo w ⟨j, hj⟩ ht.2 h2
      · rw [testBit_get7, if_neg hj]; rfl
    rw [if_neg (by simp [beq_iff_eq.mp hdisj_un])]
    -- Induct on n ≤ 12 for chkDirFast.go: for ANY rem whose set bits are all in trig, go returns true!
    suffices hgo : ∀ (n : Nat) (_hn : n ≤ 12) (rem : Nat),
        (∀ k, rem.testBit k = true → trig.testBit k = true) →
        chkDirFast.go s rhw (rw_m &&& noC)
          (if (s.can5 &&& 1 <<< v.val != 0) = true then 1 else 0)
          (s.must5 &&& 1 <<< v.val != 0) ((0xfff - get12 s.rNo w.val) &&& s.can5)
          (rw_m &&& rv &&& s.must5) n rem = true by
      exact hgo 12 (le_refl 12) trig (fun _ h => h)
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn rem hrem
      unfold chkDirFast.go
      by_cases hrz : rem == 0
      · simp [hrz]
      · simp only [hrz, Bool.false_eq_true, ↓reduceIte]
        rw [bne_zero_and_shiftLeft]
        by_cases hbit : rem.testBit n = true
        · simp only [hbit, ↓reduceIte]
          let u : Fin 12 := ⟨n, by omega⟩
          have hu_trig : trig.testBit u.val = true := hrem n hbit
          obtain ⟨hvuR, hcu⟩ := htrig_bit u hu_trig
          -- Check 1: swap_rdeg_ge -> rdeg u ≤ rdeg w + 1 -> !(rlu > 0 && rhw + 1 < rlu)
          have hsw := (swap_rdeg_ge hs.hA hs.hmin (by simpa [pair_comm] using hvuR) hp hcu).2
          have hrlu := hs.hrdLo u
          have hc1 : (decide (get3 s.rdLo n > 0) && decide (rhw + 1 < get3 s.rdLo n)) = false := by
            have hrlu' : get3 s.rdLo n ≤ rdeg M A (vmap u) := hrlu
            have : ¬ (rhw + 1 < get3 s.rdLo n) := by omega
            simp [this]
          simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          -- Check 2: l3 -> (rwNoC &&& (0xfff - uBit)) == 0
          have hc2 : (((rw_m &&& noC) &&& (0xfff - (1 <<< n))) != 0) = false := by
            simp only [bne_eq_false_iff_eq]
            apply Nat.eq_of_testBit_eq; intro z
            rw [Nat.testBit_and, Nat.testBit_and, Nat.zero_testBit]
            by_cases hz : z < 12
            · rw [testBit_compl12 (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) u.isLt) hz,
                  testBit_one_shiftLeft]
              by_cases hzn : n = z
              · subst hzn; simp
              · by_contra hne
                have ht := Bool.eq_true_of_not_eq_false hne
                rw [Bool.and_eq_true, Bool.and_eq_true] at ht
                have hno := ht.1.2
                rw [testBit_mkNoCMask s.uNo col.val col.isLt z, if_pos hz] at hno
                have hcz := no_two_add_after_drop hs.hA hs.hmin hp hvuR hcu (hs.hrYes w ⟨z, hz⟩ ht.1.1)
                  (fun he => hzn (congrArg Fin.val (vmap.injective he)).symm)
                exact hs.huNo ⟨z, hz⟩ col hno hcz
            · rw [testBit_get12, if_neg hz]; rfl
          simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          -- Check 3: okPhi2 = true!
          have hokPhi2 : (if (s.must5 &&& 1 <<< n != 0) && decide (rhw < 5) then
              let d5u := E19C4Micro.popc12 (get12 s.rYes n &&& s.must5)
              let c5w := (0xfff - get12 s.rNo w.val) &&& s.can5 &&& (0xfff - 1 <<< n)
              if E19C4Micro.popc12 c5w + (if (s.can5 &&& 1 <<< v.val != 0) = true then 1 else 0) < d5u then false
              else if (s.must5 &&& 1 <<< v.val != 0) && (rw_m &&& rv &&& s.must5 &&& (0xfff - 1 <<< n) != 0) then false
              else true else true) = true := by
            by_cases hcond : ((s.must5 &&& 1 <<< n != 0) = true ∧ rhw < 5)
            · have hm5u : s.must5.testBit u.val = true := by simpa [bne_zero_and_shiftLeft] using hcond.1
              have hru5 : rdeg M A (vmap u) = 5 := hs.hmust5 u hm5u
              have hrw4 : rdeg M A (vmap w) ≤ 4 := by omega
              obtain ⟨hrw_eq4, hDv, hphi_eq, hrD, he5_eq⟩ :=
                phi2_swap_54 hs.hA hs.hmin2 hs.hr5 hp hvuR hcu hru5 hrw4
              have he5_le : e5 M A ≤ e5 M (insert ({vmap v, vmap u}, cmap col) (A.erase ({vmap v, vmap w}, cmap col))) :=
                e5_le_of_phi2_le (hs.hmin2 _ hDv) hphi_eq.symm
              have hd5u_le := (hs.d5_bounds u).1
              have hc5w_ge := hs.c5w_upper w u
              have hv5_ge : (if rdeg M A (vmap v) = 5 then 1 else 0) ≤
                  (if (s.can5 &&& 1 <<< v.val != 0) = true then 1 else 0) := by
                split_ifs with h1 h2
                · exact le_refl 1
                · exact (h2 (by rw [bne_zero_and_shiftLeft]; exact hs.hcan5 v h1)).elim
                · omega
                · exact le_refl 0
              have hd5u_le' : E19C4Micro.popc12 (get12 s.rYes n &&& s.must5) ≤ (nb (remaining M A) (vmap u) ∩ S5 M A).card := hd5u_le
              have hc5w_ge' : ((nb (remaining M A) (vmap w) ∩ S5 M A).erase (vmap u)).card ≤
                  E19C4Micro.popc12 (((0xfff - get12 s.rNo w.val) &&& s.can5) &&& (0xfff - 1 <<< n)) := hc5w_ge
              have hnot_lt : ¬ (E19C4Micro.popc12 (((0xfff - get12 s.rNo w.val) &&& s.can5) &&& (0xfff - 1 <<< n)) +
                  (if (s.can5 &&& 1 <<< v.val != 0) = true then 1 else 0) <
                  E19C4Micro.popc12 (get12 s.rYes n &&& s.must5)) := by omega
              have hno_tri : ¬ ((s.must5 &&& 1 <<< v.val != 0) = true ∧
                  (rw_m &&& rv &&& s.must5 &&& (0xfff - 1 <<< n) != 0) = true) := by
                rintro ⟨hv5m, htri⟩
                have hrv5 : rdeg M A (vmap v) = 5 := hs.hmust5 v (by simpa [bne_zero_and_shiftLeft] using hv5m)
                have hne : (rw_m &&& rv &&& s.must5 &&& (0xfff - 1 <<< n)) ≠ 0 := by simpa using htri
                obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero hne
                have hx12 : x < 12 := by
                  by_contra! hge
                  have hlt : (rw_m &&& rv &&& s.must5 &&& (0xfff - 1 <<< n)) < 4096 := and_lt_4096 (sub_lt_4096 _)
                  have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
                  rw [hf] at hx; exact Bool.noConfusion hx
                rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
                    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                    testBit_compl12 (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) u.isLt) hx12,
                    testBit_one_shiftLeft] at hx
                let xf : Fin 12 := ⟨x, hx12⟩
                have hxu : xf ≠ u := fun h => by
                  have : n = x := (congrArg Fin.val h).symm
                  have h2 := hx.2; rw [decide_eq_true this] at h2; simp at h2
                have hwxR := hs.hrYes w xf hx.1.1.1
                have hvxR := hs.hrYes v xf hx.1.1.2
                have hrx5 := hs.hmust5 xf hx.1.2
                -- In swapped D, {vmap v, vmap w}, {vmap w, vmap xf}, {vmap v, vmap xf} form a C_3 in S5(D)!
                let D := insert (({vmap v, vmap u} : B), cmap col) (A.erase (({vmap v, vmap w} : B), cmap col))
                have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => by
                  rw [hphi_eq]; exact hs.hmin E hE
                have hremD := mem_remaining_swap hs.hA hp hvuR
                have hvw : vmap v ≠ vmap w := mem_pair_ne (hs.hA.1 _ hp).1
                have hvu_ne : vmap v ≠ vmap u := mem_pair_ne (mem_sdiff.mp hvuR).1
                have huw : vmap u ≠ vmap w := fun h => (mem_sdiff.mp hvuR).2 (mem_image.mpr ⟨_, hp, by rw [h]⟩)
                have hxv_ne : vmap xf ≠ vmap v := (mem_pair_ne (mem_sdiff.mp hvxR).1).symm
                have hxw_ne : vmap xf ≠ vmap w := (mem_pair_ne (mem_sdiff.mp hwxR).1).symm
                have hxu_ne : vmap xf ≠ vmap u := fun h => hxu (vmap.injective h)
                have hvwD : ({vmap v, vmap w} : B) ∈ remaining M D := by rw [hremD]; exact mem_insert_self _ _
                have hwxD : ({vmap w, vmap xf} : B) ∈ remaining M D := by
                  rw [hremD]; refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hwxR⟩)
                  intro h; have : vmap w ∈ ({vmap v, vmap u} : B) := h ▸ (by simp); simp [hvw.symm, huw.symm] at this
                have hvxD : ({vmap v, vmap xf} : B) ∈ remaining M D := by
                  rw [hremD]; refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hvxR⟩)
                  intro h; have : vmap xf ∈ ({vmap v, vmap u} : B) := h ▸ (by simp); simp [hxv_ne, hxu_ne] at this
                have hvD5 : rdeg M D (vmap v) = 5 := by rw [hrD]; simp [hvu_ne, hvw, hrv5]
                have hwD5 : rdeg M D (vmap w) = 5 := by rw [hrD]; simp [huw.symm]
                have hxD5 : rdeg M D (vmap xf) = 5 := by rw [hrD]; simp [hxu_ne, hxw_ne, hrx5]
                exact no_c3 hM hd hc hDv hminD hvD5 hwD5 hxD5 hvwD hwxD hvxD
              dsimp only
              rw [if_pos (by simp [hcond.1, hcond.2]), if_neg hnot_lt]
              rw [if_neg (by intro h; simp only [Bool.and_eq_true] at h; exact hno_tri h)]
            · rw [if_neg (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hcond h)]
          rw [if_neg (by rw [hokPhi2]; decide)]
          apply ih (by omega)
          intro k hk
          have hsub : rem - (1 <<< n) = rem - 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
          rw [hsub, testBit_sub_two_pow hbit] at hk
          by_cases hkn : k = n
          · rw [if_pos hkn] at hk; exact absurd hk Bool.false_ne_true
          · rw [if_neg hkn] at hk; exact hrem k hk
        · have hbitf : rem.testBit n = false := Bool.eq_false_iff.mpr hbit
          simp only [hbitf, Bool.false_eq_true, ↓reduceIte]
          exact ih (by omega) rem hrem

-- Soundness of applyDirFast
lemma Sound.applyDirFast_sound (hs : Sound hM hd hc vmap cmap A s)
    {v w : Fin 12} {col : Fin 7}
    (hp : (({vmap v, vmap w} : B), cmap col) ∈ A) :
    Sound hM hd hc vmap cmap A (applyDirFast s v.val w.val (get12 s.rYes v.val) (mkNoCMask s.uNo col.val)) := by
  unfold applyDirFast
  let noC := mkNoCMask s.uNo col.val
  let rv := get12 s.rYes v.val
  let trig := rv &&& noC
  have htrig_bit : ∀ u : Fin 12, trig.testBit u.val = true →
      ({vmap v, vmap u} : B) ∈ remaining M A ∧ cmap col ∉ used c A (vmap u) := by
    intro u hu
    rw [Nat.testBit_and, Bool.and_eq_true] at hu
    have hno := hu.2
    rw [testBit_mkNoCMask s.uNo col.val col.isLt u.val, if_pos u.isLt] at hno
    exact ⟨hs.hrYes v u hu.1, hs.huNo u col hno⟩
  dsimp only
  by_cases htz : trig == 0
  · rw [if_pos (by simpa [trig, rv, noC] using htz)]; exact hs
  · rw [if_neg (by simpa [trig, rv, noC] using htz)]
    have hex_u : ∃ u0 : Fin 12, trig.testBit u0.val = true := by
      have hne : trig ≠ 0 := by simpa using htz
      obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero hne
      have hk12 : k < 12 := by
        by_contra! hge
        have hlt : trig < 4096 := and_lt_4096 (mkNoCMask_lt s.uNo col.val col.isLt)
        have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
        rw [hf] at hk; exact Bool.noConfusion hk
      exact ⟨⟨k, hk12⟩, hk⟩
    obtain ⟨u0, hu0⟩ := hex_u
    obtain ⟨hvu0R, hcu0⟩ := htrig_bit u0 hu0
    have hun := recolor_used_univ hs.hA hs.hmin (by simpa [pair_comm] using hvu0R) hp hcu0
    have hs1 : Sound hM hd hc vmap cmap A
        { s with uYes := or7 (or7 s.uYes w.val (get7 s.uNo v.val)) v.val (get7 s.uNo w.val) } :=
      { hs with
        huYes := fun x j hj => by
          rw [testBit_or7 v.isLt x.isLt j.isLt] at hj
          split_ifs at hj with hxv
          · have hxv' : x = v := Fin.ext hxv; subst hxv'
            rw [testBit_or7 w.isLt x.isLt j.isLt] at hj
            rcases Bool.or_eq_true_iff.mp hj with h1 | h2
            · split_ifs at h1 with hxw
              · exact (mem_pair_ne (hs.hA.1 _ hp).1 (congrArg vmap (Fin.ext hxw))).elim
              · exact hs.huYes x j h1
            · exact (mem_union.mp (by rw [hun]; exact mem_univ (cmap j))).resolve_right (hs.huNo w j h2)
          · rw [testBit_or7 w.isLt x.isLt j.isLt] at hj
            split_ifs at hj with hxw
            · have hxw' : x = w := Fin.ext hxw; subst hxw'
              rcases Bool.or_eq_true_iff.mp hj with h1 | h2
              · exact hs.huYes x j h1
              · exact (mem_union.mp (hun ▸ mem_univ (cmap j))).resolve_left (hs.huNo v j h2)
            · exact hs.huYes x j hj }
    suffices hgo : ∀ (n : Nat) (_hn : n ≤ 12) (rem : Nat) (st : State),
        Sound hM hd hc vmap cmap A st →
        (∀ k, rem.testBit k = true → trig.testBit k = true) →
        Sound hM hd hc vmap cmap A (applyDirFast.go w.val n rem st) by
      exact hgo 12 (le_refl 12) trig _ hs1 (fun _ h => h)
    intro n
    induction n with
    | zero => intro _ _ st hst _; exact hst
    | succ n ih =>
      intro hn rem st hst hrem
      unfold applyDirFast.go
      by_cases hrz : rem == 0
      · simp [hrz]; exact hst
      · simp only [hrz, Bool.false_eq_true, ↓reduceIte]
        rw [bne_zero_and_shiftLeft]
        by_cases hbit : rem.testBit n = true
        · simp only [hbit, ↓reduceIte]
          let u : Fin 12 := ⟨n, by omega⟩
          obtain ⟨hvuR, hcu⟩ := htrig_bit u (hrem n hbit)
          have hsw := (swap_rdeg_ge hst.hA hst.hmin (by simpa [pair_comm] using hvuR) hp hcu).2
          have hrlu := hst.hrdLo u
          have hst' : Sound hM hd hc vmap cmap A (if get3 st.rdLo n > 0 then setRdLo st w.val (get3 st.rdLo n - 1) else st) := by
            split_ifs with hpos
            · exact hst.setRdLo_sound (v := w) (by have hrlu' : get3 st.rdLo n ≤ rdeg M A (vmap u) := hrlu; omega)
            · exact hst
          apply ih (by omega) _ _ hst'
          intro k hk
          have hsub : rem - (1 <<< n) = rem - 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
          rw [hsub, testBit_sub_two_pow hbit] at hk
          by_cases hkn : k = n
          · rw [if_pos hkn] at hk; exact absurd hk Bool.false_ne_true
          · rw [if_neg hkn] at hk; exact hrem k hk
        · have hbitf : rem.testBit n = false := Bool.eq_false_iff.mpr hbit
          simp only [hbitf, Bool.false_eq_true, ↓reduceIte]
          exact ih (by omega) rem st hst hrem

private lemma setRdHi_rYes (s : State) (v val : Nat) : (setRdHi s v val).rYes = s.rYes := by
  unfold setRdHi; dsimp only; split_ifs <;> rfl

private lemma setRdHi_uNo (s : State) (v val : Nat) : (setRdHi s v val).uNo = s.uNo := by
  unfold setRdHi; dsimp only; split_ifs <;> rfl

private lemma setRdLo_rYes (s : State) (v val : Nat) : (setRdLo s v val).rYes = s.rYes := by
  unfold setRdLo; dsimp only; split_ifs <;> rfl

private lemma setRdLo_uNo (s : State) (v val : Nat) : (setRdLo s v val).uNo = s.uNo := by
  unfold setRdLo; dsimp only; split_ifs <;> rfl

private lemma applyDirFast_go_rYes (w n rem : Nat) (st : State) :
    (applyDirFast.go w n rem st).rYes = st.rYes := by
  induction n generalizing rem st with
  | zero => rfl
  | succ n ih =>
    unfold applyDirFast.go; dsimp only
    split_ifs <;> try rfl
    · rw [ih, setRdLo_rYes]
    · rw [ih]
    · rw [ih]

private lemma applyDirFast_go_uNo (w n rem : Nat) (st : State) :
    (applyDirFast.go w n rem st).uNo = st.uNo := by
  induction n generalizing rem st with
  | zero => rfl
  | succ n ih =>
    unfold applyDirFast.go; dsimp only
    split_ifs <;> try rfl
    · rw [ih, setRdLo_uNo]
    · rw [ih]
    · rw [ih]

private lemma applyDirFast_rYes (s : State) (v w rv noC : Nat) :
    (applyDirFast s v w rv noC).rYes = s.rYes := by
  unfold applyDirFast; dsimp only
  split_ifs
  · rfl
  · rw [applyDirFast_go_rYes]

private lemma applyDirFast_uNo (s : State) (v w rv noC : Nat) :
    (applyDirFast s v w rv noC).uNo = s.uNo := by
  unfold applyDirFast; dsimp only
  split_ifs
  · rfl
  · rw [applyDirFast_go_uNo]

-- Soundness of addAEdgeHoisted: if ({vmap a, vmap b}, cmap col) ∈ A and is NOT in s.aEdges,
-- then addAEdgeHoisted MUST succeed and return a Sound state!
lemma Sound.addAEdgeHoisted_some (hs : Sound hM hd hc vmap cmap A s)
    {a b : Fin 12} {col : Fin 7}
    (hp : (({vmap a, vmap b} : B), cmap col) ∈ A)
    (hfresh : ∀ e ∈ s.aEdges, ({e.1, e.2.1} : Finset Nat) ≠ {a.val, b.val}) :
    let rva := get12 s.rYes a.val
    let rda := max (get3 s.rdLo a.val) (E19C4Micro.popc12 rva)
    let aca := get3 s.acCnt a.val
    let uya := E19C4Micro.popc7 (get7 s.uYes a.val ||| (1 <<< col.val))
    let rha := min (get3 s.rdHi a.val) (min (8 - aca - 1) (9 - uya))
    let noC := mkNoCMask s.uNo col.val
    aca + rda + 1 ≤ 8 ∧ uya + rda ≤ 9 ∧ rda ≤ rha ∧
    ∃ t, addAEdgeHoisted s a.val b.val col.val rva aca rha noC = some t ∧
      Sound hM hd hc vmap cmap A t := by
  intro rva rda aca uya rha noC
  have hab : a ≠ b := fun h => by subst h; exact mem_pair_ne (hs.hA.1 _ hp).1 rfl
  have hnot_mem : (a.val, b.val, col.val) ∉ s.aEdges := fun hm => hfresh _ hm rfl
  have hcol_used_a : cmap col ∈ used c A (vmap a) := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
  have hcol_used_b : cmap col ∈ used c A (vmap b) := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
  -- acCnt a + 1 ≤ ac A (vmap a) because ({vmap a, vmap b}, cmap col) is NOT in s.aEdges!
  have hac_strict : ∀ x : Fin 12, (x = a ∨ x = b) → get3 s.acCnt x.val + 1 ≤ ac A (vmap x) := by
    intro x hx
    rw [hs.hacCnt x]
    let L := s.aEdges.filter fun e => e.1 = x.val ∨ e.2.1 = x.val
    have hnod : L.Pairwise fun e1 e2 => ({e1.1, e1.2.1} : Finset Nat) ≠ {e2.1, e2.2.1} :=
      hs.haEdges_nodup.filter _
    have hnodL : L.Nodup := hnod.imp fun h heq => h (by rw [heq])
    let toE (e : Nat × Nat × Nat) : Entry :=
      if h : e ∈ s.aEdges then
        (({vmap ⟨e.1, (hs.haEdges_wf e h).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e h).2.1⟩} : B),
         cmap ⟨e.2.2, (hs.haEdges_wf e h).2.2.1⟩)
      else (∅, 0)
    have hp_ai : (({vmap a, vmap b} : B), cmap col) ∈ ai A (vmap x) := by
      refine mem_filter.mpr ⟨hp, ?_⟩
      rcases hx with rfl | rfl <;> simp
    have hsub : L.toFinset.image toE ⊆ (ai A (vmap x)).erase (({vmap a, vmap b} : B), cmap col) := by
      intro p hp_im
      obtain ⟨e, he, rfl⟩ := mem_image.mp hp_im
      have heL : e ∈ L := List.mem_toFinset.mp he
      obtain ⟨heS, hex⟩ := List.mem_filter.mp heL
      simp only [toE, heS, ↓reduceDIte]
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hs.haEdges_mem e heS, ?_⟩⟩
      · intro heq
        exact hfresh e heS (pair_nat_eq_of_vmap_eq (a1 := ⟨e.1, (hs.haEdges_wf e heS).1⟩)
          (a2 := ⟨e.2.1, (hs.haEdges_wf e heS).2.1⟩) (b1 := a) (b2 := b) (congrArg Prod.fst heq))
      · simp only [mem_insert, mem_singleton]
        rcases (show e.1 = x.val ∨ e.2.1 = x.val by simpa using hex) with h1 | h2
        · left; congr 1; exact Fin.ext h1.symm
        · right; congr 1; exact Fin.ext h2.symm
    have hinj : Set.InjOn toE (L.toFinset : Set (Nat × Nat × Nat)) := by
      intro e1 he1 e2 he2 heq
      have h1L : e1 ∈ L := List.mem_toFinset.mp (mem_coe.mp he1)
      have h2L : e2 ∈ L := List.mem_toFinset.mp (mem_coe.mp he2)
      have h1S : e1 ∈ s.aEdges := (List.mem_filter.mp h1L).1
      have h2S : e2 ∈ s.aEdges := (List.mem_filter.mp h2L).1
      by_contra hne
      have hneq_pair := pairwise_ne_of_mem (fun _ _ h => Ne.symm h) hnod h1L h2L hne
      simp only [toE, h1S, h2S, ↓reduceDIte] at heq
      exact hneq_pair (pair_nat_eq_of_vmap_eq (a1 := ⟨e1.1, (hs.haEdges_wf e1 h1S).1⟩)
        (a2 := ⟨e1.2.1, (hs.haEdges_wf e1 h1S).2.1⟩)
        (b1 := ⟨e2.1, (hs.haEdges_wf e2 h2S).1⟩)
        (b2 := ⟨e2.2.1, (hs.haEdges_wf e2 h2S).2.1⟩) (congrArg Prod.fst heq))
    have hcard_le := card_le_card hsub
    rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodL] at hcard_le
    have her := card_erase_add_one hp_ai
    have hcard_er : ((ai A (vmap x)).erase (({vmap a, vmap b} : B), cmap col)).card + 1 = ac A (vmap x) := her
    change L.length + 1 ≤ ac A (vmap x)
    omega
  have haca1 : aca + 1 ≤ ac A (vmap a) := hac_strict a (Or.inl rfl)
  have hacb1 : get3 s.acCnt b.val + 1 ≤ ac A (vmap b) := hac_strict b (Or.inr rfl)
  have huy_le : ∀ x : Fin 12, (x = a ∨ x = b) →
      E19C4Micro.popc7 (get7 s.uYes x.val ||| (1 <<< col.val)) ≤ (used c A (vmap x)).card := by
    intro x hx
    rw [popc7_eq_card (or_lt_128 (get7_lt _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) col.isLt))]
    refine card_le_card_of_injOn (fun j => cmap j) ?_ (fun i1 _ i2 _ h => cmap.injective h)
    intro j hj
    have htb := (mem_filter.mp (mem_coe.mp hj)).2
    rw [Nat.testBit_or, testBit_one_shiftLeft] at htb
    rcases Bool.or_eq_true_iff.mp htb with h1 | h2
    · exact hs.huYes x j h1
    · have hcj : col = j := Fin.ext (of_decide_eq_true h2)
      subst hcj
      rcases hx with rfl | rfl <;> assumption
  have hrda_le : rda ≤ rdeg M A (vmap a) := max_le (hs.hrdLo a) (hs.ry_le_rdeg a)
  have h7a := rdeg_add_ac_le_eight hd hs.hA (vmap a)
  have h9a := rdeg_add_used_le_nine hM hd hc hs.hA (vmap a)
  have huya_le := huy_le a (Or.inl rfl)
  have hrha_ge : rdeg M A (vmap a) ≤ rha := by
    have := hs.hrdHi a; omega
  have h1a : aca + rda + 1 ≤ 8 := by omega
  have h2a : uya + rda ≤ 9 := by omega
  have h3a : rda ≤ rha := by omega
  refine ⟨h1a, h2a, h3a, ?_⟩
  -- Now unfold addAEdgeHoisted and check all guards pass!
  unfold addAEdgeHoisted
  dsimp only
  let rvb := get12 s.rYes b.val
  let rdb := max (get3 s.rdLo b.val) (E19C4Micro.popc12 rvb)
  let acb := get3 s.acCnt b.val
  let uyb := E19C4Micro.popc7 (get7 s.uYes b.val ||| (1 <<< col.val))
  let rhb := min (get3 s.rdHi b.val) (min (8 - acb - 1) (9 - uyb))
  have hrdb_le : rdb ≤ rdeg M A (vmap b) := max_le (hs.hrdLo b) (hs.ry_le_rdeg b)
  have h7b := rdeg_add_ac_le_eight hd hs.hA (vmap b)
  have h9b := rdeg_add_used_le_nine hM hd hc hs.hA (vmap b)
  have huyb_le := huy_le b (Or.inr rfl)
  have hrhb_ge : rdeg M A (vmap b) ≤ rhb := by
    have := hs.hrdHi b; omega
  have hg1 : ¬ (acb + rdb + 1 > 8) := by omega
  have hg2 : ¬ (uyb + rdb > 9) := by omega
  have hg3 : ¬ (rdb > rhb) := by omega
  have hchk1 : chkDirFast s a.val b.val rva rvb noC rhb = true := hs.chkDirFast_true hp hrhb_ge
  have hchk2 : chkDirFast s b.val a.val rvb rva noC rha = true := hs.chkDirFast_true (by simpa [pair_comm] using hp) hrha_ge
  have hchk_both : ((!chkDirFast s a.val b.val rva rvb noC rhb) || (!chkDirFast s b.val a.val rvb rva noC rha)) = false := by
    rw [hchk1, hchk2]; rfl
  rw [if_neg hg1, if_neg hg2, if_neg hg3, if_neg (by dsimp only [rva, rvb, rha, rhb, noC] at hchk_both ⊢; rw [hchk_both]; exact Bool.false_ne_true)]
  refine ⟨_, rfl, ?_⟩
  -- Prove s1 is Sound, then s2 = setRdHi, then s3 = applyDirFast!
  have hs1 : Sound hM hd hc vmap cmap A
      { s with
        rNo := or12 s.rNo a.val b.val
        uYes := or7 (or7 s.uYes a.val (1 <<< col.val)) b.val (1 <<< col.val)
        aMask := or7 (or7 s.aMask a.val (1 <<< col.val)) b.val (1 <<< col.val)
        aNbr := or12 s.aNbr a.val b.val
        acCnt := set3 (set3 s.acCnt a.val (aca + 1)) b.val (acb + 1)
        aEdges := s.aEdges ++ [(a.val, b.val, col.val)] } :=
    { hs with
      hrNo := fun u v huv => by
        rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt] at huv
        rcases Bool.or_eq_true_iff.mp huv with h1 | h2
        · exact hs.hrNo u v h1
        · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
          · obtain ⟨rfl, rfl⟩ : u = a ∧ v = b := by
              have h := of_decide_eq_true h2a; exact ⟨Fin.ext h.1, Fin.ext h.2⟩
            exact fun hm => (mem_sdiff.mp hm).2 (mem_image.mpr ⟨_, hp, rfl⟩)
          · obtain ⟨rfl, rfl⟩ : u = b ∧ v = a := by
              have h := of_decide_eq_true h2b; exact ⟨Fin.ext h.1, Fin.ext h.2⟩
            exact fun hm => (mem_sdiff.mp hm).2 (mem_image.mpr ⟨_, hp, pair_comm _ _⟩)
      huYes := fun v j hvj => by
        rw [testBit_or7 b.isLt v.isLt j.isLt] at hvj
        split_ifs at hvj with hvb
        · have hvb' : v = b := Fin.ext hvb; subst hvb'
          rw [testBit_or7 a.isLt v.isLt j.isLt, if_neg (fun h => hab (Fin.ext h.symm))] at hvj
          rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
          · exact hs.huYes v j h1
          · rw [testBit_one_shiftLeft] at h2
            rw [show j = col from Fin.ext (of_decide_eq_true h2).symm]; exact hcol_used_b
        · rw [testBit_or7 a.isLt v.isLt j.isLt] at hvj
          split_ifs at hvj with hva
          · have hva' : v = a := Fin.ext hva; subst hva'
            rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
            · exact hs.huYes v j h1
            · rw [testBit_one_shiftLeft] at h2
              rw [show j = col from Fin.ext (of_decide_eq_true h2).symm]; exact hcol_used_a
          · exact hs.huYes v j hvj
      haEdges_wf := fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hs.haEdges_wf e h1
        · rcases List.mem_singleton.mp h2 with rfl
          exact ⟨a.isLt, b.isLt, col.isLt, fun h => hab (Fin.ext h)⟩
      haEdges_mem := fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hs.haEdges_mem e h1
        · rcases List.mem_singleton.mp h2 with rfl
          exact hp
      haEdges_nodup := by
        rw [List.pairwise_append]
        exact ⟨hs.haEdges_nodup, List.pairwise_singleton _ _, fun e1 h1 e2 h2 => by
          rcases List.mem_singleton.mp h2 with rfl; exact hfresh e1 h1⟩
      haMask := fun v j => by
        rw [testBit_or7 b.isLt v.isLt j.isLt]
        constructor
        · intro hm
          split_ifs at hm with hvb
          · have hvb' : v = b := Fin.ext hvb; subst v
            rw [testBit_or7 a.isLt b.isLt j.isLt, if_neg (fun h => hab (Fin.ext h.symm))] at hm
            rcases Bool.or_eq_true_iff.mp hm with h1 | h2
            · obtain ⟨e, he, hrest⟩ := (hs.haMask b j).mp h1
              exact ⟨e, List.mem_append_left _ he, hrest⟩
            · rw [testBit_one_shiftLeft] at h2
              exact ⟨(a.val, b.val, col.val), List.mem_append_right _ (List.mem_singleton.mpr rfl),
                Or.inr rfl, of_decide_eq_true h2⟩
          · rw [testBit_or7 a.isLt v.isLt j.isLt] at hm
            split_ifs at hm with hva
            · have hva' : v = a := Fin.ext hva; subst v
              rcases Bool.or_eq_true_iff.mp hm with h1 | h2
              · obtain ⟨e, he, hrest⟩ := (hs.haMask a j).mp h1
                exact ⟨e, List.mem_append_left _ he, hrest⟩
              · rw [testBit_one_shiftLeft] at h2
                exact ⟨(a.val, b.val, col.val), List.mem_append_right _ (List.mem_singleton.mpr rfl),
                  Or.inl rfl, of_decide_eq_true h2⟩
            · obtain ⟨e, he, hrest⟩ := (hs.haMask v j).mp hm
              exact ⟨e, List.mem_append_left _ he, hrest⟩
        · rintro ⟨e, he, hve, hec⟩
          rcases List.mem_append.mp he with h1 | h2
          · have h1m := (hs.haMask v j).mpr ⟨e, h1, hve, hec⟩
            split_ifs with hvb
            · have hvb' : v = b := Fin.ext hvb; subst hvb'
              rw [testBit_or7 a.isLt v.isLt j.isLt, if_neg (fun h => hab (Fin.ext h.symm)), h1m]; rfl
            · rw [testBit_or7 a.isLt v.isLt j.isLt]
              split_ifs with hva <;> simp [h1m]
          · rcases List.mem_singleton.mp h2 with rfl
            rcases hve with h1 | h2
            · rw [if_neg (fun h => hab (Fin.ext (h1.trans h))),
                  testBit_or7 a.isLt v.isLt j.isLt, if_pos h1.symm, testBit_one_shiftLeft,
                  decide_eq_true hec, Bool.or_true]
            · rw [if_pos h2.symm, testBit_one_shiftLeft, decide_eq_true hec, Bool.or_true]
      haNbr := fun u v => by
        rw [testBit_or12 a.isLt b.isLt u.isLt v.isLt]
        constructor
        · intro hm
          rcases Bool.or_eq_true_iff.mp hm with h1 | h2
          · obtain ⟨e, he, hrest⟩ := (hs.haNbr u v).mp h1
            exact ⟨e, List.mem_append_left _ he, hrest⟩
          · refine ⟨(a.val, b.val, col.val), List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩
            rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
            · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a; exact Or.inl ⟨h1.symm, h2.symm⟩
            · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b; exact Or.inr ⟨h2.symm, h1.symm⟩
        · rintro ⟨e, he, huv⟩
          rcases List.mem_append.mp he with h1 | h2
          · rw [(hs.haNbr u v).mpr ⟨e, h1, huv⟩]; rfl
          · rcases List.mem_singleton.mp h2 with rfl
            rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp [h1.symm, h2.symm]
            · simp [h1.symm, h2.symm]
      hacCnt := fun v => by
        rw [List.filter_append, List.length_append, get3_set3 b.isLt v.isLt]
        have haca7 : aca + 1 < 8 := by
          have hu : (used c A (vmap a)).card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
          have huc := used_card hc hs.hA (vmap a)
          omega
        have hacb7 : acb + 1 < 8 := by
          have hu : (used c A (vmap b)).card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
          have huc := used_card hc hs.hA (vmap b)
          omega
        have hand7 : ∀ x : Nat, x < 8 → x &&& 7 = x := fun x hx => by
          have : ∀ y : Fin 8, y.val &&& 7 = y.val := by decide
          exact this ⟨x, hx⟩
        split_ifs with hvb
        · have hvne : v.val ≠ a.val := fun h => hab (Fin.ext (h.symm.trans hvb))
          rw [hand7 (acb + 1) hacb7]
          have hfl : ([(a.val, b.val, col.val)].filter fun e => e.1 = v.val ∨ e.2.1 = v.val).length = 1 := by
            simp [hvb]
          rw [hfl, show v = b from Fin.ext hvb, ← hs.hacCnt b]
        · rw [get3_set3 a.isLt v.isLt]
          split_ifs with hva
          · rw [hand7 (aca + 1) haca7]
            have hfl : ([(a.val, b.val, col.val)].filter fun e => e.1 = v.val ∨ e.2.1 = v.val).length = 1 := by
              simp [hva]
            rw [hfl, show v = a from Fin.ext hva, ← hs.hacCnt a]
          · have hfl : ([(a.val, b.val, col.val)].filter fun e => e.1 = v.val ∨ e.2.1 = v.val).length = 0 := by
              have : ¬ (a.val = v.val ∨ b.val = v.val) := by omega
              simp [this]
            rw [hfl, add_zero, ← hs.hacCnt v] }
  have hs2 := (hs1.setRdHi_sound (v := a) hrha_ge).setRdHi_sound (v := b) hrhb_ge
  have hrYes2 : (setRdHi (setRdHi { s with rNo := or12 s.rNo a.val b.val, uYes := or7 (or7 s.uYes a.val (1 <<< col.val)) b.val (1 <<< col.val), aMask := or7 (or7 s.aMask a.val (1 <<< col.val)) b.val (1 <<< col.val), aNbr := or12 s.aNbr a.val b.val, acCnt := set3 (set3 s.acCnt a.val (aca + 1)) b.val (acb + 1), aEdges := s.aEdges ++ [(a.val, b.val, col.val)] } a.val rha) b.val rhb).rYes = s.rYes := by
    rw [setRdHi_rYes, setRdHi_rYes]
  have huNo2 : (setRdHi (setRdHi { s with rNo := or12 s.rNo a.val b.val, uYes := or7 (or7 s.uYes a.val (1 <<< col.val)) b.val (1 <<< col.val), aMask := or7 (or7 s.aMask a.val (1 <<< col.val)) b.val (1 <<< col.val), aNbr := or12 s.aNbr a.val b.val, acCnt := set3 (set3 s.acCnt a.val (aca + 1)) b.val (acb + 1), aEdges := s.aEdges ++ [(a.val, b.val, col.val)] } a.val rha) b.val rhb).uNo = s.uNo := by
    rw [setRdHi_uNo, setRdHi_uNo]
  have hs3 := hs2.applyDirFast_sound (v := a) (w := b) hp
  rw [hrYes2, huNo2] at hs3
  have hs4 := hs3.applyDirFast_sound (v := b) (w := a) (by rw [pair_comm]; exact hp)
  rw [applyDirFast_rYes, applyDirFast_uNo, hrYes2, huNo2] at hs4
  exact hs4

-- Soundness of applySwapTie
lemma Sound.applySwapTie_sound (hs : Sound hM hd hc vmap cmap A s)
    {k dir u : Nat} (hu12 : u < 12) {D_st : State}
    (hsw : applySwapTie s k dir u = some D_st) :
    ∃ D : Assign, Sound hM hd hc vmap cmap D D_st := by
  unfold applySwapTie at hsw
  cases hget : getAEdge s.aEdges k with
  | none => rw [hget] at hsw; simp at hsw
  | some edge =>
    rcases edge with ⟨eu, ev, col⟩
    rw [hget] at hsw
    have hk_lt : k < s.aEdges.length ∧ s.aEdges[k]? = some (eu, ev, col) := by
      unfold getAEdge at hget
      cases hd_eq : s.aEdges.drop k with
      | nil => rw [hd_eq] at hget; simp at hget
      | cons e rest =>
        rw [hd_eq] at hget
        have heq : e = (eu, ev, col) := Option.some.inj hget
        subst heq
        have hlt : k < s.aEdges.length := by
          by_contra! hge; rw [List.drop_eq_nil_of_le hge] at hd_eq; simp at hd_eq
        refine ⟨hlt, ?_⟩
        rw [List.getElem?_eq_getElem hlt]
        have hhd := List.drop_eq_getElem_cons hlt
        rw [hd_eq] at hhd
        exact congrArg some (List.cons.inj hhd).1.symm
    have hmem_e : (eu, ev, col) ∈ s.aEdges := List.mem_of_getElem? hk_lt.2
    obtain ⟨heu12, hev12, hcol7, heuv_ne⟩ := hs.haEdges_wf _ hmem_e
    have hp_orig := hs.haEdges_mem _ hmem_e
    let v_n := if dir == 0 then eu else ev
    let w_n := if dir == 0 then ev else eu
    have hv12 : v_n < 12 := by unfold v_n; split_ifs <;> assumption
    have hw12 : w_n < 12 := by unfold w_n; split_ifs <;> assumption
    let v : Fin 12 := ⟨v_n, hv12⟩
    let w : Fin 12 := ⟨w_n, hw12⟩
    let uf : Fin 12 := ⟨u, hu12⟩
    let colf : Fin 7 := ⟨col, hcol7⟩
    have hp : (({vmap v, vmap w} : B), cmap colf) ∈ A := by
      by_cases hd0 : dir == 0
      · simpa [v, w, v_n, w_n, hd0, colf] using hp_orig
      · simpa [v, w, v_n, w_n, hd0, colf, pair_comm] using hp_orig
    dsimp only at hsw
    have hsw' : (if ((get12 s.rYes v.val &&& 1 <<< uf.val == 0) || (get7 s.uNo uf.val &&& 1 <<< colf.val == 0)) = true then none
      else if ((s.must5 &&& 1 <<< uf.val == 0) || (s.must5 &&& 1 <<< v.val == 0) ||
               (s.can5 &&& 1 <<< w.val != 0) || decide (get3 s.rdLo w.val < 4)) = true then none
      else if ((E19C4Micro.popc12 (get12 s.rYes uf.val &&& s.must5) != E19C4Micro.popc12 ((0xfff - get12 s.rNo uf.val) &&& s.can5)) ||
               (E19C4Micro.popc12 (((0xfff - get12 s.rNo w.val) &&& s.can5) &&& (0xfff - 1 <<< uf.val)) + 1 !=
                E19C4Micro.popc12 (get12 s.rYes uf.val &&& s.must5))) = true then none
      else some
        { rYes := or12 (clr12 s.rYes v.val uf.val) v.val w.val
          rNo := or12 (clr12 s.rNo v.val w.val) v.val uf.val
          uYes := or7 (clr7bit s.uYes w.val colf.val) uf.val (1 <<< colf.val)
          uNo := or7 (clr7bit s.uNo uf.val colf.val) w.val (1 <<< colf.val)
          rdLo := set3 (set3 s.rdLo uf.val 4) w.val 5
          rdHi := set3 (set3 s.rdHi uf.val 4) w.val 5
          aMask := or7 (clr7bit s.aMask w.val colf.val) uf.val (1 <<< colf.val)
          aNbr := or12 (clr12 s.aNbr v.val w.val) v.val uf.val
          acCnt := set3 (set3 s.acCnt w.val (get3 s.acCnt w.val - 1)) uf.val (get3 s.acCnt uf.val + 1)
          must5 := (if s.must5 &&& 1 <<< uf.val != 0 then s.must5 - 1 <<< uf.val else s.must5) ||| 1 <<< w.val
          can5 := (if s.can5 &&& 1 <<< uf.val != 0 then s.can5 - 1 <<< uf.val else s.can5) ||| 1 <<< w.val
          aEdges := updAEdge (v.val, uf.val, colf.val) s.aEdges k }) = some D_st := hsw
    clear hsw
    by_cases hg1 : ((get12 s.rYes v.val &&& 1 <<< uf.val == 0) || (get7 s.uNo uf.val &&& 1 <<< colf.val == 0)) = true
    · rw [if_pos hg1] at hsw'; simp at hsw'
    rw [if_neg hg1] at hsw'
    by_cases hg2 : ((s.must5 &&& 1 <<< uf.val == 0) || (s.must5 &&& 1 <<< v.val == 0) ||
               (s.can5 &&& 1 <<< w.val != 0) || decide (get3 s.rdLo w.val < 4)) = true
    · rw [if_pos hg2] at hsw'; simp at hsw'
    rw [if_neg hg2] at hsw'
    by_cases hg3 : ((E19C4Micro.popc12 (get12 s.rYes uf.val &&& s.must5) != E19C4Micro.popc12 ((0xfff - get12 s.rNo uf.val) &&& s.can5)) ||
               (E19C4Micro.popc12 (((0xfff - get12 s.rNo w.val) &&& s.can5) &&& (0xfff - 1 <<< uf.val)) + 1 !=
                E19C4Micro.popc12 (get12 s.rYes uf.val &&& s.must5))) = true
    · rw [if_pos hg3] at hsw'; simp at hsw'
    rw [if_neg hg3] at hsw'
    have hvuR : ({vmap v, vmap uf} : B) ∈ remaining M A := by
      have h1 : (get12 s.rYes v.val &&& 1 <<< uf.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hg1
        simp [bne_iff_ne, hg1.1]
      rw [bne_zero_and_shiftLeft] at h1
      exact hs.hrYes v uf h1
    have hcu : cmap colf ∉ used c A (vmap uf) := by
      have h1 : (get7 s.uNo uf.val &&& 1 <<< colf.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hg1
        simp [bne_iff_ne, hg1.2]
      rw [bne_zero_and_shiftLeft] at h1
      exact hs.huNo uf colf h1
    have hru5 : rdeg M A (vmap uf) = 5 := by
      have h1 : (s.must5 &&& 1 <<< uf.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or] at hg2
        simp [bne_iff_ne, hg2.1.1.1]
      rw [bne_zero_and_shiftLeft] at h1
      exact hs.hmust5 uf h1
    have hrv5 : rdeg M A (vmap v) = 5 := by
      have h1 : (s.must5 &&& 1 <<< v.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or] at hg2
        simp [bne_iff_ne, hg2.1.1.2]
      rw [bne_zero_and_shiftLeft] at h1
      exact hs.hmust5 v h1
    have hrw_le4 : rdeg M A (vmap w) ≤ 4 := by
      have h1 : (s.can5 &&& 1 <<< w.val) = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or] at hg2
        exact Classical.not_not.mp hg2.1.2
      have hnot5 : rdeg M A (vmap w) ≠ 5 := by
        intro h5
        have ht := hs.hcan5 w h5
        have htb := bne_zero_and_shiftLeft s.can5 w.val
        rw [h1, bne_self_eq_false] at htb
        rw [← htb] at ht; exact Bool.noConfusion ht
      have := hs.hr5 (vmap w); omega
    obtain ⟨hrw4, hDv, hphi_eq, hrD, he5_eq⟩ :=
      phi2_swap_54 hs.hA hs.hmin2 hs.hr5 hp hvuR hcu hru5 hrw_le4
    let D := insert (({vmap v, vmap uf} : B), cmap colf) (A.erase (({vmap v, vmap w} : B), cmap colf))
    -- Show phi2 M D = phi2 M A from hg3!
    have hd5_eq : E19C4Micro.popc12 (get12 s.rYes uf.val &&& s.must5) =
        E19C4Micro.popc12 ((0xfff - get12 s.rNo uf.val) &&& s.can5) ∧
        E19C4Micro.popc12 (((0xfff - get12 s.rNo w.val) &&& s.can5) &&& (0xfff - 1 <<< uf.val)) + 1 =
        E19C4Micro.popc12 (get12 s.rYes uf.val &&& s.must5) := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hg3
      exact hg3
    have he5_le : e5 M A ≤ e5 M D := e5_le_of_phi2_le (hs.hmin2 D hDv) hphi_eq.symm
    have hd5b := hs.d5_bounds uf
    have hc5w := hs.c5w_upper w uf
    have he5_D_eq : e5 M D = e5 M A := by
      have h1 : (nb (remaining M A) (vmap uf) ∩ S5 M A).card = E19C4Micro.popc12 (get12 s.rYes uf.val &&& s.must5) := by omega
      have h2 : ((nb (remaining M A) (vmap w) ∩ S5 M A).erase (vmap uf)).card + 1 ≤ (nb (remaining M A) (vmap uf) ∩ S5 M A).card := by omega
      change e5 M D + (nb (remaining M A) (vmap uf) ∩ S5 M A).card =
        e5 M A + (((nb (remaining M A) (vmap w) ∩ S5 M A).erase (vmap uf)).card + if rdeg M A (vmap v) = 5 then 1 else 0) at he5_eq
      rw [if_pos hrv5] at he5_eq
      omega
    have hmin2_D : ∀ E, Valid c E → phi2 M D ≤ phi2 M E := fun E hE => by
      have : phi2 M D = phi2 M A := by unfold phi2; rw [hphi_eq, he5_D_eq]
      rw [this]; exact hs.hmin2 E hE
    have hremD := mem_remaining_swap hs.hA hp hvuR
    have hvw_ne : v ≠ w := fun h => mem_pair_ne (hs.hA.1 _ hp).1 (congrArg vmap h)
    have hvu_ne : v ≠ uf := fun h => mem_pair_ne (mem_sdiff.mp hvuR).1 (congrArg vmap h)
    have huw_ne : uf ≠ w := fun h => (mem_sdiff.mp hvuR).2 (mem_image.mpr ⟨_, hp, by rw [h]⟩)
    -- Show D_st = some-value
    have hDst : D_st = _ := (Option.some.inj hsw').symm
    rw [hDst]
    refine ⟨D, ?_⟩
    -- Prove every field of Sound for D and D_st!
    -- Helper: properties of updAEdge
    have hupd_len : (updAEdge (v.val, uf.val, colf.val) s.aEdges k).length = s.aEdges.length := by
      have : ∀ (L : List (Nat × Nat × Nat)) (i : Nat), (updAEdge (v.val, uf.val, colf.val) L i).length = L.length := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons x xs ih => intro i; cases i <;> simp [updAEdge, ih]
      exact this s.aEdges k
    have hupd_get : ∀ (i : Nat) (hi : i < s.aEdges.length),
        (updAEdge (v.val, uf.val, colf.val) s.aEdges k)[i]'(by omega) =
          if i = k then (v.val, uf.val, colf.val) else s.aEdges[i] := by
      have : ∀ (L : List (Nat × Nat × Nat)) (j i : Nat) (hi : i < L.length),
          (updAEdge (v.val, uf.val, colf.val) L j)[i]'(by
            have hlen : ∀ (M : List (Nat × Nat × Nat)) (m : Nat), (updAEdge (v.val, uf.val, colf.val) M m).length = M.length := by
              intro M; induction M with | nil => intro _; rfl | cons a as iha => intro m; cases m <;> simp [updAEdge, iha]
            rw [hlen]; exact hi) = if i = j then (v.val, uf.val, colf.val) else L[i] := by
        intro L; induction L with
        | nil => intro _ _ hi; simp at hi
        | cons x xs ih =>
          intro j i hi
          cases j with
          | zero => cases i <;> simp [updAEdge]
          | succ j =>
            cases i with
            | zero => simp [updAEdge]
            | succ i =>
              simp only [updAEdge, List.getElem_cons_succ, Nat.succ.injEq]
              exact ih j i (by simpa using hi)
      exact this s.aEdges k
    have hmem_upd : ∀ e, e ∈ updAEdge (v.val, uf.val, colf.val) s.aEdges k ↔
        e = (v.val, uf.val, colf.val) ∨ (e ∈ s.aEdges ∧ e ≠ (eu, ev, col)) := by
      intro e
      constructor
      · intro hm
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
        have hi' : i < s.aEdges.length := by omega
        rw [hupd_get i hi']
        by_cases hik : i = k
        · left; simp [hik]
        · right
          rw [if_neg hik]
          refine ⟨List.getElem_mem hi', ?_⟩
          intro heq
          have hnod_e : s.aEdges.Nodup := hs.haEdges_nodup.imp fun h h0 => h (by rw [h0])
          have hgetk : s.aEdges[k]'(hk_lt.1) = (eu, ev, col) := by
            have := hk_lt.2; rw [List.getElem?_eq_getElem hk_lt.1] at this; exact Option.some.inj this
          exact hik ((List.Nodup.getElem_inj_iff hnod_e).mp (heq.trans hgetk.symm))
      · rintro (rfl | ⟨hm, hne⟩)
        · exact List.mem_iff_getElem.mpr ⟨k, by omega, by rw [hupd_get k hk_lt.1, if_pos rfl]⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
          have hik : i ≠ k := fun h => by
            subst h
            have := hk_lt.2; rw [List.getElem?_eq_getElem hk_lt.1] at this
            exact hne (Option.some.inj this)
          exact List.mem_iff_getElem.mpr ⟨i, by omega, by rw [hupd_get i hi, if_neg hik]⟩
    -- Note: used c D x = used c A x for x ≠ u, w; u gains colf; w loses colf!
    have hused_D : ∀ x : V, ∀ j : I,
        (x ≠ vmap uf → x ≠ vmap w → (j ∈ used c D x ↔ j ∈ used c A x)) ∧
        (x = vmap uf → (j ∈ used c D x ↔ j = cmap colf ∨ j ∈ used c A x)) ∧
        (x = vmap w → (j ∈ used c D x ↔ j ≠ cmap colf ∧ j ∈ used c A x)) := by
      intro x j
      have hp_eq : (({vmap v, vmap w} : B), cmap colf) ∈ A := hp
      have hnot_er : cmap colf ∉ used c (A.erase (({vmap v, vmap w} : B), cmap colf)) (vmap w) :=
        erase_free hs.hA hp_eq (by simp)
      refine ⟨?_, ?_, ?_⟩
      · intro hxu hxw
        simp only [used, mem_union, mem_pc, D, mem_insert, mem_erase]
        constructor
        · rintro (ht | ⟨q, (rfl | ⟨_, hqA⟩), hxq, rfl⟩)
          · exact Or.inl ht
          · rcases (show x = vmap v ∨ x = vmap uf by simpa using hxq) with rfl | rfl
            · exact Or.inr ⟨_, hp_eq, by simp, rfl⟩
            · exact (hxu rfl).elim
          · exact Or.inr ⟨q, hqA, hxq, rfl⟩
        · rintro (ht | ⟨q, hqA, hxq, rfl⟩)
          · exact Or.inl ht
          · by_cases hqp : q = ({vmap v, vmap w}, cmap colf)
            · subst hqp
              rcases (show x = vmap v ∨ x = vmap w by simpa using hxq) with rfl | rfl
              · exact Or.inr ⟨_, Or.inl rfl, by simp, rfl⟩
              · exact (hxw rfl).elim
            · exact Or.inr ⟨q, Or.inr ⟨hqp, hqA⟩, hxq, rfl⟩
      · rintro rfl
        simp only [used, mem_union, mem_pc, D, mem_insert, mem_erase]
        constructor
        · rintro (ht | ⟨q, (rfl | ⟨_, hqA⟩), hxq, rfl⟩)
          · exact Or.inr (Or.inl ht)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨q, hqA, hxq, rfl⟩)
        · rintro (rfl | ht | ⟨q, hqA, hxq, rfl⟩)
          · exact Or.inr ⟨_, Or.inl rfl, by simp, rfl⟩
          · exact Or.inl ht
          · have hqp : q ≠ ({vmap v, vmap w}, cmap colf) := fun h => by
              subst h; simp [hvu_ne.symm, huw_ne] at hxq
            exact Or.inr ⟨q, Or.inr ⟨hqp, hqA⟩, hxq, rfl⟩
      · rintro rfl
        simp only [used, mem_union, mem_pc, D, mem_insert, mem_erase]
        constructor
        · rintro (ht | ⟨q, (rfl | ⟨hqp, hqA⟩), hxq, rfl⟩)
          · exact ⟨fun h => hnot_er (mem_union_left _ (h ▸ ht)), Or.inl ht⟩
          · simp [hvw_ne.symm, huw_ne.symm] at hxq
          · exact ⟨fun h => hnot_er (mem_union_right _ (mem_pc.mpr ⟨q, mem_erase.mpr ⟨hqp, hqA⟩, hxq, h⟩)),
              Or.inr ⟨q, hqA, hxq, rfl⟩⟩
        · rintro ⟨hne, ht | ⟨q, hqA, hxq, rfl⟩⟩
          · exact Or.inl ht
          · have hqp : q ≠ ({vmap v, vmap w}, cmap colf) := fun h => hne (congrArg Prod.snd h)
            exact Or.inr ⟨q, Or.inr ⟨hqp, hqA⟩, hxq, rfl⟩
    have hand7 : ∀ x : Nat, x < 8 → x &&& 7 = x := fun x hx => by
      have : ∀ y : Fin 8, y.val &&& 7 = y.val := by decide
      exact this ⟨x, hx⟩
    have hpair_eu : ({eu, ev} : Finset Nat) = {v.val, w.val} := by
      by_cases hd0 : (dir == 0) = true
      · simp [v, w, v_n, w_n, hd0]
      · have hd0' : (dir == 0) = false := Bool.eq_false_iff.mpr hd0
        simp only [v, w, v_n, w_n, hd0', Bool.false_eq_true, ↓reduceIte, Finset.pair_comm]
    refine
      { hA := hDv
        hmin2 := hmin2_D
        hr5 := fun x => by rw [hrD x]; split_ifs <;> [omega; omega; exact hs.hr5 x]
        hrYes := fun x y hxy => by
          rw [testBit_or12 v.isLt w.isLt x.isLt y.isLt, testBit_clr12 v.isLt uf.isLt x.isLt y.isLt] at hxy
          rw [hremD]
          rcases Bool.or_eq_true_iff.mp hxy with h1 | h2
          · by_cases hvu' : (x.val = v.val ∧ y.val = uf.val) ∨ (x.val = uf.val ∧ y.val = v.val)
            · rw [if_pos hvu'] at h1; exact absurd h1 Bool.false_ne_true
            · rw [if_neg hvu'] at h1
              refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hs.hrYes x y h1⟩)
              intro heq
              apply hvu'
              have hx_in : vmap x ∈ ({vmap v, vmap uf} : B) := heq ▸ (by simp)
              have hy_in : vmap y ∈ ({vmap v, vmap uf} : B) := heq ▸ (by simp)
              have hxy_ne : x ≠ y := fun h => mem_pair_ne (mem_sdiff.mp (hs.hrYes x y h1)).1 (congrArg vmap h)
              rcases (show x = v ∨ x = uf by simpa using hx_in) with rfl | rfl <;>
                rcases (show y = v ∨ y = uf by simpa using hy_in) with rfl | rfl
              · exact (hxy_ne rfl).elim
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact (hxy_ne rfl).elim
          · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
            · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a
              rw [show x = v from Fin.ext h1, show y = w from Fin.ext h2]; exact mem_insert_self _ _
            · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b
              rw [show x = w from Fin.ext h1, show y = v from Fin.ext h2, pair_comm]; exact mem_insert_self _ _
        hrNo := fun x y hxy => by
          rw [testBit_or12 v.isLt uf.isLt x.isLt y.isLt, testBit_clr12 v.isLt w.isLt x.isLt y.isLt] at hxy
          rw [hremD]
          rcases Bool.or_eq_true_iff.mp hxy with h1 | h2
          · by_cases hvw' : (x.val = v.val ∧ y.val = w.val) ∨ (x.val = w.val ∧ y.val = v.val)
            · rw [if_pos hvw'] at h1; exact absurd h1 Bool.false_ne_true
            · rw [if_neg hvw'] at h1
              intro hm
              rcases mem_insert.mp hm with heq | hm'
              · apply hvw'
                have hx_in : vmap x ∈ ({vmap v, vmap w} : B) := heq ▸ (by simp)
                have hy_in : vmap y ∈ ({vmap v, vmap w} : B) := heq ▸ (by simp)
                have hxy_ne : x ≠ y := fun h => by
                  subst h; have : ({vmap x} : B) = {vmap v, vmap w} := by simpa using heq
                  have hc1 := congrArg Finset.card this
                  rw [card_singleton, card_pair (fun h => hvw_ne (vmap.injective h))] at hc1; omega
                rcases (show x = v ∨ x = w by simpa using hx_in) with rfl | rfl <;>
                  rcases (show y = v ∨ y = w by simpa using hy_in) with rfl | rfl
                · exact (hxy_ne rfl).elim
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact (hxy_ne rfl).elim
              · exact hs.hrNo x y h1 (mem_erase.mp hm').2
          · intro hm
            rcases mem_insert.mp hm with heq | hm'
            · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
              · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a
                rw [show x = v from Fin.ext h1, show y = uf from Fin.ext h2] at heq
                have : vmap uf ∈ ({vmap v, vmap w} : B) := heq ▸ (by simp)
                simp [hvu_ne.symm, huw_ne] at this
              · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b
                rw [show x = uf from Fin.ext h1, show y = v from Fin.ext h2] at heq
                have : vmap uf ∈ ({vmap v, vmap w} : B) := heq ▸ (by simp)
                simp [hvu_ne.symm, huw_ne] at this
            · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
              · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a
                exact (mem_erase.mp hm').1 (by rw [show x = v from Fin.ext h1, show y = uf from Fin.ext h2])
              · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b
                exact (mem_erase.mp hm').1 (by rw [show x = uf from Fin.ext h1, show y = v from Fin.ext h2, pair_comm])
        huYes := fun x j hxj => by
          rw [testBit_or7 uf.isLt x.isLt j.isLt] at hxj
          split_ifs at hxj with hxu
          · have hxu' : x = uf := Fin.ext hxu; subst x
            rw [testBit_clr7bit w.isLt colf.isLt uf.isLt j.isLt, if_neg (fun h => huw_ne (Fin.ext h.1))] at hxj
            rw [(hused_D (vmap uf) (cmap j)).2.1 rfl]
            rcases Bool.or_eq_true_iff.mp hxj with h1 | h2
            · exact Or.inr (hs.huYes uf j h1)
            · rw [testBit_one_shiftLeft] at h2
              exact Or.inl (congrArg cmap (Fin.ext (of_decide_eq_true h2).symm))
          · rw [testBit_clr7bit w.isLt colf.isLt x.isLt j.isLt] at hxj
            by_cases hxwj : x.val = w.val ∧ j.val = colf.val
            · rw [if_pos hxwj] at hxj; exact absurd hxj Bool.false_ne_true
            · rw [if_neg hxwj] at hxj
              by_cases hxw : x = w
              · subst x
                rw [(hused_D (vmap w) (cmap j)).2.2 rfl]
                exact ⟨fun h => hxwj ⟨rfl, congrArg Fin.val (cmap.injective h)⟩, hs.huYes w j hxj⟩
              · rw [(hused_D (vmap x) (cmap j)).1 (fun h => hxu (congrArg Fin.val (vmap.injective h)))
                    (fun h => hxw (vmap.injective h))]
                exact hs.huYes x j hxj
        huNo := fun x j hxj => by
          rw [testBit_or7 w.isLt x.isLt j.isLt] at hxj
          split_ifs at hxj with hxw
          · have hxw' : x = w := Fin.ext hxw; subst x
            rw [testBit_clr7bit uf.isLt colf.isLt w.isLt j.isLt, if_neg (fun h => huw_ne (Fin.ext h.1.symm))] at hxj
            rw [(hused_D (vmap w) (cmap j)).2.2 rfl]
            rcases Bool.or_eq_true_iff.mp hxj with h1 | h2
            · exact fun h => hs.huNo w j h1 h.2
            · rw [testBit_one_shiftLeft] at h2
              exact fun h => h.1 (congrArg cmap (Fin.ext (of_decide_eq_true h2).symm))
          · rw [testBit_clr7bit uf.isLt colf.isLt x.isLt j.isLt] at hxj
            by_cases hxuj : x.val = uf.val ∧ j.val = colf.val
            · rw [if_pos hxuj] at hxj; exact absurd hxj Bool.false_ne_true
            · rw [if_neg hxuj] at hxj
              by_cases hxu : x = uf
              · subst x
                rw [(hused_D (vmap uf) (cmap j)).2.1 rfl]
                rintro (h1 | h2)
                · exact hxuj ⟨rfl, congrArg Fin.val (cmap.injective h1)⟩
                · exact hs.huNo uf j hxj h2
              · rw [(hused_D (vmap x) (cmap j)).1 (fun h => hxu (vmap.injective h))
                    (fun h => hxw (congrArg Fin.val (vmap.injective h)))]
                exact hs.huNo x j hxj
        hrdLo := fun x => by
          rw [get3_set3 w.isLt x.isLt, hrD (vmap x)]
          by_cases hxw : x = w
          · subst hxw
            rw [if_pos rfl, if_neg (fun h => huw_ne (vmap.injective h).symm), if_pos rfl, hand7 5 (by omega)]
          · rw [if_neg (fun h => hxw (Fin.ext h)), get3_set3 uf.isLt x.isLt]
            by_cases hxu : x = uf
            · subst hxu
              rw [if_pos rfl, if_pos rfl, hand7 4 (by omega)]
            · rw [if_neg (fun h => hxu (Fin.ext h)), if_neg (fun h => hxu (vmap.injective h)),
                  if_neg (fun h => hxw (vmap.injective h))]
              exact hs.hrdLo x
        hrdHi := fun x => by
          rw [get3_set3 w.isLt x.isLt, hrD (vmap x)]
          by_cases hxw : x = w
          · subst hxw
            rw [if_pos rfl, if_neg (fun h => huw_ne (vmap.injective h).symm), if_pos rfl, hand7 5 (by omega)]
          · rw [if_neg (fun h => hxw (Fin.ext h)), get3_set3 uf.isLt x.isLt]
            by_cases hxu : x = uf
            · subst hxu
              rw [if_pos rfl, if_pos rfl, hand7 4 (by omega)]
            · rw [if_neg (fun h => hxu (Fin.ext h)), if_neg (fun h => hxu (vmap.injective h)),
                  if_neg (fun h => hxw (vmap.injective h))]
              exact hs.hrdHi x
        hm5_lt := or_lt_4096 (by split_ifs; exact lt_of_le_of_lt (Nat.sub_le _ _) hs.hm5_lt; exact hs.hm5_lt)
          (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) w.isLt)
        hc5_lt := or_lt_4096 (by split_ifs; exact lt_of_le_of_lt (Nat.sub_le _ _) hs.hc5_lt; exact hs.hc5_lt)
          (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) w.isLt)
        hmust5 := fun x hx => by
          rw [Nat.testBit_or, testBit_clrBit, testBit_one_shiftLeft] at hx
          rw [hrD (vmap x)]
          rcases Bool.or_eq_true_iff.mp hx with h1 | h2
          · by_cases hxu : x.val = uf.val
            · rw [if_pos hxu] at h1; exact absurd h1 Bool.false_ne_true
            · rw [if_neg hxu] at h1
              rw [if_neg (fun h => hxu (congrArg Fin.val (vmap.injective h)))]
              split_ifs
              · rfl
              · exact hs.hmust5 x h1
          · have hxw : x = w := Fin.ext (of_decide_eq_true h2).symm
            subst hxw; simp [huw_ne.symm]
        hcan5 := fun x hx => by
          rw [Nat.testBit_or, testBit_clrBit, testBit_one_shiftLeft]
          rw [hrD (vmap x)] at hx
          by_cases hxw : x = w
          · subst hxw; simp
          · by_cases hxu : x = uf
            · subst hxu; simp at hx
            · rw [if_neg (fun h => hxu (vmap.injective h)), if_neg (fun h => hxw (vmap.injective h))] at hx
              rw [if_neg (fun h => hxu (Fin.ext h)), hs.hcan5 x hx]; rfl
        haEdges_wf := fun e he => by
          rcases (hmem_upd e).mp he with rfl | ⟨heS, _⟩
          · exact ⟨v.isLt, uf.isLt, colf.isLt, fun h => hvu_ne (Fin.ext h)⟩
          · exact hs.haEdges_wf e heS
        haEdges_mem := fun e he => by
          rcases (hmem_upd e).mp he with rfl | ⟨heS, hne⟩
          · exact mem_insert_self _ _
          · refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hs.haEdges_mem e heS⟩)
            intro heq
            have hnod_p := pairwise_ne_of_mem (fun _ _ h => Ne.symm h) hs.haEdges_nodup heS hmem_e hne
            apply hnod_p
            rw [hpair_eu]
            exact pair_nat_eq_of_vmap_eq (a1 := ⟨e.1, (hs.haEdges_wf e heS).1⟩)
              (a2 := ⟨e.2.1, (hs.haEdges_wf e heS).2.1⟩) (b1 := v) (b2 := w) (congrArg Prod.fst heq)
        haEdges_nodup := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          have hi' : i < s.aEdges.length := by rw [← hupd_len]; exact hi
          have hj' : j < s.aEdges.length := by rw [← hupd_len]; exact hj
          rw [hupd_get i hi', hupd_get j hj']
          have hvu_not_in : ∀ e ∈ s.aEdges, ({e.1, e.2.1} : Finset Nat) ≠ {v.val, uf.val} := by
            intro e he heq
            have hA_mem := hs.haEdges_mem e he
            have hB : ({vmap ⟨e.1, (hs.haEdges_wf e he).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩} : B) = {vmap v, vmap uf} := by
              ext z; simp only [mem_insert, mem_singleton]
              have h1 : v.val ∈ ({e.1, e.2.1} : Finset Nat) := heq ▸ (by simp)
              have h2 : uf.val ∈ ({e.1, e.2.1} : Finset Nat) := heq ▸ (by simp)
              have h3 : e.1 ∈ ({v.val, uf.val} : Finset Nat) := heq.symm ▸ (by simp)
              have h4 : e.2.1 ∈ ({v.val, uf.val} : Finset Nat) := heq.symm ▸ (by simp)
              simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
              constructor
              · rintro (rfl | rfl)
                · rcases h3 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
                · rcases h4 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
              · rintro (rfl | rfl)
                · rcases h1 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
                · rcases h2 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
            exact (mem_sdiff.mp hvuR).2 (mem_image.mpr ⟨_, hA_mem, hB⟩)
          split_ifs with hik hjk
          · omega
          · exact (hvu_not_in _ (List.getElem_mem hj')).symm
          · exact hvu_not_in _ (List.getElem_mem hi')
          · exact (List.pairwise_iff_getElem.mp hs.haEdges_nodup) i j hi' hj' hij
        haMask := fun x j => by
          rw [testBit_or7 uf.isLt x.isLt j.isLt]
          have hno_other_w : ∀ e ∈ s.aEdges, e ≠ (eu, ev, col) → (e.1 = w.val ∨ e.2.1 = w.val) → e.2.2 ≠ colf.val := by
            intro e he hne hwe hec
            have hm1 := hs.haEdges_mem e he
            have hne_p : (({vmap ⟨e.1, (hs.haEdges_wf e he).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩} : B),
                cmap ⟨e.2.2, (hs.haEdges_wf e he).2.2.1⟩) ≠ (({vmap v, vmap w} : B), cmap colf) := by
              intro heq
              have hnod_p := pairwise_ne_of_mem (fun _ _ h => Ne.symm h) hs.haEdges_nodup he hmem_e hne
              apply hnod_p; rw [hpair_eu]
              exact pair_nat_eq_of_vmap_eq (a1 := ⟨e.1, (hs.haEdges_wf e he).1⟩)
                (a2 := ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩) (b1 := v) (b2 := w) (congrArg Prod.fst heq)
            have hdisj := (hs.hA.2 _ hm1 _ hp hne_p).2 (congrArg cmap (Fin.ext hec))
            have hwin : vmap w ∈ ({vmap ⟨e.1, (hs.haEdges_wf e he).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩} : B) := by
              simp only [mem_insert, mem_singleton]
              rcases hwe with h1 | h2
              · left; congr 1; exact Fin.ext h1.symm
              · right; congr 1; exact Fin.ext h2.symm
            exact disjoint_left.mp hdisj hwin (by simp)
          constructor
          · intro hm
            split_ifs at hm with hxu
            · have hxu' : x = uf := Fin.ext hxu; subst x
              rw [testBit_clr7bit w.isLt colf.isLt uf.isLt j.isLt, if_neg (fun h => huw_ne (Fin.ext h.1))] at hm
              rcases Bool.or_eq_true_iff.mp hm with h1 | h2
              · obtain ⟨e, he, hxe, hec⟩ := (hs.haMask uf j).mp h1
                have hne : e ≠ (eu, ev, col) := fun h => by
                  subst h
                  have : uf.val ∈ ({v.val, w.val} : Finset Nat) := by
                    rw [← hpair_eu]; rcases hxe with h | h <;> simp [← h]
                  simp only [mem_insert, mem_singleton] at this
                  rcases this with h | h <;> [exact hvu_ne (Fin.ext h.symm); exact huw_ne (Fin.ext h)]
                exact ⟨e, (hmem_upd e).mpr (Or.inr ⟨he, hne⟩), hxe, hec⟩
              · rw [testBit_one_shiftLeft] at h2
                exact ⟨(v.val, uf.val, colf.val), (hmem_upd _).mpr (Or.inl rfl), Or.inr rfl, of_decide_eq_true h2⟩
            · rw [testBit_clr7bit w.isLt colf.isLt x.isLt j.isLt] at hm
              by_cases hxwj : x.val = w.val ∧ j.val = colf.val
              · rw [if_pos hxwj] at hm; exact absurd hm Bool.false_ne_true
              · rw [if_neg hxwj] at hm
                obtain ⟨e, he, hxe, hec⟩ := (hs.haMask x j).mp hm
                by_cases hne : e = (eu, ev, col)
                · subst hne
                  have hxv : x.val = v.val := by
                    have : x.val ∈ ({v.val, w.val} : Finset Nat) := by
                      rw [← hpair_eu]; rcases hxe with h | h <;> simp [← h]
                    simp only [mem_insert, mem_singleton] at this
                    rcases this with h | h
                    · exact h
                    · exact (hxwj ⟨h, hec.symm⟩).elim
                  exact ⟨(v.val, uf.val, colf.val), (hmem_upd _).mpr (Or.inl rfl), Or.inl hxv.symm, hec⟩
                · exact ⟨e, (hmem_upd e).mpr (Or.inr ⟨he, hne⟩), hxe, hec⟩
          · rintro ⟨e, he, hxe, hec⟩
            rcases (hmem_upd e).mp he with rfl | ⟨heS, hne⟩
            · rcases hxe with h1 | h2
              · rw [if_neg (fun h => hvu_ne (Fin.ext (h1.trans h))),
                    testBit_clr7bit w.isLt colf.isLt x.isLt j.isLt,
                    if_neg (fun h => hvw_ne (Fin.ext (h1.trans h.1)))]
                refine (hs.haMask x j).mpr ⟨(eu, ev, col), hmem_e, ?_, hec⟩
                have : v.val ∈ ({eu, ev} : Finset Nat) := hpair_eu.symm ▸ (by simp)
                simp only [mem_insert, mem_singleton] at this
                rcases this with h | h <;> [exact Or.inl (h.symm.trans h1); exact Or.inr (h.symm.trans h1)]
              · rw [if_pos h2.symm, testBit_one_shiftLeft, decide_eq_true hec, Bool.or_true]
            · have hm := (hs.haMask x j).mpr ⟨e, heS, hxe, hec⟩
              split_ifs with hxu
              · have hxu' : x = uf := Fin.ext hxu; subst x
                rw [testBit_clr7bit w.isLt colf.isLt uf.isLt j.isLt, if_neg (fun h => huw_ne (Fin.ext h.1)), hm]; rfl
              · rw [testBit_clr7bit w.isLt colf.isLt x.isLt j.isLt, if_neg ?_]
                · exact hm
                · rintro ⟨hxw, hjc⟩
                  exact hno_other_w e heS hne (hxw ▸ hxe) (hec.trans hjc)
        haNbr := fun x y => by
          rw [testBit_or12 v.isLt uf.isLt x.isLt y.isLt, testBit_clr12 v.isLt w.isLt x.isLt y.isLt]
          constructor
          · intro hm
            rcases Bool.or_eq_true_iff.mp hm with h1 | h2
            · by_cases hvw' : (x.val = v.val ∧ y.val = w.val) ∨ (x.val = w.val ∧ y.val = v.val)
              · rw [if_pos hvw'] at h1; exact absurd h1 Bool.false_ne_true
              · rw [if_neg hvw'] at h1
                obtain ⟨e, he, hxy⟩ := (hs.haNbr x y).mp h1
                have hne : e ≠ (eu, ev, col) := fun h => by
                  subst h; apply hvw'
                  have : ({x.val, y.val} : Finset Nat) = {v.val, w.val} := by
                    rw [← hpair_eu]
                    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · rw [← h1, ← h2]
                    · rw [← h1, ← h2, Finset.pair_comm]
                  have hx_in : x.val ∈ ({v.val, w.val} : Finset Nat) := this ▸ (by simp)
                  have hy_in : y.val ∈ ({v.val, w.val} : Finset Nat) := this ▸ (by simp)
                  simp only [mem_insert, mem_singleton] at hx_in hy_in
                  have hxy_ne : x.val ≠ y.val := by
                    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h1 ▸ h2 ▸ heuv_ne; exact h1 ▸ h2 ▸ heuv_ne.symm]
                  rcases hx_in with h1 | h1 <;> rcases hy_in with h2 | h2
                  · exact (hxy_ne (h1.trans h2.symm)).elim
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr ⟨h1, h2⟩
                  · exact (hxy_ne (h1.trans h2.symm)).elim
                exact ⟨e, (hmem_upd e).mpr (Or.inr ⟨he, hne⟩), hxy⟩
            · refine ⟨(v.val, uf.val, colf.val), (hmem_upd _).mpr (Or.inl rfl), ?_⟩
              rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
              · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a; exact Or.inl ⟨h1.symm, h2.symm⟩
              · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b; exact Or.inr ⟨h2.symm, h1.symm⟩
          · rintro ⟨e, he, hxy⟩
            rcases (hmem_upd e).mp he with rfl | ⟨heS, hne⟩
            · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1.symm, h2.symm]
            · have hm := (hs.haNbr x y).mpr ⟨e, heS, hxy⟩
              have hnot_vw : ¬ ((x.val = v.val ∧ y.val = w.val) ∨ (x.val = w.val ∧ y.val = v.val)) := by
                intro hvw'
                have hnod_p := pairwise_ne_of_mem (fun _ _ h => Ne.symm h) hs.haEdges_nodup heS hmem_e hne
                apply hnod_p; rw [hpair_eu]
                rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hvw' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
                  simp [h1, h2, h3, h4, Finset.pair_comm]
              rw [if_neg hnot_vw, hm]; rfl
        hacCnt := fun x => by
          -- Count filtered elements in updAEdge vs s.aEdges
          have hfl_diff : ∀ (L : List (Nat × Nat × Nat)) (i : Nat) (hi : i < L.length)
              (p : Nat × Nat × Nat → Bool),
              (updAEdge (v.val, uf.val, colf.val) L i |>.filter p).length + (if p L[i] then 1 else 0) =
              (L.filter p).length + (if p (v.val, uf.val, colf.val) then 1 else 0) := by
            intro L; induction L with
            | nil => intro _ hi; simp at hi
            | cons a as ih =>
              intro i hi p
              cases i with
              | zero =>
                simp only [updAEdge, List.filter_cons, List.getElem_cons_zero]
                by_cases h1 : p (v.val, uf.val, colf.val) = true <;> by_cases h2 : p a = true <;> simp [h1, h2]
              | succ i =>
                simp only [updAEdge, List.filter_cons, List.getElem_cons_succ]
                have h := ih i (by simpa using hi) p
                by_cases h2 : p a = true <;> simp [h2] <;> omega
          have hdiff := hfl_diff s.aEdges k hk_lt.1 (fun e => decide (e.1 = x.val ∨ e.2.1 = x.val))
          have hgetk : s.aEdges[k]'(hk_lt.1) = (eu, ev, col) := by
            have := hk_lt.2; rw [List.getElem?_eq_getElem hk_lt.1] at this; exact Option.some.inj this
          rw [hgetk] at hdiff
          have h_eu_iff : (eu = x.val ∨ ev = x.val) ↔ (x = v ∨ x = w) := by
            have hmem_iff : x.val ∈ ({eu, ev} : Finset Nat) ↔ x.val ∈ ({v.val, w.val} : Finset Nat) := by rw [hpair_eu]
            simp only [mem_insert, mem_singleton] at hmem_iff
            constructor
            · intro h
              have h' : x.val = v.val ∨ x.val = w.val := hmem_iff.mp (by rcases h with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])
              rcases h' with h' | h' <;> [exact Or.inl (Fin.ext h'); exact Or.inr (Fin.ext h')]
            · intro h
              have h' : x.val = eu ∨ x.val = ev := hmem_iff.mpr (by rcases h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
              rcases h' with h' | h' <;> [exact Or.inl h'.symm; exact Or.inr h'.symm]
          have h_vu_iff : (v.val = x.val ∨ uf.val = x.val) ↔ (x = v ∨ x = uf) := by
            constructor
            · rintro (h | h) <;> [exact Or.inl (Fin.ext h.symm); exact Or.inr (Fin.ext h.symm)]
            · rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]
          have hac_old : get3 s.acCnt x.val = (s.aEdges.filter fun e => decide (e.1 = x.val ∨ e.2.1 = x.val)).length := hs.hacCnt x
          change get3 (set3 (set3 s.acCnt w.val (get3 s.acCnt w.val - 1)) uf.val (get3 s.acCnt uf.val + 1)) x.val =
            ((updAEdge (v.val, uf.val, colf.val) s.aEdges k).filter fun e => decide (e.1 = x.val ∨ e.2.1 = x.val)).length
          have hacw_pos : 1 ≤ get3 s.acCnt w.val := by
            rw [hs.hacCnt w]
            have hm_fl : (eu, ev, col) ∈ s.aEdges.filter fun e => decide (e.1 = w.val ∨ e.2.1 = w.val) := by
              rw [List.mem_filter]
              have hw_eu : eu = w.val ∨ ev = w.val := by
                have : w.val ∈ ({eu, ev} : Finset Nat) := by rw [hpair_eu]; simp
                simp only [mem_insert, mem_singleton] at this
                rcases this with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
              exact ⟨hmem_e, decide_eq_true hw_eu⟩
            exact List.length_pos_iff.mpr (List.ne_nil_of_mem hm_fl)
          have hacu_lt : get3 s.acCnt uf.val + 1 < 8 := by
            have := hs.acCnt_le_ac uf; have := rdeg_add_ac_le_eight hd hs.hA (vmap uf); omega
          rw [get3_set3 uf.isLt x.isLt]
          by_cases hxu : x = uf
          · subst x
            rw [if_pos rfl, hand7 _ hacu_lt]
            have h1 : decide (eu = uf.val ∨ ev = uf.val) = false :=
              decide_eq_false (by rw [h_eu_iff]; push Not; exact ⟨hvu_ne.symm, huw_ne⟩)
            have h2 : decide (v.val = uf.val ∨ uf.val = uf.val) = true := decide_eq_true (Or.inr rfl)
            rw [h1, h2] at hdiff
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hdiff
            omega
          · rw [if_neg (fun h => hxu (Fin.ext h)), get3_set3 w.isLt x.isLt]
            by_cases hxw : x = w
            · subst x
              rw [if_pos rfl, hand7 _ (lt_of_le_of_lt (Nat.sub_le _ _) (get3_lt _ _))]
              have h1 : decide (eu = w.val ∨ ev = w.val) = true := decide_eq_true (h_eu_iff.mpr (Or.inr rfl))
              have h2 : decide (v.val = w.val ∨ uf.val = w.val) = false :=
                decide_eq_false (by rw [h_vu_iff]; push Not; exact ⟨hvw_ne.symm, huw_ne.symm⟩)
              rw [h1, h2] at hdiff
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hdiff
              omega
            · rw [if_neg (fun h => hxw (Fin.ext h))]
              by_cases hxv : x = v
              · subst x
                have h1 : decide (eu = v.val ∨ ev = v.val) = true := decide_eq_true (h_eu_iff.mpr (Or.inl rfl))
                have h2 : decide (v.val = v.val ∨ uf.val = v.val) = true := decide_eq_true (Or.inl rfl)
                rw [h1, h2] at hdiff
                simp only [↓reduceIte] at hdiff
                omega
              · have h1 : decide (eu = x.val ∨ ev = x.val) = false :=
                  decide_eq_false (by rw [h_eu_iff]; push Not; exact ⟨hxv, hxw⟩)
                have h2 : decide (v.val = x.val ∨ uf.val = x.val) = false :=
                  decide_eq_false (by rw [h_vu_iff]; push Not; exact ⟨hxv, hxu⟩)
                simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, add_zero] at hdiff
                omega }

-- Soundness of setAll5
lemma Sound.setAll5_sound (hs : Sound hM hd hc vmap cmap A s)
    {w : Fin 12} {c5w : Nat}
    (hforce : ∀ x : Fin 12, c5w.testBit x.val = true →
      ({vmap w, vmap x} : B) ∈ remaining M A ∧ rdeg M A (vmap x) = 5) :
    Sound hM hd hc vmap cmap A (setAll5 w.val c5w 12 s) := by
  suffices h : ∀ (n : Nat) (_hn : n ≤ 12) (st : State),
      Sound hM hd hc vmap cmap A st → Sound hM hd hc vmap cmap A (setAll5 w.val c5w n st) by
    exact h 12 (le_refl 12) s hs
  intro n
  induction n with
  | zero => intro _ st hst; exact hst
  | succ n ih =>
    intro hn st hst
    unfold setAll5
    rw [bne_zero_and_shiftLeft]
    by_cases hm : c5w.testBit n = true
    · simp only [hm, ↓reduceIte]
      let xf : Fin 12 := ⟨n, by omega⟩
      obtain ⟨hwxR, hrx5⟩ := hforce xf hm
      have hst1 : Sound hM hd hc vmap cmap A { st with rYes := or12 st.rYes w.val n } :=
        { hst with
          hrYes := fun u v huv => by
            rw [testBit_or12 w.isLt xf.isLt u.isLt v.isLt] at huv
            rcases Bool.or_eq_true_iff.mp huv with h1 | h2
            · exact hst.hrYes u v h1
            · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
              · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a
                rw [show u = w from Fin.ext h1, show v = xf from Fin.ext h2]; exact hwxR
              · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b
                rw [show u = xf from Fin.ext h1, show v = w from Fin.ext h2, pair_comm]; exact hwxR }
      exact ih (by omega) _ (hst1.setRdLo_sound (v := xf) (by omega))
    · have hmf : c5w.testBit n = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) st hst

-- Helper for runLoopW / runLoopC: if step refutes every Sound state, and there is a valid (w, col) in range,
-- then runLoopW / runLoopC cannot return `some _`!
lemma runLoopW_sound {step : State → List Nat → Option (List Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    {a : Fin 12} {col : Fin 7} {b : Fin 12} {rva aca rha noC candW : Nat}
    (hrva : rva = get12 s.rYes a.val) (haca : aca = get3 s.acCnt a.val)
    (hrha : rha = min (get3 s.rdHi a.val) (min (8 - aca - 1) (9 - E19C4Micro.popc7 (get7 s.uYes a.val ||| (1 <<< col.val)))))
    (hnoC : noC = mkNoCMask s.uNo col.val)
    (hcand : candW.testBit b.val = true)
    (hp : (({vmap a, vmap b} : B), cmap col) ∈ A)
    (hfresh : ∀ e ∈ s.aEdges, ({e.1, e.2.1} : Finset Nat) ≠ {a.val, b.val})
    (hstep : ∀ t ts r, Sound hM hd hc vmap cmap A t → step t ts = some r → False)
    {rem : Nat} (hrem : b.val ≥ 12 - rem) (hrem12 : rem ≤ 12)
    {ts r : List Nat} (hrun : runLoopW step s a.val col.val rva aca rha noC candW rem ts = some r) :
    False := by
  induction rem generalizing ts with
  | zero => omega
  | succ rem ih =>
    unfold runLoopW at hrun
    dsimp only at hrun
    let w := 11 - rem
    by_cases hwb : w = b.val
    · have hbit : (candW &&& (1 <<< w) == 0) = false := by
        have h1 := bne_zero_and_shiftLeft candW w
        rw [hwb, hcand] at h1
        rw [← hwb] at h1
        simpa [bne_iff_ne] using h1
      simp only [w] at hbit
      rw [if_neg (by simp [hbit])] at hrun
      have ⟨_, _, _, t, hadd, htS⟩ := hs.addAEdgeHoisted_some hp hfresh
      rw [← hrva, ← haca, ← hrha, ← hnoC, ← hwb] at hadd
      rw [hadd] at hrun
      dsimp only at hrun
      cases hst : step t ts with
      | none => rw [hst] at hrun; simp at hrun
      | some ts' => exact hstep t ts ts' htS hst
    · have hgt : b.val ≥ 12 - rem := by omega
      split_ifs at hrun
      · exact ih hgt (by omega) hrun
      · cases hadd : addAEdgeHoisted s a.val (11 - rem) col.val rva aca rha noC with
        | none => rw [hadd] at hrun; exact ih hgt (by omega) hrun
        | some t =>
          rw [hadd] at hrun
          dsimp only at hrun
          cases hst : step t ts with
          | none => rw [hst] at hrun; simp at hrun
          | some ts' => rw [hst] at hrun; exact ih hgt (by omega) hrun

lemma runLoopC_sound {step : State → List Nat → Option (List Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    {a b : Fin 12} {col : Fin 7} {cmask avail : Nat}
    (hcmask : cmask.testBit col.val = true)
    (havail : avail.testBit col.val = true)
    (hp : (({vmap a, vmap b} : B), cmap col) ∈ A)
    (hfresh : ∀ e ∈ s.aEdges, ({e.1, e.2.1} : Finset Nat) ≠ {a.val, b.val})
    (hstep : ∀ t ts r, Sound hM hd hc vmap cmap A t → step t ts = some r → False)
    {rem : Nat} (hrem : col.val ≥ 7 - rem) (hrem7 : rem ≤ 7)
    {ts r : List Nat} (hrun : runLoopC step s a.val cmask avail rem ts = some r) :
    False := by
  induction rem generalizing ts with
  | zero => omega
  | succ rem ih =>
    unfold runLoopC at hrun
    dsimp only at hrun
    let c0 := 6 - rem
    by_cases hcb : c0 = col.val
    · have hcond : ((cmask &&& 1 <<< c0 != 0) && (avail &&& 1 <<< c0 != 0)) = true := by
        rw [bne_zero_and_shiftLeft, bne_zero_and_shiftLeft, hcb, hcmask, havail]; rfl
      simp only [c0] at hcond
      rw [if_pos hcond] at hrun
      have ⟨h1a, h2a, h3a, _, _, _⟩ := hs.addAEdgeHoisted_some hp hfresh
      have hg1 : ¬ (get3 s.acCnt a.val + max (get3 s.rdLo a.val) (E19C4Micro.popc12 (get12 s.rYes a.val)) + 1 > 8) := by omega
      have hg2 : ¬ (E19C4Micro.popc7 (get7 s.uYes a.val ||| (1 <<< (6 - rem))) +
          max (get3 s.rdLo a.val) (E19C4Micro.popc12 (get12 s.rYes a.val)) > 9) := by change ¬ (E19C4Micro.popc7 (get7 s.uYes a.val ||| (1 <<< c0)) + _ > 9); rw [hcb]; omega
      have hg3 : ¬ (max (get3 s.rdLo a.val) (E19C4Micro.popc12 (get12 s.rYes a.val)) >
          min (get3 s.rdHi a.val) (min (8 - get3 s.acCnt a.val - 1)
            (9 - E19C4Micro.popc7 (get7 s.uYes a.val ||| (1 <<< (6 - rem)))))) := by change ¬ (_ > min _ (min _ (9 - E19C4Micro.popc7 (get7 s.uYes a.val ||| (1 <<< c0))))); rw [hcb]; omega
      rw [if_neg hg1, if_neg hg2, if_neg hg3] at hrun
      -- Show b is in candW = 0xfff - forb!
      have hforb_lt : (get12 s.aNbr a.val ||| get12 s.rYes a.val ||| (1 <<< a.val) |||
          mkNoCMask s.uNo col.val ||| mkNoAMask s.aMask col.val) < 4096 :=
        or_lt_4096 (or_lt_4096 (or_lt_4096 (or_lt_4096 (get12_lt _ _) (get12_lt _ _))
          (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) a.isLt))
          (mkNoCMask_lt _ _ col.isLt)) (mkNoAMask_lt _ _ col.isLt)
      have hcand_b : (0xfff - (get12 s.aNbr a.val ||| get12 s.rYes a.val ||| (1 <<< a.val) |||
          mkNoCMask s.uNo col.val ||| mkNoAMask s.aMask col.val)).testBit b.val = true := by
        rw [testBit_compl12 hforb_lt b.isLt, Bool.not_eq_true']
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
        have hf1 : (get12 s.aNbr a.val).testBit b.val = false := by
          by_contra h
          obtain ⟨e, he, hxy⟩ := (hs.haNbr a b).mp (Bool.eq_true_of_not_eq_false h)
          apply hfresh e he
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [simp [h1, h2]; simp [h1, h2, Finset.pair_comm]]
        have hf2 : (get12 s.rYes a.val).testBit b.val = false := by
          by_contra h
          exact (mem_sdiff.mp (hs.hrYes a b (Bool.eq_true_of_not_eq_false h))).2 (mem_image.mpr ⟨_, hp, rfl⟩)
        have hf3 : (1 <<< a.val).testBit b.val = false := by
          rw [testBit_one_shiftLeft]
          exact decide_eq_false (fun h => mem_pair_ne (hs.hA.1 _ hp).1 (congrArg vmap (Fin.ext h)))
        have hf4 : (mkNoCMask s.uNo col.val).testBit b.val = false := by
          rw [testBit_mkNoCMask _ _ col.isLt, if_pos b.isLt]
          by_contra h
          exact hs.huNo b col (Bool.eq_true_of_not_eq_false h) (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩))
        have hf5 : (mkNoAMask s.aMask col.val).testBit b.val = false := by
          rw [testBit_mkNoAMask _ _ col.isLt, if_pos b.isLt]
          by_contra h
          obtain ⟨e, he, hbe, hec⟩ := (hs.haMask b col).mp (Bool.eq_true_of_not_eq_false h)
          have hm1 := hs.haEdges_mem e he
          have hne_p : (({vmap ⟨e.1, (hs.haEdges_wf e he).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩} : B),
              cmap ⟨e.2.2, (hs.haEdges_wf e he).2.2.1⟩) ≠ (({vmap a, vmap b} : B), cmap col) := fun heq =>
            hfresh e he (pair_nat_eq_of_vmap_eq (a1 := ⟨e.1, (hs.haEdges_wf e he).1⟩)
              (a2 := ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩) (b1 := a) (b2 := b) (congrArg Prod.fst heq))
          have hdisj := (hs.hA.2 _ hm1 _ hp hne_p).2 (congrArg cmap (Fin.ext hec))
          have hbin : vmap b ∈ ({vmap ⟨e.1, (hs.haEdges_wf e he).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩} : B) := by
            simp only [mem_insert, mem_singleton]
            rcases hbe with h1 | h2
            · left; congr 1; exact Fin.ext h1.symm
            · right; congr 1; exact Fin.ext h2.symm
          exact disjoint_left.mp hdisj hbin (by simp)
        rw [hf1, hf2, hf3, hf4, hf5]; rfl
      cases hlw : runLoopW step s a.val (6 - rem) (get12 s.rYes a.val) (get3 s.acCnt a.val)
          (min (get3 s.rdHi a.val) (min (8 - get3 s.acCnt a.val - 1)
            (9 - E19C4Micro.popc7 (get7 s.uYes a.val ||| (1 <<< (6 - rem))))))
          (mkNoCMask s.uNo (6 - rem))
          (0xfff - (get12 s.aNbr a.val ||| get12 s.rYes a.val ||| (1 <<< a.val) |||
            mkNoCMask s.uNo (6 - rem) ||| mkNoAMask s.aMask (6 - rem))) 12 ts with
      | none => rw [hlw] at hrun; simp at hrun
      | some ts' =>
        have hcb' : 6 - rem = col.val := hcb
        rw [hcb'] at hlw
        exact runLoopW_sound hs rfl rfl rfl rfl hcand_b hp hfresh hstep (by omega) (le_refl 12) hlw
    · have hgt : col.val ≥ 7 - rem := by omega
      by_cases hcond : ((cmask &&& 1 <<< c0 != 0) && (avail &&& 1 <<< c0 != 0)) = true
      · simp only [c0] at hcond
        rw [if_pos hcond] at hrun
        split_ifs at hrun
        · exact ih hgt (by omega) hrun
        · exact ih hgt (by omega) hrun
        · exact ih hgt (by omega) hrun
        · cases hlw : runLoopW step s a.val (6 - rem) _ _ _ _ _ 12 ts with
          | none => rw [hlw] at hrun; simp at hrun
          | some ts' => rw [hlw] at hrun; exact ih hgt (by omega) hrun
      · simp only [c0] at hcond
        rw [if_neg hcond] at hrun
        exact ih hgt (by omega) hrun

-- ============================================================
-- Main soundness theorem for E19C4Micro.runStep!
-- ============================================================

private def ForcesHold (vmap : Fin 12 ≃ V) (cmap : Fin 7 ≃ I) (A : Assign) (forces : List (Nat × Nat)) : Prop :=
  ∀ fc ∈ forces, ∃ (h1 : fc.1 < 12) (h2 : fc.2 < 7) (w : V),
    (({vmap ⟨fc.1, h1⟩, w} : B), cmap ⟨fc.2, h2⟩) ∈ A

private lemma runStep_zero (s : State) (ts : List Nat) (forces : List (Nat × Nat)) :
    runStep 0 s ts forces = none := rfl

private lemma runStep_nil (fuel : Nat) (s : State) (forces : List (Nat × Nat)) :
    runStep (fuel + 1) s [] forces = none := rfl

private lemma runStep_cons (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat) (forces : List (Nat × Nat)) :
    runStep (fuel + 1) s (tok :: rest) forces = (
    let kind := tok &&& 15
    match kind with
    | 0 => -- OP_DEAD_V
      let a := (tok >>> 4) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a)
      let rn := popc12 (get12 s.rNo a)
      let uy := popc7 (get7 s.uYes a)
      let un := popc7 (get7 s.uNo a)
      let rdL := max (get3 s.rdLo a) ry
      let rdH := min (get3 s.rdHi a) (min 5 (min (12 - rn) (min (9 - uy) (8 - get3 s.acCnt a))))
      let uHi := min (7 - un) (9 - rdL)
      if (get12 s.rYes a &&& get12 s.rNo a) != 0 || (get7 s.uYes a &&& get7 s.uNo a) != 0 || rdL > rdH || uy > uHi then some rest else none
    | 1 => -- OP_DEAD_C3
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      let c := (tok >>> 12) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 5 && get3 s.rdLo b == 5 && get3 s.rdLo c == 5 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0 && (get12 s.rYes b &&& (1 <<< c)) != 0
      then some rest else none
    | 2 => -- OP_DEAD_PAIR
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      if (get12 s.rYes a &&& (1 <<< b)) != 0 &&
         popc7 (get7 s.uYes a &&& get7 s.uYes b) + get3 s.rdLo a + get3 s.rdLo b > 11
      then some rest else none
    | 3 => -- OP_DEAD_PHI2
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      if u >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else if (s.must5 &&& (1 <<< u)) == 0 || (s.can5 &&& (1 <<< w)) != 0 then none
        else
          let d5u := popc12 (get12 s.rYes u &&& s.must5)
          let v5 := if (s.can5 &&& (1 <<< v)) != 0 then 1 else 0
          let c5w := ((0xfff - get12 s.rNo w) &&& s.can5) &&& (0xfff - (1 <<< u))
          if popc12 c5w + v5 < d5u then some rest
          else if (s.must5 &&& (1 <<< v)) != 0 && ((get12 s.rYes w &&& get12 s.rYes v &&& s.must5) &&& (0xfff - (1 <<< u))) != 0 then some rest
          else none
    | 4 => -- OP_V_UPD
      let a := (tok >>> 4) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a)
      let rn := popc12 (get12 s.rNo a)
      let uy := popc7 (get7 s.uYes a)
      let un := popc7 (get7 s.uNo a)
      let s1 := setRdLo s a ry
      let rh := min (get3 s1.rdHi a) (min 5 (min (12 - rn) (min (9 - uy) (8 - get3 s1.acCnt a))))
      let s2 := setRdHi s1 a rh
      let uHi := min (7 - un) (9 - get3 s2.rdLo a)
      let s3 := if uy == uHi then { s2 with uNo := or7 s2.uNo a (0x7f - get7 s2.uYes a) } else s2
      let s4 := if get3 s3.rdLo a == 12 - rn then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3
      let s5 := if ry == get3 s4.rdHi a then { s4 with rNo := orMaskRYes s4.rNo a (0xfff - get12 s4.rYes a) } else s4
      runStep fuel s5 rest forces
    | 5 => -- OP_C3
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      let c := (tok >>> 12) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 5 && get3 s.rdLo b == 5 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0 && (get12 s.rYes b &&& (1 <<< c)) != 0
      then runStep fuel (setRdHi s c 4) rest forces else none
    | 6 => -- OP_PAIR_Y
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      if (get12 s.rYes a &&& (1 <<< b)) == 0 then none
      else
        let ov := popc7 (get7 s.uYes a &&& get7 s.uYes b)
        let s1 := { s with uYes := or7 (or7 s.uYes a (get7 s.uNo b)) b (get7 s.uNo a) }
        let hu := 11 - ov - get3 s1.rdLo b
        let hv := 11 - ov - get3 s1.rdLo a
        runStep fuel (setRdHi (setRdHi s1 a hu) b hv) rest forces
    | 7 => -- OP_PAIR_N
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      let ov := popc7 (get7 s.uYes a &&& get7 s.uYes b)
      if (get7 s.uNo a &&& get7 s.uNo b) != 0 || ov + get3 s.rdLo a + get3 s.rdLo b > 11 then
        runStep fuel { s with rNo := or12 s.rNo a b } rest forces
      else none
    | 8 => -- OP_A_TRIG
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      if u >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else
          let rlu := get3 s.rdLo u
          let s1 := if rlu > 0 then setRdLo s w (rlu - 1) else s
          let s2 := { s1 with uYes := or7 (or7 s1.uYes w (get7 s1.uNo v)) v (get7 s1.uNo w) }
          let s3 :=
            if (s2.must5 &&& (1 <<< u)) != 0 && (s2.can5 &&& (1 <<< w)) == 0 then
              let d5u := popc12 (get12 s2.rYes u &&& s2.must5)
              let v5 := if (s2.can5 &&& (1 <<< v)) != 0 then 1 else 0
              let c5w := ((0xfff - get12 s2.rNo w) &&& s2.can5) &&& (0xfff - (1 <<< u))
              let s2a := if popc12 c5w + v5 == d5u then setAll5 w c5w 12 s2 else s2
              if (s2a.must5 &&& (1 <<< v)) != 0 then
                let bad := (get12 s2a.rYes v &&& s2a.must5) &&& (0xfff - (1 <<< u))
                { s2a with rNo := orMaskRYes s2a.rNo w bad }
              else s2a
            else s2
          runStep fuel s3 rest forces
    | 9 => -- OP_L3
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      let z := (tok >>> 12) &&& 15
      if u >= 12 || z >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if z == u || z == v || z == w then none
        else if (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else
          let cond1 := (get12 s.rYes w &&& (1 <<< z)) != 0
          let cond2 := (get7 s.uNo z &&& (1 <<< col)) != 0
          if !cond1 && !cond2 then none
          else
            let s1 := if cond1 then { s with uYes := or7 s.uYes z (1 <<< col) } else s
            let s2 := if cond2 then { s1 with rNo := or12 s1.rNo w z } else s1
            runStep fuel s2 rest forces
    | 10 => -- OP_SPLIT_R
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      match runStep fuel { s with rYes := or12 s.rYes a b } rest forces with
      | none => none
      | some r1 => runStep fuel { s with rNo := or12 s.rNo a b } r1 forces
    | 11 => -- OP_SPLIT_U
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 7 then none else
      match runStep fuel { s with uNo := or7 s.uNo a (1 <<< b) } rest forces with
      | none => none
      | some r1 => runStep fuel { s with uYes := or7 s.uYes a (1 <<< b) } r1 forces
    | 12 => -- OP_SPLIT_IS5
      let a := (tok >>> 4) &&& 15
      if a >= 12 then none else
      match runStep fuel (setRdLo s a 5) rest forces with
      | none => none
      | some r1 => runStep fuel (setRdHi s a 4) r1 forces
    | 13 => -- OP_SPLIT_A
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 127
      if a >= 12 then none else
      let avail := 0x7f &&& (0x7f - (get7 s.uNo a ||| get7 s.aMask a))
      match forces with
      | (fv, fc) :: frest =>
        if a == fv && b == (1 <<< fc) && (avail &&& b) != 0 then
          runLoopC (fun t ts => runStep fuel t ts frest) s a b avail 7 rest
        else none
      | [] =>
        let need := 2 * popc7 (get7 s.uYes a) + get3 s.rdLo a
        let rem := need - 11 - get3 s.acCnt a
        if need > 11 + get3 s.acCnt a && popc7 (avail &&& (0x7f - b)) < rem then
          runLoopC (fun t ts => runStep fuel t ts []) s a b avail 7 rest
        else none
    | 14 => -- OP_SWAP_TIE
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      if u >= 12 || !forces.isEmpty then none else
      match applySwapTie s k dir u with
      | none => none
      | some D => runStep fuel D rest []
    | _ => none

    ) := rfl

private lemma runStep_kind0 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 0) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_DEAD_V
      let a := (tok >>> 4) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a)
      let rn := popc12 (get12 s.rNo a)
      let uy := popc7 (get7 s.uYes a)
      let un := popc7 (get7 s.uNo a)
      let rdL := max (get3 s.rdLo a) ry
      let rdH := min (get3 s.rdHi a) (min 5 (min (12 - rn) (min (9 - uy) (8 - get3 s.acCnt a))))
      let uHi := min (7 - un) (9 - rdL)
      if (get12 s.rYes a &&& get12 s.rNo a) != 0 || (get7 s.uYes a &&& get7 s.uNo a) != 0 || rdL > rdH || uy > uHi then some rest else none
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind1 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 1) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_DEAD_C3
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      let c := (tok >>> 12) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 5 && get3 s.rdLo b == 5 && get3 s.rdLo c == 5 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0 && (get12 s.rYes b &&& (1 <<< c)) != 0
      then some rest else none
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind2 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 2) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_DEAD_PAIR
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      if (get12 s.rYes a &&& (1 <<< b)) != 0 &&
         popc7 (get7 s.uYes a &&& get7 s.uYes b) + get3 s.rdLo a + get3 s.rdLo b > 11
      then some rest else none
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind3 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 3) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_DEAD_PHI2
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      if u >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else if (s.must5 &&& (1 <<< u)) == 0 || (s.can5 &&& (1 <<< w)) != 0 then none
        else
          let d5u := popc12 (get12 s.rYes u &&& s.must5)
          let v5 := if (s.can5 &&& (1 <<< v)) != 0 then 1 else 0
          let c5w := ((0xfff - get12 s.rNo w) &&& s.can5) &&& (0xfff - (1 <<< u))
          if popc12 c5w + v5 < d5u then some rest
          else if (s.must5 &&& (1 <<< v)) != 0 && ((get12 s.rYes w &&& get12 s.rYes v &&& s.must5) &&& (0xfff - (1 <<< u))) != 0 then some rest
          else none
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind4 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 4) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_V_UPD
      let a := (tok >>> 4) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a)
      let rn := popc12 (get12 s.rNo a)
      let uy := popc7 (get7 s.uYes a)
      let un := popc7 (get7 s.uNo a)
      let s1 := setRdLo s a ry
      let rh := min (get3 s1.rdHi a) (min 5 (min (12 - rn) (min (9 - uy) (8 - get3 s1.acCnt a))))
      let s2 := setRdHi s1 a rh
      let uHi := min (7 - un) (9 - get3 s2.rdLo a)
      let s3 := if uy == uHi then { s2 with uNo := or7 s2.uNo a (0x7f - get7 s2.uYes a) } else s2
      let s4 := if get3 s3.rdLo a == 12 - rn then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3
      let s5 := if ry == get3 s4.rdHi a then { s4 with rNo := orMaskRYes s4.rNo a (0xfff - get12 s4.rYes a) } else s4
      runStep fuel s5 rest forces
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind5 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 5) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_C3
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      let c := (tok >>> 12) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 s.rdLo a == 5 && get3 s.rdLo b == 5 &&
         (get12 s.rYes a &&& (1 <<< b)) != 0 && (get12 s.rYes a &&& (1 <<< c)) != 0 && (get12 s.rYes b &&& (1 <<< c)) != 0
      then runStep fuel (setRdHi s c 4) rest forces else none
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind6 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 6) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_PAIR_Y
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      if (get12 s.rYes a &&& (1 <<< b)) == 0 then none
      else
        let ov := popc7 (get7 s.uYes a &&& get7 s.uYes b)
        let s1 := { s with uYes := or7 (or7 s.uYes a (get7 s.uNo b)) b (get7 s.uNo a) }
        let hu := 11 - ov - get3 s1.rdLo b
        let hv := 11 - ov - get3 s1.rdLo a
        runStep fuel (setRdHi (setRdHi s1 a hu) b hv) rest forces
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind7 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 7) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_PAIR_N
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      let ov := popc7 (get7 s.uYes a &&& get7 s.uYes b)
      if (get7 s.uNo a &&& get7 s.uNo b) != 0 || ov + get3 s.rdLo a + get3 s.rdLo b > 11 then
        runStep fuel { s with rNo := or12 s.rNo a b } rest forces
      else none
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind8 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 8) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_A_TRIG
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      if u >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else
          let rlu := get3 s.rdLo u
          let s1 := if rlu > 0 then setRdLo s w (rlu - 1) else s
          let s2 := { s1 with uYes := or7 (or7 s1.uYes w (get7 s1.uNo v)) v (get7 s1.uNo w) }
          let s3 :=
            if (s2.must5 &&& (1 <<< u)) != 0 && (s2.can5 &&& (1 <<< w)) == 0 then
              let d5u := popc12 (get12 s2.rYes u &&& s2.must5)
              let v5 := if (s2.can5 &&& (1 <<< v)) != 0 then 1 else 0
              let c5w := ((0xfff - get12 s2.rNo w) &&& s2.can5) &&& (0xfff - (1 <<< u))
              let s2a := if popc12 c5w + v5 == d5u then setAll5 w c5w 12 s2 else s2
              if (s2a.must5 &&& (1 <<< v)) != 0 then
                let bad := (get12 s2a.rYes v &&& s2a.must5) &&& (0xfff - (1 <<< u))
                { s2a with rNo := orMaskRYes s2a.rNo w bad }
              else s2a
            else s2
          runStep fuel s3 rest forces
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind9 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 9) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_L3
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      let z := (tok >>> 12) &&& 15
      if u >= 12 || z >= 12 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if z == u || z == v || z == w then none
        else if (get12 s.rYes v &&& (1 <<< u)) == 0 || (get7 s.uNo u &&& (1 <<< col)) == 0 then none
        else
          let cond1 := (get12 s.rYes w &&& (1 <<< z)) != 0
          let cond2 := (get7 s.uNo z &&& (1 <<< col)) != 0
          if !cond1 && !cond2 then none
          else
            let s1 := if cond1 then { s with uYes := or7 s.uYes z (1 <<< col) } else s
            let s2 := if cond2 then { s1 with rNo := or12 s1.rNo w z } else s1
            runStep fuel s2 rest forces
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind10 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 10) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_SPLIT_R
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 12 then none else
      match runStep fuel { s with rYes := or12 s.rYes a b } rest forces with
      | none => none
      | some r1 => runStep fuel { s with rNo := or12 s.rNo a b } r1 forces
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind11 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 11) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_SPLIT_U
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 15
      if a >= 12 || b >= 7 then none else
      match runStep fuel { s with uNo := or7 s.uNo a (1 <<< b) } rest forces with
      | none => none
      | some r1 => runStep fuel { s with uYes := or7 s.uYes a (1 <<< b) } r1 forces
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind12 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 12) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_SPLIT_IS5
      let a := (tok >>> 4) &&& 15
      if a >= 12 then none else
      match runStep fuel (setRdLo s a 5) rest forces with
      | none => none
      | some r1 => runStep fuel (setRdHi s a 4) r1 forces
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind13 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 13) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_SPLIT_A
      let a := (tok >>> 4) &&& 15
      let b := (tok >>> 8) &&& 127
      if a >= 12 then none else
      let avail := 0x7f &&& (0x7f - (get7 s.uNo a ||| get7 s.aMask a))
      match forces with
      | (fv, fc) :: frest =>
        if a == fv && b == (1 <<< fc) && (avail &&& b) != 0 then
          runLoopC (fun t ts => runStep fuel t ts frest) s a b avail 7 rest
        else none
      | [] =>
        let need := 2 * popc7 (get7 s.uYes a) + get3 s.rdLo a
        let rem := need - 11 - get3 s.acCnt a
        if need > 11 + get3 s.acCnt a && popc7 (avail &&& (0x7f - b)) < rem then
          runLoopC (fun t ts => runStep fuel t ts []) s a b avail 7 rest
        else none
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind14 (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : tok &&& 15 = 14) :
    runStep (fuel + 1) s (tok :: rest) forces = ( -- OP_SWAP_TIE
      let k := (tok >>> 4) &&& 7
      let dir := (tok >>> 7) &&& 1
      let u := (tok >>> 8) &&& 15
      if u >= 12 || !forces.isEmpty then none else
      match applySwapTie s k dir u with
      | none => none
      | some D => runStep fuel D rest []
    ) := by
  rw [runStep_cons]
  generalize (tok &&& 15) = k at hk ⊢; subst hk; rfl

private lemma runStep_kind_other (fuel : Nat) (s : State) (tok : Nat) (rest : List Nat)
    (forces : List (Nat × Nat)) (hk : 15 ≤ tok &&& 15) :
    runStep (fuel + 1) s (tok :: rest) forces = none := by
  rw [runStep_cons]
  have hlt : tok &&& 15 < 16 := by
    have : ∀ x : Nat, x &&& 15 < 16 := fun x => by
      change x &&& (2 ^ 4 - 1) < 2 ^ 4
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
    exact this tok
  have h15 : tok &&& 15 = 15 := by omega
  generalize (tok &&& 15) = k at h15 ⊢; subst h15; rfl

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k0 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (_hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 0)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (_ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind0 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  split_ifs at hrun with ha hdead
  have ha12 : (tok >>> 4) &&& 15 < 12 := by omega
  let a : Fin 12 := ⟨(tok >>> 4) &&& 15, ha12⟩
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hdead
  rcases hdead with ((h1 | h2) | h3) | h4
  · obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h1
    have hk12 : k < 12 := by
      by_contra! hge
      have hf' := Nat.testBit_lt_two_pow (lt_of_lt_of_le (and_lt_4096 (a := get12 s.rYes a.val) (get12_lt s.rNo a.val)) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
      rw [hf'] at hk; exact Bool.noConfusion hk
    rw [Nat.testBit_and, Bool.and_eq_true] at hk
    exact hs.hrNo a ⟨k, hk12⟩ hk.2 (hs.hrYes a ⟨k, hk12⟩ hk.1)
  · obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h2
    have hk7 : k < 7 := by
      by_contra! hge
      have hf' := Nat.testBit_lt_two_pow (lt_of_lt_of_le (and_lt_128 (a := get7 s.uYes a.val) (get7_lt s.uNo a.val)) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
      rw [hf'] at hk; exact Bool.noConfusion hk
    rw [Nat.testBit_and, Bool.and_eq_true] at hk
    exact hs.huNo a ⟨k, hk7⟩ hk.2 (hs.huYes a ⟨k, hk7⟩ hk.1)
  · have h_lo1 : get3 s.rdLo ((tok >>> 4) &&& 15) ≤ rdeg M A (vmap a) := hs.hrdLo a
    have h_lo2 : E19C4Micro.popc12 (get12 s.rYes ((tok >>> 4) &&& 15)) ≤ rdeg M A (vmap a) := hs.ry_le_rdeg a
    have h_hi1 : rdeg M A (vmap a) ≤ get3 s.rdHi ((tok >>> 4) &&& 15) := hs.hrdHi a
    have h_hi2 := hs.hr5 (vmap a)
    have h_hi3 : rdeg M A (vmap a) ≤ 12 - E19C4Micro.popc12 (get12 s.rNo ((tok >>> 4) &&& 15)) := hs.rdeg_le_sub_rn a
    have h_hi4 := rdeg_add_used_le_nine hM hd hc hs.hA (vmap a)
    have h_uy : E19C4Micro.popc7 (get7 s.uYes ((tok >>> 4) &&& 15)) ≤ (used c A (vmap a)).card := hs.uy_le_used a
    have h_hi5 := rdeg_add_ac_le_eight hd hs.hA (vmap a)
    have h_ac : get3 s.acCnt ((tok >>> 4) &&& 15) ≤ ac A (vmap a) := hs.acCnt_le_ac a
    omega
  · have h_uy : E19C4Micro.popc7 (get7 s.uYes ((tok >>> 4) &&& 15)) ≤ (used c A (vmap a)).card := hs.uy_le_used a
    have h_un : (used c A (vmap a)).card ≤ 7 - E19C4Micro.popc7 (get7 s.uNo ((tok >>> 4) &&& 15)) := hs.used_le_sub_un a
    have h_9 := rdeg_add_used_le_nine hM hd hc hs.hA (vmap a)
    have h_lo1 : get3 s.rdLo ((tok >>> 4) &&& 15) ≤ rdeg M A (vmap a) := hs.hrdLo a
    have h_lo2 : E19C4Micro.popc12 (get12 s.rYes ((tok >>> 4) &&& 15)) ≤ rdeg M A (vmap a) := hs.ry_le_rdeg a
    omega

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k1 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (_hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 1)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (_ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind1 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  split_ifs at hrun with hbd hcond
  have ha12 : (tok >>> 4) &&& 15 < 12 := by simp at hbd; omega
  have hb12 : (tok >>> 8) &&& 15 < 12 := by simp at hbd; omega
  have hc12 : (tok >>> 12) &&& 15 < 12 := by simp at hbd; omega
  let af : Fin 12 := ⟨(tok >>> 4) &&& 15, ha12⟩
  let bf : Fin 12 := ⟨(tok >>> 8) &&& 15, hb12⟩
  let cf : Fin 12 := ⟨(tok >>> 12) &&& 15, hc12⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_zero_and_shiftLeft] at hcond
  have hra : rdeg M A (vmap af) = 5 := by have h1 : get3 s.rdLo ((tok >>> 4) &&& 15) ≤ rdeg M A (vmap af) := hs.hrdLo af; have h2 := hs.hr5 (vmap af); omega
  have hrb : rdeg M A (vmap bf) = 5 := by have h1 : get3 s.rdLo ((tok >>> 8) &&& 15) ≤ rdeg M A (vmap bf) := hs.hrdLo bf; have h2 := hs.hr5 (vmap bf); omega
  have hrc : rdeg M A (vmap cf) = 5 := by have h1 : get3 s.rdLo ((tok >>> 12) &&& 15) ≤ rdeg M A (vmap cf) := hs.hrdLo cf; have h2 := hs.hr5 (vmap cf); omega
  exact no_c3 hM hd hc hs.hA hs.hmin hra hrb hrc
    (hs.hrYes af bf hcond.1.1.2) (hs.hrYes bf cf hcond.2) (hs.hrYes af cf hcond.1.2)

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k2 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (_hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 2)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (_ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind2 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  split_ifs at hrun with hbd hcond
  have ha12 : (tok >>> 4) &&& 15 < 12 := by simp at hbd; omega
  have hb12 : (tok >>> 8) &&& 15 < 12 := by simp at hbd; omega
  let af : Fin 12 := ⟨(tok >>> 4) &&& 15, ha12⟩
  let bf : Fin 12 := ⟨(tok >>> 8) &&& 15, hb12⟩
  simp only [Bool.and_eq_true, bne_zero_and_shiftLeft, decide_eq_true_eq] at hcond
  have habR := hs.hrYes af bf hcond.1
  have h11 := inter_used_add_rdeg_le_eleven hM hd hc hs.hA hs.hmin habR
  have hov : E19C4Micro.popc7 (get7 s.uYes ((tok >>> 4) &&& 15) &&& get7 s.uYes ((tok >>> 8) &&& 15)) ≤
      (used c A (vmap af) ∩ used c A (vmap bf)).card := by
    rw [popc7_eq_card (and_lt_128 (get7_lt _ _))]
    refine card_le_card_of_injOn (fun j => cmap j) ?_ (fun i1 _ i2 _ h => cmap.injective h)
    intro j hj
    have htb := (mem_filter.mp (mem_coe.mp hj)).2
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    exact mem_inter.mpr ⟨hs.huYes af j htb.1, hs.huYes bf j htb.2⟩
  have hlo_a : get3 s.rdLo ((tok >>> 4) &&& 15) ≤ rdeg M A (vmap af) := hs.hrdLo af
  have hlo_b : get3 s.rdLo ((tok >>> 8) &&& 15) ≤ rdeg M A (vmap bf) := hs.hrdLo bf
  omega

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k3 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (_hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 3)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (_ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind3 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  by_cases hu12 : (tok >>> 8) &&& 15 ≥ 12
  · rw [if_pos hu12] at hrun; simp at hrun
  rw [if_neg hu12] at hrun
  have hu : (tok >>> 8) &&& 15 < 12 := by omega
  let uf : Fin 12 := ⟨(tok >>> 8) &&& 15, hu⟩
  cases hget : getAEdge s.aEdges ((tok >>> 4) &&& 7) with
  | none => rw [hget] at hrun; simp at hrun
  | some edge =>
    rcases edge with ⟨eu, ev, col⟩
    rw [hget] at hrun; dsimp only at hrun
    have hmem_e : (eu, ev, col) ∈ s.aEdges := by
      unfold getAEdge at hget
      cases hd_eq : s.aEdges.drop ((tok >>> 4) &&& 7) with
      | nil => rw [hd_eq] at hget; simp at hget
      | cons e rest =>
        rw [hd_eq] at hget; have := Option.some.inj hget; subst this
        exact List.mem_of_mem_drop (hd_eq ▸ List.mem_cons_self ..)
    obtain ⟨heu12, hev12, hcol7, _⟩ := hs.haEdges_wf _ hmem_e
    have hp_orig := hs.haEdges_mem _ hmem_e
    let dir := (tok >>> 7) &&& 1
    let v_n := if dir == 0 then eu else ev
    let w_n := if dir == 0 then ev else eu
    have hv12 : v_n < 12 := by unfold v_n; split_ifs <;> assumption
    have hw12 : w_n < 12 := by unfold w_n; split_ifs <;> assumption
    let vf : Fin 12 := ⟨v_n, hv12⟩
    let wf : Fin 12 := ⟨w_n, hw12⟩
    let colf : Fin 7 := ⟨col, hcol7⟩
    have hp : (({vmap vf, vmap wf} : B), cmap colf) ∈ A := by
      by_cases hd0 : dir == 0
      · simpa [vf, wf, v_n, w_n, hd0, colf] using hp_orig
      · simpa [vf, wf, v_n, w_n, hd0, colf, pair_comm] using hp_orig
    have hrun' : (if ((get12 s.rYes vf.val &&& 1 <<< uf.val == 0) || (get7 s.uNo uf.val &&& 1 <<< colf.val == 0)) = true then none
      else if ((s.must5 &&& 1 <<< uf.val == 0) || (s.can5 &&& 1 <<< wf.val != 0)) = true then none
      else if E19C4Micro.popc12 (((0xfff - get12 s.rNo wf.val) &&& s.can5) &&& (0xfff - 1 <<< uf.val)) +
          (if (s.can5 &&& 1 <<< vf.val != 0) = true then 1 else 0) <
          E19C4Micro.popc12 (get12 s.rYes uf.val &&& s.must5) then some rest
      else if ((s.must5 &&& 1 <<< vf.val != 0) &&
          ((get12 s.rYes wf.val &&& get12 s.rYes vf.val &&& s.must5) &&& (0xfff - 1 <<< uf.val) != 0)) = true then some rest
      else none) = some r := hrun
    clear hrun
    by_cases hg1 : ((get12 s.rYes vf.val &&& 1 <<< uf.val == 0) || (get7 s.uNo uf.val &&& 1 <<< colf.val == 0)) = true
    · rw [if_pos hg1] at hrun'; simp at hrun'
    rw [if_neg hg1] at hrun'
    by_cases hg2 : ((s.must5 &&& 1 <<< uf.val == 0) || (s.can5 &&& 1 <<< wf.val != 0)) = true
    · rw [if_pos hg2] at hrun'; simp at hrun'
    rw [if_neg hg2] at hrun'
    have hvuR : ({vmap vf, vmap uf} : B) ∈ remaining M A := by
      have h1 : (get12 s.rYes vf.val &&& 1 <<< uf.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hg1
        exact bne_iff_ne.mpr hg1.1
      rw [bne_zero_and_shiftLeft] at h1; exact hs.hrYes vf uf h1
    have hcu : cmap colf ∉ used c A (vmap uf) := by
      have h1 : (get7 s.uNo uf.val &&& 1 <<< colf.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hg1
        exact bne_iff_ne.mpr hg1.2
      rw [bne_zero_and_shiftLeft] at h1; exact hs.huNo uf colf h1
    have hru5 : rdeg M A (vmap uf) = 5 := by
      have h1 : (s.must5 &&& 1 <<< uf.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hg2
        exact bne_iff_ne.mpr hg2.1
      rw [bne_zero_and_shiftLeft] at h1; exact hs.hmust5 uf h1
    have hrw4 : rdeg M A (vmap wf) ≤ 4 := by
      have h1 : s.can5 &&& 1 <<< wf.val = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hg2
        exact Classical.not_not.mp hg2.2
      have hnot5 : rdeg M A (vmap wf) ≠ 5 := fun h5 => by
        have ht := hs.hcan5 wf h5
        have htb := bne_zero_and_shiftLeft s.can5 wf.val
        rw [h1, bne_self_eq_false] at htb; rw [← htb] at ht; exact Bool.noConfusion ht
      have := hs.hr5 (vmap wf); omega
    obtain ⟨_, hDv, hphi_eq, hrD, he5_eq⟩ := phi2_swap_54 hs.hA hs.hmin2 hs.hr5 hp hvuR hcu hru5 hrw4
    by_cases hg3 : E19C4Micro.popc12 (((0xfff - get12 s.rNo wf.val) &&& s.can5) &&& (0xfff - 1 <<< uf.val)) +
        (if (s.can5 &&& 1 <<< vf.val != 0) = true then 1 else 0) <
        E19C4Micro.popc12 (get12 s.rYes uf.val &&& s.must5)
    · have he5_le := e5_le_of_phi2_le (hs.hmin2 _ hDv) hphi_eq.symm
      have hd5u_le := (hs.d5_bounds uf).1
      have hc5w_ge := hs.c5w_upper wf uf
      have hv5_ge : (if rdeg M A (vmap vf) = 5 then 1 else 0) ≤
          (if (s.can5 &&& 1 <<< vf.val != 0) = true then 1 else 0) := by
        split_ifs with h1 h2
        · exact le_refl 1
        · exact (h2 (by rw [bne_zero_and_shiftLeft]; exact hs.hcan5 vf h1)).elim
        · omega
        · exact le_refl 0
      omega
    · rw [if_neg hg3] at hrun'
      by_cases hg4 : ((s.must5 &&& 1 <<< vf.val != 0) &&
          ((get12 s.rYes wf.val &&& get12 s.rYes vf.val &&& s.must5) &&& (0xfff - 1 <<< uf.val) != 0)) = true
      · simp only [Bool.and_eq_true, bne_iff_ne] at hg4
        have hrv5 : rdeg M A (vmap vf) = 5 :=
          hs.hmust5 vf (by rw [← bne_zero_and_shiftLeft]; exact bne_iff_ne.mpr hg4.1)
        obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero hg4.2
        have hx12 : x < 12 := by
          by_contra! hge
          have hlt : (get12 s.rYes wf.val &&& get12 s.rYes vf.val &&& s.must5 &&& (0xfff - 1 <<< uf.val)) < 4096 :=
            and_lt_4096 (sub_lt_4096 _)
          have hf' := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
          rw [hf'] at hx; exact Bool.noConfusion hx
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
            Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
            testBit_compl12 (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) uf.isLt) hx12,
            testBit_one_shiftLeft] at hx
        let xf : Fin 12 := ⟨x, hx12⟩
        have hxu : xf ≠ uf := fun h => by
          have h1 : uf.val = x := (congrArg Fin.val h).symm
          have h2 := hx.2; rw [decide_eq_true h1] at h2; simp at h2
        have hwxR := hs.hrYes wf xf hx.1.1.1
        have hvxR := hs.hrYes vf xf hx.1.1.2
        have hrx5 := hs.hmust5 xf hx.1.2
        let D := insert (({vmap vf, vmap uf} : B), cmap colf) (A.erase (({vmap vf, vmap wf} : B), cmap colf))
        have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => by rw [hphi_eq]; exact hs.hmin E hE
        have hremD := mem_remaining_swap hs.hA hp hvuR
        have hvw : vmap vf ≠ vmap wf := mem_pair_ne (hs.hA.1 _ hp).1
        have hvu_ne : vmap vf ≠ vmap uf := mem_pair_ne (mem_sdiff.mp hvuR).1
        have huw : vmap uf ≠ vmap wf := fun h => (mem_sdiff.mp hvuR).2 (mem_image.mpr ⟨_, hp, by rw [h]⟩)
        have hxv_ne : vmap xf ≠ vmap vf := (mem_pair_ne (mem_sdiff.mp hvxR).1).symm
        have hxw_ne : vmap xf ≠ vmap wf := (mem_pair_ne (mem_sdiff.mp hwxR).1).symm
        have hxu_ne : vmap xf ≠ vmap uf := fun h => hxu (vmap.injective h)
        have hvwD : ({vmap vf, vmap wf} : B) ∈ remaining M D := by rw [hremD]; exact mem_insert_self _ _
        have hwxD : ({vmap wf, vmap xf} : B) ∈ remaining M D := by
          rw [hremD]; refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hwxR⟩)
          intro h; have : vmap wf ∈ ({vmap vf, vmap uf} : B) := h ▸ (by simp); simp [hvw.symm, huw.symm] at this
        have hvxD : ({vmap vf, vmap xf} : B) ∈ remaining M D := by
          rw [hremD]; refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hvxR⟩)
          intro h; have : vmap xf ∈ ({vmap vf, vmap uf} : B) := h ▸ (by simp); simp [hxv_ne, hxu_ne] at this
        have hvD5 : rdeg M D (vmap vf) = 5 := by rw [hrD]; simp [hvu_ne, hvw, hrv5]
        have hwD5 : rdeg M D (vmap wf) = 5 := by rw [hrD]; simp [huw.symm]
        have hxD5 : rdeg M D (vmap xf) = 5 := by rw [hrD]; simp [hxu_ne, hxw_ne, hrx5]
        exact no_c3 hM hd hc hDv hminD hvD5 hwD5 hxD5 hvwD hwxD hvxD
      · rw [if_neg hg4] at hrun'; simp at hrun'

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k4 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 4)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind4 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  by_cases ha12 : (tok >>> 4) &&& 15 ≥ 12
  · rw [if_pos ha12] at hrun; simp at hrun
  rw [if_neg ha12] at hrun
  have ha : (tok >>> 4) &&& 15 < 12 := by omega
  let af : Fin 12 := ⟨(tok >>> 4) &&& 15, ha⟩
  have hs1 : Sound hM hd hc vmap cmap A (setRdLo s af.val (E19C4Micro.popc12 (get12 s.rYes af.val))) :=
    hs.setRdLo_sound (v := af) (hs.ry_le_rdeg af)
  have hrh_ge : rdeg M A (vmap af) ≤ min (get3 (setRdLo s af.val (E19C4Micro.popc12 (get12 s.rYes af.val))).rdHi af.val)
      (min 5 (min (12 - E19C4Micro.popc12 (get12 s.rNo af.val))
        (min (9 - E19C4Micro.popc7 (get7 s.uYes af.val)) (8 - get3 (setRdLo s af.val (E19C4Micro.popc12 (get12 s.rYes af.val))).acCnt af.val)))) := by
    have := hs1.hrdHi af; have := hs.hr5 (vmap af); have := hs.rdeg_le_sub_rn af
    have := rdeg_add_used_le_nine hM hd hc hs.hA (vmap af); have := hs.uy_le_used af
    have := rdeg_add_ac_le_eight hd hs.hA (vmap af); have := hs1.acCnt_le_ac af
    omega
  let s1 := setRdLo s af.val (E19C4Micro.popc12 (get12 s.rYes af.val))
  let rh := min (get3 s1.rdHi af.val) (min 5 (min (12 - E19C4Micro.popc12 (get12 s.rNo af.val))
    (min (9 - E19C4Micro.popc7 (get7 s.uYes af.val)) (8 - get3 s1.acCnt af.val))))
  let s2 := setRdHi s1 af.val rh
  have hs2 : Sound hM hd hc vmap cmap A s2 := hs1.setRdHi_sound (v := af) hrh_ge
  let uHi := min (7 - E19C4Micro.popc7 (get7 s.uNo af.val)) (9 - get3 s2.rdLo af.val)
  let s3 := if E19C4Micro.popc7 (get7 s.uYes af.val) == uHi then
      { s2 with uNo := or7 s2.uNo af.val (0x7f - get7 s2.uYes af.val) } else s2
  have hs3 : Sound hM hd hc vmap cmap A s3 := by
    unfold s3
    by_cases heq : (E19C4Micro.popc7 (get7 s.uYes af.val) == uHi) = true
    · rw [if_pos heq]
      have huy_eq : E19C4Micro.popc7 (get7 s2.uYes af.val) = (used c A (vmap af)).card := by
        have h1 : E19C4Micro.popc7 (get7 s.uYes af.val) = uHi := by simpa using heq
        have h2 := hs2.uy_le_used af
        have h3 := hs.used_le_sub_un af
        have h4 := rdeg_add_used_le_nine hM hd hc hs.hA (vmap af)
        have h5 := hs2.hrdLo af
        have h6 : get7 s2.uYes af.val = get7 s.uYes af.val := by
          simp only [s2, s1, setRdHi, setRdLo]; split_ifs <;> rfl
        rw [h6] at h2 ⊢; omega
      refine { hs2 with huNo := fun v j hvj => ?_ }
      rw [testBit_or7 af.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      · have hva' : v = af := Fin.ext hva; subst v
        rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        · exact hs2.huNo af j h1
        · rw [testBit_compl7 (get7_lt _ _) j.isLt, Bool.not_eq_true'] at h2
          intro hmem
          let U1 := (univ : Finset (Fin 7)).filter fun k => (get7 s2.uYes af.val).testBit k.val = true
          let U2 := (univ : Finset (Fin 7)).filter fun k => cmap k ∈ used c A (vmap af)
          have hsub : U1 ⊆ U2 := fun k hk => mem_filter.mpr ⟨mem_univ _, hs2.huYes af k (mem_filter.mp hk).2⟩
          have hU2c : U2.card = (used c A (vmap af)).card := by
            refine card_bij (fun k _ => cmap k) (fun k hk => (mem_filter.mp hk).2)
              (fun a _ b _ h => cmap.injective h)
              (fun i hi => ⟨cmap.symm i, mem_filter.mpr ⟨mem_univ _, by simpa using hi⟩, cmap.apply_symm_apply i⟩)
          have hU1c : U1.card = U2.card := by rw [← popc7_eq_card (get7_lt _ _), huy_eq, hU2c]
          have heqU := eq_of_subset_of_card_le hsub (by omega)
          have hjU1 : j ∈ U1 := heqU ▸ mem_filter.mpr ⟨mem_univ _, hmem⟩
          have ht := (mem_filter.mp hjU1).2
          rw [h2] at ht; exact Bool.noConfusion ht
      · exact hs2.huNo v j hvj
    · rw [if_neg heq]; exact hs2
  let s4 := if get3 s3.rdLo af.val == 12 - E19C4Micro.popc12 (get12 s.rNo af.val) then
      { s3 with rYes := orMaskRYes s3.rYes af.val (0xfff - get12 s3.rNo af.val) } else s3
  have hs4 : Sound hM hd hc vmap cmap A s4 := by
    unfold s4
    by_cases heq : (get3 s3.rdLo af.val == 12 - E19C4Micro.popc12 (get12 s.rNo af.val)) = true
    · rw [if_pos heq]
      have hrn_eq : rdeg M A (vmap af) = 12 - E19C4Micro.popc12 (get12 s3.rNo af.val) := by
        have h1 : get3 s3.rdLo af.val = 12 - E19C4Micro.popc12 (get12 s.rNo af.val) := by simpa using heq
        have h2 := hs3.hrdLo af
        have h3 := hs3.rdeg_le_sub_rn af
        have h4 : get12 s3.rNo af.val = get12 s.rNo af.val := by
          simp only [s3, s2, s1, setRdHi, setRdLo]; split_ifs <;> rfl
        rw [h4] at h3 ⊢; omega
      refine { hs3 with hrYes := fun u v huv => ?_ }
      rw [testBit_orMaskRYes af.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      · exact hs3.hrYes u v h1
      · have hcompl : ∀ w : Fin 12, (0xfff - get12 s3.rNo af.val).testBit w.val = true →
            ({vmap af, vmap w} : B) ∈ remaining M A := by
          intro w hw
          rw [testBit_compl12 (get12_lt _ _) w.isLt, Bool.not_eq_true'] at hw
          let R := (univ : Finset (Fin 12)).filter fun x => ({vmap af, vmap x} : B) ∈ remaining M A
          let N := (univ : Finset (Fin 12)).filter fun x => (get12 s3.rNo af.val).testBit x.val = true
          have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
          have hRc : R.card = rdeg M A (vmap af) := by
            unfold rdeg; rw [← nb_card hrem2 (vmap af)]
            refine card_bij (fun x _ => vmap x) (fun x hx => mem_nb.mpr (mem_filter.mp hx).2)
              (fun a _ b _ h => vmap.injective h)
              (fun y hy => ⟨vmap.symm y, mem_filter.mpr ⟨mem_univ _, by simpa using mem_nb.mp hy⟩, vmap.apply_symm_apply y⟩)
          have hNc : N.card = E19C4Micro.popc12 (get12 s3.rNo af.val) := (popc12_eq_card (get12_lt _ _)).symm
          have hdisj : Disjoint R N := disjoint_left.mpr fun x hxR hxN =>
            hs3.hrNo af x (mem_filter.mp hxN).2 (mem_filter.mp hxR).2
          have h12u : (univ : Finset (Fin 12)).card = 12 := by simp
          have hun : R ∪ N = univ := eq_of_subset_of_card_le (subset_univ _) (by
            rw [card_union_of_disjoint hdisj, hRc, hNc]; omega)
          have hm : w ∈ R ∪ N := hun ▸ mem_univ w
          rcases mem_union.mp hm with hR | hN
          · exact (mem_filter.mp hR).2
          · have ht := (mem_filter.mp hN).2; rw [hw] at ht; exact Bool.noConfusion ht
        rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        · rw [Bool.and_eq_true] at h2a
          rw [show u = af from Fin.ext (of_decide_eq_true h2a.1)]; exact hcompl v h2a.2
        · rw [Bool.and_eq_true] at h2b
          rw [show v = af from Fin.ext (of_decide_eq_true h2b.1), pair_comm]; exact hcompl u h2b.2
    · rw [if_neg heq]; exact hs3
  let s5 := if E19C4Micro.popc12 (get12 s.rYes af.val) == get3 s4.rdHi af.val then
      { s4 with rNo := orMaskRYes s4.rNo af.val (0xfff - get12 s4.rYes af.val) } else s4
  have hs5 : Sound hM hd hc vmap cmap A s5 := by
    unfold s5
    by_cases heq : (E19C4Micro.popc12 (get12 s.rYes af.val) == get3 s4.rdHi af.val) = true
    · rw [if_pos heq]
      have hry_eq : E19C4Micro.popc12 (get12 s.rYes af.val) = rdeg M A (vmap af) := by
        have h1 : E19C4Micro.popc12 (get12 s.rYes af.val) = get3 s4.rdHi af.val := by simpa using heq
        have h2 := hs.ry_le_rdeg af; have h3 := hs4.hrdHi af; omega
      refine { hs4 with hrNo := fun u v huv => ?_ }
      rw [testBit_orMaskRYes af.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with h1 | h2
      · exact hs4.hrNo u v h1
      · have hcompl : ∀ w : Fin 12, (0xfff - get12 s4.rYes af.val).testBit w.val = true →
            ({vmap af, vmap w} : B) ∉ remaining M A := by
          intro w hw hmem
          rw [testBit_compl12 (get12_lt _ _) w.isLt, Bool.not_eq_true'] at hw
          let Y := (univ : Finset (Fin 12)).filter fun x => (get12 s4.rYes af.val).testBit x.val = true
          let R := (univ : Finset (Fin 12)).filter fun x => ({vmap af, vmap x} : B) ∈ remaining M A
          have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
          have hsub : Y ⊆ R := fun x hx => mem_filter.mpr ⟨mem_univ _, hs4.hrYes af x (mem_filter.mp hx).2⟩
          have hRc : R.card = rdeg M A (vmap af) := by
            unfold rdeg; rw [← nb_card hrem2 (vmap af)]
            refine card_bij (fun x _ => vmap x) (fun x hx => mem_nb.mpr (mem_filter.mp hx).2)
              (fun a _ b _ h => vmap.injective h)
              (fun y hy => ⟨vmap.symm y, mem_filter.mpr ⟨mem_univ _, by simpa using mem_nb.mp hy⟩, vmap.apply_symm_apply y⟩)
          have hYc : Y.card = E19C4Micro.popc12 (get12 s4.rYes af.val) := (popc12_eq_card (get12_lt _ _)).symm
          have hY_ge : E19C4Micro.popc12 (get12 s.rYes af.val) ≤ E19C4Micro.popc12 (get12 s4.rYes af.val) := by
            rw [popc12_eq_card (get12_lt _ _), popc12_eq_card (get12_lt _ _)]
            refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩
            have hx' := (mem_filter.mp hx).2
            have : get12 s3.rYes af.val = get12 s.rYes af.val := by
              simp only [s3, s2, s1, setRdHi, setRdLo]; split_ifs <;> rfl
            dsimp only [s4]; split_ifs
            · rw [testBit_orMaskRYes af.isLt af.isLt x.isLt, this, hx']; rfl
            · rw [this]; exact hx'
          have heqYR := eq_of_subset_of_card_le hsub (by omega)
          have hwY : w ∈ Y := heqYR ▸ mem_filter.mpr ⟨mem_univ _, hmem⟩
          have ht := (mem_filter.mp hwY).2; rw [hw] at ht; exact Bool.noConfusion ht
        rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        · rw [Bool.and_eq_true] at h2a
          rw [show u = af from Fin.ext (of_decide_eq_true h2a.1)]; exact hcompl v h2a.2
        · rw [Bool.and_eq_true] at h2b
          rw [show v = af from Fin.ext (of_decide_eq_true h2b.1), pair_comm]; exact hcompl u h2b.2
    · rw [if_neg heq]; exact hs4
  exact ih hs5 hf hrun

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k5 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 5)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind5 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  split_ifs at hrun with hbd hcond
  have ha12 : (tok >>> 4) &&& 15 < 12 := by simp at hbd; omega
  have hb12 : (tok >>> 8) &&& 15 < 12 := by simp at hbd; omega
  have hc12 : (tok >>> 12) &&& 15 < 12 := by simp at hbd; omega
  let af : Fin 12 := ⟨(tok >>> 4) &&& 15, ha12⟩
  let bf : Fin 12 := ⟨(tok >>> 8) &&& 15, hb12⟩
  let cf : Fin 12 := ⟨(tok >>> 12) &&& 15, hc12⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_zero_and_shiftLeft] at hcond
  have hra : rdeg M A (vmap af) = 5 := by have h1 : get3 s.rdLo ((tok >>> 4) &&& 15) ≤ rdeg M A (vmap af) := hs.hrdLo af; have h2 := hs.hr5 (vmap af); omega
  have hrb : rdeg M A (vmap bf) = 5 := by have h1 : get3 s.rdLo ((tok >>> 8) &&& 15) ≤ rdeg M A (vmap bf) := hs.hrdLo bf; have h2 := hs.hr5 (vmap bf); omega
  have hrc4 : rdeg M A (vmap cf) ≤ 4 := by
    have hnot5 : rdeg M A (vmap cf) ≠ 5 := fun h5 =>
      no_c3 hM hd hc hs.hA hs.hmin hra hrb h5
        (hs.hrYes af bf hcond.1.1.2) (hs.hrYes bf cf hcond.2) (hs.hrYes af cf hcond.1.2)
    have := hs.hr5 (vmap cf); omega
  exact ih (hs.setRdHi_sound (v := cf) hrc4) hf hrun

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k6 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 6)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind6 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  split_ifs at hrun with hbd hno
  have ha12 : (tok >>> 4) &&& 15 < 12 := by simp at hbd; omega
  have hb12 : (tok >>> 8) &&& 15 < 12 := by simp at hbd; omega
  let af : Fin 12 := ⟨(tok >>> 4) &&& 15, ha12⟩
  let bf : Fin 12 := ⟨(tok >>> 8) &&& 15, hb12⟩
  have habR : ({vmap af, vmap bf} : B) ∈ remaining M A := by
    have h1 : (get12 s.rYes af.val &&& 1 <<< bf.val != 0) = true := by
      simp only [beq_iff_eq] at hno; exact bne_iff_ne.mpr hno
    rw [bne_zero_and_shiftLeft] at h1; exact hs.hrYes af bf h1
  have hna := no_add hs.hA hs.hmin habR
  let s1 : State := { s with uYes := or7 (or7 s.uYes af.val (get7 s.uNo bf.val)) bf.val (get7 s.uNo af.val) }
  have hs1 : Sound hM hd hc vmap cmap A s1 :=
    { hs with
      huYes := fun x j hj => by
        rw [testBit_or7 bf.isLt x.isLt j.isLt] at hj
        split_ifs at hj with hxb
        · have hxb' : x = bf := Fin.ext hxb; subst x
          rw [testBit_or7 af.isLt bf.isLt j.isLt] at hj
          rcases Bool.or_eq_true_iff.mp hj with h1 | h2
          · split_ifs at h1 with hxa
            · exact (mem_pair_ne (mem_sdiff.mp habR).1 (congrArg vmap (Fin.ext hxa.symm))).elim
            · exact hs.huYes bf j h1
          · exact (mem_union.mp (hna ▸ mem_univ (cmap j))).resolve_left (hs.huNo af j h2)
        · rw [testBit_or7 af.isLt x.isLt j.isLt] at hj
          split_ifs at hj with hxa
          · have hxa' : x = af := Fin.ext hxa; subst x
            rcases Bool.or_eq_true_iff.mp hj with h1 | h2
            · exact hs.huYes af j h1
            · exact (mem_union.mp (hna ▸ mem_univ (cmap j))).resolve_right (hs.huNo bf j h2)
          · exact hs.huYes x j hj }
  have h11 := inter_used_add_rdeg_le_eleven hM hd hc hs.hA hs.hmin habR
  have hov : E19C4Micro.popc7 (get7 s.uYes af.val &&& get7 s.uYes bf.val) ≤
      (used c A (vmap af) ∩ used c A (vmap bf)).card := by
    rw [popc7_eq_card (and_lt_128 (get7_lt _ _))]
    refine card_le_card_of_injOn (fun j => cmap j) ?_ (fun i1 _ i2 _ h => cmap.injective h)
    intro j hj
    have htb := (mem_filter.mp (mem_coe.mp hj)).2
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    exact mem_inter.mpr ⟨hs.huYes af j htb.1, hs.huYes bf j htb.2⟩
  have hlo_a := hs1.hrdLo af
  have hlo_b := hs1.hrdLo bf
  let ov := E19C4Micro.popc7 (get7 s.uYes af.val &&& get7 s.uYes bf.val)
  have hs2a : Sound hM hd hc vmap cmap A (setRdHi s1 af.val (11 - ov - get3 s1.rdLo bf.val)) :=
    hs1.setRdHi_sound (v := af) (val := 11 - ov - get3 s1.rdLo bf.val) (by omega)
  have hs2 : Sound hM hd hc vmap cmap A
      (setRdHi (setRdHi s1 af.val (11 - ov - get3 s1.rdLo bf.val)) bf.val (11 - ov - get3 s1.rdLo af.val)) :=
    hs2a.setRdHi_sound (v := bf) (val := 11 - ov - get3 s1.rdLo af.val) (by omega)
  exact ih hs2 hf hrun

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k7 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 7)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind7 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  split_ifs at hrun with hbd hcond
  have ha12 : (tok >>> 4) &&& 15 < 12 := by simp at hbd; omega
  have hb12 : (tok >>> 8) &&& 15 < 12 := by simp at hbd; omega
  let af : Fin 12 := ⟨(tok >>> 4) &&& 15, ha12⟩
  let bf : Fin 12 := ⟨(tok >>> 8) &&& 15, hb12⟩
  have hnotR : ({vmap af, vmap bf} : B) ∉ remaining M A := by
    intro hR
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
    rcases hcond with h1 | h2
    · obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h1
      have hk7 : k < 7 := by
        by_contra! hge
        have hf' := Nat.testBit_lt_two_pow (lt_of_lt_of_le (and_lt_128 (a := get7 s.uNo af.val) (get7_lt s.uNo bf.val)) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
        rw [hf'] at hk; exact Bool.noConfusion hk
      rw [Nat.testBit_and, Bool.and_eq_true] at hk
      have hna := no_add hs.hA hs.hmin hR
      rcases mem_union.mp (hna ▸ mem_univ (cmap ⟨k, hk7⟩)) with ha | hb
      · exact hs.huNo af ⟨k, hk7⟩ hk.1 ha
      · exact hs.huNo bf ⟨k, hk7⟩ hk.2 hb
    · have h11 := inter_used_add_rdeg_le_eleven hM hd hc hs.hA hs.hmin hR
      have hov : E19C4Micro.popc7 (get7 s.uYes ((tok >>> 4) &&& 15) &&& get7 s.uYes ((tok >>> 8) &&& 15)) ≤
          (used c A (vmap af) ∩ used c A (vmap bf)).card := by
        rw [popc7_eq_card (and_lt_128 (get7_lt _ _))]
        refine card_le_card_of_injOn (fun j => cmap j) ?_ (fun i1 _ i2 _ h => cmap.injective h)
        intro j hj
        have htb := (mem_filter.mp (mem_coe.mp hj)).2
        rw [Nat.testBit_and, Bool.and_eq_true] at htb
        exact mem_inter.mpr ⟨hs.huYes af j htb.1, hs.huYes bf j htb.2⟩
      have hlo_a : get3 s.rdLo ((tok >>> 4) &&& 15) ≤ rdeg M A (vmap af) := hs.hrdLo af
      have hlo_b : get3 s.rdLo ((tok >>> 8) &&& 15) ≤ rdeg M A (vmap bf) := hs.hrdLo bf
      omega
  have hs' : Sound hM hd hc vmap cmap A { s with rNo := or12 s.rNo af.val bf.val } :=
    { hs with
      hrNo := fun u v huv => by
        rw [testBit_or12 af.isLt bf.isLt u.isLt v.isLt] at huv
        rcases Bool.or_eq_true_iff.mp huv with h1 | h2
        · exact hs.hrNo u v h1
        · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
          · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a
            rw [show u = af from Fin.ext h1, show v = bf from Fin.ext h2]; exact hnotR
          · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b
            rw [show u = bf from Fin.ext h1, show v = af from Fin.ext h2, pair_comm]; exact hnotR }
  exact ih hs' hf hrun

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k8 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 8)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind8 _ _ _ _ _ hkind] at hrun
  by_cases hu12 : (tok >>> 8) &&& 15 ≥ 12
  · rw [if_pos hu12] at hrun; simp at hrun
  rw [if_neg hu12] at hrun
  have hu : (tok >>> 8) &&& 15 < 12 := by omega
  let uf : Fin 12 := ⟨(tok >>> 8) &&& 15, hu⟩
  cases hget : getAEdge s.aEdges ((tok >>> 4) &&& 7) with
  | none => rw [hget] at hrun; simp at hrun
  | some edge =>
    rcases edge with ⟨eu, ev, col⟩
    rw [hget] at hrun
    have hmem_e : (eu, ev, col) ∈ s.aEdges := by
      unfold getAEdge at hget
      cases hd_eq : s.aEdges.drop ((tok >>> 4) &&& 7) with
      | nil => rw [hd_eq] at hget; simp at hget
      | cons e rest =>
        rw [hd_eq] at hget; have := Option.some.inj hget; subst this
        exact List.mem_of_mem_drop (hd_eq ▸ List.mem_cons_self ..)
    obtain ⟨heu12, hev12, hcol7, _⟩ := hs.haEdges_wf _ hmem_e
    have hp_orig := hs.haEdges_mem _ hmem_e
    let dir := (tok >>> 7) &&& 1
    let v_n := if dir == 0 then eu else ev
    let w_n := if dir == 0 then ev else eu
    have hv12 : v_n < 12 := by unfold v_n; split_ifs <;> assumption
    have hw12 : w_n < 12 := by unfold w_n; split_ifs <;> assumption
    let vf : Fin 12 := ⟨v_n, hv12⟩
    let wf : Fin 12 := ⟨w_n, hw12⟩
    let colf : Fin 7 := ⟨col, hcol7⟩
    have hp : (({vmap vf, vmap wf} : B), cmap colf) ∈ A := by
      by_cases hd0 : dir == 0
      · simpa [vf, wf, v_n, w_n, hd0, colf] using hp_orig
      · simpa [vf, wf, v_n, w_n, hd0, colf, pair_comm] using hp_orig
    let s1 := if get3 s.rdLo uf.val > 0 then setRdLo s wf.val (get3 s.rdLo uf.val - 1) else s
    let s2 := { s1 with uYes := or7 (or7 s1.uYes wf.val (get7 s1.uNo vf.val)) vf.val (get7 s1.uNo wf.val) }
    let s3 := if (s2.must5 &&& 1 <<< uf.val != 0) && (s2.can5 &&& 1 <<< wf.val == 0) then
        let d5u := E19C4Micro.popc12 (get12 s2.rYes uf.val &&& s2.must5)
        let v5 := if (s2.can5 &&& 1 <<< vf.val != 0) then 1 else 0
        let c5w := ((0xfff - get12 s2.rNo wf.val) &&& s2.can5) &&& (0xfff - 1 <<< uf.val)
        let s2a := if E19C4Micro.popc12 c5w + v5 == d5u then setAll5 wf.val c5w 12 s2 else s2
        if (s2a.must5 &&& 1 <<< vf.val != 0) then
          let bad := (get12 s2a.rYes vf.val &&& s2a.must5) &&& (0xfff - 1 <<< uf.val)
          { s2a with rNo := orMaskRYes s2a.rNo wf.val bad }
        else s2a
      else s2
    have hrun' : (if ((get12 s.rYes vf.val &&& 1 <<< uf.val == 0) || (get7 s.uNo uf.val &&& 1 <<< colf.val == 0)) = true then none
      else runStep fuel s3 rest forces) = some r := hrun
    clear hrun
    by_cases hg1 : ((get12 s.rYes vf.val &&& 1 <<< uf.val == 0) || (get7 s.uNo uf.val &&& 1 <<< colf.val == 0)) = true
    · rw [if_pos hg1] at hrun'; simp at hrun'
    rw [if_neg hg1] at hrun'
    have hvuR : ({vmap vf, vmap uf} : B) ∈ remaining M A := by
      have h1 : (get12 s.rYes vf.val &&& 1 <<< uf.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hg1
        exact bne_iff_ne.mpr hg1.1
      rw [bne_zero_and_shiftLeft] at h1; exact hs.hrYes vf uf h1
    have hcu : cmap colf ∉ used c A (vmap uf) := by
      have h1 : (get7 s.uNo uf.val &&& 1 <<< colf.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hg1
        exact bne_iff_ne.mpr hg1.2
      rw [bne_zero_and_shiftLeft] at h1; exact hs.huNo uf colf h1
    have hsw := (swap_rdeg_ge hs.hA hs.hmin (by simpa [pair_comm] using hvuR) hp hcu).2
    have hun := recolor_used_univ hs.hA hs.hmin (by simpa [pair_comm] using hvuR) hp hcu
    have hs1 : Sound hM hd hc vmap cmap A s1 := by
      unfold s1
      by_cases hpos : get3 s.rdLo uf.val > 0
      · rw [if_pos hpos]; exact hs.setRdLo_sound (v := wf) (by have := hs.hrdLo uf; omega)
      · rw [if_neg hpos]; exact hs
    have hs2 : Sound hM hd hc vmap cmap A s2 :=
      { hs1 with
        huYes := fun x j hj => by
          rw [testBit_or7 vf.isLt x.isLt j.isLt] at hj
          split_ifs at hj with hxv
          · have hxv' : x = vf := Fin.ext hxv; subst x
            rw [testBit_or7 wf.isLt vf.isLt j.isLt] at hj
            rcases Bool.or_eq_true_iff.mp hj with h1 | h2
            · split_ifs at h1 with hxw
              · exact (mem_pair_ne (hs1.hA.1 _ hp).1 (congrArg vmap (Fin.ext hxw))).elim
              · exact hs1.huYes vf j h1
            · exact (mem_union.mp (by rw [hun]; exact mem_univ (cmap j))).resolve_right (hs1.huNo wf j h2)
          · rw [testBit_or7 wf.isLt x.isLt j.isLt] at hj
            split_ifs at hj with hxw
            · have hxw' : x = wf := Fin.ext hxw; subst x
              rcases Bool.or_eq_true_iff.mp hj with h1 | h2
              · exact hs1.huYes wf j h1
              · exact (mem_union.mp (by rw [hun]; exact mem_univ (cmap j))).resolve_left (hs1.huNo vf j h2)
            · exact hs1.huYes x j hj }
    have hs3 : Sound hM hd hc vmap cmap A s3 := by
      unfold s3
      by_cases hcond : ((s2.must5 &&& 1 <<< uf.val != 0) && (s2.can5 &&& 1 <<< wf.val == 0)) = true
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true, bne_zero_and_shiftLeft, beq_iff_eq] at hcond
        have hru5 : rdeg M A (vmap uf) = 5 := hs2.hmust5 uf hcond.1
        have hrw4 : rdeg M A (vmap wf) ≤ 4 := by
          have hnot5 : rdeg M A (vmap wf) ≠ 5 := fun h5 => by
            have ht := hs2.hcan5 wf h5
            have htb := bne_zero_and_shiftLeft s2.can5 wf.val
            rw [hcond.2, bne_self_eq_false] at htb; rw [← htb] at ht; exact Bool.noConfusion ht
          have := hs2.hr5 (vmap wf); omega
        obtain ⟨_, hDv, hphi_eq, hrD, he5_eq⟩ := phi2_swap_54 hs2.hA hs2.hmin2 hs2.hr5 hp hvuR hcu hru5 hrw4
        have he5_le := e5_le_of_phi2_le (hs2.hmin2 _ hDv) hphi_eq.symm
        let d5u := E19C4Micro.popc12 (get12 s2.rYes uf.val &&& s2.must5)
        let v5 := if (s2.can5 &&& 1 <<< vf.val != 0) then 1 else 0
        let c5w := ((0xfff - get12 s2.rNo wf.val) &&& s2.can5) &&& (0xfff - 1 <<< uf.val)
        let s2a := if E19C4Micro.popc12 c5w + v5 == d5u then setAll5 wf.val c5w 12 s2 else s2
        have hs2a : Sound hM hd hc vmap cmap A s2a := by
          unfold s2a
          by_cases heq_d : (E19C4Micro.popc12 c5w + v5 == d5u) = true
          · rw [if_pos heq_d]
            have hpop_eq : E19C4Micro.popc12 c5w + v5 = d5u := by simpa using heq_d
            have hd5u_le : d5u ≤ (nb (remaining M A) (vmap uf) ∩ S5 M A).card := (hs2.d5_bounds uf).1
            have hc5w_ge : ((nb (remaining M A) (vmap wf) ∩ S5 M A).erase (vmap uf)).card ≤ E19C4Micro.popc12 c5w := hs2.c5w_upper wf uf
            have hv5_ge : (if rdeg M A (vmap vf) = 5 then 1 else 0) ≤ v5 := by
              unfold v5
              by_cases h1 : rdeg M A (vmap vf) = 5
              · rw [if_pos h1, if_pos (by rw [bne_zero_and_shiftLeft]; exact hs2.hcan5 vf h1)]
              · rw [if_neg h1]; exact Nat.zero_le _
            have hcard_eq : ((nb (remaining M A) (vmap wf) ∩ S5 M A).erase (vmap uf)).card = E19C4Micro.popc12 c5w := by
              omega
            apply hs2.setAll5_sound (w := wf) (c5w := c5w)
            intro x hx
            let T1 := (univ : Finset (Fin 12)).filter fun y =>
              vmap y ∈ (nb (remaining M A) (vmap wf) ∩ S5 M A).erase (vmap uf)
            let T2 := (univ : Finset (Fin 12)).filter fun y => c5w.testBit y.val = true
            have hsub : T1 ⊆ T2 := fun y hy => by
              obtain ⟨hyu, hyI⟩ := mem_erase.mp (mem_filter.mp hy).2
              obtain ⟨hyR, hyS⟩ := mem_inter.mp hyI
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
                  testBit_compl12 (get12_lt _ _) y.isLt,
                  testBit_compl12 (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) uf.isLt) y.isLt,
                  testBit_one_shiftLeft]
              refine ⟨⟨?_, hs2.hcan5 y (mem_filter.mp hyS).2⟩, ?_⟩
              · rw [Bool.not_eq_true']; by_contra h
                exact hs2.hrNo wf y (Bool.eq_true_of_not_eq_false h) (mem_nb.mp hyR)
              · simp [show uf.val ≠ y.val from fun he => hyu (congrArg vmap (Fin.ext he.symm))]
            have hT1c : T1.card = ((nb (remaining M A) (vmap wf) ∩ S5 M A).erase (vmap uf)).card := by
              refine card_bij (fun y _ => vmap y) (fun y hy => (mem_filter.mp hy).2)
                (fun a _ b _ h => vmap.injective h)
                (fun z hz => ⟨vmap.symm z, mem_filter.mpr ⟨mem_univ _, by simpa using hz⟩, vmap.apply_symm_apply z⟩)
            have hT2c : T2.card = E19C4Micro.popc12 c5w := (popc12_eq_card (and_lt_4096 (sub_lt_4096 _))).symm
            have heqT := eq_of_subset_of_card_le hsub (by omega)
            have hxT1 : x ∈ T1 := heqT ▸ mem_filter.mpr ⟨mem_univ _, hx⟩
            obtain ⟨_, hxI⟩ := mem_erase.mp (mem_filter.mp hxT1).2
            obtain ⟨hxR, hxS⟩ := mem_inter.mp hxI
            exact ⟨mem_nb.mp hxR, (mem_filter.mp hxS).2⟩
          · rw [if_neg heq_d]; exact hs2
        dsimp only
        by_cases hv5m : (s2a.must5 &&& 1 <<< vf.val != 0) = true
        · rw [if_pos hv5m]
          have hrv5 : rdeg M A (vmap vf) = 5 :=
            hs2a.hmust5 vf (by simpa [bne_zero_and_shiftLeft] using hv5m)
          let bad := (get12 s2a.rYes vf.val &&& s2a.must5) &&& (0xfff - 1 <<< uf.val)
          have hbad_notR : ∀ xf : Fin 12, bad.testBit xf.val = true → ({vmap wf, vmap xf} : B) ∉ remaining M A := by
            intro xf hxf hwxR
            rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
                testBit_compl12 (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) uf.isLt) xf.isLt,
                testBit_one_shiftLeft] at hxf
            have hxu : xf ≠ uf := fun h => by
              have h1 : uf.val = xf.val := (congrArg Fin.val h).symm
              have h2 := hxf.2; rw [decide_eq_true h1] at h2; simp at h2
            have hvxR := hs2a.hrYes vf xf hxf.1.1
            have hrx5 := hs2a.hmust5 xf hxf.1.2
            let D := insert (({vmap vf, vmap uf} : B), cmap colf) (A.erase (({vmap vf, vmap wf} : B), cmap colf))
            have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => by rw [hphi_eq]; exact hs2.hmin E hE
            have hremD := mem_remaining_swap hs2.hA hp hvuR
            have hvw : vmap vf ≠ vmap wf := mem_pair_ne (hs2.hA.1 _ hp).1
            have hvu_ne : vmap vf ≠ vmap uf := mem_pair_ne (mem_sdiff.mp hvuR).1
            have huw : vmap uf ≠ vmap wf := fun h => (mem_sdiff.mp hvuR).2 (mem_image.mpr ⟨_, hp, by rw [h]⟩)
            have hxv_ne : vmap xf ≠ vmap vf := (mem_pair_ne (mem_sdiff.mp hvxR).1).symm
            have hxw_ne : vmap xf ≠ vmap wf := (mem_pair_ne (mem_sdiff.mp hwxR).1).symm
            have hxu_ne : vmap xf ≠ vmap uf := fun h => hxu (vmap.injective h)
            have hvwD : ({vmap vf, vmap wf} : B) ∈ remaining M D := by rw [hremD]; exact mem_insert_self _ _
            have hwxD : ({vmap wf, vmap xf} : B) ∈ remaining M D := by
              rw [hremD]; refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hwxR⟩)
              intro h; have : vmap wf ∈ ({vmap vf, vmap uf} : B) := h ▸ (by simp); simp [hvw.symm, huw.symm] at this
            have hvxD : ({vmap vf, vmap xf} : B) ∈ remaining M D := by
              rw [hremD]; refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hvxR⟩)
              intro h; have : vmap xf ∈ ({vmap vf, vmap uf} : B) := h ▸ (by simp); simp [hxv_ne, hxu_ne] at this
            have hvD5 : rdeg M D (vmap vf) = 5 := by rw [hrD]; simp [hvu_ne, hvw, hrv5]
            have hwD5 : rdeg M D (vmap wf) = 5 := by rw [hrD]; simp [huw.symm]
            have hxD5 : rdeg M D (vmap xf) = 5 := by rw [hrD]; simp [hxu_ne, hxw_ne, hrx5]
            exact no_c3 hM hd hc hDv hminD hvD5 hwD5 hxD5 hvwD hwxD hvxD
          refine { hs2a with hrNo := fun u v huv => ?_ }
          rw [testBit_orMaskRYes wf.isLt u.isLt v.isLt] at huv
          rcases Bool.or_eq_true_iff.mp huv with h1 | h2
          · exact hs2a.hrNo u v h1
          · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
            · rw [Bool.and_eq_true] at h2a
              rw [show u = wf from Fin.ext (of_decide_eq_true h2a.1)]; exact hbad_notR v h2a.2
            · rw [Bool.and_eq_true] at h2b
              rw [show v = wf from Fin.ext (of_decide_eq_true h2b.1), pair_comm]; exact hbad_notR u h2b.2
        · rw [if_neg hv5m]; exact hs2a
      · rw [if_neg hcond]; exact hs2
    exact ih hs3 hf hrun'

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k9 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 9)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind9 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  by_cases hbd : (decide ((tok >>> 8) &&& 15 ≥ 12) || decide ((tok >>> 12) &&& 15 ≥ 12)) = true
  · rw [if_pos hbd] at hrun; simp at hrun
  rw [if_neg hbd] at hrun
  have hu12 : (tok >>> 8) &&& 15 < 12 := by simp at hbd; omega
  have hz12 : (tok >>> 12) &&& 15 < 12 := by simp at hbd; omega
  let uf : Fin 12 := ⟨(tok >>> 8) &&& 15, hu12⟩
  let zf : Fin 12 := ⟨(tok >>> 12) &&& 15, hz12⟩
  cases hget : getAEdge s.aEdges ((tok >>> 4) &&& 7) with
  | none => rw [hget] at hrun; simp at hrun
  | some edge =>
    rcases edge with ⟨eu, ev, col⟩
    rw [hget] at hrun; dsimp only at hrun
    have hmem_e : (eu, ev, col) ∈ s.aEdges := by
      unfold getAEdge at hget
      cases hd_eq : s.aEdges.drop ((tok >>> 4) &&& 7) with
      | nil => rw [hd_eq] at hget; simp at hget
      | cons e rest =>
        rw [hd_eq] at hget; have := Option.some.inj hget; subst this
        exact List.mem_of_mem_drop (hd_eq ▸ List.mem_cons_self ..)
    obtain ⟨heu12, hev12, hcol7, _⟩ := hs.haEdges_wf _ hmem_e
    have hp_orig := hs.haEdges_mem _ hmem_e
    let dir := (tok >>> 7) &&& 1
    let v_n := if dir == 0 then eu else ev
    let w_n := if dir == 0 then ev else eu
    have hv12 : v_n < 12 := by unfold v_n; split_ifs <;> assumption
    have hw12 : w_n < 12 := by unfold w_n; split_ifs <;> assumption
    let vf : Fin 12 := ⟨v_n, hv12⟩
    let wf : Fin 12 := ⟨w_n, hw12⟩
    let colf : Fin 7 := ⟨col, hcol7⟩
    have hp : (({vmap vf, vmap wf} : B), cmap colf) ∈ A := by
      by_cases hd0 : dir == 0
      · simpa [vf, wf, v_n, w_n, hd0, colf] using hp_orig
      · simpa [vf, wf, v_n, w_n, hd0, colf, pair_comm] using hp_orig
    let s1 := if (get12 s.rYes wf.val &&& 1 <<< zf.val != 0) then
        { s with uYes := or7 s.uYes zf.val (1 <<< colf.val) } else s
    let s2 := if (get7 s.uNo zf.val &&& 1 <<< colf.val != 0) then
        { s1 with rNo := or12 s1.rNo wf.val zf.val } else s1
    have hrun' : (if ((zf.val == uf.val) || (zf.val == vf.val) || (zf.val == wf.val)) = true then none
      else if ((get12 s.rYes vf.val &&& 1 <<< uf.val == 0) || (get7 s.uNo uf.val &&& 1 <<< colf.val == 0)) = true then none
      else if ((!(get12 s.rYes wf.val &&& 1 <<< zf.val != 0)) && (!(get7 s.uNo zf.val &&& 1 <<< colf.val != 0))) = true then none
      else runStep fuel s2 rest forces) = some r := hrun
    clear hrun
    by_cases hg0 : ((zf.val == uf.val) || (zf.val == vf.val) || (zf.val == wf.val)) = true
    · rw [if_pos hg0] at hrun'; simp at hrun'
    rw [if_neg hg0] at hrun'
    by_cases hg1 : ((get12 s.rYes vf.val &&& 1 <<< uf.val == 0) || (get7 s.uNo uf.val &&& 1 <<< colf.val == 0)) = true
    · rw [if_pos hg1] at hrun'; simp at hrun'
    rw [if_neg hg1] at hrun'
    by_cases hg2 : ((!(get12 s.rYes wf.val &&& 1 <<< zf.val != 0)) && (!(get7 s.uNo zf.val &&& 1 <<< colf.val != 0))) = true
    · rw [if_pos hg2] at hrun'; simp at hrun'
    rw [if_neg hg2] at hrun'
    have hzu : vmap zf ≠ vmap uf := fun h => by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hg0
      exact hg0.1.1 (congrArg Fin.val (vmap.injective h))
    have hvuR : ({vmap vf, vmap uf} : B) ∈ remaining M A := by
      have h1 : (get12 s.rYes vf.val &&& 1 <<< uf.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hg1
        exact bne_iff_ne.mpr hg1.1
      rw [bne_zero_and_shiftLeft] at h1; exact hs.hrYes vf uf h1
    have hcu : cmap colf ∉ used c A (vmap uf) := by
      have h1 : (get7 s.uNo uf.val &&& 1 <<< colf.val != 0) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hg1
        exact bne_iff_ne.mpr hg1.2
      rw [bne_zero_and_shiftLeft] at h1; exact hs.huNo uf colf h1
    have hs1 : Sound hM hd hc vmap cmap A s1 := by
      unfold s1
      by_cases hc1 : (get12 s.rYes wf.val &&& 1 <<< zf.val != 0) = true
      · rw [if_pos hc1]
        rw [bne_zero_and_shiftLeft] at hc1
        have hcz := no_two_add_after_drop hs.hA hs.hmin hp hvuR hcu (hs.hrYes wf zf hc1) hzu
        refine { hs with huYes := fun x j hj => ?_ }
        rw [testBit_or7 zf.isLt x.isLt j.isLt] at hj
        split_ifs at hj with hxz
        · have hxz' : x = zf := Fin.ext hxz; subst x
          rcases Bool.or_eq_true_iff.mp hj with h1 | h2
          · exact hs.huYes zf j h1
          · rw [testBit_one_shiftLeft] at h2
            rw [show j = colf from Fin.ext (of_decide_eq_true h2).symm]; exact hcz
        · exact hs.huYes x j hj
      · rw [if_neg hc1]; exact hs
    have hs2 : Sound hM hd hc vmap cmap A s2 := by
      unfold s2
      by_cases hc2 : (get7 s.uNo zf.val &&& 1 <<< colf.val != 0) = true
      · rw [if_pos hc2]
        rw [bne_zero_and_shiftLeft] at hc2
        have hnotR : ({vmap wf, vmap zf} : B) ∉ remaining M A := fun hR =>
          hs.huNo zf colf hc2 (no_two_add_after_drop hs.hA hs.hmin hp hvuR hcu hR hzu)
        refine { hs1 with hrNo := fun x y hxy => ?_ }
        rw [testBit_or12 wf.isLt zf.isLt x.isLt y.isLt] at hxy
        rcases Bool.or_eq_true_iff.mp hxy with h1 | h2
        · exact hs1.hrNo x y h1
        · rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
          · obtain ⟨h1, h2⟩ := of_decide_eq_true h2a
            rw [show x = wf from Fin.ext h1, show y = zf from Fin.ext h2]; exact hnotR
          · obtain ⟨h1, h2⟩ := of_decide_eq_true h2b
            rw [show x = zf from Fin.ext h1, show y = wf from Fin.ext h2, pair_comm]; exact hnotR
      · rw [if_neg hc2]; exact hs1
    exact ih hs2 hf hrun'

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k10 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 10)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind10 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  split_ifs at hrun with hbd
  have ha12 : (tok >>> 4) &&& 15 < 12 := by simp at hbd; omega
  have hb12 : (tok >>> 8) &&& 15 < 12 := by simp at hbd; omega
  let af : Fin 12 := ⟨(tok >>> 4) &&& 15, ha12⟩
  let bf : Fin 12 := ⟨(tok >>> 8) &&& 15, hb12⟩
  cases h1 : runStep fuel { s with rYes := or12 s.rYes af.val bf.val } rest forces with
  | none => rw [h1] at hrun; simp at hrun
  | some r1 =>
    rw [h1] at hrun; dsimp only at hrun
    by_cases habR : ({vmap af, vmap bf} : B) ∈ remaining M A
    · refine ih (s := { s with rYes := or12 s.rYes af.val bf.val }) { hs with hrYes := fun u v huv => ?_ } hf h1
      rw [testBit_or12 af.isLt bf.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with ha | hb
      · exact hs.hrYes u v ha
      · rcases Bool.or_eq_true_iff.mp hb with h2a | h2b
        · obtain ⟨h1', h2'⟩ := of_decide_eq_true h2a
          rw [show u = af from Fin.ext h1', show v = bf from Fin.ext h2']; exact habR
        · obtain ⟨h1', h2'⟩ := of_decide_eq_true h2b
          rw [show u = bf from Fin.ext h1', show v = af from Fin.ext h2', pair_comm]; exact habR
    · refine ih (s := { s with rNo := or12 s.rNo af.val bf.val }) { hs with hrNo := fun u v huv => ?_ } hf hrun
      rw [testBit_or12 af.isLt bf.isLt u.isLt v.isLt] at huv
      rcases Bool.or_eq_true_iff.mp huv with ha | hb
      · exact hs.hrNo u v ha
      · rcases Bool.or_eq_true_iff.mp hb with h2a | h2b
        · obtain ⟨h1', h2'⟩ := of_decide_eq_true h2a
          rw [show u = af from Fin.ext h1', show v = bf from Fin.ext h2']; exact habR
        · obtain ⟨h1', h2'⟩ := of_decide_eq_true h2b
          rw [show u = bf from Fin.ext h1', show v = af from Fin.ext h2', pair_comm]; exact habR

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k11 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 11)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind11 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  split_ifs at hrun with hbd
  have ha12 : (tok >>> 4) &&& 15 < 12 := by simp at hbd; omega
  have hb7 : (tok >>> 8) &&& 15 < 7 := by simp at hbd; omega
  let af : Fin 12 := ⟨(tok >>> 4) &&& 15, ha12⟩
  let bf : Fin 7 := ⟨(tok >>> 8) &&& 15, hb7⟩
  cases h1 : runStep fuel { s with uNo := or7 s.uNo af.val (1 <<< bf.val) } rest forces with
  | none => rw [h1] at hrun; simp at hrun
  | some r1 =>
    rw [h1] at hrun; dsimp only at hrun
    by_cases hmem : cmap bf ∈ used c A (vmap af)
    · refine ih (s := { s with uYes := or7 s.uYes af.val (1 <<< bf.val) }) { hs with huYes := fun v j hvj => ?_ } hf hrun
      rw [testBit_or7 af.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      · have hva' : v = af := Fin.ext hva; subst v
        rcases Bool.or_eq_true_iff.mp hvj with h1' | h2'
        · exact hs.huYes af j h1'
        · rw [testBit_one_shiftLeft] at h2'
          rw [show j = bf from Fin.ext (of_decide_eq_true h2').symm]; exact hmem
      · exact hs.huYes v j hvj
    · refine ih (s := { s with uNo := or7 s.uNo af.val (1 <<< bf.val) }) { hs with huNo := fun v j hvj => ?_ } hf h1
      rw [testBit_or7 af.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      · have hva' : v = af := Fin.ext hva; subst v
        rcases Bool.or_eq_true_iff.mp hvj with h1' | h2'
        · exact hs.huNo af j h1'
        · rw [testBit_one_shiftLeft] at h2'
          rw [show j = bf from Fin.ext (of_decide_eq_true h2').symm]; exact hmem
      · exact hs.huNo v j hvj

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k12 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 12)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind12 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  split_ifs at hrun with hbd
  have ha12 : (tok >>> 4) &&& 15 < 12 := by omega
  let af : Fin 12 := ⟨(tok >>> 4) &&& 15, ha12⟩
  cases h1 : runStep fuel (setRdLo s af.val 5) rest forces with
  | none => rw [h1] at hrun; simp at hrun
  | some r1 =>
    rw [h1] at hrun; dsimp only at hrun
    by_cases h5 : rdeg M A (vmap af) = 5
    · exact ih (hs.setRdLo_sound (v := af) (by omega)) hf h1
    · have h4 : rdeg M A (vmap af) ≤ 4 := by have := hs.hr5 (vmap af); omega
      exact ih (hs.setRdHi_sound (v := af) h4) hf hrun

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k13 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 13)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind13 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  by_cases hbd : (tok >>> 4) &&& 15 ≥ 12
  · rw [if_pos hbd] at hrun; simp at hrun
  rw [if_neg hbd] at hrun
  have ha12 : (tok >>> 4) &&& 15 < 12 := by omega
  let af : Fin 12 := ⟨(tok >>> 4) &&& 15, ha12⟩
  let cmask := (tok >>> 8) &&& 127
  let avail := 0x7f &&& (0x7f - (get7 s.uNo af.val ||| get7 s.aMask af.val))
  have havail_bit : ∀ j : Fin 7, avail.testBit j.val =
      (!(get7 s.uNo af.val).testBit j.val && !(get7 s.aMask af.val).testBit j.val) := by
    intro j
    unfold avail
    rw [Nat.testBit_and, testBit_compl7 (or_lt_128 (get7_lt _ _) (get7_lt _ _)) j.isLt, Nat.testBit_or]
    have h7 : (0x7f : Nat).testBit j.val = true := by
      change (2 ^ 7 - 1 : Nat).testBit j.val = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true j.isLt
    rw [h7, Bool.true_and, Bool.not_or]
  cases forces with
  | cons f0 frest =>
    rcases f0 with ⟨fv, fc⟩
    dsimp only at hrun
    split_ifs at hrun with heqf
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at heqf
    have hf0 := hf (fv, fc) (List.mem_cons_self ..)
    obtain ⟨hfv12, hfc7, w, hwA⟩ := hf0
    have hfa : af = ⟨fv, hfv12⟩ := Fin.ext heqf.1.1
    let colf : Fin 7 := ⟨fc, hfc7⟩
    let bf : Fin 12 := vmap.symm w
    have hp : (({vmap af, vmap bf} : B), cmap colf) ∈ A := by
      simpa [hfa, bf, colf] using hwA
    have hfrest : ForcesHold vmap cmap A frest := fun x hx => hf x (List.mem_cons_of_mem _ hx)
    have hcm_col : cmask.testBit colf.val = true := by
      change ((tok >>> 8) &&& 127).testBit fc = true
      rw [heqf.1.2, testBit_one_shiftLeft]; exact decide_eq_true rfl
    have hav_col : avail.testBit colf.val = true := by
      have h1 := heqf.2
      rw [heqf.1.2] at h1
      have h2 := bne_zero_and_shiftLeft avail fc
      rw [bne_iff_ne.mpr h1] at h2
      exact h2.symm
    have hnot_mask : (get7 s.aMask af.val).testBit colf.val = false := by
      have h1 := havail_bit colf
      rw [hav_col] at h1
      have h2 := (Bool.and_eq_true _ _).mp h1.symm
      simpa using h2.2
    have hfresh : ∀ e ∈ s.aEdges, ({e.1, e.2.1} : Finset Nat) ≠ {af.val, bf.val} := by
      intro e he heq
      have hve : e.1 = af.val ∨ e.2.1 = af.val := by
        have : af.val ∈ ({e.1, e.2.1} : Finset Nat) := heq ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
      have hm1 := hs.haEdges_mem e he
      have hB : ({vmap ⟨e.1, (hs.haEdges_wf e he).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩} : B) = {vmap af, vmap bf} := by
        ext z; simp only [mem_insert, mem_singleton]
        have h1 : af.val ∈ ({e.1, e.2.1} : Finset Nat) := heq ▸ (by simp)
        have h2 : bf.val ∈ ({e.1, e.2.1} : Finset Nat) := heq ▸ (by simp)
        have h3 : e.1 ∈ ({af.val, bf.val} : Finset Nat) := heq.symm ▸ (by simp)
        have h4 : e.2.1 ∈ ({af.val, bf.val} : Finset Nat) := heq.symm ▸ (by simp)
        simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
        constructor
        · rintro (rfl | rfl)
          · rcases h3 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
          · rcases h4 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
        · rintro (rfl | rfl)
          · rcases h1 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
          · rcases h2 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
      have hec : e.2.2 = colf.val := by
        by_contra hne
        have hne_p : (({vmap ⟨e.1, (hs.haEdges_wf e he).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩} : B),
            cmap ⟨e.2.2, (hs.haEdges_wf e he).2.2.1⟩) ≠ (({vmap af, vmap bf} : B), cmap colf) :=
          fun h => hne (congrArg Fin.val (cmap.injective (congrArg Prod.snd h)))
        exact (hs.hA.2 _ hm1 _ hp hne_p).1 hB
      have ht := (hs.haMask af colf).mpr ⟨e, he, hve, hec⟩
      rw [hnot_mask] at ht; exact Bool.noConfusion ht
    exact runLoopC_sound hs hcm_col hav_col hp hfresh
      (fun t ts r' ht hst => ih ht hfrest hst) (by omega) (le_refl 7) hrun
  | nil =>
    dsimp only at hrun
    split_ifs at hrun with hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    -- Unrecorded absorbed edges at af have >= rem distinct colors in avail!
    let U_rec := (univ : Finset (Fin 7)).filter fun j => (get7 s.aMask af.val).testBit j.val = true
    let U_pc := (univ : Finset (Fin 7)).filter fun j => cmap j ∈ pc A (vmap af)
    have hU_sub : U_rec ⊆ U_pc := fun j hj => by
      obtain ⟨e, he, hve, hec⟩ := (hs.haMask af j).mp (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _, mem_pc.mpr ⟨_, hs.haEdges_mem e he, ?_, congrArg cmap (Fin.ext hec)⟩⟩
      simp only [mem_insert, mem_singleton]
      rcases hve with h1 | h2
      · left; congr 1; exact Fin.ext h1.symm
      · right; congr 1; exact Fin.ext h2.symm
    have hU_pc_card : U_pc.card = ac A (vmap af) := by
      have hpc : (pc A (vmap af)).card = ac A (vmap af) := by
        unfold pc
        exact card_image_of_injOn fun x hx y hy he => by
          by_contra hn
          exact disjoint_left.mp ((hs.hA.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hn).2 he)
            (mem_filter.mp hx).2 (mem_filter.mp hy).2
      rw [← hpc]
      refine card_bij (fun j _ => cmap j) (fun j hj => (mem_filter.mp hj).2)
        (fun a _ b _ h => cmap.injective h)
        (fun i hi => ⟨cmap.symm i, mem_filter.mpr ⟨mem_univ _, by simpa using hi⟩, cmap.apply_symm_apply i⟩)
    have hU_rec_card : U_rec.card ≤ get3 s.acCnt af.val := by
      rw [hs.hacCnt af]
      let L := s.aEdges.filter fun e => e.1 = af.val ∨ e.2.1 = af.val
      have hsub_im : U_rec ⊆ L.toFinset.image (fun e => ⟨e.2.2 % 7, Nat.mod_lt _ (by omega)⟩) := by
        intro j hj
        obtain ⟨e, he, hve, hec⟩ := (hs.haMask af j).mp (mem_filter.mp hj).2
        refine mem_image.mpr ⟨e, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he, by simp [hve]⟩), ?_⟩
        exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (hs.haEdges_wf e he).2.2.1]; exact hec)
      exact (card_le_card hsub_im).trans (card_image_le.trans (List.toFinset_card_le L))
    have hac_lo : 2 * E19C4Micro.popc7 (get7 s.uYes af.val) + get3 s.rdLo af.val ≤ 11 + ac A (vmap af) := by
      have := ac_ge_of_rdeg_used hM hc hs.hA (vmap af)
      have := hs.uy_le_used af; have := hs.hrdLo af; omega
    -- Every j ∈ U_pc \ U_rec has avail.testBit j = true!
    have hdiff_avail : ∀ j ∈ U_pc \ U_rec, avail.testBit j.val = true := by
      intro j hj
      rw [havail_bit j, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      obtain ⟨hj_pc, hj_nrec⟩ := mem_sdiff.mp hj
      refine ⟨?_, ?_⟩
      · by_contra h
        exact hs.huNo af j (Bool.eq_true_of_not_eq_false h) (mem_union_right _ (mem_filter.mp hj_pc).2)
      · by_contra h
        exact hj_nrec (mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false h⟩)
    -- Pigeonhole: since popc7 (avail &&& (0x7f - cmask)) < rem ≤ (U_pc \ U_rec).card,
    -- some j ∈ U_pc \ U_rec has cmask.testBit j = true!
    have hex_j : ∃ j ∈ U_pc \ U_rec, cmask.testBit j.val = true := by
      by_contra! hall
      have hsub_av : U_pc \ U_rec ⊆ (univ : Finset (Fin 7)).filter fun j => (avail &&& (0x7f - cmask)).testBit j.val = true := by
        intro j hj
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [Nat.testBit_and, hdiff_avail j hj, Bool.true_and,
            testBit_compl7 (by unfold cmask; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) j.isLt,
            Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr (hall j hj)
      have hc_le := card_le_card hsub_av
      rw [← popc7_eq_card (and_lt_128 (sub_lt_128 _)), card_sdiff_of_subset hU_sub, hU_pc_card] at hc_le
      have hok' : 2 * E19C4Micro.popc7 (get7 s.uYes af.val) + get3 s.rdLo af.val > 11 + get3 s.acCnt af.val ∧
          E19C4Micro.popc7 (avail &&& (0x7f - cmask)) <
            2 * E19C4Micro.popc7 (get7 s.uYes af.val) + get3 s.rdLo af.val - 11 - get3 s.acCnt af.val := hok
      omega
    obtain ⟨colf, hcol_diff, hcm_col⟩ := hex_j
    obtain ⟨p, hpA, haf_p, hpc_col⟩ := mem_pc.mp (mem_filter.mp (mem_sdiff.mp hcol_diff).1).2
    obtain ⟨w, _, hpe⟩ := ends (pair2 (hs.hA.1 p hpA).1) haf_p
    let bf : Fin 12 := vmap.symm w
    have hp : (({vmap af, vmap bf} : B), cmap colf) ∈ A := by
      have : p = ({vmap af, vmap bf}, cmap colf) := Prod.ext (by simpa [bf] using hpe) hpc_col
      rwa [← this]
    have hfresh : ∀ e ∈ s.aEdges, ({e.1, e.2.1} : Finset Nat) ≠ {af.val, bf.val} := by
      intro e he heq
      have hve : e.1 = af.val ∨ e.2.1 = af.val := by
        have : af.val ∈ ({e.1, e.2.1} : Finset Nat) := heq ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
      have hm1 := hs.haEdges_mem e he
      have hB : ({vmap ⟨e.1, (hs.haEdges_wf e he).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩} : B) = {vmap af, vmap bf} := by
        ext z; simp only [mem_insert, mem_singleton]
        have h1 : af.val ∈ ({e.1, e.2.1} : Finset Nat) := heq ▸ (by simp)
        have h2 : bf.val ∈ ({e.1, e.2.1} : Finset Nat) := heq ▸ (by simp)
        have h3 : e.1 ∈ ({af.val, bf.val} : Finset Nat) := heq.symm ▸ (by simp)
        have h4 : e.2.1 ∈ ({af.val, bf.val} : Finset Nat) := heq.symm ▸ (by simp)
        simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
        constructor
        · rintro (rfl | rfl)
          · rcases h3 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
          · rcases h4 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
        · rintro (rfl | rfl)
          · rcases h1 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
          · rcases h2 with h | h <;> [exact Or.inl (congrArg vmap (Fin.ext h)); exact Or.inr (congrArg vmap (Fin.ext h))]
      have hec : e.2.2 = colf.val := by
        by_contra hne
        have hne_p : (({vmap ⟨e.1, (hs.haEdges_wf e he).1⟩, vmap ⟨e.2.1, (hs.haEdges_wf e he).2.1⟩} : B),
            cmap ⟨e.2.2, (hs.haEdges_wf e he).2.2.1⟩) ≠ (({vmap af, vmap bf} : B), cmap colf) :=
          fun h => hne (congrArg Fin.val (cmap.injective (congrArg Prod.snd h)))
        exact (hs.hA.2 _ hm1 _ hp hne_p).1 hB
      exact (mem_sdiff.mp hcol_diff).2 (mem_filter.mpr ⟨mem_univ _, (hs.haMask af colf).mpr ⟨e, he, hve, hec⟩⟩)
    exact runLoopC_sound hs hcm_col (hdiff_avail colf hcol_diff) hp hfresh
      (fun t ts r' ht hst => ih ht hf hst) (by omega) (le_refl 7) hrun

set_option maxHeartbeats 800000 in
private lemma runStep_sound_k14 {fuel : Nat} {A : Assign} {s : State} {tok : Nat}
    {rest r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hkind : tok &&& 15 = 14)
    (hrun : runStep (fuel + 1) s (tok :: rest) forces = some r)
    (ih : ∀ {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)},
      Sound hM hd hc vmap cmap A s → ForcesHold vmap cmap A forces →
      runStep fuel s ts forces = some r → False) : False := by
  rw [runStep_kind14 _ _ _ _ _ hkind] at hrun; dsimp only at hrun
  split_ifs at hrun with hbd
  have hu12 : (tok >>> 8) &&& 15 < 12 := by simp at hbd; omega
  have hfe : forces = [] := by simp at hbd; exact hbd.2
  subst hfe
  cases hsw : applySwapTie s ((tok >>> 4) &&& 7) ((tok >>> 7) &&& 1) ((tok >>> 8) &&& 15) with
  | none => rw [hsw] at hrun; simp at hrun
  | some D_st =>
    rw [hsw] at hrun; dsimp only at hrun
    obtain ⟨D, hDS⟩ := hs.applySwapTie_sound hu12 hsw
    exact ih hDS (fun _ h => by cases h) hrun

theorem runStep_sound {fuel : Nat} {A : Assign} {s : State} {ts r : List Nat} {forces : List (Nat × Nat)}
    (hs : Sound hM hd hc vmap cmap A s)
    (hf : ForcesHold vmap cmap A forces)
    (hrun : runStep fuel s ts forces = some r) : False := by
  induction fuel generalizing A s ts r forces with
  | zero => rw [runStep_zero] at hrun; simp at hrun
  | succ fuel ih =>
    cases ts with
    | nil => rw [runStep_nil] at hrun; simp at hrun
    | cons tok rest =>
      match hkind : tok &&& 15 with
      | 0 => exact runStep_sound_k0 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 1 => exact runStep_sound_k1 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 2 => exact runStep_sound_k2 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 3 => exact runStep_sound_k3 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 4 => exact runStep_sound_k4 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 5 => exact runStep_sound_k5 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 6 => exact runStep_sound_k6 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 7 => exact runStep_sound_k7 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 8 => exact runStep_sound_k8 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 9 => exact runStep_sound_k9 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 10 => exact runStep_sound_k10 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 11 => exact runStep_sound_k11 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 12 => exact runStep_sound_k12 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 13 => exact runStep_sound_k13 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | 14 => exact runStep_sound_k14 hs hf hkind hrun (fun hs' hf' hrun' => ih hs' hf' hrun')
      | n + 15 =>
        rw [runStep_kind_other _ _ _ _ _ (by omega)] at hrun; simp at hrun

end Helpers


-- ============================================================
-- Section 1: mkBase_sound and checkPat_sound
-- ============================================================

lemma testBit_diag12 (i j : Nat) (hi : i < 12) (hj : j < 12) :
    (get12 (mkBase.diag 12 0) i).testBit j = decide (i = j) := by
  have hall : ∀ a : Fin 12, ∀ b : Fin 12,
      (get12 (mkBase.diag 12 0) a.val).testBit b.val = decide (a.val = b.val) := by
    decide +kernel
  exact hall ⟨i, hi⟩ ⟨j, hj⟩

lemma get3_all5 (i : Nat) (hi : i < 12) :
    get3 (mkBase.all5 12 0) i = 5 := by
  have hall : ∀ a : Fin 12, get3 (mkBase.all5 12 0) a.val = 5 := by decide +kernel
  exact hall ⟨i, hi⟩

lemma mkBase_sound {L M : S} {hM : QuadCore L M} {hd : ∀ v, pd M v ≤ 8}
    {c : Paint M 7} {hc : Proper c} {A : Assign}
    (hA : Valid c A) (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D) (hr5 : ∀ x, rdeg M A x ≤ 5)
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I}
    {sub a2m b1m b3m : Nat}
    (hC : IsChordlessCycle M A 4 (fun k => vmap ⟨k.val, by omega⟩))
    (ha0 : ∀ w : Fin 12, (0x70 : Nat).testBit w.val = true → ({vmap 0, vmap w} : B) ∈ remaining M A)
    (ha2 : ∀ w : Fin 12, a2m.testBit w.val = true → ({vmap 2, vmap w} : B) ∈ remaining M A)
    (hb1 : ∀ w : Fin 12, b1m.testBit w.val = true → ({vmap 1, vmap w} : B) ∈ remaining M A)
    (hb3 : ∀ w : Fin 12, b3m.testBit w.val = true → ({vmap 3, vmap w} : B) ∈ remaining M A)
    (huYes : ∀ (v : Fin 12) (j : Fin 7), (get7 (mkBase sub a2m b1m b3m).uYes v.val).testBit j.val = true →
      cmap j ∈ used c A (vmap v))
    (huNo : ∀ (v : Fin 12) (j : Fin 7), (get7 (mkBase sub a2m b1m b3m).uNo v.val).testBit j.val = true →
      cmap j ∉ used c A (vmap v)) :
    Sound hM hd hc vmap cmap A (mkBase sub a2m b1m b3m) := by
  have hcyc : ∀ j k : Fin 4,
      ({vmap ⟨j.val, by omega⟩, vmap ⟨k.val, by omega⟩} : B) ∈ remaining M A ↔
      (j.val + 1) % 4 = k.val ∨ (k.val + 1) % 4 = j.val := hC.2.2.2
  have hr01 : ({vmap 0, vmap 1} : B) ∈ remaining M A := (hcyc 0 1).mpr (Or.inl rfl)
  have hr12 : ({vmap 1, vmap 2} : B) ∈ remaining M A := (hcyc 1 2).mpr (Or.inl rfl)
  have hr23 : ({vmap 2, vmap 3} : B) ∈ remaining M A := (hcyc 2 3).mpr (Or.inl rfl)
  have hr03 : ({vmap 0, vmap 3} : B) ∈ remaining M A := (hcyc 0 3).mpr (Or.inr rfl)
  have hr02 : ({vmap 0, vmap 2} : B) ∉ remaining M A := fun h => by
    have := (hcyc 0 2).mp h; simp at this
  have hr13 : ({vmap 1, vmap 3} : B) ∉ remaining M A := fun h => by
    have := (hcyc 1 3).mp h; simp at this
  have hr5_c : ∀ k : Fin 4, rdeg M A (vmap ⟨k.val, by omega⟩) = 5 := hC.2.2.1
  refine
    { hA := hA
      hmin2 := hmin2
      hr5 := hr5
      hrYes := fun u v huv => by
        dsimp only [mkBase] at huv
        rw [testBit_orMaskRYes (by omega) u.isLt v.isLt] at huv
        rcases Bool.or_eq_true_iff.mp huv with h1 | h2
        · rw [testBit_orMaskRYes (by omega) u.isLt v.isLt] at h1
          rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b
          · rw [testBit_orMaskRYes (by omega) u.isLt v.isLt] at h1a
            rcases Bool.or_eq_true_iff.mp h1a with h1a1 | h1a2
            · rw [testBit_orMaskRYes (by omega) u.isLt v.isLt] at h1a1
              rcases Bool.or_eq_true_iff.mp h1a1 with hbase | h0m
              · rw [testBit_or12 (by omega) (by omega) u.isLt v.isLt,
                    testBit_or12 (by omega) (by omega) u.isLt v.isLt,
                    testBit_or12 (by omega) (by omega) u.isLt v.isLt,
                    testBit_or12 (by omega) (by omega) u.isLt v.isLt] at hbase
                have hz : (get12 0 u.val).testBit v.val = false := by rw [testBit_get12]; simp
                rw [hz] at hbase
                simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hbase
                rcases hbase with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)) | (⟨h1, h2⟩ | ⟨h1, h2⟩)) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
                · rw [show u = 0 from Fin.ext h1, show v = 1 from Fin.ext h2]; exact hr01
                · rw [show u = 1 from Fin.ext h1, show v = 0 from Fin.ext h2, pair_comm]; exact hr01
                · rw [show u = 1 from Fin.ext h1, show v = 2 from Fin.ext h2]; exact hr12
                · rw [show u = 2 from Fin.ext h1, show v = 1 from Fin.ext h2, pair_comm]; exact hr12
                · rw [show u = 2 from Fin.ext h1, show v = 3 from Fin.ext h2]; exact hr23
                · rw [show u = 3 from Fin.ext h1, show v = 2 from Fin.ext h2, pair_comm]; exact hr23
                · rw [show u = 0 from Fin.ext h1, show v = 3 from Fin.ext h2]; exact hr03
                · rw [show u = 3 from Fin.ext h1, show v = 0 from Fin.ext h2, pair_comm]; exact hr03
              · rcases Bool.or_eq_true_iff.mp h0m with h | h
                · rw [Bool.and_eq_true] at h
                  rw [show u = 0 from Fin.ext (of_decide_eq_true h.1)]; exact ha0 v h.2
                · rw [Bool.and_eq_true] at h
                  rw [show v = 0 from Fin.ext (of_decide_eq_true h.1), pair_comm]; exact ha0 u h.2
            · rcases Bool.or_eq_true_iff.mp h1a2 with h | h
              · rw [Bool.and_eq_true] at h
                rw [show u = 2 from Fin.ext (of_decide_eq_true h.1)]; exact ha2 v h.2
              · rw [Bool.and_eq_true] at h
                rw [show v = 2 from Fin.ext (of_decide_eq_true h.1), pair_comm]; exact ha2 u h.2
          · rcases Bool.or_eq_true_iff.mp h1b with h | h
            · rw [Bool.and_eq_true] at h
              rw [show u = 1 from Fin.ext (of_decide_eq_true h.1)]; exact hb1 v h.2
            · rw [Bool.and_eq_true] at h
              rw [show v = 1 from Fin.ext (of_decide_eq_true h.1), pair_comm]; exact hb1 u h.2
        · rcases Bool.or_eq_true_iff.mp h2 with h | h
          · rw [Bool.and_eq_true] at h
            rw [show u = 3 from Fin.ext (of_decide_eq_true h.1)]; exact hb3 v h.2
          · rw [Bool.and_eq_true] at h
            rw [show v = 3 from Fin.ext (of_decide_eq_true h.1), pair_comm]; exact hb3 u h.2
      hrNo := fun u v huv => by
        dsimp only [mkBase] at huv
        rw [testBit_or12 (by omega) (by omega) u.isLt v.isLt,
            testBit_or12 (by omega) (by omega) u.isLt v.isLt,
            testBit_diag12 u.val v.val u.isLt v.isLt] at huv
        rcases Bool.or_eq_true_iff.mp huv with h1 | h2
        · rcases Bool.or_eq_true_iff.mp h1 with hdiag | h02
          · rw [show u = v from Fin.ext (of_decide_eq_true hdiag)]
            exact fun h => mem_pair_ne (mem_sdiff.mp h).1 rfl
          · rcases Bool.or_eq_true_iff.mp h02 with h | h
            · obtain ⟨h1', h2'⟩ := of_decide_eq_true h
              rw [show u = 0 from Fin.ext h1', show v = 2 from Fin.ext h2']; exact hr02
            · obtain ⟨h1', h2'⟩ := of_decide_eq_true h
              rw [show u = 2 from Fin.ext h1', show v = 0 from Fin.ext h2', pair_comm]; exact hr02
        · rcases Bool.or_eq_true_iff.mp h2 with h | h
          · obtain ⟨h1', h2'⟩ := of_decide_eq_true h
            rw [show u = 1 from Fin.ext h1', show v = 3 from Fin.ext h2']; exact hr13
          · obtain ⟨h1', h2'⟩ := of_decide_eq_true h
            rw [show u = 3 from Fin.ext h1', show v = 1 from Fin.ext h2', pair_comm]; exact hr13
      huYes := huYes
      huNo := huNo
      hrdLo := fun v => by
        dsimp only [mkBase]
        rw [get3_set3 (by omega) v.isLt, get3_set3 (by omega) v.isLt,
            get3_set3 (by omega) v.isLt, get3_set3 (by omega) v.isLt]
        have h0 : get3 0 v.val = 0 := by unfold get3; simp
        have h5 : (5 : Nat) &&& 7 = 5 := by decide
        fin_cases v <;> simp [h0, h5]
        · exact (hr5_c 0).ge
        · exact (hr5_c 1).ge
        · exact (hr5_c 2).ge
        · exact (hr5_c 3).ge
      hrdHi := fun v => by
        dsimp only [mkBase]
        rw [get3_all5 v.val v.isLt]
        exact hr5 (vmap v)
      hm5_lt := by dsimp only [mkBase]; decide
      hc5_lt := by dsimp only [mkBase]; decide
      hmust5 := fun v hv => by
        dsimp only [mkBase] at hv
        fin_cases v
        · exact hr5_c 0
        · exact hr5_c 1
        · exact hr5_c 2
        · exact hr5_c 3
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
      hcan5 := fun v _ => by
        dsimp only [mkBase]
        have : ∀ x : Fin 12, (0xfff : Nat).testBit x.val = true := by decide
        exact this v
      haEdges_wf := fun _ h => nomatch h
      haEdges_mem := fun _ h => nomatch h
      haEdges_nodup := List.Pairwise.nil
      haMask := fun v j => by
        dsimp only [mkBase]
        have hz : (get7 0 v.val).testBit j.val = false := by rw [testBit_get7]; simp
        simp [hz]
      haNbr := fun u v => by
        dsimp only [mkBase]
        have hz : (get12 0 u.val).testBit v.val = false := by rw [testBit_get12]; simp
        simp [hz]
      hacCnt := fun v => by
        dsimp only [mkBase]; unfold get3; simp }

-- Helper: build a color bijection Fin 7 ≃ I from a Nodup list of length 7!
private noncomputable def equivOfList7 (L : List I) (hlen : L.length = 7) (hnod : L.Nodup) : Fin 7 ≃ I :=
  Equiv.ofBijective (fun j : Fin 7 => L[j.val]'(by omega)) (by
    have hinj : Function.Injective (fun j : Fin 7 => L[j.val]'(by omega)) := fun a b hab =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hab)
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

-- Helper: pick an element of pc A x inside a subset T ⊆ used c A x when |T| ≥ 3 and |used| = 4, rdeg = 5!
lemma exists_pc_in_three {L M : S} (hM : QuadCore L M) {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) {x : V} (hr5 : rdeg M A x = 5) (hu4 : (used c A x).card = 4)
    {T : Finset I} (hTsub : T ⊆ used c A x) (hT3 : 3 ≤ T.card) :
    ∃ i ∈ T, ∃ w : V, (({x, w} : B), i) ∈ A := by
  have hac : 2 ≤ ac A x := by have := ac_ge_of_rdeg_used hM hc hA x; omega
  have hpc_card : (pc A x).card = ac A x := by
    unfold pc
    exact card_image_of_injOn fun a ha b hb he => by
      by_contra hn
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hpc_sub : pc A x ⊆ used c A x := subset_union_right
  have hne : (T ∩ pc A x).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint T (pc A x) := disjoint_iff_inter_eq_empty.mpr hemp
    have hle := card_le_card (union_subset hTsub hpc_sub)
    rw [card_union_of_disjoint hdisj, hpc_card] at hle
    omega
  obtain ⟨i, hi⟩ := hne
  obtain ⟨hiT, hipc⟩ := mem_inter.mp hi
  obtain ⟨p, hpA, hxp, rfl⟩ := mem_pc.mp hipc
  obtain ⟨w, _, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hxp
  have hp_eq : p = (({x, w} : B), p.2) := Prod.ext hpe rfl
  exact ⟨p.2, hiT, w, hp_eq ▸ hpA⟩

-- Helper: pick TWO distinct elements of pc A x (when |used| = 4, rdeg = 5)
lemma exists_two_pc {L M : S} (hM : QuadCore L M) {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) {x : V} (hr5 : rdeg M A x = 5) (hu4 : (used c A x).card = 4) :
    ∃ i0 i1, i0 ≠ i1 ∧ i0 ∈ used c A x ∧ i1 ∈ used c A x ∧
      (∃ w0 : V, (({x, w0} : B), i0) ∈ A) ∧ (∃ w1 : V, (({x, w1} : B), i1) ∈ A) := by
  have hac : 2 ≤ ac A x := by have := ac_ge_of_rdeg_used hM hc hA x; omega
  have hpc_card : (pc A x).card = ac A x := by
    unfold pc
    exact card_image_of_injOn fun a ha b hb he => by
      by_contra hn
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
  obtain ⟨i0, hi0, i1, hi1, hne⟩ := one_lt_card.mp (by omega : 1 < (pc A x).card)
  obtain ⟨p0, hp0, hx0, rfl⟩ := mem_pc.mp hi0
  obtain ⟨w0, _, he0⟩ := ends (pair2 (hA.1 p0 hp0).1) hx0
  obtain ⟨p1, hp1, hx1, rfl⟩ := mem_pc.mp hi1
  obtain ⟨w1, _, he1⟩ := ends (pair2 (hA.1 p1 hp1).1) hx1
  have hp0_eq : p0 = (({x, w0} : B), p0.2) := Prod.ext he0 rfl
  have hp1_eq : p1 = (({x, w1} : B), p1.2) := Prod.ext he1 rfl
  exact ⟨p0.2, p1.2, hne, mem_union_right _ hi0, mem_union_right _ hi1,
    ⟨w0, hp0_eq ▸ hp0⟩, ⟨w1, hp1_eq ▸ hp1⟩⟩

-- Helper: given a Finset I of card k, enumerate it as a Nodup List I of length k!
private lemma exists_list_of_finset (F : Finset I) :
    ∃ L : List I, L.Nodup ∧ L.length = F.card ∧ ∀ x, x ∈ L ↔ x ∈ F :=
  ⟨F.toList, F.nodup_toList, F.length_toList, fun _ => Finset.mem_toList⟩

lemma checkSub_sound {L M : S} {hM : QuadCore L M} {hd : ∀ v, pd M v ≤ 8}
    {c : Paint M 7} {hc : Proper c} {A : Assign}
    {vmap : Fin 12 ≃ V} {cmap : Fin 7 ≃ I}
    {a2m b1m b3m sub : Nat} {sc : SubCert}
    (hs : Sound hM hd hc vmap cmap A (mkBase sub a2m b1m b3m))
    (hforces : ∃ f ∈ forcesFor sub, ForcesHold vmap cmap A f)
    (hchk : checkSub a2m b1m b3m sub sc = true) : False := by
  unfold checkSub at hchk
  split_ifs at hchk with hm0
  · cases hsc2 : sc.2 with
    | nil => rw [hsc2] at hchk; exact Bool.noConfusion hchk
    | cons ps rest =>
      cases rest with
      | nil =>
        rw [hsc2] at hchk
        dsimp only [checkStream] at hchk
        cases hrun : runStep (unpackStream ps.1 ps.2).length (mkBase sub a2m b1m b3m) (unpackStream ps.1 ps.2) [] with
        | none => rw [hrun] at hchk; exact Bool.noConfusion hchk
        | some r =>
          exact runStep_sound hs (fun _ h => by cases h) hrun
      | cons _ _ => rw [hsc2] at hchk; exact Bool.noConfusion hchk
  · rw [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨f, hf_mem, hf_hold⟩ := hforces
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hf_mem
    have hidx2 : idx < sc.2.length := by omega
    have hzip_mem : ((forcesFor sub)[idx], sc.2[idx]) ∈ (forcesFor sub).zip sc.2 := by
      rw [List.mem_iff_getElem]
      refine ⟨idx, by simp [hidx, hidx2], by simp⟩
    have hst := List.all_eq_true.mp hchk.2 _ hzip_mem
    dsimp only [checkStream] at hst
    cases hrun : runStep (unpackStream sc.2[idx].1 sc.2[idx].2).length (mkBase sub a2m b1m b3m)
        (unpackStream sc.2[idx].1 sc.2[idx].2) (forcesFor sub)[idx] with
    | none => rw [hrun] at hst; exact Bool.noConfusion hst
    | some r => exact runStep_sound hs hf_hold hrun

-- Helper to check mkBase uYes/uNo bits for all 5 subcases!
private lemma mkBase_u_bits (sub a2m b1m b3m : Nat) :
    (∀ v : Fin 12, ∀ j : Fin 7, (get7 (mkBase sub a2m b1m b3m).uYes v.val).testBit j.val =
      match sub with
      | 0 => (v.val == 0 || v.val == 2) && decide (j.val < 4)
      | 1 => ((v.val == 0 || v.val == 2) && decide (j.val < 4)) || (v.val == 3 && decide (3 ≤ j.val))
      | 2 => ((v.val == 0 || v.val == 2) && decide (j.val < 4)) || (v.val == 1 && decide (3 ≤ j.val))
      | 3 => ((v.val == 0 || v.val == 2) && decide (j.val < 4)) || (v.val == 1 && decide (3 ≤ j.val)) ||
             (v.val == 3 && (j.val == 2 || decide (4 ≤ j.val)))
      | _ => ((v.val == 0 || v.val == 2) && decide (j.val < 4)) || ((v.val == 1 || v.val == 3) && decide (3 ≤ j.val))) ∧
    (∀ v : Fin 12, ∀ j : Fin 7, (get7 (mkBase sub a2m b1m b3m).uNo v.val).testBit j.val =
      match sub with
      | 0 => ((v.val == 0 || v.val == 2) && decide (4 ≤ j.val)) || ((v.val == 1 || v.val == 3) && decide (j.val < 4))
      | 1 => ((v.val == 0 || v.val == 2) && decide (4 ≤ j.val)) || (v.val == 1 && decide (j.val < 4)) ||
             (v.val == 3 && decide (j.val < 3))
      | 2 => ((v.val == 0 || v.val == 2) && decide (4 ≤ j.val)) || (v.val == 3 && decide (j.val < 4)) ||
             (v.val == 1 && decide (j.val < 3))
      | 3 => ((v.val == 0 || v.val == 2) && decide (4 ≤ j.val)) || (v.val == 1 && decide (j.val < 3)) ||
             (v.val == 3 && (j.val == 0 || j.val == 1 || j.val == 3))
      | _ => ((v.val == 0 || v.val == 2) && decide (4 ≤ j.val)) || ((v.val == 1 || v.val == 3) && decide (j.val < 3))) := by
  have h1 : ∀ s0 : Fin 5, ∀ v : Fin 12, ∀ j : Fin 7,
      (get7 (mkBase s0.val 0 0 0).uYes v.val).testBit j.val =
      match s0.val with
      | 0 => (v.val == 0 || v.val == 2) && decide (j.val < 4)
      | 1 => ((v.val == 0 || v.val == 2) && decide (j.val < 4)) || (v.val == 3 && decide (3 ≤ j.val))
      | 2 => ((v.val == 0 || v.val == 2) && decide (j.val < 4)) || (v.val == 1 && decide (3 ≤ j.val))
      | 3 => ((v.val == 0 || v.val == 2) && decide (j.val < 4)) || (v.val == 1 && decide (3 ≤ j.val)) ||
             (v.val == 3 && (j.val == 2 || decide (4 ≤ j.val)))
      | _ => ((v.val == 0 || v.val == 2) && decide (j.val < 4)) || ((v.val == 1 || v.val == 3) && decide (3 ≤ j.val)) := by
    decide +kernel
  have h2 : ∀ s0 : Fin 5, ∀ v : Fin 12, ∀ j : Fin 7,
      (get7 (mkBase s0.val 0 0 0).uNo v.val).testBit j.val =
      match s0.val with
      | 0 => ((v.val == 0 || v.val == 2) && decide (4 ≤ j.val)) || ((v.val == 1 || v.val == 3) && decide (j.val < 4))
      | 1 => ((v.val == 0 || v.val == 2) && decide (4 ≤ j.val)) || (v.val == 1 && decide (j.val < 4)) ||
             (v.val == 3 && decide (j.val < 3))
      | 2 => ((v.val == 0 || v.val == 2) && decide (4 ≤ j.val)) || (v.val == 3 && decide (j.val < 4)) ||
             (v.val == 1 && decide (j.val < 3))
      | 3 => ((v.val == 0 || v.val == 2) && decide (4 ≤ j.val)) || (v.val == 1 && decide (j.val < 3)) ||
             (v.val == 3 && (j.val == 0 || j.val == 1 || j.val == 3))
      | _ => ((v.val == 0 || v.val == 2) && decide (4 ≤ j.val)) || ((v.val == 1 || v.val == 3) && decide (j.val < 3)) := by
    decide +kernel
  have hindY : (mkBase sub a2m b1m b3m).uYes = (mkBase (min sub 4) 0 0 0).uYes := by
    rcases sub with _ | _ | _ | _ | n <;> simp [mkBase]
  have hindN : (mkBase sub a2m b1m b3m).uNo = (mkBase (min sub 4) 0 0 0).uNo := by
    rcases sub with _ | _ | _ | _ | n <;> simp [mkBase]
  constructor
  · intro v j; rw [hindY]; have := h1 ⟨min sub 4, by omega⟩ v j
    rcases sub with _ | _ | _ | _ | n
    · exact this
    · exact this
    · exact this
    · exact this
    · have hm4 : min (n + 4) 4 = 4 := by omega
      simpa [hm4] using this
  · intro v j; rw [hindN]; have := h2 ⟨min sub 4, by omega⟩ v j
    rcases sub with _ | _ | _ | _ | n
    · exact this
    · exact this
    · exact this
    · exact this
    · have hm4 : min (n + 4) 4 = 4 := by omega
      simpa [hm4] using this

set_option maxHeartbeats 800000 in
theorem checkPat_sound {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign}
    (hA : Valid c A) (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D) (hr5 : ∀ x, rdeg M A x ≤ 5)
    {vmap : Fin 12 ≃ V} {a2m b1m b3m : Nat} {pc : PatCert}
    (hC : IsChordlessCycle M A 4 (fun k => vmap ⟨k.val, by omega⟩))
    (ha0 : ∀ w : Fin 12, (0x70 : Nat).testBit w.val = true → ({vmap 0, vmap w} : B) ∈ remaining M A)
    (ha2 : ∀ w : Fin 12, a2m.testBit w.val = true → ({vmap 2, vmap w} : B) ∈ remaining M A)
    (hb1 : ∀ w : Fin 12, b1m.testBit w.val = true → ({vmap 1, vmap w} : B) ∈ remaining M A)
    (hb3 : ∀ w : Fin 12, b3m.testBit w.val = true → ({vmap 3, vmap w} : B) ∈ remaining M A)
    (hu0_card : (used c A (vmap 0)).card = 4)
    (hu02_eq : used c A (vmap 0) = used c A (vmap 2))
    (hchk : checkPat (a2m, b1m, b3m) pc = true) : False := by
  have hmin : ∀ D, Valid c D → phi M A ≤ phi M D := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  match pc, hchk with
  | [s0, s1, s2, s3, s4], hchk =>
    unfold checkPat at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hchk
    let U0 := used c A (vmap 0)
    have hU0_card : U0.card = 4 := hu0_card
    let F0 := (univ : Finset I) \ U0
    let F1 := (univ : Finset I) \ used c A (vmap 1)
    let F3 := (univ : Finset I) \ used c A (vmap 3)
    have hF0_card : F0.card = 3 := by
      have h := card_sdiff_of_subset (subset_univ U0); change F0.card = _ at h
      have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
    have hF1_sub : F1 ⊆ U0 := fun i hi => by
      have hna := no_add hA hmin ((hC.2.2.2 0 1).mpr (Or.inl rfl))
      exact (mem_union.mp (hna ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
    have hF3_sub : F3 ⊆ U0 := fun i hi => by
      have hna := no_add hA hmin ((hC.2.2.2 0 3).mpr (Or.inr rfl))
      exact (mem_union.mp (hna ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
    have hF1_lo : 3 ≤ F1.card := free_card_ge_three_of_rdeg5 hM hd hc hA (hC.2.2.1 1)
    have hF3_lo : 3 ≤ F3.card := free_card_ge_three_of_rdeg5 hM hd hc hA (hC.2.2.1 3)
    have hF1_hi : F1.card ≤ 4 := (card_le_card hF1_sub).trans (by omega)
    have hF3_hi : F3.card ≤ 4 := (card_le_card hF3_sub).trans (by omega)
    have hr0 : rdeg M A (vmap 0) = 5 := hC.2.2.1 0
    have hr1 : rdeg M A (vmap 1) = 5 := hC.2.2.1 1
    have hr2 : rdeg M A (vmap 2) = 5 := hC.2.2.1 2
    have hr3 : rdeg M A (vmap 3) = 5 := hC.2.2.1 3
    -- Dispatch on (F1.card, F3.card) ∈ {3, 4} × {3, 4}!
    have hcases : (F1.card = 4 ∧ F3.card = 4) ∨ (F1.card = 4 ∧ F3.card = 3) ∨
        (F1.card = 3 ∧ F3.card = 4) ∨ (F1.card = 3 ∧ F3.card = 3 ∧ F1 ≠ F3) ∨
        (F1.card = 3 ∧ F3.card = 3 ∧ F1 = F3) := by
      by_cases h1 : F1.card = 4 <;> by_cases h3 : F3.card = 4
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr (Or.inl ⟨h1, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3⟩))
      · by_cases heq : F1 = F3
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, heq⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, heq⟩)))
    rcases hcases with ⟨h14, h34⟩ | ⟨h14, h33⟩ | ⟨h13, h34⟩ | ⟨h13, h33, hne13⟩ | ⟨h13, h33, heq13⟩
    · -- SUB 0: F1 = F3 = U0 (card 4)
      have hF1_eq : F1 = U0 := eq_of_subset_of_card_le hF1_sub (by omega)
      have hF3_eq : F3 = U0 := eq_of_subset_of_card_le hF3_sub (by omega)
      obtain ⟨i0, i1, h01, hi0U, hi1U, ⟨w0, hw0⟩, ⟨w1, hw1⟩⟩ := exists_two_pc hM hc hA hr0 hu0_card
      obtain ⟨L23, hnod23, hlen23, hmem23⟩ := exists_list_of_finset ((U0.erase i0).erase i1)
      have hcard23 : ((U0.erase i0).erase i1).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨h01.symm, hi1U⟩), card_erase_of_mem hi0U]; omega
      obtain ⟨L456, hnod456, hlen456, hmem456⟩ := exists_list_of_finset F0
      let L : List I := i0 :: i1 :: (L23 ++ L456)
      have hLlen : L.length = 7 := by simp [L, hlen23, hcard23, hlen456, hF0_card]
      have hLnod : L.Nodup := by
        simp only [L, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append, not_or]
        refine ⟨⟨h01, fun h => by rw [hmem23] at h; simp at h, fun h => by rw [hmem456] at h; exact (mem_sdiff.mp h).2 hi0U⟩,
          ⟨fun h => by rw [hmem23] at h; simp at h, fun h => by rw [hmem456] at h; exact (mem_sdiff.mp h).2 hi1U⟩,
          hnod23, hnod456, fun x hx1 y hy2 hxy => by
            subst hxy
            exact (mem_sdiff.mp ((hmem456 x).mp hy2)).2 (mem_of_mem_erase (mem_of_mem_erase ((hmem23 x).mp hx1)))⟩
      let cmap := equivOfList7 L hLlen hLnod
      have hcmap_mem : ∀ j : Fin 7, cmap j ∈ U0 ↔ j.val < 4 := by
        intro j
        have hlt4 : j.val < 4 → cmap j ∈ U0 := by
          intro hj
          match j with
          | ⟨0, _⟩ => exact hi0U
          | ⟨1, _⟩ => exact hi1U
          | ⟨2, _⟩ =>
            have hm : L[2]'(by omega) ∈ L23 := by
              change (L23 ++ L456)[0]'(by simp [hlen23, hcard23, hlen456, hF0_card]) ∈ L23
              rw [List.getElem_append_left (by omega)]; exact List.getElem_mem _
            exact mem_of_mem_erase (mem_of_mem_erase ((hmem23 _).mp hm))
          | ⟨3, _⟩ =>
            have hm : L[3]'(by omega) ∈ L23 := by
              change (L23 ++ L456)[1]'(by simp [hlen23, hcard23, hlen456, hF0_card]) ∈ L23
              rw [List.getElem_append_left (by omega)]; exact List.getElem_mem _
            exact mem_of_mem_erase (mem_of_mem_erase ((hmem23 _).mp hm))
          | ⟨n + 4, _⟩ => simp at hj
        have hge4 : 4 ≤ j.val → cmap j ∉ U0 := by
          intro hj
          have hm : L[j.val]'(by omega) ∈ L456 := by
            have : L[j.val]'(by omega) = (L23 ++ L456)[j.val - 2]'(by simp [hlen23, hcard23, hlen456, hF0_card]; have := j.isLt; omega) := by
              match j with | ⟨n + 4, _⟩ => rfl
            rw [this, List.getElem_append_right (by omega)]
            exact List.getElem_mem _
          exact (mem_sdiff.mp ((hmem456 _).mp hm)).2
        exact ⟨fun h => by by_contra hge; exact hge4 (by omega) h, hlt4⟩
      have hs := mkBase_sound (hM := hM) (hd := hd) (hc := hc) (sub := 0) (a2m := a2m) (b1m := b1m) (b3m := b3m)
        (vmap := vmap) (cmap := cmap) hA hmin2 hr5 hC ha0 ha2 hb1 hb3
        (fun v j hj => by
          rw [(mkBase_u_bits 0 a2m b1m b3m).1 v j] at hj
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
          rcases hj.1 with h0 | h2
          · rw [show v = 0 from Fin.ext h0]; exact (hcmap_mem j).mpr hj.2
          · rw [show v = 2 from Fin.ext h2, ← hu02_eq]; exact (hcmap_mem j).mpr hj.2)
        (fun v j hj => by
          rw [(mkBase_u_bits 0 a2m b1m b3m).2 v j] at hj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
          rcases hj with ⟨h02, hge⟩ | ⟨h13, hlt⟩
          · rcases h02 with h0 | h2
            · rw [show v = 0 from Fin.ext h0]; exact mt (hcmap_mem j).mp (by omega)
            · rw [show v = 2 from Fin.ext h2, ← hu02_eq]; exact mt (hcmap_mem j).mp (by omega)
          · rcases h13 with h1 | h3
            · rw [show v = 1 from Fin.ext h1]; exact (mem_sdiff.mp (hF1_eq.symm ▸ (hcmap_mem j).mpr hlt)).2
            · rw [show v = 3 from Fin.ext h3]; exact (mem_sdiff.mp (hF3_eq.symm ▸ (hcmap_mem j).mpr hlt)).2)
      refine checkSub_sound hs ⟨[(0, 0), (0, 1)], by simp [forcesFor], ?_⟩ hc0
      intro fc hfc
      rcases List.mem_cons.mp hfc with rfl | hfc'
      · exact ⟨by omega, by omega, w0, hw0⟩
      · rcases List.mem_singleton.mp hfc' with rfl
        exact ⟨by omega, by omega, w1, hw1⟩
    · -- SUB 1: F1 = U0 (card 4), F3 ⊂ U0 (card 3)
      have hF1_eq : F1 = U0 := eq_of_subset_of_card_le hF1_sub (by omega)
      have hu3_card : (used c A (vmap 3)).card = 4 := by
        have h := card_sdiff_of_subset (subset_univ (used c A (vmap 3))); change F3.card = _ at h
        have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
      have hU3_eq : used c A (vmap 3) = F0 ∪ (U0 \ F3) := by
        ext i; have hsub : i ∈ F3 → i ∈ U0 := fun h => hF3_sub h
        simp only [F0, F3, U0, mem_union, mem_sdiff, mem_univ, true_and] at hsub ⊢; tauto
      have hF0_sub_U3 : F0 ⊆ used c A (vmap 3) := by rw [hU3_eq]; exact subset_union_left
      obtain ⟨i0, hi0F3, w0, hw0⟩ := exists_pc_in_three hM hc hA hr0 hu0_card hF3_sub (by omega)
      obtain ⟨i4, hi4F0, w4, hw4⟩ := exists_pc_in_three hM hc hA hr3 hu3_card hF0_sub_U3 (by omega)
      obtain ⟨L12, hnod12, hlen12, hmem12⟩ := exists_list_of_finset (F3.erase i0)
      have hcard12 : (F3.erase i0).card = 2 := by rw [card_erase_of_mem hi0F3]; omega
      obtain ⟨i3, hi3_eq⟩ := card_eq_one.mp (show (U0 \ F3).card = 1 by rw [card_sdiff_of_subset hF3_sub]; omega)
      have hi3U : i3 ∈ U0 := (mem_sdiff.mp (hi3_eq ▸ mem_singleton_self i3)).1
      have hi3nF3 : i3 ∉ F3 := (mem_sdiff.mp (hi3_eq ▸ mem_singleton_self i3)).2
      obtain ⟨L56, hnod56, hlen56, hmem56⟩ := exists_list_of_finset (F0.erase i4)
      have hcard56 : (F0.erase i4).card = 2 := by rw [card_erase_of_mem hi4F0]; omega
      let L : List I := i0 :: (L12 ++ [i3, i4] ++ L56)
      have hLlen : L.length = 7 := by simp [L, hlen12, hcard12, hlen56, hcard56]
      have hLnod : L.Nodup := by
        have h12_sub_F3 : ∀ x ∈ L12, x ∈ F3 ∧ x ≠ i0 := fun x hx =>
          let h := mem_erase.mp ((hmem12 x).mp hx); ⟨h.2, h.1⟩
        have h56_sub_F0 : ∀ x ∈ L56, x ∈ F0 ∧ x ≠ i4 := fun x hx =>
          let h := mem_erase.mp ((hmem56 x).mp hx); ⟨h.2, h.1⟩
        have hF0_disj_U0 : ∀ x ∈ F0, x ∉ U0 := fun x hx => (mem_sdiff.mp hx).2
        have hne34 : i3 ≠ i4 := fun h => hF0_disj_U0 i4 hi4F0 (h ▸ hi3U)
        simp only [L, List.nodup_cons, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
            List.nodup_append, not_or]
        refine ⟨⟨⟨fun h => (h12_sub_F3 i0 h).2 rfl, fun h => hi3nF3 (h ▸ hi0F3),
          fun h => hF0_disj_U0 i4 hi4F0 (h ▸ hF3_sub hi0F3)⟩,
          fun h => hF0_disj_U0 i0 (h56_sub_F0 i0 h).1 (hF3_sub hi0F3)⟩,
          ⟨hnod12, ⟨hne34, ⟨not_false, List.nodup_nil⟩⟩,
            fun x hx1 y hy2 hxy => by
              subst hxy
              rcases hy2 with rfl | rfl
              · exact hi3nF3 (h12_sub_F3 _ hx1).1
              · exact hF0_disj_U0 _ hi4F0 (hF3_sub (h12_sub_F3 _ hx1).1)⟩,
          hnod56, fun x hx1 y hy2 hxy => by
            subst hxy
            rcases hx1 with hx1 | (rfl | rfl)
            · exact hF0_disj_U0 x (h56_sub_F0 x hy2).1 (hF3_sub (h12_sub_F3 x hx1).1)
            · exact hF0_disj_U0 _ (h56_sub_F0 _ hy2).1 hi3U
            · exact (h56_sub_F0 _ hy2).2 rfl⟩
      let cmap := equivOfList7 L hLlen hLnod
      have hU0_mem : ∀ j : Fin 7, cmap j ∈ U0 ↔ j.val < 4 := by
        intro j
        have hc3 : cmap 3 = i3 := by
          change ((L12 ++ [i3, i4]) ++ L56)[2]'(by simp [hlen12, hcard12, hlen56, hcard56]) = i3
          rw [List.getElem_append_left (by simp [hlen12, hcard12]),
              List.getElem_append_right (by rw [hlen12, hcard12])]
          simp [hlen12, hcard12]
        have hc4 : cmap 4 = i4 := by
          change ((L12 ++ [i3, i4]) ++ L56)[3]'(by simp [hlen12, hcard12, hlen56, hcard56]) = i4
          rw [List.getElem_append_left (by simp [hlen12, hcard12]),
              List.getElem_append_right (by rw [hlen12, hcard12]; omega)]
          simp [hlen12, hcard12]
        have hlt4 : j.val < 4 → cmap j ∈ U0 := by
          intro hj; fin_cases j
          · exact hF3_sub hi0F3
          · have hm : L[1]'(by omega) ∈ L12 := by
              change ((L12 ++ [i3, i4]) ++ L56)[0]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L12
              rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_left (by omega)]
              exact List.getElem_mem _
            exact hF3_sub (mem_of_mem_erase ((hmem12 _).mp hm))
          · have hm : L[2]'(by omega) ∈ L12 := by
              change ((L12 ++ [i3, i4]) ++ L56)[1]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L12
              rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_left (by omega)]
              exact List.getElem_mem _
            exact hF3_sub (mem_of_mem_erase ((hmem12 _).mp hm))
          · change cmap 3 ∈ U0; rw [hc3]; exact hi3U
          all_goals simp at hj
        have hge4 : 4 ≤ j.val → cmap j ∉ U0 := by
          intro hj; fin_cases j
          · simp at hj
          · simp at hj
          · simp at hj
          · simp at hj
          · change cmap 4 ∉ U0; rw [hc4]; exact (mem_sdiff.mp hi4F0).2
          · have hm : L[5]'(by omega) ∈ L56 := by
              change ((L12 ++ [i3, i4]) ++ L56)[4]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L56
              rw [List.getElem_append_right (by simp [hlen12, hcard12])]; exact List.getElem_mem _
            exact (mem_sdiff.mp (mem_of_mem_erase ((hmem56 _).mp hm))).2
          · have hm : L[6]'(by omega) ∈ L56 := by
              change ((L12 ++ [i3, i4]) ++ L56)[5]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L56
              rw [List.getElem_append_right (by simp [hlen12, hcard12])]; exact List.getElem_mem _
            exact (mem_sdiff.mp (mem_of_mem_erase ((hmem56 _).mp hm))).2
        exact ⟨fun h => by by_contra hge; exact hge4 (by omega) h, hlt4⟩
      have hF3_mem : ∀ j : Fin 7, cmap j ∈ F3 ↔ j.val < 3 := by
        intro j
        have hc3 : cmap 3 = i3 := by
          change ((L12 ++ [i3, i4]) ++ L56)[2]'(by simp [hlen12, hcard12, hlen56, hcard56]) = i3
          rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_right (by rw [hlen12, hcard12])]
          simp [hlen12, hcard12]
        constructor
        · intro hj
          have hlt4 := (hU0_mem j).mp (hF3_sub hj)
          have hne3 : j.val ≠ 3 := fun h => hi3nF3 (by rwa [← hc3, show (3 : Fin 7) = j from Fin.ext h.symm])
          omega
        · intro hj; fin_cases j
          · exact hi0F3
          · have hm : L[1]'(by omega) ∈ L12 := by
              change ((L12 ++ [i3, i4]) ++ L56)[0]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L12
              rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_left (by omega)]
              exact List.getElem_mem _
            exact mem_of_mem_erase ((hmem12 _).mp hm)
          · have hm : L[2]'(by omega) ∈ L12 := by
              change ((L12 ++ [i3, i4]) ++ L56)[1]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L12
              rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_left (by omega)]
              exact List.getElem_mem _
            exact mem_of_mem_erase ((hmem12 _).mp hm)
          all_goals simp at hj
      have hs := mkBase_sound (hM := hM) (hd := hd) (hc := hc) (sub := 1) (a2m := a2m) (b1m := b1m) (b3m := b3m)
        (vmap := vmap) (cmap := cmap) hA hmin2 hr5 hC ha0 ha2 hb1 hb3
        (fun v j hj => by
          rw [(mkBase_u_bits 1 a2m b1m b3m).1 v j] at hj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
          rcases hj with ⟨h02, hlt⟩ | ⟨h3, hge⟩
          · rcases h02 with h0 | h2
            · rw [show v = 0 from Fin.ext h0]; exact (hU0_mem j).mpr hlt
            · rw [show v = 2 from Fin.ext h2, ← hu02_eq]; exact (hU0_mem j).mpr hlt
          · rw [show v = 3 from Fin.ext h3]
            have hnf3 : cmap j ∉ F3 := mt (hF3_mem j).mp (by omega)
            by_contra hnu; exact hnf3 (mem_sdiff.mpr ⟨mem_univ _, hnu⟩))
        (fun v j hj => by
          rw [(mkBase_u_bits 1 a2m b1m b3m).2 v j] at hj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
          rcases hj with (⟨h02, hge⟩ | ⟨h1, hlt⟩) | ⟨h3, hlt⟩
          · rcases h02 with h0 | h2
            · rw [show v = 0 from Fin.ext h0]; exact mt (hU0_mem j).mp (by omega)
            · rw [show v = 2 from Fin.ext h2, ← hu02_eq]; exact mt (hU0_mem j).mp (by omega)
          · rw [show v = 1 from Fin.ext h1]; exact (mem_sdiff.mp (hF1_eq.symm ▸ (hU0_mem j).mpr hlt)).2
          · rw [show v = 3 from Fin.ext h3]; exact (mem_sdiff.mp ((hF3_mem j).mpr hlt)).2)
      refine checkSub_sound hs ⟨[(0, 0), (3, 4)], by simp [forcesFor], ?_⟩ hc1
      intro fc hfc
      rcases List.mem_cons.mp hfc with rfl | hfc'
      · exact ⟨by omega, by omega, w0, hw0⟩
      · rcases List.mem_singleton.mp hfc' with rfl
        have hc4 : cmap 4 = i4 := by
          change ((L12 ++ [i3, i4]) ++ L56)[3]'(by simp [hlen12, hcard12, hlen56, hcard56]) = i4
          rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_right (by rw [hlen12, hcard12]; omega)]
          simp [hlen12, hcard12]
        exact ⟨by omega, by omega, w4, by simpa [hc4] using hw4⟩
    · -- SUB 2: F3 = U0 (card 4), F1 ⊂ U0 (card 3) (exact mirror of sub 1!)
      have hF3_eq : F3 = U0 := eq_of_subset_of_card_le hF3_sub (by omega)
      have hu1_card : (used c A (vmap 1)).card = 4 := by
        have h := card_sdiff_of_subset (subset_univ (used c A (vmap 1))); change F1.card = _ at h
        have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
      have hU1_eq : used c A (vmap 1) = F0 ∪ (U0 \ F1) := by
        ext i; have hsub : i ∈ F1 → i ∈ U0 := fun h => hF1_sub h
        simp only [F0, F1, U0, mem_union, mem_sdiff, mem_univ, true_and] at hsub ⊢; tauto
      have hF0_sub_U1 : F0 ⊆ used c A (vmap 1) := by rw [hU1_eq]; exact subset_union_left
      obtain ⟨i0, hi0F1, w0, hw0⟩ := exists_pc_in_three hM hc hA hr0 hu0_card hF1_sub (by omega)
      obtain ⟨i4, hi4F0, w4, hw4⟩ := exists_pc_in_three hM hc hA hr1 hu1_card hF0_sub_U1 (by omega)
      obtain ⟨L12, hnod12, hlen12, hmem12⟩ := exists_list_of_finset (F1.erase i0)
      have hcard12 : (F1.erase i0).card = 2 := by rw [card_erase_of_mem hi0F1]; omega
      obtain ⟨i3, hi3_eq⟩ := card_eq_one.mp (show (U0 \ F1).card = 1 by rw [card_sdiff_of_subset hF1_sub]; omega)
      have hi3U : i3 ∈ U0 := (mem_sdiff.mp (hi3_eq ▸ mem_singleton_self i3)).1
      have hi3nF1 : i3 ∉ F1 := (mem_sdiff.mp (hi3_eq ▸ mem_singleton_self i3)).2
      obtain ⟨L56, hnod56, hlen56, hmem56⟩ := exists_list_of_finset (F0.erase i4)
      have hcard56 : (F0.erase i4).card = 2 := by rw [card_erase_of_mem hi4F0]; omega
      let L : List I := i0 :: (L12 ++ [i3, i4] ++ L56)
      have hLlen : L.length = 7 := by simp [L, hlen12, hcard12, hlen56, hcard56]
      have hLnod : L.Nodup := by
        have h12_sub : ∀ x ∈ L12, x ∈ F1 ∧ x ≠ i0 := fun x hx => let h := mem_erase.mp ((hmem12 x).mp hx); ⟨h.2, h.1⟩
        have h56_sub : ∀ x ∈ L56, x ∈ F0 ∧ x ≠ i4 := fun x hx => let h := mem_erase.mp ((hmem56 x).mp hx); ⟨h.2, h.1⟩
        have hF0_disj : ∀ x ∈ F0, x ∉ U0 := fun x hx => (mem_sdiff.mp hx).2
        have hne34 : i3 ≠ i4 := fun h => hF0_disj i4 hi4F0 (h ▸ hi3U)
        simp only [L, List.nodup_cons, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
            List.nodup_append, not_or]
        refine ⟨⟨⟨fun h => (h12_sub i0 h).2 rfl, fun h => hi3nF1 (h ▸ hi0F1),
          fun h => hF0_disj i4 hi4F0 (h ▸ hF1_sub hi0F1)⟩,
          fun h => hF0_disj i0 (h56_sub i0 h).1 (hF1_sub hi0F1)⟩,
          ⟨hnod12, ⟨hne34, ⟨not_false, List.nodup_nil⟩⟩,
            fun x hx1 y hy2 hxy => by
              subst hxy
              rcases hy2 with rfl | rfl
              · exact hi3nF1 (h12_sub _ hx1).1
              · exact hF0_disj _ hi4F0 (hF1_sub (h12_sub _ hx1).1)⟩,
          hnod56, fun x hx1 y hy2 hxy => by
            subst hxy
            rcases hx1 with hx1 | (rfl | rfl)
            · exact hF0_disj x (h56_sub x hy2).1 (hF1_sub (h12_sub x hx1).1)
            · exact hF0_disj _ (h56_sub _ hy2).1 hi3U
            · exact (h56_sub _ hy2).2 rfl⟩
      let cmap := equivOfList7 L hLlen hLnod
      have hc3 : cmap 3 = i3 := by
        change ((L12 ++ [i3, i4]) ++ L56)[2]'(by simp [hlen12, hcard12, hlen56, hcard56]) = i3
        rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_right (by rw [hlen12, hcard12])]
        simp [hlen12, hcard12]
      have hc4 : cmap 4 = i4 := by
        change ((L12 ++ [i3, i4]) ++ L56)[3]'(by simp [hlen12, hcard12, hlen56, hcard56]) = i4
        rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_right (by rw [hlen12, hcard12]; omega)]
        simp [hlen12, hcard12]
      have hU0_mem : ∀ j : Fin 7, cmap j ∈ U0 ↔ j.val < 4 := by
        intro j
        have hlt4 : j.val < 4 → cmap j ∈ U0 := by
          intro hj; fin_cases j
          · exact hF1_sub hi0F1
          · have hm : L[1]'(by omega) ∈ L12 := by
              change ((L12 ++ [i3, i4]) ++ L56)[0]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L12
              rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_left (by omega)]
              exact List.getElem_mem _
            exact hF1_sub (mem_of_mem_erase ((hmem12 _).mp hm))
          · have hm : L[2]'(by omega) ∈ L12 := by
              change ((L12 ++ [i3, i4]) ++ L56)[1]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L12
              rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_left (by omega)]
              exact List.getElem_mem _
            exact hF1_sub (mem_of_mem_erase ((hmem12 _).mp hm))
          · change cmap 3 ∈ U0; rw [hc3]; exact hi3U
          all_goals simp at hj
        have hge4 : 4 ≤ j.val → cmap j ∉ U0 := by
          intro hj; fin_cases j
          · simp at hj
          · simp at hj
          · simp at hj
          · simp at hj
          · change cmap 4 ∉ U0; rw [hc4]; exact (mem_sdiff.mp hi4F0).2
          · have hm : L[5]'(by omega) ∈ L56 := by
              change ((L12 ++ [i3, i4]) ++ L56)[4]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L56
              rw [List.getElem_append_right (by simp [hlen12, hcard12])]; exact List.getElem_mem _
            exact (mem_sdiff.mp (mem_of_mem_erase ((hmem56 _).mp hm))).2
          · have hm : L[6]'(by omega) ∈ L56 := by
              change ((L12 ++ [i3, i4]) ++ L56)[5]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L56
              rw [List.getElem_append_right (by simp [hlen12, hcard12])]; exact List.getElem_mem _
            exact (mem_sdiff.mp (mem_of_mem_erase ((hmem56 _).mp hm))).2
        exact ⟨fun h => by by_contra hge; exact hge4 (by omega) h, hlt4⟩
      have hF1_mem : ∀ j : Fin 7, cmap j ∈ F1 ↔ j.val < 3 := by
        intro j
        constructor
        · intro hj
          have hlt4 := (hU0_mem j).mp (hF1_sub hj)
          have hne3 : j.val ≠ 3 := fun h => hi3nF1 (by rwa [← hc3, show (3 : Fin 7) = j from Fin.ext h.symm])
          omega
        · intro hj; fin_cases j
          · exact hi0F1
          · have hm : L[1]'(by omega) ∈ L12 := by
              change ((L12 ++ [i3, i4]) ++ L56)[0]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L12
              rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_left (by omega)]
              exact List.getElem_mem _
            exact mem_of_mem_erase ((hmem12 _).mp hm)
          · have hm : L[2]'(by omega) ∈ L12 := by
              change ((L12 ++ [i3, i4]) ++ L56)[1]'(by simp [hlen12, hcard12, hlen56, hcard56]) ∈ L12
              rw [List.getElem_append_left (by simp [hlen12, hcard12]), List.getElem_append_left (by omega)]
              exact List.getElem_mem _
            exact mem_of_mem_erase ((hmem12 _).mp hm)
          all_goals simp at hj
      have hs := mkBase_sound (hM := hM) (hd := hd) (hc := hc) (sub := 2) (a2m := a2m) (b1m := b1m) (b3m := b3m)
        (vmap := vmap) (cmap := cmap) hA hmin2 hr5 hC ha0 ha2 hb1 hb3
        (fun v j hj => by
          rw [(mkBase_u_bits 2 a2m b1m b3m).1 v j] at hj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
          rcases hj with ⟨h02, hlt⟩ | ⟨h1, hge⟩
          · rcases h02 with h0 | h2
            · rw [show v = 0 from Fin.ext h0]; exact (hU0_mem j).mpr hlt
            · rw [show v = 2 from Fin.ext h2, ← hu02_eq]; exact (hU0_mem j).mpr hlt
          · rw [show v = 1 from Fin.ext h1]
            have hnf1 : cmap j ∉ F1 := mt (hF1_mem j).mp (by omega)
            by_contra hnu; exact hnf1 (mem_sdiff.mpr ⟨mem_univ _, hnu⟩))
        (fun v j hj => by
          rw [(mkBase_u_bits 2 a2m b1m b3m).2 v j] at hj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
          rcases hj with (⟨h02, hge⟩ | ⟨h3, hlt⟩) | ⟨h1, hlt⟩
          · rcases h02 with h0 | h2
            · rw [show v = 0 from Fin.ext h0]; exact mt (hU0_mem j).mp (by omega)
            · rw [show v = 2 from Fin.ext h2, ← hu02_eq]; exact mt (hU0_mem j).mp (by omega)
          · rw [show v = 3 from Fin.ext h3]; exact (mem_sdiff.mp (hF3_eq.symm ▸ (hU0_mem j).mpr hlt)).2
          · rw [show v = 1 from Fin.ext h1]; exact (mem_sdiff.mp ((hF1_mem j).mpr hlt)).2)
      refine checkSub_sound hs ⟨[(0, 0), (1, 4)], by simp [forcesFor], ?_⟩ hc2
      intro fc hfc
      rcases List.mem_cons.mp hfc with rfl | hfc'
      · exact ⟨by omega, by omega, w0, hw0⟩
      · rcases List.mem_singleton.mp hfc' with rfl
        exact ⟨by omega, by omega, w4, by simpa [hc4] using hw4⟩
    · -- SUB 3: F1, F3 distinct 3-subsets of U0 (size 4)
      have hu1_card : (used c A (vmap 1)).card = 4 := by
        have h := card_sdiff_of_subset (subset_univ (used c A (vmap 1))); change F1.card = _ at h
        have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
      have hF0_sub_U1 : F0 ⊆ used c A (vmap 1) := fun i hi => by
        by_contra hnu; exact (mem_sdiff.mp hi).2 (hF1_sub (mem_sdiff.mpr ⟨mem_univ _, hnu⟩))
      obtain ⟨i4, hi4F0, w4, hw4⟩ := exists_pc_in_three hM hc hA hr1 hu1_card hF0_sub_U1 (by omega)
      have hU13_eq : F1 ∪ F3 = U0 := by
        have hle := card_le_card (union_subset hF1_sub hF3_sub)
        have hgt : 3 < (F1 ∪ F3).card := by
          by_contra! hle3
          have he1 : F1 = F1 ∪ F3 := eq_of_subset_of_card_le subset_union_left (by omega)
          have he3 : F3 = F1 ∪ F3 := eq_of_subset_of_card_le subset_union_right (by omega)
          exact hne13 (he1.trans he3.symm)
        exact eq_of_subset_of_card_le (union_subset hF1_sub hF3_sub) (by omega)
      have hinter_card : (F1 ∩ F3).card = 2 := by
        have := card_union_add_card_inter F1 F3; rw [hU13_eq] at this; omega
      obtain ⟨i2, hi2_eq⟩ := card_eq_one.mp (show (F1 \ F3).card = 1 by
        rw [card_sdiff_eq_card_sdiff_iff.mp rfl]; have := card_sdiff_add_card_inter F1 F3; omega)
      obtain ⟨i3, hi3_eq⟩ := card_eq_one.mp (show (F3 \ F1).card = 1 by
        have := card_sdiff_add_card_inter F3 F1; rw [inter_comm] at this; omega)
      have hi2F1 : i2 ∈ F1 := (mem_sdiff.mp (hi2_eq ▸ mem_singleton_self i2)).1
      have hi2nF3 : i2 ∉ F3 := (mem_sdiff.mp (hi2_eq ▸ mem_singleton_self i2)).2
      have hi3F3 : i3 ∈ F3 := (mem_sdiff.mp (hi3_eq ▸ mem_singleton_self i3)).1
      have hi3nF1 : i3 ∉ F1 := (mem_sdiff.mp (hi3_eq ▸ mem_singleton_self i3)).2
      obtain ⟨L01, hnod01, hlen01, hmem01⟩ := exists_list_of_finset (F1 ∩ F3)
      obtain ⟨L56, hnod56, hlen56, hmem56⟩ := exists_list_of_finset (F0.erase i4)
      have hcard56 : (F0.erase i4).card = 2 := by rw [card_erase_of_mem hi4F0]; omega
      let L : List I := L01 ++ [i2, i3, i4] ++ L56
      have hLlen : L.length = 7 := by simp [L, hlen01, hinter_card, hlen56, hcard56]
      have hLnod : L.Nodup := by
        have hF0_disj : ∀ x ∈ F0, x ∉ U0 := fun x hx => (mem_sdiff.mp hx).2
        have h01_sub : ∀ x ∈ L01, x ∈ F1 ∧ x ∈ F3 := fun x hx => mem_inter.mp ((hmem01 x).mp hx)
        have h56_sub : ∀ x ∈ L56, x ∈ F0 ∧ x ≠ i4 := fun x hx => let h := mem_erase.mp ((hmem56 x).mp hx); ⟨h.2, h.1⟩
        simp only [L, List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
            List.mem_append, not_or]
        refine ⟨⟨hnod01, ⟨⟨fun h => hi3nF1 (h ▸ hi2F1), fun h => hF0_disj i4 hi4F0 (h ▸ hF1_sub hi2F1)⟩,
            fun h => hF0_disj i4 hi4F0 (h ▸ hF3_sub hi3F3), ⟨not_false, List.nodup_nil⟩⟩,
            fun x hx1 y hy2 hxy => by
              subst hxy
              rcases hy2 with rfl | rfl | rfl
              · exact hi2nF3 (h01_sub _ hx1).2
              · exact hi3nF1 (h01_sub _ hx1).1
              · exact hF0_disj _ hi4F0 (hF1_sub (h01_sub _ hx1).1)⟩,
          hnod56, fun x hx1 y hy2 hxy => by
            subst hxy
            rcases hx1 with hx1 | (rfl | rfl | rfl)
            · exact hF0_disj x (h56_sub x hy2).1 (hF1_sub (h01_sub x hx1).1)
            · exact hF0_disj _ (h56_sub _ hy2).1 (hF1_sub hi2F1)
            · exact hF0_disj _ (h56_sub _ hy2).1 (hF3_sub hi3F3)
            · exact (h56_sub _ hy2).2 rfl⟩
      let cmap := equivOfList7 L hLlen hLnod
      have hc2' : cmap 2 = i2 := by
        change ((L01 ++ [i2, i3, i4]) ++ L56)[2]'(by simp [hlen01, hinter_card, hlen56, hcard56]) = i2
        rw [List.getElem_append_left (by simp [hlen01, hinter_card]), List.getElem_append_right (by rw [hlen01, hinter_card])]
        simp [hlen01, hinter_card]
      have hc3' : cmap 3 = i3 := by
        change ((L01 ++ [i2, i3, i4]) ++ L56)[3]'(by simp [hlen01, hinter_card, hlen56, hcard56]) = i3
        rw [List.getElem_append_left (by simp [hlen01, hinter_card]), List.getElem_append_right (by rw [hlen01, hinter_card]; omega)]
        simp [hlen01, hinter_card]
      have hc4' : cmap 4 = i4 := by
        change ((L01 ++ [i2, i3, i4]) ++ L56)[4]'(by simp [hlen01, hinter_card, hlen56, hcard56]) = i4
        rw [List.getElem_append_left (by simp [hlen01, hinter_card]), List.getElem_append_right (by rw [hlen01, hinter_card]; omega)]
        simp [hlen01, hinter_card]
      have h01_at : ∀ j : Fin 7, j.val < 2 → cmap j ∈ F1 ∩ F3 := by
        intro j hj
        have hm : L[j.val]'(by omega) ∈ L01 := by
          change ((L01 ++ [i2, i3, i4]) ++ L56)[j.val]'(by simp [hlen01, hinter_card, hlen56, hcard56]) ∈ L01
          rw [List.getElem_append_left (by simp [hlen01, hinter_card]; omega), List.getElem_append_left (by omega)]
          exact List.getElem_mem _
        exact (hmem01 _).mp hm
      have h56_at : ∀ j : Fin 7, 5 ≤ j.val → cmap j ∈ F0 := by
        intro j hj
        have hm : L[j.val]'(by omega) ∈ L56 := by
          change ((L01 ++ [i2, i3, i4]) ++ L56)[j.val]'(by simp [hlen01, hinter_card, hlen56, hcard56]) ∈ L56
          rw [List.getElem_append_right (by simp [hlen01, hinter_card]; omega)]
          exact List.getElem_mem _
        exact mem_of_mem_erase ((hmem56 _).mp hm)
      have hU0_mem : ∀ j : Fin 7, cmap j ∈ U0 ↔ j.val < 4 := by
        intro j
        constructor
        · intro hj; by_contra hge
          have hF0 : cmap j ∈ F0 := by
            rcases (show j.val = 4 ∨ 5 ≤ j.val by omega) with h4 | h5
            · rw [show j = 4 from Fin.ext h4, hc4']; exact hi4F0
            · exact h56_at j h5
          exact (mem_sdiff.mp hF0).2 hj
        · intro hj
          rcases (show j.val < 2 ∨ j.val = 2 ∨ j.val = 3 by omega) with h2 | h2 | h3
          · exact hF1_sub (mem_inter.mp (h01_at j h2)).1
          · rw [show j = 2 from Fin.ext h2, hc2']; exact hF1_sub hi2F1
          · rw [show j = 3 from Fin.ext h3, hc3']; exact hF3_sub hi3F3
      have hF1_mem : ∀ j : Fin 7, cmap j ∈ F1 ↔ j.val < 3 := by
        intro j; constructor
        · intro hj
          have hlt4 := (hU0_mem j).mp (hF1_sub hj)
          have hne3 : j.val ≠ 3 := fun h => hi3nF1 (by rwa [← hc3', show (3 : Fin 7) = j from Fin.ext h.symm])
          omega
        · intro hj
          rcases (show j.val < 2 ∨ j.val = 2 by omega) with h2 | h2
          · exact (mem_inter.mp (h01_at j h2)).1
          · rw [show j = 2 from Fin.ext h2, hc2']; exact hi2F1
      have hF3_mem : ∀ j : Fin 7, cmap j ∈ F3 ↔ (j.val = 0 ∨ j.val = 1 ∨ j.val = 3) := by
        intro j; constructor
        · intro hj
          have hlt4 := (hU0_mem j).mp (hF3_sub hj)
          have hne2 : j.val ≠ 2 := fun h => hi2nF3 (by rwa [← hc2', show (2 : Fin 7) = j from Fin.ext h.symm])
          omega
        · rintro (h0 | h1 | h3)
          · exact (mem_inter.mp (h01_at j (by omega))).2
          · exact (mem_inter.mp (h01_at j (by omega))).2
          · rw [show j = 3 from Fin.ext h3, hc3']; exact hi3F3
      have hs := mkBase_sound (hM := hM) (hd := hd) (hc := hc) (sub := 3) (a2m := a2m) (b1m := b1m) (b3m := b3m)
        (vmap := vmap) (cmap := cmap) hA hmin2 hr5 hC ha0 ha2 hb1 hb3
        (fun v j hj => by
          rw [(mkBase_u_bits 3 a2m b1m b3m).1 v j] at hj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
          rcases hj with (⟨h02, hlt⟩ | ⟨h1, hge⟩) | ⟨h3, h24⟩
          · rcases h02 with h0 | h2
            · rw [show v = 0 from Fin.ext h0]; exact (hU0_mem j).mpr hlt
            · rw [show v = 2 from Fin.ext h2, ← hu02_eq]; exact (hU0_mem j).mpr hlt
          · rw [show v = 1 from Fin.ext h1]
            by_contra hnu; exact absurd ((hF1_mem j).mp (mem_sdiff.mpr ⟨mem_univ _, hnu⟩)) (by omega)
          · rw [show v = 3 from Fin.ext h3]
            by_contra hnu; have := (hF3_mem j).mp (mem_sdiff.mpr ⟨mem_univ _, hnu⟩); omega)
        (fun v j hj => by
          rw [(mkBase_u_bits 3 a2m b1m b3m).2 v j] at hj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
          rcases hj with (⟨h02, hge⟩ | ⟨h1, hlt⟩) | ⟨h3, h013⟩
          · rcases h02 with h0 | h2
            · rw [show v = 0 from Fin.ext h0]; exact mt (hU0_mem j).mp (by omega)
            · rw [show v = 2 from Fin.ext h2, ← hu02_eq]; exact mt (hU0_mem j).mp (by omega)
          · rw [show v = 1 from Fin.ext h1]; exact (mem_sdiff.mp ((hF1_mem j).mpr hlt)).2
          · rw [show v = 3 from Fin.ext h3]
            have hf3 : cmap j ∈ F3 := (hF3_mem j).mpr (by tauto)
            exact (mem_sdiff.mp hf3).2)
      refine checkSub_sound hs ⟨[(1, 4)], by simp [forcesFor], ?_⟩ hc3
      intro fc hfc
      rcases List.mem_singleton.mp hfc with rfl
      exact ⟨by omega, by omega, w4, by simpa [hc4'] using hw4⟩
    · -- SUB 4: F1 = F3 (card 3) ⊂ U0 (card 4)
      have hu1_card : (used c A (vmap 1)).card = 4 := by
        have h := card_sdiff_of_subset (subset_univ (used c A (vmap 1))); change F1.card = _ at h
        have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
      have hu2_card : (used c A (vmap 2)).card = 4 := hu02_eq ▸ hu0_card
      have hu3_card : (used c A (vmap 3)).card = 4 := by
        have h := card_sdiff_of_subset (subset_univ (used c A (vmap 3))); change F3.card = _ at h
        have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
      have hF0_sub_U1 : F0 ⊆ used c A (vmap 1) := fun i hi => by
        by_contra hnu; exact (mem_sdiff.mp hi).2 (hF1_sub (mem_sdiff.mpr ⟨mem_univ _, hnu⟩))
      have hF0_sub_U3 : F0 ⊆ used c A (vmap 3) := fun i hi => by
        by_contra hnu; exact (mem_sdiff.mp hi).2 (hF3_sub (mem_sdiff.mpr ⟨mem_univ _, hnu⟩))
      obtain ⟨i0, hi0F1, w0, hw0⟩ := exists_pc_in_three hM hc hA hr0 hu0_card hF1_sub (by omega)
      obtain ⟨i2_pc, hi2F1, w2, hw2⟩ := exists_pc_in_three hM hc hA hr2 hu2_card (T := F1) (by rw [← hu02_eq]; exact hF1_sub) (by omega)
      obtain ⟨i4, hi4F0, w4, hw4⟩ := exists_pc_in_three hM hc hA hr1 hu1_card hF0_sub_U1 (by omega)
      obtain ⟨i5_pc, hi5F0, w3, hw3⟩ := exists_pc_in_three hM hc hA hr3 hu3_card hF0_sub_U3 (by omega)
      -- Pick i1 ∈ F1 \ {i0} (with i1 = i2_pc if i2_pc ≠ i0!) and i5 ∈ F0 \ {i4} (with i5 = i5_pc if i5_pc ≠ i4!)
      have hex_i1 : ∃ i1 ∈ F1.erase i0, (i2_pc ≠ i0 → i1 = i2_pc) := by
        by_cases h : i2_pc = i0
        · obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hi0F1]; omega : 0 < (F1.erase i0).card)
          exact ⟨x, hx, fun hn => (hn h).elim⟩
        · exact ⟨i2_pc, mem_erase.mpr ⟨h, hi2F1⟩, fun _ => rfl⟩
      have hex_i5 : ∃ i5 ∈ F0.erase i4, (i5_pc ≠ i4 → i5 = i5_pc) := by
        by_cases h : i5_pc = i4
        · obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hi4F0]; omega : 0 < (F0.erase i4).card)
          exact ⟨x, hx, fun hn => (hn h).elim⟩
        · exact ⟨i5_pc, mem_erase.mpr ⟨h, hi5F0⟩, fun _ => rfl⟩
      obtain ⟨i1, hi1E, hi1_spec⟩ := hex_i1
      obtain ⟨i5, hi5E, hi5_spec⟩ := hex_i5
      obtain ⟨i2, hi2_eq⟩ := card_eq_one.mp (show ((F1.erase i0).erase i1).card = 1 by
        rw [card_erase_of_mem hi1E, card_erase_of_mem hi0F1]; omega)
      obtain ⟨i3, hi3_eq⟩ := card_eq_one.mp (show (U0 \ F1).card = 1 by rw [card_sdiff_of_subset hF1_sub]; omega)
      obtain ⟨i6, hi6_eq⟩ := card_eq_one.mp (show ((F0.erase i4).erase i5).card = 1 by
        rw [card_erase_of_mem hi5E, card_erase_of_mem hi4F0]; omega)
      have hi1F1 : i1 ∈ F1 := (mem_erase.mp hi1E).2
      have hi1ne0 : i1 ≠ i0 := (mem_erase.mp hi1E).1
      have hi2m : i2 ∈ (F1.erase i0).erase i1 := hi2_eq ▸ mem_singleton_self i2
      have hi2F1 : i2 ∈ F1 := (mem_erase.mp (mem_erase.mp hi2m).2).2
      have hi2ne0 : i2 ≠ i0 := (mem_erase.mp (mem_erase.mp hi2m).2).1
      have hi2ne1 : i2 ≠ i1 := (mem_erase.mp hi2m).1
      have hi3U : i3 ∈ U0 := (mem_sdiff.mp (hi3_eq ▸ mem_singleton_self i3)).1
      have hi3nF1 : i3 ∉ F1 := (mem_sdiff.mp (hi3_eq ▸ mem_singleton_self i3)).2
      have hi5F0 : i5 ∈ F0 := (mem_erase.mp hi5E).2
      have hi5ne4 : i5 ≠ i4 := (mem_erase.mp hi5E).1
      have hi6m : i6 ∈ (F0.erase i4).erase i5 := hi6_eq ▸ mem_singleton_self i6
      have hi6F0 : i6 ∈ F0 := (mem_erase.mp (mem_erase.mp hi6m).2).2
      have hi6ne4 : i6 ≠ i4 := (mem_erase.mp (mem_erase.mp hi6m).2).1
      have hi6ne5 : i6 ≠ i5 := (mem_erase.mp hi6m).1
      let L : List I := [i0, i1, i2, i3, i4, i5, i6]
      have hLlen : L.length = 7 := rfl
      have hLnod : L.Nodup := by
        have hdisj : ∀ x ∈ F0, x ∉ U0 := fun x hx => (mem_sdiff.mp hx).2
        simp only [L, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨hi1ne0.symm, hi2ne0.symm, fun h => hi3nF1 (h ▸ hi0F1),
          fun h => hdisj i4 hi4F0 (h ▸ hF1_sub hi0F1), fun h => hdisj i5 hi5F0 (h ▸ hF1_sub hi0F1),
          fun h => hdisj i6 hi6F0 (h ▸ hF1_sub hi0F1)⟩,
          ⟨hi2ne1.symm, fun h => hi3nF1 (h ▸ hi1F1),
          fun h => hdisj i4 hi4F0 (h ▸ hF1_sub hi1F1), fun h => hdisj i5 hi5F0 (h ▸ hF1_sub hi1F1),
          fun h => hdisj i6 hi6F0 (h ▸ hF1_sub hi1F1)⟩,
          ⟨fun h => hi3nF1 (h ▸ hi2F1),
          fun h => hdisj i4 hi4F0 (h ▸ hF1_sub hi2F1), fun h => hdisj i5 hi5F0 (h ▸ hF1_sub hi2F1),
          fun h => hdisj i6 hi6F0 (h ▸ hF1_sub hi2F1)⟩,
          ⟨fun h => hdisj i4 hi4F0 (h ▸ hi3U), fun h => hdisj i5 hi5F0 (h ▸ hi3U),
          fun h => hdisj i6 hi6F0 (h ▸ hi3U)⟩,
          ⟨hi5ne4.symm, hi6ne4.symm⟩, hi6ne5.symm⟩
      let cmap := equivOfList7 L hLlen hLnod
      have hU0_mem : ∀ j : Fin 7, cmap j ∈ U0 ↔ j.val < 4 := by
        intro j; fin_cases j
        · change i0 ∈ U0 ↔ 0 < 4; simp [hF1_sub hi0F1]
        · change i1 ∈ U0 ↔ 1 < 4; simp [hF1_sub hi1F1]
        · change i2 ∈ U0 ↔ 2 < 4; simp [hF1_sub hi2F1]
        · change i3 ∈ U0 ↔ 3 < 4; simp [hi3U]
        · change i4 ∈ U0 ↔ 4 < 4; simp [(mem_sdiff.mp hi4F0).2]
        · change i5 ∈ U0 ↔ 5 < 4; simp [(mem_sdiff.mp hi5F0).2]
        · change i6 ∈ U0 ↔ 6 < 4; simp [(mem_sdiff.mp hi6F0).2]
      have hF1_mem : ∀ j : Fin 7, cmap j ∈ F1 ↔ j.val < 3 := by
        intro j; fin_cases j
        · change i0 ∈ F1 ↔ 0 < 3; simp [hi0F1]
        · change i1 ∈ F1 ↔ 1 < 3; simp [hi1F1]
        · change i2 ∈ F1 ↔ 2 < 3; simp [hi2F1]
        · change i3 ∈ F1 ↔ 3 < 3; simp [hi3nF1]
        · change i4 ∈ F1 ↔ 4 < 3
          have h : i4 ∉ F1 := fun h => (mem_sdiff.mp hi4F0).2 (hF1_sub h); simp [h]
        · change i5 ∈ F1 ↔ 5 < 3
          have h : i5 ∉ F1 := fun h => (mem_sdiff.mp hi5F0).2 (hF1_sub h); simp [h]
        · change i6 ∈ F1 ↔ 6 < 3
          have h : i6 ∉ F1 := fun h => (mem_sdiff.mp hi6F0).2 (hF1_sub h); simp [h]
      have hs := mkBase_sound (hM := hM) (hd := hd) (hc := hc) (sub := 4) (a2m := a2m) (b1m := b1m) (b3m := b3m)
        (vmap := vmap) (cmap := cmap) hA hmin2 hr5 hC ha0 ha2 hb1 hb3
        (fun v j hj => by
          rw [(mkBase_u_bits 4 a2m b1m b3m).1 v j] at hj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
          rcases hj with ⟨h02, hlt⟩ | ⟨h13, hge⟩
          · rcases h02 with h0 | h2
            · rw [show v = 0 from Fin.ext h0]; exact (hU0_mem j).mpr hlt
            · rw [show v = 2 from Fin.ext h2, ← hu02_eq]; exact (hU0_mem j).mpr hlt
          · rcases h13 with h1 | h3
            · rw [show v = 1 from Fin.ext h1]
              by_contra hnu; exact absurd ((hF1_mem j).mp (mem_sdiff.mpr ⟨mem_univ _, hnu⟩)) (by omega)
            · rw [show v = 3 from Fin.ext h3]
              by_contra hnu; exact absurd ((hF1_mem j).mp (heq13 ▸ mem_sdiff.mpr ⟨mem_univ _, hnu⟩)) (by omega))
        (fun v j hj => by
          rw [(mkBase_u_bits 4 a2m b1m b3m).2 v j] at hj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
          rcases hj with ⟨h02, hge⟩ | ⟨h13, hlt⟩
          · rcases h02 with h0 | h2
            · rw [show v = 0 from Fin.ext h0]; exact mt (hU0_mem j).mp (by omega)
            · rw [show v = 2 from Fin.ext h2, ← hu02_eq]; exact mt (hU0_mem j).mp (by omega)
          · rcases h13 with h1 | h3
            · rw [show v = 1 from Fin.ext h1]; exact (mem_sdiff.mp ((hF1_mem j).mpr hlt)).2
            · rw [show v = 3 from Fin.ext h3]; exact (mem_sdiff.mp (heq13.symm ▸ (hF1_mem j).mpr hlt)).2)
      let c2 : Nat := if i2_pc = i0 then 0 else 1
      let c3 : Nat := if i5_pc = i4 then 4 else 5
      refine checkSub_sound hs ⟨[(0, 0), (1, 4), (2, c2), (3, c3)], ?_, ?_⟩ hc4
      · unfold c2 c3 forcesFor; split_ifs <;> simp
      · intro fc hfc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfc
        rcases hfc with rfl | rfl | rfl | rfl
        · exact ⟨by omega, by omega, w0, hw0⟩
        · exact ⟨by omega, by omega, w4, hw4⟩
        · refine ⟨by omega, by unfold c2; split_ifs <;> omega, w2, ?_⟩
          unfold c2; split_ifs with h
          · subst h; exact hw2
          · change ({vmap 2, w2}, i1) ∈ A; rw [hi1_spec h]; exact hw2
        · refine ⟨by omega, by unfold c3; split_ifs <;> omega, w3, ?_⟩
          unfold c3; split_ifs with h
          · subst h; exact hw3
          · change ({vmap 3, w3}, i5) ∈ A; rw [hi5_spec h]; exact hw3
  | [], hchk => exact Bool.noConfusion hchk
  | [_], hchk => exact Bool.noConfusion hchk
  | [_, _], hchk => exact Bool.noConfusion hchk
  | [_, _, _], hchk => exact Bool.noConfusion hchk
  | [_, _, _, _], hchk => exact Bool.noConfusion hchk
  | _ :: _ :: _ :: _ :: _ :: _ :: _, hchk => exact Bool.noConfusion hchk

-- ============================================================
-- Section 2: 266-pattern symmetry reduction (0.05s decide+kernel!)
-- ============================================================

private def rangeMask (st len : Nat) : Nat :=
  match len with
  | 0 => 0
  | n + 1 => (1 <<< (st + n)) ||| rangeMask st n

private def mkPatFromCounts (ov02 : Nat) (c0 c1 c2 c3 : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let a2m := rangeMask 4 ov02 ||| rangeMask 7 (3 - ov02)
  let b1m := rangeMask 4 (c0.1 + c0.2.1) ||| rangeMask (4 + ov02) (c1.1 + c1.2.1) |||
             rangeMask 7 (c2.1 + c2.2.1) ||| rangeMask (10 - ov02) (c3.1 + c3.2.1)
  let b3m := rangeMask 4 c0.1 ||| rangeMask (4 + c0.1 + c0.2.1) c0.2.2 |||
             rangeMask (4 + ov02) c1.1 ||| rangeMask (4 + ov02 + c1.1 + c1.2.1) c1.2.2 |||
             rangeMask 7 c2.1 ||| rangeMask (7 + c2.1 + c2.2.1) c2.2.2 |||
             rangeMask (10 - ov02) c3.1 ||| rangeMask (10 - ov02 + c3.1 + c3.2.1) c3.2.2
  (a2m, b1m, b3m)

private def enumTriples (sz : Nat) : List (Nat × Nat × Nat) :=
  (List.range (sz + 1)).flatMap fun a =>
    (List.range (sz + 1 - a)).flatMap fun b =>
      (List.range (sz + 1 - a - b)).map fun c => (a, b, c)

private def packPat (p : Nat × Nat × Nat) : Nat :=
  p.1 * 16777216 + p.2.1 * 4096 + p.2.2

private inductive PatTree where
  | leaf : PatTree
  | node : (Nat × Nat × Nat) → Nat → PatTree → PatTree → PatTree

private def PatTree.insert (p : Nat × Nat × Nat) (k : Nat) : PatTree → PatTree
  | .leaf => .node p k .leaf .leaf
  | .node pv kv l r =>
    if k < kv then .node pv kv (l.insert p k) r
    else if kv < k then .node pv kv l (r.insert p k)
    else .node pv kv l r

private def PatTree.has (p : Nat × Nat × Nat) (k : Nat) : PatTree → Bool
  | .leaf => false
  | .node pv kv l r =>
    if k < kv then l.has p k
    else if kv < k then r.has p k
    else p == pv

private lemma PatTree.has_insert {p q : Nat × Nat × Nat} {k kq : Nat} {t : PatTree}
    (h : (t.insert q kq).has p k = true) : p = q ∨ t.has p k = true := by
  induction t with
  | leaf =>
    simp only [PatTree.insert, PatTree.has] at h
    split_ifs at h
    exact Or.inl (beq_iff_eq.mp h)
  | node pv kv l r ihl ihr =>
    simp only [PatTree.insert] at h
    split_ifs at h with hq1 hq2
    · simp only [PatTree.has] at h ⊢
      split_ifs at h ⊢ with hp1 hp2
      · exact ihl h
      · exact Or.inr h
      · exact Or.inr h
    · simp only [PatTree.has] at h ⊢
      split_ifs at h ⊢ with hp1 hp2
      · exact Or.inr h
      · exact ihr h
      · exact Or.inr h
    · exact Or.inr h

private lemma PatTree.has_foldl_imp {xs : List (Nat × Nat × Nat)} {t : PatTree}
    {p : Nat × Nat × Nat} {k : Nat}
    (h : (xs.foldl (fun acc q => acc.insert q (packPat q)) t).has p k = true) :
    p ∈ xs ∨ t.has p k = true := by
  induction xs generalizing t with
  | nil => exact Or.inr h
  | cons q qs ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with hmem | hins
    · exact Or.inl (List.mem_cons_of_mem q hmem)
    · rcases PatTree.has_insert hins with rfl | ht
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr ht

private def allPatsTree : PatTree :=
  allPats.foldl (fun acc q => acc.insert q (packPat q)) .leaf

private lemma mem_allPats_of_has {p : Nat × Nat × Nat} (h : allPatsTree.has p (packPat p) = true) :
    p ∈ allPats := by
  rcases PatTree.has_foldl_imp h with hmem | hleaf
  · exact hmem
  · simp [PatTree.has] at hleaf

private def allCountTuplesCovered : Bool :=
  let pt := allPatsTree
  (List.range 4).all fun ov02 =>
    let p0 := enumTriples ov02
    let p1 := enumTriples (3 - ov02)
    let p2 := enumTriples (3 - ov02)
    p0.all fun c0 =>
      p1.all fun c1 =>
        if c0.1 + c0.2.1 + c1.1 + c1.2.1 > 3 || c0.1 + c0.2.2 + c1.1 + c1.2.2 > 3 then true else
        p2.all fun c2 =>
          let b1s := c0.1 + c0.2.1 + c1.1 + c1.2.1 + c2.1 + c2.2.1
          let b3s := c0.1 + c0.2.2 + c1.1 + c1.2.2 + c2.1 + c2.2.2
          if b1s > 3 || b3s > 3 then true else
          (List.range 4).all fun a3 =>
            if a3 > 3 - b1s || a3 > 3 - b3s || (3 - b1s) + (3 - b3s) - a3 > 2 + ov02 then true else
            let c3 := (a3, 3 - b1s - a3, 3 - b3s - a3)
            let m0 := mkPatFromCounts ov02 c0 c1 c2 c3
            let mB := mkPatFromCounts ov02 (c0.1, c0.2.2, c0.2.1) (c1.1, c1.2.2, c1.2.1) (c2.1, c2.2.2, c2.2.1) (c3.1, c3.2.2, c3.2.1)
            let mA := mkPatFromCounts ov02 c0 c2 c1 c3
            let mAB := mkPatFromCounts ov02 (c0.1, c0.2.2, c0.2.1) (c2.1, c2.2.2, c2.2.1) (c1.1, c1.2.2, c1.2.1) (c3.1, c3.2.2, c3.2.1)
            pt.has m0 (packPat m0) || pt.has mB (packPat mB) ||
            pt.has mA (packPat mA) || pt.has mAB (packPat mAB)

private theorem allCountTuplesCovered_true : allCountTuplesCovered = true := by
  decide +kernel

private lemma mem_enumTriples {sz a b c : Nat} (h : a + b + c ≤ sz) :
    (a, b, c) ∈ enumTriples sz := by
  unfold enumTriples
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨a, by omega, b, by omega, c, by omega, rfl⟩

private lemma testBit_rangeMask (st len k : Nat) :
    (rangeMask st len).testBit k = decide (st ≤ k ∧ k < st + len) := by
  induction len with
  | zero => simp [rangeMask]
  | succ n ih =>
    unfold rangeMask
    rw [Nat.testBit_or, testBit_one_shiftLeft, ih]
    by_cases h : st + n = k
    · subst h; simp [show st ≤ st + n by omega]
    · have hiff : (st ≤ k ∧ k < st + (n + 1)) ↔ (st ≤ k ∧ k < st + n) := by omega
      simp [h, hiff]

-- Helper: build a canonical vmap : Fin 12 ≃ V for a given oriented C4 `g : Fin 4 → V`
-- putting A0 at {4,5,6}, A2 at rangeMask 4 ov02 ∪ rangeMask 7 (3-ov02), and B1/B3 at mkPatFromCounts!
private lemma exists_vmap_for_counts {M : S} {A : Assign} {g : Fin 4 → V}
    (hC : IsChordlessCycle M A 4 g) :
    let C := (univ : Finset (Fin 4)).image g
    let W := (univ : B) \ C
    let A0 := nb (remaining M A) (g 0) ∩ W
    let A2 := nb (remaining M A) (g 2) ∩ W
    let B1 := nb (remaining M A) (g 1) ∩ W
    let B3 := nb (remaining M A) (g 3) ∩ W
    let P0 := A0 ∩ A2
    let P1 := A0 \ A2
    let P2 := A2 \ A0
    let P3 := W \ (A0 ∪ A2)
    let cnt (P : B) : Nat × Nat × Nat := ((P ∩ (B1 ∩ B3)).card, (P ∩ (B1 \ B3)).card, (P ∩ (B3 \ B1)).card)
    let pat := mkPatFromCounts P0.card (cnt P0) (cnt P1) (cnt P2) (cnt P3)
    ∃ vmap : Fin 12 ≃ V,
      (∀ k : Fin 4, vmap ⟨k.val, by omega⟩ = g k) ∧
      (∀ w : Fin 12, (0x70 : Nat).testBit w.val = true → ({vmap 0, vmap w} : B) ∈ remaining M A) ∧
      (∀ w : Fin 12, pat.1.testBit w.val = true → ({vmap 2, vmap w} : B) ∈ remaining M A) ∧
      (∀ w : Fin 12, pat.2.1.testBit w.val = true → ({vmap 1, vmap w} : B) ∈ remaining M A) ∧
      (∀ w : Fin 12, pat.2.2.testBit w.val = true → ({vmap 3, vmap w} : B) ∈ remaining M A) := by
  intro C W A0 A2 B1 B3 P0 P1 P2 P3 cnt pat
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hdeg3 : ∀ k : Fin 4, (nb (remaining M A) (g k) ∩ W).card = 3 := by
    intro k
    have htot : (nb (remaining M A) (g k)).card = 5 := by rw [nb_card hrem2, ← rdeg, hC.2.2.1 k]
    have hdisj : Disjoint (nb (remaining M A) (g k) ∩ C) (nb (remaining M A) (g k) ∩ W) :=
      disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (mem_inter.mp hx2).2).2 (mem_inter.mp hx1).2
    have hun : (nb (remaining M A) (g k) ∩ C) ∪ (nb (remaining M A) (g k) ∩ W) = nb (remaining M A) (g k) := by
      ext x; simp [W]; tauto
    have hadd := card_union_of_disjoint hdisj
    rw [hun, htot, rem_deg_in_cycle hC k] at hadd; omega
  have hA0c : A0.card = 3 := hdeg3 0
  have hA2c : A2.card = 3 := hdeg3 2
  have hWc : W.card = 8 := by
    have hC4 : C.card = 4 := by rw [card_image_of_injective _ hC.2.1, card_univ, Fintype.card_fin]
    have h := card_sdiff_of_subset (subset_univ C)
    have h12 : (univ : B).card = 12 := by simp
    change W.card = _ at h; omega
  have hP0_le : P0.card ≤ 3 := (card_le_card inter_subset_left).trans (by omega)
  have hP1c : P1.card = 3 - P0.card := by
    have := card_sdiff_add_card_inter A0 A2; change P1.card + P0.card = A0.card at this; omega
  have hP2c : P2.card = 3 - P0.card := by
    have := card_sdiff_add_card_inter A2 A0; rw [inter_comm] at this; change P2.card + P0.card = A2.card at this; omega
  have hP3c : P3.card = 2 + P0.card := by
    have hsub : A0 ∪ A2 ⊆ W := union_subset inter_subset_right inter_subset_right
    have hu : (A0 ∪ A2).card = 6 - P0.card := by
      have := card_union_add_card_inter A0 A2; change (A0 ∪ A2).card + P0.card = A0.card + A2.card at this; omega
    have := card_sdiff_of_subset hsub; change P3.card = W.card - (A0 ∪ A2).card at this; omega
  -- Helper: order any subset P ⊆ W into a Nodup list of length P.card: (P∩B1∩B3) ++ (P∩(B1\B3)) ++ (P∩(B3\B1)) ++ (P\(B1∪B3))
  have orderPart : ∀ P : B, ∃ L : List V, L.Nodup ∧ L.length = P.card ∧ (∀ x, x ∈ L ↔ x ∈ P) ∧
      (∀ (i : Nat) (hi : i < L.length), i < (cnt P).1 + (cnt P).2.1 → L[i] ∈ B1) ∧
      (∀ (i : Nat) (hi : i < L.length), (i < (cnt P).1 ∨ ((cnt P).1 + (cnt P).2.1 ≤ i ∧ i < (cnt P).1 + (cnt P).2.1 + (cnt P).2.2)) → L[i] ∈ B3) := by
    intro P
    let Q0 := P ∩ (B1 ∩ B3)
    let Q1 := P ∩ (B1 \ B3)
    let Q2 := P ∩ (B3 \ B1)
    let Q3 := P \ (B1 ∪ B3)
    let L := Q0.toList ++ Q1.toList ++ Q2.toList ++ Q3.toList
    have hdisj01 : Disjoint Q0 Q1 := disjoint_left.mpr fun x h0 h1 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h0).2).2
    have hdisj02 : Disjoint Q0 Q2 := disjoint_left.mpr fun x h0 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp (mem_inter.mp h0).2).1
    have hdisj03 : Disjoint Q0 Q3 := disjoint_left.mpr fun x h0 h3 => (mem_sdiff.mp h3).2 (mem_union_left _ (mem_inter.mp (mem_inter.mp h0).2).1)
    have hdisj12 : Disjoint Q1 Q2 := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_sdiff.mp (mem_inter.mp h1).2).1
    have hdisj13 : Disjoint Q1 Q3 := disjoint_left.mpr fun x h1 h3 => (mem_sdiff.mp h3).2 (mem_union_left _ (mem_sdiff.mp (mem_inter.mp h1).2).1)
    have hdisj23 : Disjoint Q2 Q3 := disjoint_left.mpr fun x h2 h3 => (mem_sdiff.mp h3).2 (mem_union_right _ (mem_sdiff.mp (mem_inter.mp h2).2).1)
    have hun : Q0 ∪ Q1 ∪ Q2 ∪ Q3 = P := by
      ext x; simp only [Q0, Q1, Q2, Q3, mem_union, mem_inter, mem_sdiff]; tauto
    have hcard : Q0.card + Q1.card + Q2.card + Q3.card = P.card := by
      rw [← hun, card_union_of_disjoint (by simp [disjoint_union_left, hdisj03, hdisj13, hdisj23]),
          card_union_of_disjoint (by simp [disjoint_union_left, hdisj02, hdisj12]),
          card_union_of_disjoint hdisj01]
    refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [L, List.nodup_append, List.mem_append, Finset.mem_toList]
      refine ⟨⟨⟨Q0.nodup_toList, Q1.nodup_toList, fun x h0 y h1 hxy => by subst hxy; exact disjoint_left.mp hdisj01 h0 h1⟩,
        Q2.nodup_toList, fun x h01 y h2 hxy => by
          subst hxy; rcases h01 with h0 | h1
          · exact disjoint_left.mp hdisj02 h0 h2
          · exact disjoint_left.mp hdisj12 h1 h2⟩,
        Q3.nodup_toList, fun x h012 y h3 hxy => by
          subst hxy; rcases h012 with (h0 | h1) | h2
          · exact disjoint_left.mp hdisj03 h0 h3
          · exact disjoint_left.mp hdisj13 h1 h3
          · exact disjoint_left.mp hdisj23 h2 h3⟩
    · simp only [L, List.length_append, Finset.length_toList]; exact hcard
    · intro x; simp only [L, List.mem_append, Finset.mem_toList]
      rw [← hun]; simp only [mem_union]
    · intro i hi hlt
      have hlt' : i < (Q0.toList ++ Q1.toList).length := by simp [cnt, Q0, Q1] at hlt ⊢; omega
      have heq : L[i] = (Q0.toList ++ Q1.toList)[i]'hlt' := by
        simp only [L]
        rw [List.getElem_append_left (by simp only [List.length_append] at hlt' ⊢; omega), List.getElem_append_left hlt']
      rw [heq]
      have hm := List.getElem_mem hlt'
      simp only [List.mem_append, Finset.mem_toList] at hm
      rcases hm with h0 | h1
      · exact (mem_inter.mp (mem_inter.mp h0).2).1
      · exact (mem_sdiff.mp (mem_inter.mp h1).2).1
    · intro i hi hcond
      rcases hcond with h0 | ⟨hlo, hhi⟩
      · have hlt0 : i < Q0.toList.length := by simp [cnt, Q0] at h0 ⊢; omega
        have heq : L[i] = Q0.toList[i]'hlt0 := by
          simp only [L]
          rw [List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_left hlt0]
        rw [heq]; exact (mem_inter.mp (mem_inter.mp (Finset.mem_toList.mp (List.getElem_mem hlt0))).2).2
      · have hlt2 : i < (Q0.toList ++ Q1.toList ++ Q2.toList).length := by simp [cnt, Q0, Q1, Q2] at hhi ⊢; omega
        have hge : (Q0.toList ++ Q1.toList).length ≤ i := by simp [cnt, Q0, Q1] at hlo ⊢; omega
        have heq : L[i] = Q2.toList[i - (Q0.toList ++ Q1.toList).length]'(by simp at hlt2 hge ⊢; omega) := by
          simp only [L]
          rw [List.getElem_append_left hlt2, List.getElem_append_right hge]
        rw [heq]; exact (mem_sdiff.mp (mem_inter.mp (Finset.mem_toList.mp (List.getElem_mem _))).2).1
  obtain ⟨L0, hn0, hl0, hm0, hb1_0, hb3_0⟩ := orderPart P0
  obtain ⟨L1, hn1, hl1, hm1, hb1_1, hb3_1⟩ := orderPart P1
  obtain ⟨L2, hn2, hl2, hm2, hb1_2, hb3_2⟩ := orderPart P2
  obtain ⟨L3, hn3, hl3, hm3, hb1_3, hb3_3⟩ := orderPart P3
  let Lc : List V := [g 0, g 1, g 2, g 3]
  let Lall : List V := Lc ++ L0 ++ L1 ++ L2 ++ L3
  have hLlen : Lall.length = 12 := by simp [Lall, Lc, hl0, hl1, hl2, hl3, hP1c, hP2c, hP3c]; omega
  have hP0W : P0 ⊆ W := inter_subset_left.trans inter_subset_right
  have hP1W : P1 ⊆ W := sdiff_subset.trans inter_subset_right
  have hP2W : P2 ⊆ W := sdiff_subset.trans inter_subset_right
  have hP3W : P3 ⊆ W := sdiff_subset
  have hLnod : Lall.Nodup := by
    have hcnod : Lc.Nodup := by
      simp only [Lc, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun h => by have := hC.2.1 h; simp at this, fun h => by have := hC.2.1 h; simp at this,
        fun h => by have := hC.2.1 h; simp at this⟩,
        ⟨fun h => by have := hC.2.1 h; simp at this, fun h => by have := hC.2.1 h; simp at this⟩,
        fun h => by have := hC.2.1 h; simp at this⟩
    have hnotC : ∀ x ∈ W, x ∉ Lc := fun x hx hxc => by
      have hxC : x ∈ C := by
        simp only [Lc, List.mem_cons, List.mem_nil_iff, or_false] at hxc
        rcases hxc with rfl | rfl | rfl | rfl <;> exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
      exact (mem_sdiff.mp hx).2 hxC
    simp only [Lall, List.nodup_append, List.mem_append]
    refine ⟨⟨⟨⟨hcnod, hn0, fun x hx1 y hx2 hxy => by subst hxy; exact hnotC x (hP0W ((hm0 x).mp hx2)) hx1⟩,
      hn1, fun x hx1 y hx2 hxy => by
        subst hxy; rcases hx1 with hxc | hx0
        · exact hnotC x (hP1W ((hm1 x).mp hx2)) hxc
        · exact (mem_sdiff.mp ((hm1 x).mp hx2)).2 (mem_inter.mp ((hm0 x).mp hx0)).2⟩,
      hn2, fun x hx1 y hx2 hxy => by
        subst hxy; rcases hx1 with (hxc | hx0) | hx1'
        · exact hnotC x (hP2W ((hm2 x).mp hx2)) hxc
        · exact (mem_sdiff.mp ((hm2 x).mp hx2)).2 (mem_inter.mp ((hm0 x).mp hx0)).1
        · exact (mem_sdiff.mp ((hm2 x).mp hx2)).2 (mem_sdiff.mp ((hm1 x).mp hx1')).1⟩,
      hn3, fun x hx1 y hx2 hxy => by
        subst hxy; have hx3 := (hm3 x).mp hx2
        rcases hx1 with ((hxc | hx0) | hx1') | hx2'
        · exact hnotC x (hP3W hx3) hxc
        · exact (mem_sdiff.mp hx3).2 (mem_union_left _ (mem_inter.mp ((hm0 x).mp hx0)).1)
        · exact (mem_sdiff.mp hx3).2 (mem_union_left _ (mem_sdiff.mp ((hm1 x).mp hx1')).1)
        · exact (mem_sdiff.mp hx3).2 (mem_union_right _ (mem_sdiff.mp ((hm2 x).mp hx2')).1)⟩
  let vmap : Fin 12 ≃ V := Equiv.ofBijective (fun j : Fin 12 => Lall[j.val]'(by omega)) (by
    have hinj : Function.Injective (fun j : Fin 12 => Lall[j.val]'(by omega)) := fun a b hab =>
      Fin.ext ((List.Nodup.getElem_inj_iff hLnod).mp hab)
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
  -- Indexing helpers for vmap on the 4 parts P0, P1, P2, P3
  have hv_c : ∀ k : Fin 4, vmap ⟨k.val, by omega⟩ = g k := by
    intro k; fin_cases k <;> rfl
  have hv_P0 : ∀ (w : Fin 12) (h1 : 4 ≤ w.val) (h2 : w.val < 4 + P0.card),
      vmap w = L0[w.val - 4]'(by rw [hl0]; omega) := by
    intro w h1 h2
    have hwlt : w.val < Lall.length := hLlen.symm ▸ w.isLt
    change ((((Lc ++ L0) ++ L1) ++ L2) ++ L3)[w.val]'hwlt = _
    rw [List.getElem_append_left (by simp [Lc, hl0, hl1, hl2, hP1c, hP2c]; omega),
        List.getElem_append_left (by simp [Lc, hl0, hl1, hP1c]; omega),
        List.getElem_append_left (by simp [Lc, hl0]; omega),
        List.getElem_append_right (by simp [Lc]; omega)]
    rfl
  have hv_P1 : ∀ (w : Fin 12) (h1 : 4 + P0.card ≤ w.val) (h2 : w.val < 7),
      vmap w = L1[w.val - (4 + P0.card)]'(by rw [hl1, hP1c]; omega) := by
    intro w h1 h2
    have hwlt : w.val < Lall.length := hLlen.symm ▸ w.isLt
    change ((((Lc ++ L0) ++ L1) ++ L2) ++ L3)[w.val]'hwlt = _
    rw [List.getElem_append_left (by simp [Lc, hl0, hl1, hl2, hP1c, hP2c]; omega),
        List.getElem_append_left (by simp [Lc, hl0, hl1, hP1c]; omega),
        List.getElem_append_right (by simp [Lc, hl0]; omega)]
    congr 1; simp [Lc, hl0]; omega
  have hv_P2 : ∀ (w : Fin 12) (h1 : 7 ≤ w.val) (h2 : w.val < 10 - P0.card),
      vmap w = L2[w.val - 7]'(by rw [hl2, hP2c]; omega) := by
    intro w h1 h2
    have hwlt : w.val < Lall.length := hLlen.symm ▸ w.isLt
    change ((((Lc ++ L0) ++ L1) ++ L2) ++ L3)[w.val]'hwlt = _
    rw [List.getElem_append_left (by simp [Lc, hl0, hl1, hl2, hP1c, hP2c]; omega),
        List.getElem_append_right (by simp [Lc, hl0, hl1, hP1c]; omega)]
    congr 1; simp [Lc, hl0, hl1, hP1c]; omega
  have hv_P3 : ∀ (w : Fin 12) (h1 : 10 - P0.card ≤ w.val),
      vmap w = L3[w.val - (10 - P0.card)]'(by have := w.isLt; rw [hl3, hP3c]; omega) := by
    intro w h1
    have hwlt : w.val < Lall.length := hLlen.symm ▸ w.isLt
    change ((((Lc ++ L0) ++ L1) ++ L2) ++ L3)[w.val]'hwlt = _
    rw [List.getElem_append_right (by simp [Lc, hl0, hl1, hl2, hP1c, hP2c]; omega)]
    congr 1; simp [Lc, hl0, hl1, hl2, hP1c, hP2c]; omega
  refine ⟨vmap, hv_c, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hw46 : 4 ≤ w.val ∧ w.val < 7 := by
      have : ∀ x : Fin 12, (0x70 : Nat).testBit x.val = decide (4 ≤ x.val ∧ x.val < 7) := by decide
      rw [this w] at hw; exact of_decide_eq_true hw
    rw [show vmap 0 = g 0 from hv_c 0]
    by_cases hlt : w.val < 4 + P0.card
    · rw [hv_P0 w hw46.1 hlt]
      exact mem_nb.mp (mem_inter.mp (mem_inter.mp ((hm0 _).mp (List.getElem_mem _))).1).1
    · rw [hv_P1 w (by omega) hw46.2]
      exact mem_nb.mp (mem_inter.mp (mem_sdiff.mp ((hm1 _).mp (List.getElem_mem _))).1).1
  · intro w hw
    dsimp only [pat, mkPatFromCounts] at hw
    rw [Nat.testBit_or, testBit_rangeMask, testBit_rangeMask, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hw
    rw [show vmap 2 = g 2 from hv_c 2]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hv_P0 w h1 h2]
      exact mem_nb.mp (mem_inter.mp (mem_inter.mp ((hm0 _).mp (List.getElem_mem _))).2).1
    · rw [hv_P2 w h1 (by omega)]
      exact mem_nb.mp (mem_inter.mp (mem_sdiff.mp ((hm2 _).mp (List.getElem_mem _))).1).1
  · intro w hw
    dsimp only [pat, mkPatFromCounts] at hw
    simp only [Nat.testBit_or, testBit_rangeMask, Bool.or_eq_true, decide_eq_true_eq] at hw
    rw [show vmap 1 = g 1 from hv_c 1]
    have hP0_b : (cnt P0).1 + (cnt P0).2.1 ≤ P0.card := by
      have hd : Disjoint (P0 ∩ (B1 ∩ B3)) (P0 ∩ (B1 \ B3)) := disjoint_left.mpr fun x h0 h1 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h0).2).2
      have hle := card_le_card (union_subset (inter_subset_left (s₁ := P0) (s₂ := B1 ∩ B3)) (inter_subset_left (s₁ := P0) (s₂ := B1 \ B3)))
      rw [card_union_of_disjoint hd] at hle; exact hle
    have hP1_b : (cnt P1).1 + (cnt P1).2.1 ≤ P1.card := by
      have hd : Disjoint (P1 ∩ (B1 ∩ B3)) (P1 ∩ (B1 \ B3)) := disjoint_left.mpr fun x h0 h1 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h0).2).2
      have hle := card_le_card (union_subset (inter_subset_left (s₁ := P1) (s₂ := B1 ∩ B3)) (inter_subset_left (s₁ := P1) (s₂ := B1 \ B3)))
      rw [card_union_of_disjoint hd] at hle; exact hle
    have hP2_b : (cnt P2).1 + (cnt P2).2.1 ≤ P2.card := by
      have hd : Disjoint (P2 ∩ (B1 ∩ B3)) (P2 ∩ (B1 \ B3)) := disjoint_left.mpr fun x h0 h1 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h0).2).2
      have hle := card_le_card (union_subset (inter_subset_left (s₁ := P2) (s₂ := B1 ∩ B3)) (inter_subset_left (s₁ := P2) (s₂ := B1 \ B3)))
      rw [card_union_of_disjoint hd] at hle; exact hle
    rcases hw with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · rw [hv_P0 w h1 (by omega)]
      exact mem_nb.mp (mem_inter.mp (hb1_0 _ (by omega) (by omega))).1
    · rw [hv_P1 w h1 (by omega)]
      exact mem_nb.mp (mem_inter.mp (hb1_1 _ (by omega) (by omega))).1
    · rw [hv_P2 w h1 (by omega)]
      exact mem_nb.mp (mem_inter.mp (hb1_2 _ (by omega) (by omega))).1
    · rw [hv_P3 w h1]
      exact mem_nb.mp (mem_inter.mp (hb1_3 _ (by have := w.isLt; omega) (by omega))).1
  · intro w hw
    dsimp only [pat, mkPatFromCounts] at hw
    simp only [Nat.testBit_or, testBit_rangeMask, Bool.or_eq_true, decide_eq_true_eq] at hw
    rw [show vmap 3 = g 3 from hv_c 3]
    have hcnt_le : ∀ P : B, (cnt P).1 + (cnt P).2.1 + (cnt P).2.2 ≤ P.card := by
      intro P
      have d01 : Disjoint (P ∩ (B1 ∩ B3)) (P ∩ (B1 \ B3)) := disjoint_left.mpr fun x h0 h1 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h0).2).2
      have d02 : Disjoint (P ∩ (B1 ∩ B3)) (P ∩ (B3 \ B1)) := disjoint_left.mpr fun x h0 h2 =>
        (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp (mem_inter.mp h0).2).1
      have d12 : Disjoint (P ∩ (B1 \ B3)) (P ∩ (B3 \ B1)) := disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_sdiff.mp (mem_inter.mp h1).2).1
      have hle := card_le_card (union_subset
      (union_subset (inter_subset_left (s₁ := P) (s₂ := B1 ∩ B3)) (inter_subset_left (s₁ := P) (s₂ := B1 \ B3)))
      (inter_subset_left (s₁ := P) (s₂ := B3 \ B1)))
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d02, d12⟩), card_union_of_disjoint d01] at hle
      exact hle
    have h0b := hcnt_le P0; have h1b := hcnt_le P1; have h2b := hcnt_le P2; have h3b := hcnt_le P3
    rcases hw with ((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · rw [hv_P0 w h1 (by omega)]; exact mem_nb.mp (mem_inter.mp (hb3_0 _ (by omega) (Or.inl (by omega)))).1
    · rw [hv_P0 w (by omega) (by omega)]; exact mem_nb.mp (mem_inter.mp (hb3_0 _ (by omega) (Or.inr ⟨by omega, by omega⟩))).1
    · rw [hv_P1 w h1 (by omega)]; exact mem_nb.mp (mem_inter.mp (hb3_1 _ (by omega) (Or.inl (by omega)))).1
    · rw [hv_P1 w (by omega) (by omega)]; exact mem_nb.mp (mem_inter.mp (hb3_1 _ (by omega) (Or.inr ⟨by omega, by omega⟩))).1
    · rw [hv_P2 w h1 (by omega)]; exact mem_nb.mp (mem_inter.mp (hb3_2 _ (by omega) (Or.inl (by omega)))).1
    · rw [hv_P2 w (by omega) (by omega)]; exact mem_nb.mp (mem_inter.mp (hb3_2 _ (by omega) (Or.inr ⟨by omega, by omega⟩))).1
    · rw [hv_P3 w h1]; exact mem_nb.mp (mem_inter.mp (hb3_3 _ (by have := w.isLt; omega) (Or.inl (by omega)))).1
    · rw [hv_P3 w (by omega)]; exact mem_nb.mp (mem_inter.mp (hb3_3 _ (by have := w.isLt; omega) (Or.inr ⟨by omega, by omega⟩))).1

set_option maxHeartbeats 800000 in
-- Final theorem: if both batches pass checkBatch, NO chordless C_4 exists in S_5!
theorem no_c4_of_batches {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign}
    (hA : Valid c A) (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D) (hr5 : ∀ x, rdeg M A x ≤ 5)
    (hLo : ∃ cLo, checkBatch patsLo cLo = true)
    (hHi : ∃ cHi, checkBatch patsHi cHi = true)
    (f : Fin 4 → V) (hC : IsChordlessCycle M A 4 f) : False := by
  have hmin : ∀ D, Valid c D → phi M A ≤ phi M D := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  -- Step 1: Every pat ∈ allPats has a valid PatCert!
  have hall_certs : ∀ pat ∈ allPats, ∃ pc, checkPat pat pc = true := by
    obtain ⟨cLo, hcLo⟩ := hLo
    obtain ⟨cHi, hcHi⟩ := hHi
    have hbatch : ∀ pats certs, checkBatch pats certs = true → ∀ pat ∈ pats, ∃ pc, checkPat pat pc = true := by
      intro pats certs hcb pat hpat
      unfold checkBatch at hcb
      rw [Bool.and_eq_true, beq_iff_eq] at hcb
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hpat
      have hidx2 : idx < certs.length := by omega
      have hzm : (pats[idx], certs[idx]) ∈ pats.zip certs := by
        rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx, hidx2], by simp⟩
      exact ⟨certs[idx], List.all_eq_true.mp hcb.2 _ hzm⟩
    intro pat hpat
    unfold allPats at hpat
    rcases List.mem_append.mp hpat with h1 | h2
    · exact hbatch patsLo cLo hcLo pat h1
    · exact hbatch patsHi cHi hcHi pat h2
  -- Step 2: Rotate f by 0 or 1 so that |used(g 0)| = 4 AND used(g 0) = used(g 2)!
  have hex_rot : ∃ g : Fin 4 → V, IsChordlessCycle M A 4 g ∧
      (used c A (g 0)).card = 4 ∧ used c A (g 0) = used c A (g 2) := by
    have hcard_u : ∀ k : Fin 4, (used c A (f k)).card = 3 ∨ (used c A (f k)).card = 4 := by
      intro k
      have hle4 : (used c A (f k)).card ≤ 4 := by
        have := rdeg_add_used_le_nine hM hd hc hA (f k); have := hC.2.2.1 k; omega
      let k1 : Fin 4 := ⟨(k.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      have hle4' : (used c A (f k1)).card ≤ 4 := by
        have := rdeg_add_used_le_nine hM hd hc hA (f k1); have := hC.2.2.1 k1; omega
      have hna := no_add hA hmin ((hC.2.2.2 k k1).mpr (Or.inl rfl))
      have h7 : 7 ≤ (used c A (f k)).card + (used c A (f k1)).card := by
        have := card_union_le (used c A (f k)) (used c A (f k1))
        rw [hna, card_univ, Fintype.card_fin] at this; exact this
      omega
    have hrot_cyc : IsChordlessCycle M A 4 (fun k : Fin 4 => f ⟨(k.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
      refine ⟨by omega, ?_, fun k => hC.2.2.1 _, fun j k => ?_⟩
      · intro a b hab; have h := congrArg Fin.val (hC.2.1 hab)
        fin_cases a <;> fin_cases b <;> simp at h ⊢
      · rw [hC.2.2.2]; fin_cases j <;> fin_cases k <;> decide
    -- Notice: for ANY opposite pair {a, a+2}, F(a) ∪ F(a+2) ⊆ used(a+1) (card ≤ 4) and F(a) ∪ F(a+2) ⊆ used(a+3)!
    -- If |used(0)| = 4 and |used(2)| = 4: either F(0) = F(2) (done with f!), OR |F(0) ∪ F(2)| ≥ 4, forcing
    -- used(1) = F(0) ∪ F(2) = used(3) of card 4 (done with rotated f!)
    -- If |used(0)| = 3 or |used(2)| = 3: then BOTH |used(1)| = 4 and |used(3)| = 4 AND F(0) (or F(2)) of card 4
    -- forces used(1) = F(0) = used(3) (or used(1) = F(2) = used(3))! Done with rotated f!
    let FF0 := (univ : Finset I) \ used c A (f 0)
    let FF2 := (univ : Finset I) \ used c A (f 2)
    by_cases h04 : (used c A (f 0)).card = 4 ∧ (used c A (f 2)).card = 4
    · by_cases heq02 : used c A (f 0) = used c A (f 2)
      · exact ⟨f, hC, h04.1, heq02⟩
      · have hF0_sub1 : FF0 ⊆ used c A (f 1) := fun i hi =>
          (mem_union.mp (no_add hA hmin ((hC.2.2.2 0 1).mpr (Or.inl rfl)) ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
        have hF2_sub1 : FF2 ⊆ used c A (f 1) := fun i hi =>
          (mem_union.mp (no_add hA hmin ((hC.2.2.2 1 2).mpr (Or.inl rfl)) ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
        have hF0_sub3 : FF0 ⊆ used c A (f 3) := fun i hi =>
          (mem_union.mp (no_add hA hmin ((hC.2.2.2 0 3).mpr (Or.inr rfl)) ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
        have hF2_sub3 : FF2 ⊆ used c A (f 3) := fun i hi =>
          (mem_union.mp (no_add hA hmin ((hC.2.2.2 2 3).mpr (Or.inl rfl)) ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
        have hF0_c : FF0.card = 3 := by
          have h := card_sdiff_of_subset (subset_univ (used c A (f 0))); change FF0.card = _ at h
          have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
        have hF2_c : FF2.card = 3 := by
          have h := card_sdiff_of_subset (subset_univ (used c A (f 2))); change FF2.card = _ at h
          have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
        have hFne : FF0 ≠ FF2 := fun h => by
          apply heq02; ext x
          have : x ∈ FF0 ↔ x ∈ FF2 := by rw [h]
          simp only [FF0, FF2, mem_sdiff, mem_univ, true_and] at this; exact not_iff_not.mp this
        have hgt3 : 3 < (FF0 ∪ FF2).card := by
          by_contra! hle
          have e1 : FF0 = FF0 ∪ FF2 := eq_of_subset_of_card_le subset_union_left (by omega)
          have e2 : FF2 = FF0 ∪ FF2 := eq_of_subset_of_card_le subset_union_right (by omega)
          exact hFne (e1.trans e2.symm)
        have hu1_le4 : (used c A (f 1)).card ≤ 4 := by
          have := rdeg_add_used_le_nine hM hd hc hA (f 1); have := hC.2.2.1 1; omega
        have hu3_le4 : (used c A (f 3)).card ≤ 4 := by
          have := rdeg_add_used_le_nine hM hd hc hA (f 3); have := hC.2.2.1 3; omega
        have hle1 := card_le_card (union_subset hF0_sub1 hF2_sub1)
        refine ⟨fun k => f ⟨(k.val + 1) % 4, Nat.mod_lt _ (by omega)⟩, hrot_cyc, ?_, ?_⟩
        · change (used c A (f 1)).card = 4; omega
        · change used c A (f 1) = used c A (f 3)
          have e1 : FF0 ∪ FF2 = used c A (f 1) := eq_of_subset_of_card_le (union_subset hF0_sub1 hF2_sub1) (by omega)
          have e3 : FF0 ∪ FF2 = used c A (f 3) := eq_of_subset_of_card_le (union_subset hF0_sub3 hF2_sub3) (by omega)
          exact e1.symm.trans e3
    · have h3_02 : (used c A (f 0)).card = 3 ∨ (used c A (f 2)).card = 3 := by
        have := hcard_u 0; have := hcard_u 2; omega
      have hu1_le4 : (used c A (f 1)).card ≤ 4 := by
        have := rdeg_add_used_le_nine hM hd hc hA (f 1); have := hC.2.2.1 1; omega
      have hu3_le4 : (used c A (f 3)).card ≤ 4 := by
        have := rdeg_add_used_le_nine hM hd hc hA (f 3); have := hC.2.2.1 3; omega
      refine ⟨fun k => f ⟨(k.val + 1) % 4, Nat.mod_lt _ (by omega)⟩, hrot_cyc, ?_, ?_⟩
      · change (used c A (f 1)).card = 4
        rcases h3_02 with h03 | h23
        · have hF0_sub1 : FF0 ⊆ used c A (f 1) := fun i hi =>
            (mem_union.mp (no_add hA hmin ((hC.2.2.2 0 1).mpr (Or.inl rfl)) ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
          have hF0_c : FF0.card = 4 := by
            have h := card_sdiff_of_subset (subset_univ (used c A (f 0))); change FF0.card = _ at h
            have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
          have := card_le_card hF0_sub1; omega
        · have hF2_sub1 : FF2 ⊆ used c A (f 1) := fun i hi =>
            (mem_union.mp (no_add hA hmin ((hC.2.2.2 1 2).mpr (Or.inl rfl)) ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
          have hF2_c : FF2.card = 4 := by
            have h := card_sdiff_of_subset (subset_univ (used c A (f 2))); change FF2.card = _ at h
            have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
          have := card_le_card hF2_sub1; omega
      · change used c A (f 1) = used c A (f 3)
        rcases h3_02 with h03 | h23
        · have hF0_sub1 : FF0 ⊆ used c A (f 1) := fun i hi =>
            (mem_union.mp (no_add hA hmin ((hC.2.2.2 0 1).mpr (Or.inl rfl)) ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
          have hF0_sub3 : FF0 ⊆ used c A (f 3) := fun i hi =>
            (mem_union.mp (no_add hA hmin ((hC.2.2.2 0 3).mpr (Or.inr rfl)) ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
          have hF0_c : FF0.card = 4 := by
            have h := card_sdiff_of_subset (subset_univ (used c A (f 0))); change FF0.card = _ at h
            have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
          exact (eq_of_subset_of_card_le hF0_sub1 (by omega)).symm.trans (eq_of_subset_of_card_le hF0_sub3 (by omega))
        · have hF2_sub1 : FF2 ⊆ used c A (f 1) := fun i hi =>
            (mem_union.mp (no_add hA hmin ((hC.2.2.2 1 2).mpr (Or.inl rfl)) ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
          have hF2_sub3 : FF2 ⊆ used c A (f 3) := fun i hi =>
            (mem_union.mp (no_add hA hmin ((hC.2.2.2 2 3).mpr (Or.inl rfl)) ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
          have hF2_c : FF2.card = 4 := by
            have h := card_sdiff_of_subset (subset_univ (used c A (f 2))); change FF2.card = _ at h
            have : (univ : Finset I).card = 7 := card_univ.trans (Fintype.card_fin 7); omega
          exact (eq_of_subset_of_card_le hF2_sub1 (by omega)).symm.trans (eq_of_subset_of_card_le hF2_sub3 (by omega))
  obtain ⟨g, hgC, hg0_card, hg02_eq⟩ := hex_rot
  -- Step 3: Compute counts for g, apply allCountTuplesCovered_true to pick the right Klein-4 symmetry of g!
  let C := (univ : Finset (Fin 4)).image g
  let W := (univ : B) \ C
  let A0 := nb (remaining M A) (g 0) ∩ W
  let A2 := nb (remaining M A) (g 2) ∩ W
  let B1 := nb (remaining M A) (g 1) ∩ W
  let B3 := nb (remaining M A) (g 3) ∩ W
  let P0 := A0 ∩ A2
  let P1 := A0 \ A2
  let P2 := A2 \ A0
  let P3 := W \ (A0 ∪ A2)
  let cnt (P : B) : Nat × Nat × Nat := ((P ∩ (B1 ∩ B3)).card, (P ∩ (B1 \ B3)).card, (P ∩ (B3 \ B1)).card)
  let ov02 := P0.card
  let c0 := cnt P0; let c1 := cnt P1; let c2 := cnt P2; let c3 := cnt P3
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hdeg3 : ∀ k : Fin 4, (nb (remaining M A) (g k) ∩ W).card = 3 := by
    intro k
    have htot : (nb (remaining M A) (g k)).card = 5 := by rw [nb_card hrem2, ← rdeg, hgC.2.2.1 k]
    have hdisj : Disjoint (nb (remaining M A) (g k) ∩ C) (nb (remaining M A) (g k) ∩ W) :=
      disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (mem_inter.mp hx2).2).2 (mem_inter.mp hx1).2
    have hun : (nb (remaining M A) (g k) ∩ C) ∪ (nb (remaining M A) (g k) ∩ W) = nb (remaining M A) (g k) := by
      ext x; simp only [W, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hxC : x ∈ C; exact Or.inl ⟨h, hxC⟩; exact Or.inr ⟨h, hxC⟩
    have hadd := card_union_of_disjoint hdisj
    rw [hun, htot, rem_deg_in_cycle hgC k] at hadd; omega
  have hA0c : A0.card = 3 := hdeg3 0
  have hA2c : A2.card = 3 := hdeg3 2
  have hB1c : B1.card = 3 := hdeg3 1
  have hB3c : B3.card = 3 := hdeg3 3
  have hWc : W.card = 8 := by
    have hC4 : C.card = 4 := by rw [card_image_of_injective _ hgC.2.1, card_univ, Fintype.card_fin]
    have h := card_sdiff_of_subset (subset_univ C)
    have h12 : (univ : B).card = 12 := by simp
    change W.card = _ at h; omega
  have hov_le : ov02 ≤ 3 := (card_le_card inter_subset_left).trans (by omega)
  have hP1c : P1.card = 3 - ov02 := by
    have := card_sdiff_add_card_inter A0 A2; change P1.card + ov02 = A0.card at this; omega
  have hP2c : P2.card = 3 - ov02 := by
    have := card_sdiff_add_card_inter A2 A0; rw [inter_comm] at this; change P2.card + ov02 = A2.card at this; omega
  have hP3c : P3.card = 2 + ov02 := by
    have hsub : A0 ∪ A2 ⊆ W := union_subset inter_subset_right inter_subset_right
    have hu : (A0 ∪ A2).card = 6 - ov02 := by
      have := card_union_add_card_inter A0 A2; change (A0 ∪ A2).card + ov02 = A0.card + A2.card at this; omega
    have := card_sdiff_of_subset hsub; change P3.card = W.card - (A0 ∪ A2).card at this; omega
  have hcnt_le : ∀ P : B, (cnt P).1 + (cnt P).2.1 + (cnt P).2.2 ≤ P.card := by
    intro P
    have d01 : Disjoint (P ∩ (B1 ∩ B3)) (P ∩ (B1 \ B3)) := disjoint_left.mpr fun x h0 h1 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h0).2).2
    have d02 : Disjoint (P ∩ (B1 ∩ B3)) (P ∩ (B3 \ B1)) := disjoint_left.mpr fun x h0 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp (mem_inter.mp h0).2).1
    have d12 : Disjoint (P ∩ (B1 \ B3)) (P ∩ (B3 \ B1)) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_sdiff.mp (mem_inter.mp h1).2).1
    have hle := card_le_card (union_subset
      (union_subset (inter_subset_left (s₁ := P) (s₂ := B1 ∩ B3)) (inter_subset_left (s₁ := P) (s₂ := B1 \ B3)))
      (inter_subset_left (s₁ := P) (s₂ := B3 \ B1)))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d02, d12⟩), card_union_of_disjoint d01] at hle
    exact hle
  -- Partition of W into P0, P1, P2, P3 gives sums of B1 and B3 counts equal to 3!
  have hsum_part : ∀ S_sub : B, S_sub ⊆ W →
      (P0 ∩ S_sub).card + (P1 ∩ S_sub).card + (P2 ∩ S_sub).card + (P3 ∩ S_sub).card = S_sub.card := by
    intro S_sub hsub
    have d01 : Disjoint (P0 ∩ S_sub) (P1 ∩ S_sub) := disjoint_left.mpr fun x h0 h1 =>
      (mem_sdiff.mp (mem_inter.mp h1).1).2 (mem_inter.mp (mem_inter.mp h0).1).2
    have d02 : Disjoint (P0 ∩ S_sub) (P2 ∩ S_sub) := disjoint_left.mpr fun x h0 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp (mem_inter.mp h0).1).1
    have d12 : Disjoint (P1 ∩ S_sub) (P2 ∩ S_sub) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_sdiff.mp (mem_inter.mp h1).1).1
    have d03 : Disjoint (P0 ∩ S_sub) (P3 ∩ S_sub) := disjoint_left.mpr fun x h0 h3 =>
      (mem_sdiff.mp (mem_inter.mp h3).1).2 (mem_union_left _ (mem_inter.mp (mem_inter.mp h0).1).1)
    have d13 : Disjoint (P1 ∩ S_sub) (P3 ∩ S_sub) := disjoint_left.mpr fun x h1 h3 =>
      (mem_sdiff.mp (mem_inter.mp h3).1).2 (mem_union_left _ (mem_sdiff.mp (mem_inter.mp h1).1).1)
    have d23 : Disjoint (P2 ∩ S_sub) (P3 ∩ S_sub) := disjoint_left.mpr fun x h2 h3 =>
      (mem_sdiff.mp (mem_inter.mp h3).1).2 (mem_union_right _ (mem_sdiff.mp (mem_inter.mp h2).1).1)
    have hun : (P0 ∩ S_sub) ∪ (P1 ∩ S_sub) ∪ (P2 ∩ S_sub) ∪ (P3 ∩ S_sub) = S_sub := by
      ext x; simp only [P0, P1, P2, P3, mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (((h | h) | h) | h) <;> exact h.2
      · intro hx; have hxW := hsub hx
        by_cases h0 : x ∈ A0 <;> by_cases h2 : x ∈ A2
        · exact Or.inl (Or.inl (Or.inl ⟨⟨h0, h2⟩, hx⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨h0, h2⟩, hx⟩))
        · exact Or.inl (Or.inr ⟨⟨h2, h0⟩, hx⟩)
        · exact Or.inr ⟨⟨hxW, fun h => h.elim h0 h2⟩, hx⟩
    symm
    calc S_sub.card = ((P0 ∩ S_sub) ∪ (P1 ∩ S_sub) ∪ (P2 ∩ S_sub) ∪ (P3 ∩ S_sub)).card := congrArg Finset.card hun.symm
      _ = (P0 ∩ S_sub).card + (P1 ∩ S_sub).card + (P2 ∩ S_sub).card + (P3 ∩ S_sub).card := by
        rw [card_union_of_disjoint (by simp [disjoint_union_left, d03, d13, d23]),
            card_union_of_disjoint (by simp [disjoint_union_left, d02, d12]),
            card_union_of_disjoint d01]
  have hB1_split : ∀ P : B, (cnt P).1 + (cnt P).2.1 = (P ∩ B1).card := by
    intro P
    have hd : Disjoint (P ∩ (B1 ∩ B3)) (P ∩ (B1 \ B3)) := disjoint_left.mpr fun x h0 h1 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h0).2).2
    have hu : (P ∩ (B1 ∩ B3)) ∪ (P ∩ (B1 \ B3)) = P ∩ B1 := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (⟨hP, h1, _⟩ | ⟨hP, h1, _⟩) <;> exact ⟨hP, h1⟩
      · rintro ⟨hP, h1⟩; by_cases h3 : x ∈ B3; exact Or.inl ⟨hP, h1, h3⟩; exact Or.inr ⟨hP, h1, h3⟩
    rw [← hu, card_union_of_disjoint hd]
  have hB3_split : ∀ P : B, (cnt P).1 + (cnt P).2.2 = (P ∩ B3).card := by
    intro P
    have hd : Disjoint (P ∩ (B1 ∩ B3)) (P ∩ (B3 \ B1)) := disjoint_left.mpr fun x h0 h1 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h0).2).1
    have hu : (P ∩ (B1 ∩ B3)) ∪ (P ∩ (B3 \ B1)) = P ∩ B3 := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (⟨hP, _, h3⟩ | ⟨hP, h3, _⟩) <;> exact ⟨hP, h3⟩
      · rintro ⟨hP, h3⟩; by_cases h1 : x ∈ B1; exact Or.inl ⟨hP, h1, h3⟩; exact Or.inr ⟨hP, h3, h1⟩
    rw [← hu, card_union_of_disjoint hd]
  have hsumB1 : c0.1 + c0.2.1 + c1.1 + c1.2.1 + c2.1 + c2.2.1 + c3.1 + c3.2.1 = 3 := by
    have s := hsum_part B1 inter_subset_right
    have e0 : c0.1 + c0.2.1 = (P0 ∩ B1).card := hB1_split P0
    have e1 : c1.1 + c1.2.1 = (P1 ∩ B1).card := hB1_split P1
    have e2 : c2.1 + c2.2.1 = (P2 ∩ B1).card := hB1_split P2
    have e3 : c3.1 + c3.2.1 = (P3 ∩ B1).card := hB1_split P3
    omega
  have hsumB3 : c0.1 + c0.2.2 + c1.1 + c1.2.2 + c2.1 + c2.2.2 + c3.1 + c3.2.2 = 3 := by
    have s := hsum_part B3 inter_subset_right
    have e0 : c0.1 + c0.2.2 = (P0 ∩ B3).card := hB3_split P0
    have e1 : c1.1 + c1.2.2 = (P1 ∩ B3).card := hB3_split P1
    have e2 : c2.1 + c2.2.2 = (P2 ∩ B3).card := hB3_split P2
    have e3 : c3.1 + c3.2.2 = (P3 ∩ B3).card := hB3_split P3
    omega
  -- Instantiate allCountTuplesCovered_true!
  have hcov : mkPatFromCounts ov02 c0 c1 c2 c3 ∈ allPats ∨
      mkPatFromCounts ov02 (c0.1, c0.2.2, c0.2.1) (c1.1, c1.2.2, c1.2.1) (c2.1, c2.2.2, c2.2.1) (c3.1, c3.2.2, c3.2.1) ∈ allPats ∨
      mkPatFromCounts ov02 c0 c2 c1 c3 ∈ allPats ∨
      mkPatFromCounts ov02 (c0.1, c0.2.2, c0.2.1) (c2.1, c2.2.2, c2.2.1) (c1.1, c1.2.2, c1.2.1) (c3.1, c3.2.2, c3.2.1) ∈ allPats := by
    have hall := allCountTuplesCovered_true
    unfold allCountTuplesCovered at hall
    have h0 := List.all_eq_true.mp hall ov02 (List.mem_range.mpr (by omega))
    have hc0_le : c0.1 + c0.2.1 + c0.2.2 ≤ ov02 := hcnt_le P0
    have hc1_le : c1.1 + c1.2.1 + c1.2.2 ≤ 3 - ov02 := by have := hcnt_le P1; change c1.1 + c1.2.1 + c1.2.2 ≤ P1.card at this; omega
    have hc2_le : c2.1 + c2.2.1 + c2.2.2 ≤ 3 - ov02 := by have := hcnt_le P2; change c2.1 + c2.2.1 + c2.2.2 ≤ P2.card at this; omega
    have hc3_le : c3.1 + c3.2.1 + c3.2.2 ≤ 2 + ov02 := by have := hcnt_le P3; change c3.1 + c3.2.1 + c3.2.2 ≤ P3.card at this; omega
    have h1 := List.all_eq_true.mp h0 c0 (mem_enumTriples hc0_le)
    have h2 := List.all_eq_true.mp h1 c1 (mem_enumTriples hc1_le)
    have hlt1 : (decide (c0.1 + c0.2.1 + c1.1 + c1.2.1 > 3) || decide (c0.1 + c0.2.2 + c1.1 + c1.2.2 > 3)) = false := by
      simp [show ¬ (c0.1 + c0.2.1 + c1.1 + c1.2.1 > 3) by omega, show ¬ (c0.1 + c0.2.2 + c1.1 + c1.2.2 > 3) by omega]
    simp only [hlt1, Bool.false_eq_true, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 c2 (mem_enumTriples hc2_le)
    have hlt2 : (decide (c0.1 + c0.2.1 + c1.1 + c1.2.1 + c2.1 + c2.2.1 > 3) ||
        decide (c0.1 + c0.2.2 + c1.1 + c1.2.2 + c2.1 + c2.2.2 > 3)) = false := by
      simp [show ¬ (c0.1 + c0.2.1 + c1.1 + c1.2.1 + c2.1 + c2.2.1 > 3) by omega,
            show ¬ (c0.1 + c0.2.2 + c1.1 + c1.2.2 + c2.1 + c2.2.2 > 3) by omega]
    simp only [hlt2, Bool.false_eq_true, ↓reduceIte] at h3
    have h4 := List.all_eq_true.mp h3 c3.1 (List.mem_range.mpr (by omega))
    have hlt3 : (decide (c3.1 > 3 - (c0.1 + c0.2.1 + c1.1 + c1.2.1 + c2.1 + c2.2.1)) ||
        decide (c3.1 > 3 - (c0.1 + c0.2.2 + c1.1 + c1.2.2 + c2.1 + c2.2.2)) ||
        decide ((3 - (c0.1 + c0.2.1 + c1.1 + c1.2.1 + c2.1 + c2.2.1)) +
                (3 - (c0.1 + c0.2.2 + c1.1 + c1.2.2 + c2.1 + c2.2.2)) - c3.1 > 2 + ov02)) = false := by
      simp [show ¬ (c3.1 > 3 - (c0.1 + c0.2.1 + c1.1 + c1.2.1 + c2.1 + c2.2.1)) by omega,
            show ¬ (c3.1 > 3 - (c0.1 + c0.2.2 + c1.1 + c1.2.2 + c2.1 + c2.2.2)) by omega,
            show ¬ ((3 - (c0.1 + c0.2.1 + c1.1 + c1.2.1 + c2.1 + c2.2.1)) +
                    (3 - (c0.1 + c0.2.2 + c1.1 + c1.2.2 + c2.1 + c2.2.2)) - c3.1 > 2 + ov02) by omega]
    simp only [hlt3, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h4
    have h3a : 3 - (c0.1 + c0.2.1 + c1.1 + c1.2.1 + c2.1 + c2.2.1) - c3.1 = c3.2.1 := by omega
    have h3b : 3 - (c0.1 + c0.2.2 + c1.1 + c1.2.2 + c2.1 + c2.2.2) - c3.1 = c3.2.2 := by omega
    have hc3_eq : (c3.1, c3.2.1, c3.2.2) = c3 := Prod.ext rfl (Prod.ext rfl rfl)
    rw [h3a, h3b] at h4
    rcases h4 with ((h | h) | h) | h
    · exact Or.inl (hc3_eq ▸ mem_allPats_of_has h)
    · exact Or.inr (Or.inl (mem_allPats_of_has h))
    · exact Or.inr (Or.inr (Or.inl (hc3_eq ▸ mem_allPats_of_has h)))
    · exact Or.inr (Or.inr (Or.inr (mem_allPats_of_has h)))
  -- Helper: close once we have an oriented g' whose pattern is in allPats!
  have closeG : ∀ (g' : Fin 4 → V), IsChordlessCycle M A 4 g' →
      (used c A (g' 0)).card = 4 → used c A (g' 0) = used c A (g' 2) →
      (let C' := (univ : Finset (Fin 4)).image g'
       let W' := (univ : B) \ C'
       let A0' := nb (remaining M A) (g' 0) ∩ W'
       let A2' := nb (remaining M A) (g' 2) ∩ W'
       let B1' := nb (remaining M A) (g' 1) ∩ W'
       let B3' := nb (remaining M A) (g' 3) ∩ W'
       let P0' := A0' ∩ A2'; let P1' := A0' \ A2'; let P2' := A2' \ A0'; let P3' := W' \ (A0' ∪ A2')
       let cnt' (P : B) := ((P ∩ (B1' ∩ B3')).card, (P ∩ (B1' \ B3')).card, (P ∩ (B3' \ B1')).card)
       mkPatFromCounts P0'.card (cnt' P0') (cnt' P1') (cnt' P2') (cnt' P3') ∈ allPats) → False := by
    intro g' hg' hu0' hu02' hmem'
    obtain ⟨vmap, hvc, ha0, ha2, hb1, hb3⟩ := exists_vmap_for_counts hg'
    obtain ⟨pc, hpc⟩ := hall_certs _ hmem'
    have hC' : IsChordlessCycle M A 4 (fun k => vmap ⟨k.val, by omega⟩) := by
      have heq : (fun k : Fin 4 => vmap ⟨k.val, by omega⟩) = g' := funext hvc
      rw [heq]; exact hg'
    exact checkPat_sound hM hd hc hA hmin2 hr5 hC' ha0 ha2 hb1 hb3
      (by rw [show vmap 0 = g' 0 from hvc 0]; exact hu0')
      (by rw [show vmap 0 = g' 0 from hvc 0, show vmap 2 = g' 2 from hvc 2]; exact hu02') hpc
  -- Dispatch on the 4 Klein-four symmetries!
  have hsym_cyc : ∀ (π : Fin 4 ≃ Fin 4),
      (∀ j k : Fin 4, ((π j).val + 1) % 4 = (π k).val ∨ ((π k).val + 1) % 4 = (π j).val ↔
        (j.val + 1) % 4 = k.val ∨ (k.val + 1) % 4 = j.val) →
      IsChordlessCycle M A 4 (g ∘ π) := fun π hπ =>
    ⟨by omega, hgC.2.1.comp π.injective, fun k => hgC.2.2.1 (π k),
     fun j k => (hgC.2.2.2 (π j) (π k)).trans (hπ j k)⟩
  rcases hcov with h0 | hB | hA' | hAB
  · exact closeG g hgC hg0_card hg02_eq h0
  · -- swB: swap 1 ↔ 3
    let πB : Fin 4 ≃ Fin 4 := Equiv.swap 1 3
    have hC_B : IsChordlessCycle M A 4 (g ∘ πB) := hsym_cyc πB (by decide)
    have hImg : (univ : Finset (Fin 4)).image (g ∘ πB) = C := by
      ext x; simp only [C, mem_image, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨k, hk⟩ => ⟨πB k, hk⟩, fun ⟨k, hk⟩ => ⟨πB.symm k, by simpa using hk⟩⟩
    apply closeG (g ∘ πB) hC_B hg0_card hg02_eq
    dsimp only [Function.comp_apply]
    have h0' : πB 0 = 0 := by decide
    have h1' : πB 1 = 3 := by decide
    have h2' : πB 2 = 2 := by decide
    have h3' : πB 3 = 1 := by decide
    rw [hImg, h0', h1', h2', h3', inter_comm B3 B1]
    exact hB
  · -- swA: swap 0 ↔ 2
    let πA : Fin 4 ≃ Fin 4 := Equiv.swap 0 2
    have hC_A : IsChordlessCycle M A 4 (g ∘ πA) := hsym_cyc πA (by decide)
    have hImg : (univ : Finset (Fin 4)).image (g ∘ πA) = C := by
      ext x; simp only [C, mem_image, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨k, hk⟩ => ⟨πA k, hk⟩, fun ⟨k, hk⟩ => ⟨πA.symm k, by simpa using hk⟩⟩
    have h0' : πA 0 = 2 := by decide
    have h1' : πA 1 = 1 := by decide
    have h2' : πA 2 = 0 := by decide
    have h3' : πA 3 = 3 := by decide
    apply closeG (g ∘ πA) hC_A (by simp [h0', ← hg02_eq, hg0_card]) (by simp [h0', h2', hg02_eq])
    dsimp only [Function.comp_apply]
    rw [hImg, h0', h1', h2', h3', inter_comm A2 A0, union_comm A2 A0]
    exact hA'
  · -- swAB: swap 0 ↔ 2 and 1 ↔ 3
    let πAB : Fin 4 ≃ Fin 4 := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
    have hC_AB : IsChordlessCycle M A 4 (g ∘ πAB) := hsym_cyc πAB (by decide)
    have hImg : (univ : Finset (Fin 4)).image (g ∘ πAB) = C := by
      ext x; simp only [C, mem_image, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨k, hk⟩ => ⟨πAB k, hk⟩, fun ⟨k, hk⟩ => ⟨πAB.symm k, by simpa using hk⟩⟩
    have h0' : πAB 0 = 2 := by decide
    have h1' : πAB 1 = 3 := by decide
    have h2' : πAB 2 = 0 := by decide
    have h3' : πAB 3 = 1 := by decide
    apply closeG (g ∘ πAB) hC_AB (by simp [h0', ← hg02_eq, hg0_card]) (by simp [h0', h2', hg02_eq])
    dsimp only [Function.comp_apply]
    rw [hImg, h0', h1', h2', h3', inter_comm A2 A0, union_comm A2 A0, inter_comm B3 B1]
    exact hAB



end E19H4Absorb7Pd8

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∃ cLo, E19C4Micro.checkBatch E19C4Micro.patsLo cLo = true

def H2 : Prop := ∃ cHi, E19C4Micro.checkBatch E19C4Micro.patsHi cHi = true

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro hLo hHi L M hM hd c hc A hA hmin2 hr5 f hC
  exact E19H4Absorb7Pd8.no_c4_of_batches hM hd hc hA hmin2 hr5 hLo hHi f hC

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
