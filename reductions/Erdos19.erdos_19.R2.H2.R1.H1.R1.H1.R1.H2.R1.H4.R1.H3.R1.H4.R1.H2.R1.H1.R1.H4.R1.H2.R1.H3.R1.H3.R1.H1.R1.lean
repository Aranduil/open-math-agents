import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
/-! Shared certificate kernel, used_cover_mass_R, and absorb_one_block for P4.H3.R1.H3.R1.H1.R1. -/
open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Paint Proper Triples Pairs PairDegree td pd Assign Valid remaining rdeg
  tc ai ac pc used nb S6 e6 phi phi2 balScore cblk csz cover mem_cover_iff
  pair2 ends mem_pair_ne mem_nb nb_card mem_tc mem_pc residual_split used_card d_bound d_bound_quad pd_le_nine
  no_add pair_comm pd_eq_pairDegree free_disj_of_rem swap_rdeg_ge swap_rdeg swap_valid phi_swap_eq
  recolor_used_univ no_two_add_after_drop phi_le_of_phi2_le rebalance_one large_count
  full_partition_of_tight sum_pd_add_6m_6q_le_132 sum_ac_eq_two_mul one_le_quad_card
  sum_rdeg_add_used_le_100 card_D9_le_five
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open Finset

namespace E19K6H1

private def classes (A : Assign) (i : I) : S := (A.filter (fun p => p.2 = i)).image Prod.fst
private lemma class_mem {A : Assign} {i : I} {e : B} : e ∈ classes A i ↔ (e, i) ∈ A := by
  simp only [classes, mem_image, mem_filter]
  exact ⟨fun ⟨p, ⟨hpA, hpi⟩, hpe⟩ => by cases p; dsimp at hpi hpe; subst hpi; subst hpe; exact hpA,
         fun h => ⟨(e, i), ⟨h, rfl⟩, rfl⟩⟩
private lemma not_self_nb {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) : x ∉ nb E x := by
  intro h; have := h2 _ (mem_nb.mp h); simp at this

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
private def get4  (m v : Nat) : Nat := (m >>> (v * 4)) &&& 15
private def set4  (m v val : Nat) : Nat :=
  let sh := v * 4
  let cur := (m >>> sh) &&& 15
  (m - (cur <<< sh)) ||| ((val &&& 15) <<< sh)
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
  maxRd  : Nat
  minU0  : Nat
  rYes   : Nat
  rNo    : Nat
  uYes   : Nat
  uNo    : Nat
  uLo    : Nat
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
private def effU (s : State) (v : Nat) : Nat :=
  max (popc6 (get6 s.uYes v)) (get4 s.uLo v)
private def setRdLo (s : State) (v val : Nat) : State :=
  let old := get4 s.rdLo v
  if val > old then { s with rdLo := set4 s.rdLo v val } else s
private def setRdHi (s : State) (v val : Nat) : State :=
  let old := get4 s.rdHi v
  if val < old then { s with rdHi := set4 s.rdHi v val } else s
private def setULo (s : State) (v val : Nat) : State :=
  let old := get4 s.uLo v
  if val > old then { s with uLo := set4 s.uLo v val } else s

private def sameW (s : State) (a b : Nat) : Bool :=
  if a < s.m || b < s.m || a == b then false
  else if get4 s.acCnt a != 0 || get4 s.acCnt b != 0 then false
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
    get4 s.rdLo a == get4 s.rdLo b &&
    get4 s.rdHi a == get4 s.rdHi b &&
    (((s.cap8 >>> a) &&& 1) == ((s.cap8 >>> b) &&& 1)) &&
    get4 s.uLo a == get4 s.uLo b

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
      let nLo := get4 s.rdLo v
      let uy := effU s v
      let needA := if 2 * uy + nLo > 11 then 2 * uy + nLo - 11 else 0
      let pdLo := nLo + max (get4 s.acCnt v) needA
      let acc' := if nLo + uy >= 10 || pdLo >= 9 then acc ||| (1 <<< v) else acc
      go v acc'
  go 12 0

private def sumRdUy (s : State) : Nat :=
  let rec go : Nat -> Nat -> Nat
    | 0, acc => acc
    | v + 1, acc => go v (acc + get4 s.rdLo v + effU s v)
  go 12 0

private def getAEdge (es : List (Nat × Nat × Nat)) (k : Nat) : Option (Nat × Nat × Nat) :=
  match es.drop k with
  | e :: _ => some e
  | [] => none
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
      acCnt := set4 (set4 s.acCnt a (get4 s.acCnt a + 1)) b (get4 s.acCnt b + 1)
      aEdges := s.aEdges ++ [(a, b, c)]
    }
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

private def setUYesSameC (s : State) (a c : Nat) : State :=
  let rec go : Nat -> Nat -> Nat
    | 0, uy => uy
    | c2 + 1, uy =>
      if sameC s c c2 then go c2 (or6 uy a (1 <<< c2))
      else go c2 uy
  { s with uYes := go 6 (or6 s.uYes a (1 <<< c)) }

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

private def vUpdAll (s : State) : State :=
  let rec go : Nat -> State -> State
    | 0, cur => cur
    | rem + 1, cur =>
      let a := 11 - rem
      let ry := popc12 (get12 cur.rYes a)
      let rn := popc12 (get12 cur.rNo a)
      let uy := effU cur a
      let un := popc6 (get6 cur.uNo a)
      let tdLo := popc6 (get6 cur.uYes a &&& get6 cur.aNo a)
      let sCap := sumCap cur a
      let pMax := pdMax cur a
      let nLo := max (get4 cur.rdLo a) ry
      let acA := get4 cur.acCnt a
      let nHi := min (get4 cur.rdHi a) (min cur.maxRd (min (12 - rn) (min (sCap - uy) (min (pMax - acA) (11 - acA - 2 * tdLo)))))
      let uHi := min (6 - un) (sCap - nLo)
      if nLo > nHi || uy > uHi then cur
      else
        let s1 := setRdHi (setRdLo cur a ry) a nHi
        let s2 := if popc6 (get6 s1.uYes a) == uHi then { s1 with uNo := or6 s1.uNo a (0x3f - get6 s1.uYes a) } else s1
        let s2b := if effU s2 a == 6 - popc6 (get6 s2.uNo a) then { s2 with uYes := or6 s2.uYes a (0x3f - get6 s2.uNo a) } else s2
        let s3 := if get4 s2b.rdLo a + get4 s2b.acCnt a == pMax then { s2b with aNo := or6 s2b.aNo a (0x3f - get6 s2b.aMask a) } else s2b
        let s4 := if get4 s3.rdLo a == 12 - rn then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3
        let s5 := if ry == get4 s4.rdHi a then { s4 with rNo := orMaskRYes s4.rNo a (0xfff - get12 s4.rYes a) } else s4
        go rem s5
  go 12 s

private def sumSlackUpd (s : State) (slack : Nat) : State :=
  let rec go : Nat -> State -> State
    | 0, cur => cur
    | rem + 1, cur =>
      let a := 11 - rem
      let s1 := setRdHi cur a (get4 cur.rdLo a + slack)
      let s2 := if slack == 0 && popc6 (get6 s1.uYes a) == effU s1 a then { s1 with uNo := or6 s1.uNo a (0x3f - get6 s1.uYes a) } else s1
      go rem s2
  go 12 s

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
      let uy := effU s a
      let un := popc6 (get6 s.uNo a)
      let tdLo := popc6 (get6 s.uYes a &&& get6 s.aNo a)
      let sCap := sumCap s a
      let pMax := pdMax s a
      let acA := get4 s.acCnt a
      let nLo := max (get4 s.rdLo a) ry
      let nHi := min (get4 s.rdHi a) (min s.maxRd (min (12 - rn) (min (sCap - uy) (min (pMax - acA) (11 - acA - 2 * tdLo)))))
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
    | 4 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 then none else
      if (get12 s.rYes a &&& (1 <<< b)) != 0 &&
         popc6 (get6 s.uYes a &&& get6 s.uYes b) + get4 s.rdLo a + get4 s.rdLo b > sumCap s a + sumCap s b - 6
      then some rest else none
    | 6 =>
      runStep okLeaf fuel (vUpdAll s) rest
    | 7 =>
      let m9 := mkMustD9 s
      if popc12 m9 != 5 then none
      else runStep okLeaf fuel { s with cap8 := s.cap8 ||| (0xfff - m9) } rest
    | 10 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 || (get12 s.rYes a &&& (1 <<< b)) == 0 then none else
      let ov := popc6 (get6 s.uYes a &&& get6 s.uYes b)
      let lim := sumCap s a + sumCap s b - 6
      let s1 := { s with uYes := or6 (or6 s.uYes a (get6 s.uNo b)) b (get6 s.uNo a) }
      let s2 := if lim >= ov + get4 s1.rdLo b then setRdHi s1 a (lim - ov - get4 s1.rdLo b) else s1
      let s3 := if lim >= ov + get4 s2.rdLo a then setRdHi s2 b (lim - ov - get4 s2.rdLo a) else s2
      runStep okLeaf fuel s3 rest
    | 11 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 then none else
      let ov := popc6 (get6 s.uYes a &&& get6 s.uYes b)
      let lim := sumCap s a + sumCap s b - 6
      if (get6 s.uNo a &&& get6 s.uNo b) != 0 || ov + get4 s.rdLo a + get4 s.rdLo b > lim then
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
          let rlu := get4 s1.rdLo u
          let s2 := if rlu > 0 then setRdLo s1 w (rlu - 1) else s1
          let s3 := applyL3All s2 u v w col
          runStep okLeaf fuel s3 rest
    | 13 =>
      let a := (tok >>> 5) &&& 15
      let c := (tok >>> 9) &&& 15
      if a >= 12 || c >= 6 then none else
      match runStep okLeaf fuel { s with uNo := or6 s.uNo a (1 <<< c) } rest with
      | none => none
      | some ts' => runStep okLeaf fuel (setUYesSameC s a c) ts'
    | 14 =>
      let tot := sumRdUy s
      if tot > 100 then some rest
      else runStep okLeaf fuel (sumSlackUpd s (100 - tot)) rest
    | 15 =>
      let k := (tok >>> 5) &&& 31
      let dir := (tok >>> 10) &&& 1
      if s.minU0 == 0 then none else
      match getAEdge s.aEdges k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if (get12 s.rYes 0 &&& (1 <<< v)) == 0 || (get6 s.uNo 0 &&& (1 <<< col)) == 0 then none
        else runStep okLeaf fuel (setULo s w s.minU0) rest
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
      if a >= 12 || popc12 (get12 s.rYes a) >= get4 s.rdLo a then none
      else runBranchE (fun t ts => runStep okLeaf fuel t ts) a 12 s rest
    | 24 => if okLeaf s then some rest else none
    | 25 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 then none else
      match runStep okLeaf fuel { s with rYes := or12 s.rYes a b } rest with
      | none => none
      | some ts' => runStep okLeaf fuel { s with rNo := or12 s.rNo a b } ts'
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
private def checkStream (okLeaf : State -> Bool) (fuel : Nat) (s : State) (nToks : Nat) (words : List Nat) : Bool :=
  (runStep okLeaf fuel s (unpackStream nToks words)).isSome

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

private lemma g4l (m v : Nat) : get4 m v < 16 := by
  unfold get4; change ((m >>> (v * 4)) &&& (2 ^ 4 - 1)) < 16; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
private lemma testBit_get12 (m v j : Nat) : (get12 m v).testBit j = if j < 12 then m.testBit (v * 12 + j) else false := by
  unfold get12; rw [Nat.testBit_and, Nat.testBit_shiftRight]
  change (m.testBit (v * 12 + j) && (2 ^ 12 - 1 : Nat).testBit j) = _
  rw [Nat.testBit_two_pow_sub_one]; by_cases h : j < 12 <;> simp [h]
private lemma testBit_get6 (m v j : Nat) : (get6 m v).testBit j = if j < 6 then m.testBit (v * 6 + j) else false := by
  unfold get6; rw [Nat.testBit_and, Nat.testBit_shiftRight]
  change (m.testBit (v * 6 + j) && (2 ^ 6 - 1 : Nat).testBit j) = _
  rw [Nat.testBit_two_pow_sub_one]; by_cases h : j < 6 <;> simp [h]
private lemma testBit_get4 (m v j : Nat) : (get4 m v).testBit j = if j < 4 then m.testBit (v * 4 + j) else false := by
  unfold get4; rw [Nat.testBit_and, Nat.testBit_shiftRight]
  change (m.testBit (v * 4 + j) && (2 ^ 4 - 1 : Nat).testBit j) = _
  rw [Nat.testBit_two_pow_sub_one]; by_cases h : j < 4 <;> simp [h]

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

private lemma get4_set4 {m a val v : Nat} (_ha : a < 12) (_hv : v < 12) : get4 (set4 m a val) v = if v = a then val &&& 15 else get4 m v := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 4
  . rw [testBit_get4, if_pos hj]; unfold set4
    have hsub_eq : ∀ k, (m - (((m >>> (a * 4)) &&& 15) <<< (a * 4))).testBit k =
        if a * 4 ≤ k /\ k < a * 4 + 4 then false else m.testBit k := by
      intro k; let sh := a * 4; let cur := (m >>> sh) &&& 15
      have hsh_eq : cur <<< sh = (m / 2 ^ sh % 16) * 2 ^ sh := by simp only [cur, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; change ((m / 2 ^ sh) &&& (2 ^ 4 - 1)) * 2 ^ sh = _; rw [Nat.and_two_pow_sub_one_eq_mod]
      have hdecomp : m - (cur <<< sh) = m % 2 ^ sh + (m / 2 ^ (sh + 4)) * 2 ^ (sh + 4) := by
        rw [hsh_eq]; have h1 := Nat.mod_add_div m (2 ^ sh); have h2 := Nat.mod_add_div (m / 2 ^ sh) 16
        have hpow : 2 ^ (sh + 4) = 2 ^ sh * 16 := by rw [Nat.pow_add]
        have hdiv : m / 2 ^ (sh + 4) = (m / 2 ^ sh) / 16 := by rw [hpow, Nat.div_div_eq_div_mul]
        rw [hdiv, hpow]
        have hmul : 2 ^ sh * (m / 2 ^ sh) = (m / 2 ^ sh % 16) * 2 ^ sh + (m / 2 ^ sh / 16) * (2 ^ sh * 16) := by
          calc 2 ^ sh * (m / 2 ^ sh) = 2 ^ sh * (m / 2 ^ sh % 16 + 16 * (m / 2 ^ sh / 16)) :=
                congrArg (2 ^ sh * ·) h2.symm
            _ = (m / 2 ^ sh % 16) * 2 ^ sh + (m / 2 ^ sh / 16) * (2 ^ sh * 16) := by ring
        omega
      rw [hdecomp]
      have hlt_low : m % 2 ^ sh < 2 ^ sh := Nat.mod_lt m (Nat.pow_pos (by omega : 0 < 2))
      by_cases hk1 : k < sh
      . have hnot : ¬ (sh ≤ k /\ k < sh + 4) := by omega
        rw [if_neg hnot, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ (sh + 4) = 2 ^ k * 2 ^ (sh + 4 - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hrw : (m / 2 ^ (sh + 4)) * 2 ^ (sh + 4) = 2 ^ k * (2 ^ (sh + 4 - k) * (m / 2 ^ (sh + 4))) := by have := congrArg ((m / 2 ^ (sh + 4)) * ·) hpow; linarith
        rw [hrw, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2))]
        have heven : 2 ∣ 2 ^ (sh + 4 - k) := by
          have : sh + 4 - k = (sh + 3 - k) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        obtain ⟨t, ht⟩ := heven
        have h1 : (m % 2 ^ sh) / 2 ^ k % 2 = m / 2 ^ k % 2 := by
          have htb : (m % 2 ^ sh).testBit k = (decide (k < sh) && m.testBit k) := Nat.testBit_mod_two_pow m sh k; rw [decide_eq_true hk1, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at htb
          by_cases hodd : m / 2 ^ k % 2 = 1
          . rw [decide_eq_true hodd] at htb; rw [hodd]; exact of_decide_eq_true htb
          . rw [decide_eq_false hodd] at htb; have hf := of_decide_eq_false htb; omega
        rw [ht, mul_assoc]; have hm : (m % 2 ^ sh / 2 ^ k + 2 * (t * (m / 2 ^ (sh + 4)))) % 2 = m / 2 ^ k % 2 := by omega
        rw [hm]
      . by_cases hk2 : k < sh + 4
        . have hin : sh ≤ k /\ k < sh + 4 := ⟨by omega, hk2⟩
          rw [if_pos hin, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ (sh + 4) = 2 ^ k * 2 ^ (sh + 4 - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          have hrw : (m / 2 ^ (sh + 4)) * 2 ^ (sh + 4) = 2 ^ k * (2 ^ (sh + 4 - k) * (m / 2 ^ (sh + 4))) := by have := congrArg ((m / 2 ^ (sh + 4)) * ·) hpow; linarith
          rw [hrw, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2))]
          have hzero : m % 2 ^ sh / 2 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt_low (Nat.pow_le_pow_right (by omega) (by omega)))
          have heven : 2 ∣ 2 ^ (sh + 4 - k) := by
            have : sh + 4 - k = (sh + 3 - k) + 1 := by omega
            rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
          obtain ⟨t, ht⟩ := heven; rw [hzero, zero_add, ht, mul_assoc]; simp
        . have hnot : ¬ (sh ≤ k /\ k < sh + 4) := by omega
          rw [if_neg hnot, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv_eq : (m % 2 ^ sh + m / 2 ^ (sh + 4) * 2 ^ (sh + 4)) / 2 ^ k = m / 2 ^ k := by
            have hpow : 2 ^ k = 2 ^ (sh + 4) * 2 ^ (k - (sh + 4)) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
            rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < 2))]
            have hzero : m % 2 ^ sh / 2 ^ (sh + 4) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt_low (Nat.pow_le_pow_right (by omega) (by omega)))
            rw [hzero, zero_add]
          rw [hdiv_eq]
    rw [Nat.testBit_or, hsub_eq, Nat.testBit_shiftLeft]
    by_cases hva : v = a
    . subst hva
      have hin : v * 4 ≤ v * 4 + j /\ v * 4 + j < v * 4 + 4 := by omega
      rw [if_pos hin, if_pos rfl, Bool.false_or, decide_eq_true (by omega : v * 4 ≤ v * 4 + j), Bool.true_and, Nat.add_sub_cancel_left]
    . have hout : ¬ (a * 4 ≤ v * 4 + j /\ v * 4 + j < a * 4 + 4) := by omega
      rw [if_neg hout, if_neg hva, testBit_get4, if_pos hj]
      by_cases hge : a * 4 ≤ v * 4 + j
      . have hgt : 4 ≤ v * 4 + j - a * 4 := by omega
        rw [decide_eq_true hge, Bool.true_and, Nat.testBit_and]
        have h7 : (15 : Nat).testBit (v * 4 + j - a * 4) = false := by change (2 ^ 4 - 1 : Nat).testBit _ = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
        rw [h7, Bool.and_false, Bool.or_false]
      . simp [hge]
  . rw [testBit_get4, if_neg hj]
    split_ifs with hva
    . rw [Nat.testBit_and]; symm; change (val.testBit j && (2 ^ 4 - 1 : Nat).testBit j) = false; rw [Nat.testBit_two_pow_sub_one]; simp [hj]
    . rw [testBit_get4, if_neg hj]

private lemma p6c {m : Nat} (hm : m < 64) : E19K6H1.popc6 m = ((univ : Finset (Fin 6)).filter fun j => m.testBit j.val = true).card := by
  have hall : ∀ x : Fin 64, E19K6H1.popc6 x.val =
      ((univ : Finset (Fin 6)).filter fun j => x.val.testBit j.val = true).card := by
    decide +kernel
  exact hall ⟨m, hm⟩
private lemma popc12_split {m : Nat} (hm : m < 4096) : E19K6H1.popc12 m = E19K6H1.popc6 (m % 64) + E19K6H1.popc6 (m / 64) := by
  have h1 : ∀ a : Fin 64, ∀ b : Fin 64, E19K6H1.popc12 (a.val + 64 * b.val) = E19K6H1.popc6 a.val + E19K6H1.popc6 b.val := by decide +kernel
  have hq : m % 64 + 64 * (m / 64) = m := Nat.mod_add_div m 64
  have ha : m % 64 < 64 := Nat.mod_lt m (by omega)
  have hb : m / 64 < 64 := by omega
  have h := h1 ⟨m % 64, ha⟩ ⟨m / 64, hb⟩; dsimp only at h; rwa [hq] at h
private lemma p12c {m : Nat} (hm : m < 4096) : E19K6H1.popc12 m = ((univ : Finset (Fin 12)).filter fun j => m.testBit j.val = true).card := by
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
open Finset E19QuadTight E19K6 E19K6H1
open scoped Classical
private lemma testBit_sub_of_and_eq_64 {a b : Nat} (ha : a < 64) (hb : b < 64) (h : (a &&& b) = b) (j : Nat) (hj : j < 6) : (a - b).testBit j = (a.testBit j && !b.testBit j) := by
  have hall : ∀ (x y : Fin 64), (x.val &&& y.val) = y.val -> ∀ k : Fin 6, (x.val - y.val).testBit k.val = (x.val.testBit k.val && !y.val.testBit k.val) := by decide +kernel
  exact hall ⟨a, ha⟩ ⟨b, hb⟩ h ⟨j, hj⟩
private lemma popc6_or_bit {m j : Nat} (hm : m < 64) (hj : j < 6) (h0 : m.testBit j = false) : popc6 (m ||| (1 <<< j)) = popc6 m + 1 := by
  have hall : ∀ (x : Fin 64) (k : Fin 6), x.val.testBit k.val = false -> popc6 (x.val ||| (1 <<< k.val)) = popc6 x.val + 1 := by decide +kernel
  exact hall ⟨m, hm⟩ ⟨j, hj⟩ h0


private lemma testBit_mkMustD9 (s : State) (v : Nat) (hv : v < 12) : (mkMustD9 s).testBit v =
      decide (get4 s.rdLo v + effU s v ≥ 10 \/ get4 s.rdLo v + max (get4 s.acCnt v) (if 2 * effU s v + get4 s.rdLo v > 11 then 2 * effU s v + get4 s.rdLo v - 11 else 0) ≥ 9) := by
  have hgo : ∀ (k acc : Nat), (mkMustD9.go s k acc).testBit v =
      (acc.testBit v || decide (v < k /\ (get4 s.rdLo v + effU s v ≥ 10 \/ get4 s.rdLo v + max (get4 s.acCnt v) (if 2 * effU s v + get4 s.rdLo v > 11 then 2 * effU s v + get4 s.rdLo v - 11 else 0) ≥ 9))) := by
    intro k
    induction k with
    | zero => intro acc; simp [mkMustD9.go]
    | succ k ih =>
      intro acc; unfold mkMustD9.go; dsimp only; rw [ih]; set need := if 2 * effU s k + get4 s.rdLo k > 11 then 2 * effU s k + get4 s.rdLo k - 11 else 0
      by_cases hc : (decide (get4 s.rdLo k + effU s k ≥ 10) || decide (get4 s.rdLo k + max (get4 s.acCnt k) need ≥ 9)) = true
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
private lemma sumRdUy_eq (s : State) : sumRdUy s = ∑ v : Fin 12, (get4 s.rdLo v.val + effU s v.val) := by
  have hgo : ∀ (k acc : Nat) (hk : k ≤ 12), sumRdUy.go s k acc = acc + ∑ v ∈ univ.filter (fun v : Fin 12 => v.val < k), (get4 s.rdLo v.val + effU s v.val) := by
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
    {c : Paint M 6} (hc : Proper c) (maxRd minU0 m : Nat)
    (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign) (s : State) : Prop where
  hA : Valid c A
  hmin : ∀ D, Valid c D -> phi M A ≤ phi M D
  hmaxRd : ∀ x, rdeg M A x ≤ maxRd
  hmaxRd_le8 : maxRd ≤ 8
  hminU0 : ∀ (y w : Fin 12) (col : Fin 6), minU0 > 0 ->
    ({vmap 0, vmap y} : B) ∈ remaining M A -> cmap col ∉ used c A (vmap 0) ->
    (({vmap y, vmap w} : B), cmap col) ∈ A -> minU0 ≤ (used c A (vmap w)).card
  hs_m : s.m = m
  hm_pos : 1 ≤ m
  hs_maxRd : s.maxRd = maxRd
  hs_minU0 : s.minU0 = minU0
  hrYes : ∀ u v : Fin 12, (get12 s.rYes u.val).testBit v.val = true -> ({vmap u, vmap v} : B) ∈ remaining M A
  hrNo : ∀ u v : Fin 12, (get12 s.rNo u.val).testBit v.val = true -> ({vmap u, vmap v} : B) ∉ remaining M A
  hrYes_sym : ∀ u v : Fin 12, (get12 s.rYes u.val).testBit v.val = (get12 s.rYes v.val).testBit u.val
  hrNo_sym : ∀ u v : Fin 12, (get12 s.rNo u.val).testBit v.val = (get12 s.rNo v.val).testBit u.val
  hrNo_diag : ∀ v : Fin 12, (get12 s.rNo v.val).testBit v.val = true
  huYes : ∀ (v : Fin 12) (j : Fin 6), (get6 s.uYes v.val).testBit j.val = true -> cmap j ∈ used c A (vmap v)
  huNo : ∀ (v : Fin 12) (j : Fin 6), (get6 s.uNo v.val).testBit j.val = true -> cmap j ∉ used c A (vmap v)
  huLo : ∀ v : Fin 12, get4 s.uLo v.val ≤ (used c A (vmap v)).card
  hrdLo : ∀ v : Fin 12, get4 s.rdLo v.val ≤ rdeg M A (vmap v)
  hrdHi : ∀ v : Fin 12, rdeg M A (vmap v) ≤ get4 s.rdHi v.val
  hrdHi_le : ∀ v : Fin 12, get4 s.rdHi v.val ≤ maxRd
  haMask : ∀ (v : Fin 12) (j : Fin 6), (get6 s.aMask v.val).testBit j.val = true -> cmap j ∈ pc A (vmap v)
  haMask_edge : ∀ (v : Fin 12) (j : Fin 6), (get6 s.aMask v.val).testBit j.val = true -> ∃ u : Fin 12, (get6 s.aMask u.val).testBit j.val = true /\ (get12 s.aNbr v.val).testBit u.val = true /\ (({vmap v, vmap u} : B), cmap j) ∈ A
  haNo : ∀ (v : Fin 12) (j : Fin 6), (get6 s.aNo v.val).testBit j.val = true -> cmap j ∉ pc A (vmap v)
  haNbr : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true -> ({vmap u, vmap v} : B) ∈ A.image Prod.fst
  haNbr_aMask : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = true -> ∃ j : Fin 6, (get6 s.aMask u.val).testBit j.val = true /\ (({vmap u, vmap v} : B), cmap j) ∈ A
  haNbr_sym : ∀ u v : Fin 12, (get12 s.aNbr u.val).testBit v.val = (get12 s.aNbr v.val).testBit u.val
  haForb : ∀ u v : Fin 12, (get12 s.aForb u.val).testBit v.val = true -> ({vmap u, vmap v} : B) ∉ A.image Prod.fst
  haForb_sym : ∀ u v : Fin 12, (get12 s.aForb u.val).testBit v.val = (get12 s.aForb v.val).testBit u.val
  hacCnt_eq : ∀ v : Fin 12, get4 s.acCnt v.val = popc6 (get6 s.aMask v.val)
  hcap8 : ∀ v : Fin 12, s.cap8.testBit v.val = true -> pd M (vmap v) ≤ 8
  haEdges : ∀ e ∈ s.aEdges, ∃ hu : e.1 < 12, ∃ hv : e.2.1 < 12, ∃ hc' : e.2.2 < 6, ({vmap ⟨e.1, hu⟩, vmap ⟨e.2.1, hv⟩}, cmap ⟨e.2.2, hc'⟩) ∈ A /\ (get12 s.aNbr e.1).testBit e.2.1 = true /\ (get6 s.aMask e.1).testBit e.2.2 = true /\ (get6 s.aMask e.2.1).testBit e.2.2 = true
  haEdges_nodup : (s.aEdges.map (fun e =>
    if h : e.1 < 12 /\ e.2.1 < 12 /\ e.2.2 < 6 then
      (({vmap ⟨e.1, h.1⟩, vmap ⟨e.2.1, h.2.1⟩} : B), cmap ⟨e.2.2, h.2.2⟩)
    else (∅, cmap 0))).Nodup

private lemma Snd.hacCnt {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (v : Fin 12) :
    get4 s.acCnt v.val ≤ ac A (vmap v) := by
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (v : Fin 12) :
    rdeg M A (vmap v) + (used c A (vmap v)).card ≤ sumCap s v.val := by
  unfold sumCap; rw [bzs]
  split_ifs with h
  . exact rdeg_add_used_le_nine_of_pd_le_eight hM hc hs.hA (hs.hcap8 v h)
  . exact rdeg_add_used_le_ten hM hc hs.hA (vmap v)
private lemma Snd.pdMax_bound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (v : Fin 12) :
    pd M (vmap v) ≤ pdMax s v.val := by
  unfold pdMax; rw [bzs]
  split_ifs with h
  . exact hs.hcap8 v h
  . exact pd_le_nine hM (vmap v)
private lemma Snd.ry_le_rdeg {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (a : Fin 12) :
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (a : Fin 12) :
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (a : Fin 12) :
    popc6 (get6 s.uYes a.val) ≤ (used c A (vmap a)).card := by
  rw [p6c (g6l s.uYes a.val)]
  have hsub : (univ.filter fun j : Fin 6 => (get6 s.uYes a.val).testBit j.val = true).image cmap ⊆
      used c A (vmap a) := by
    intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hs.huYes a j (mem_filter.mp hj).2
  calc _ = ((univ.filter fun j : Fin 6 => (get6 s.uYes a.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (used c A (vmap a)).card := card_le_card hsub
private lemma Snd.used_le_six_sub_un {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (a : Fin 12) :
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (a : Fin 12) :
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (a b : Fin 12) :
    popc6 (get6 s.uYes a.val &&& get6 s.uYes b.val) ≤ (used c A (vmap a) ∩ used c A (vmap b)).card := by
  rw [p6c (al64 (g6l s.uYes b.val))]
  have hsub : (univ.filter fun j : Fin 6 => (get6 s.uYes a.val &&& get6 s.uYes b.val).testBit j.val = true).image cmap ⊆
      used c A (vmap a) ∩ used c A (vmap b) := by
    intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; have htb := (mem_filter.mp hj).2; rw [Nat.testBit_and, Bool.and_eq_true] at htb; exact mem_inter.mpr ⟨hs.huYes a j htb.1, hs.huYes b j htb.2⟩
  calc _ = ((univ.filter fun j : Fin 6 => (get6 s.uYes a.val &&& get6 s.uYes b.val).testBit j.val = true).image cmap).card :=
        (card_image_of_injective _ cmap.injective).symm
    _ ≤ (used c A (vmap a) ∩ used c A (vmap b)).card := card_le_card hsub

private lemma Snd.effU_le_used {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (v : Fin 12) :
    effU s v.val ≤ (used c A (vmap v)).card :=
  max_le (hs.uy_le_used v) (hs.huLo v)

private lemma Snd.mustD9_pd9 {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (v : Fin 12)
    (h : (mkMustD9 s).testBit v.val = true) :
    pd M (vmap v) = 9 := by
  rw [testBit_mkMustD9 s v.val v.isLt, decide_eq_true_eq] at h
  have hrl := hs.hrdLo v; have huy := hs.effU_le_used v; have hac := hs.hacCnt v
  have hna := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap v)
  have hres := residual_split hs.hA (vmap v); have hle9 := pd_le_nine hM (vmap v)
  have hdb := d_bound hM (vmap v); have huc := used_card hc hs.hA (vmap v)
  rcases h with h1 | h2
  . omega
  . split_ifs at h2 <;> omega

private lemma Snd.swap_sameW {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {a b : Fin 12} (hsw : sameW s a.val b.val = true) :
    Snd hL hM hc maxRd minU0 m ((Equiv.swap a b).trans vmap) cmap A s := by
  unfold sameW at hsw
  have hab_lt : ¬ (a.val < s.m || b.val < s.m || a.val == b.val) = true := by intro h; rw [if_pos h] at hsw; exact Bool.noConfusion hsw
  rw [if_neg hab_lt] at hsw
  have ham : m ≤ a.val := by have := hs.hs_m; by_contra! h; exact hab_lt (by simp [show a.val < s.m by omega])
  have hbm : m ≤ b.val := by have := hs.hs_m; by_contra! h; exact hab_lt (by simp [show b.val < s.m by omega])
  have hab : a ≠ b := fun h => hab_lt (by simp [h])
  have hac0 : ¬ (get4 s.acCnt a.val != 0 || get4 s.acCnt b.val != 0) = true := by intro h; rw [if_pos h] at hsw; exact Bool.noConfusion hsw
  rw [if_neg hac0] at hsw
  have han0 : ¬ (get12 s.aNbr a.val != 0 || get12 s.aNbr b.val != 0) = true := by intro h; rw [if_pos h] at hsw; exact Bool.noConfusion hsw
  rw [if_neg han0] at hsw
  have ham0 : ¬ (get6 s.aMask a.val != 0 || get6 s.aMask b.val != 0) = true := by intro h; rw [if_pos h] at hsw; exact Bool.noConfusion hsw
  rw [if_neg ham0] at hsw; dsimp only at hsw; simp only [Bool.and_eq_true, beq_iff_eq] at hsw
  rcases hsw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hry_m, hrn_m⟩, haf_m⟩, hry_d⟩, hrn_d⟩, haf_d⟩, huy_eq⟩, hun_eq⟩, han_eq⟩, hrl_eq⟩, hrh_eq⟩, hcap_eq⟩, hulo_eq⟩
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
    hA := hs.hA, hmin := hs.hmin, hmaxRd := hs.hmaxRd, hmaxRd_le8 := hs.hmaxRd_le8, hm_pos := hs.hm_pos, hs_m := hs.hs_m, hs_maxRd := hs.hs_maxRd, hs_minU0 := hs.hs_minU0
    hminU0 := fun y w col hpos hrem hfree hmem => by
      have h0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by have := hs.hm_pos; intro h; have := congrArg Fin.val h; omega) (by have := hs.hm_pos; intro h; have := congrArg Fin.val h; omega)
      have hrem' : ({vmap 0, vmap (σ y)} : B) ∈ remaining M A := by rw [← h0]; exact hrem
      have hfree' : cmap col ∉ used c A (vmap 0) := by rw [← h0]; exact hfree
      exact hs.hminU0 (σ y) (σ w) col hpos hrem' hfree' hmem
    huLo := fun v => by
      have h' : get4 s.uLo v.val = get4 s.uLo (σ v).val := by
        by_cases hva : v = a
        . subst hva; rw [Equiv.swap_apply_left]; exact hulo_eq
        . by_cases hvb : v = b
          . subst hvb; rw [Equiv.swap_apply_right]; exact hulo_eq.symm
          . rw [Equiv.swap_apply_of_ne_of_ne hva hvb]
      rw [h']; exact hs.huLo (σ v)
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
      have h' : get4 s.rdLo v.val = get4 s.rdLo (σ v).val := by
        by_cases h1 : v = a
        . subst h1; simp [σ, hrl_eq]
        . by_cases h2 : v = b
          . subst h2; simp [σ, hrl_eq]
          . rw [show σ v = v from hσ_ne v h1 h2]
      rw [h']; exact hs.hrdLo (σ v)
    hrdHi_le := fun v => hs.hrdHi_le v
    hrdHi := fun v => by
      have h' : get4 s.rdHi v.val = get4 s.rdHi (σ v).val := by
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {c1 c2 : Fin 6} (hsc : sameC s c1.val c2.val = true) :
    Snd hL hM hc maxRd minU0 m vmap ((Equiv.swap c1 c2).trans cmap) A s := by
  obtain ⟨_, _, _, hspec⟩ := sameC_spec hsc; let τ := Equiv.swap c1 c2
  have hτ_ne : ∀ j : Fin 6, j ≠ c1 -> j ≠ c2 -> τ j = j := fun j h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hnot_am : ∀ (v : Fin 12) (j : Fin 6), (get6 s.aMask v.val).testBit j.val = true -> j ≠ c1 /\ j ≠ c2 := by
    intro v j hj; obtain ⟨h1, h2, _⟩ := hspec v
    exact ⟨fun he => by subst he; rw [h1] at hj; exact Bool.noConfusion hj, fun he => by subst he; rw [h2] at hj; exact Bool.noConfusion hj⟩
  refine {
    hA := hs.hA, hmin := hs.hmin, hmaxRd := hs.hmaxRd, hmaxRd_le8 := hs.hmaxRd_le8, hm_pos := hs.hm_pos, hs_m := hs.hs_m, hs_maxRd := hs.hs_maxRd, hs_minU0 := hs.hs_minU0, huLo := hs.huLo
    hminU0 := fun y w col hpos hrem hfree hmem => hs.hminU0 y w (τ col) hpos hrem hfree hmem
    hrYes := hs.hrYes, hrNo := hs.hrNo, hrYes_sym := hs.hrYes_sym, hrNo_sym := hs.hrNo_sym
    hrNo_diag := hs.hrNo_diag, hrdLo := hs.hrdLo, hrdHi := hs.hrdHi, hrdHi_le := hs.hrdHi_le
    haNbr := hs.haNbr, haNbr_sym := hs.haNbr_sym, haForb := hs.haForb, haForb_sym := hs.haForb_sym
    hacCnt_eq := hs.hacCnt_eq, hcap8 := hs.hcap8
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
private lemma getAEdge_mem {es : List (Nat × Nat × Nat)} {k : Nat} {e : Nat × Nat × Nat} (h : getAEdge es k = some e) : e ∈ es := by
  unfold getAEdge at h
  cases hd : es.drop k with
  | nil => rw [hd] at h; dsimp only at h; exact nomatch h
  | cons x xs =>
    rw [hd] at h; have hx : x = e := Option.some.inj h; subst hx; exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
private lemma Snd.setRdLo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {a : Fin 12} {val : Nat}
    (hval : val ≤ rdeg M A (vmap a)) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (setRdLo s a.val val) := by
  unfold setRdLo; dsimp only
  split_ifs with hgt
  . have hval16 : val < 16 := by have := hs.hmaxRd (vmap a); have := hs.hmaxRd_le8; omega
    have hand7 : val &&& 15 = val := by
      have : ∀ x : Fin 16, x.val &&& 15 = x.val := by decide
      exact this ⟨val, hval16⟩
    refine { hs with
      hrdLo := fun v => by
        rw [get4_set4 a.isLt v.isLt]
        split_ifs with hva
        . rw [hand7, show v = a from Fin.ext hva]; exact hval
        . exact hs.hrdLo v }
  . exact hs
private lemma Snd.setRdHi_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {a : Fin 12} {val : Nat}
    (hval : rdeg M A (vmap a) ≤ val) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (setRdHi s a.val val) := by
  unfold setRdHi; dsimp only
  split_ifs with hlt
  . have hval16 : val < 16 := lt_trans hlt (g4l s.rdHi a.val)
    have hand7 : val &&& 15 = val := by
      have : ∀ x : Fin 16, x.val &&& 15 = x.val := by decide
      exact this ⟨val, hval16⟩
    refine { hs with
      hrdHi := fun v => by
        rw [get4_set4 a.isLt v.isLt]
        split_ifs with hva
        . rw [hand7, show v = a from Fin.ext hva]; exact hval
        . exact hs.hrdHi v
      hrdHi_le := fun v => by
        rw [get4_set4 a.isLt v.isLt]
        split_ifs with hva
        . have hle8 : val ≤ maxRd := by have := hs.hrdHi_le a; omega
          have hand : val &&& 15 = val := by
            have h8 : ∀ x : Fin 16, x.val &&& 15 = x.val := by decide
            exact h8 ⟨val, by omega⟩
          rw [hand]; exact hle8
        . exact hs.hrdHi_le v }
  . exact hs
private lemma Snd.orRYes_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {a b : Fin 12}
    (he : ({vmap a, vmap b} : B) ∈ remaining M A) :
    Snd hL hM hc maxRd minU0 m vmap cmap A { s with rYes := or12 s.rYes a.val b.val } := by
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {a b : Fin 12}
    (he : ({vmap a, vmap b} : B) ∉ remaining M A) :
    Snd hL hM hc maxRd minU0 m vmap cmap A { s with rNo := or12 s.rNo a.val b.val } := by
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 6, bits.testBit j.val = true -> cmap j ∈ used c A (vmap a)) :
    Snd hL hM hc maxRd minU0 m vmap cmap A { s with uYes := or6 s.uYes a.val bits } := by
  refine { hs with
    huYes := fun v j hvj => by
      rw [tb6 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      . rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        . exact hs.huYes v j h1
        . rw [show v = a from Fin.ext hva]; exact hbits j h2
      . exact hs.huYes v j hvj }
private lemma Snd.orUNo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 6, bits.testBit j.val = true -> cmap j ∉ used c A (vmap a)) :
    Snd hL hM hc maxRd minU0 m vmap cmap A { s with uNo := or6 s.uNo a.val bits } := by
  refine { hs with
    huNo := fun v j hvj => by
      rw [tb6 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      . rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        . exact hs.huNo v j h1
        . rw [show v = a from Fin.ext hva]; exact hbits j h2
      . exact hs.huNo v j hvj }

private lemma Snd.setULo_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {a : Fin 12} {val : Nat} (hval : val ≤ (used c A (vmap a)).card) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (setULo s a.val val) := by
  unfold setULo; dsimp only; split_ifs with hgt
  . have hval16 : val < 16 := by have := card_le_univ (used c A (vmap a)); simp at this; omega
    exact { hs with
      huLo := fun v => by
        rw [get4_set4 a.isLt v.isLt]
        split_ifs with hva
        . have hv : v = a := Fin.ext hva; subst hv
          change (val &&& (2 ^ 4 - 1)) ≤ _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hval16]; exact hval
        . exact hs.huLo v }
  . exact hs

private lemma Snd.addAEdge_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {a b : Fin 12} {j : Fin 6}
    (hAab : (({vmap a, vmap b} : B), cmap j) ∈ A) {ns : State}
    (hadd : addAEdge s a.val b.val j.val = some ns) :
    Snd hL hM hc maxRd minU0 m vmap cmap A ns := by
  unfold addAEdge at hadd; dsimp only at hadd
  split_ifs at hadd with hbad
  have hns : ns = { s with
      rNo := or12 s.rNo a.val b.val
      aNbr := or12 s.aNbr a.val b.val
      aMask := or6 (or6 s.aMask a.val (1 <<< j.val)) b.val (1 <<< j.val)
      uYes := or6 (or6 s.uYes a.val (1 <<< j.val)) b.val (1 <<< j.val)
      acCnt := set4 (set4 s.acCnt a.val (get4 s.acCnt a.val + 1)) b.val (get4 s.acCnt b.val + 1)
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
  have hand7 : ∀ x : Nat, x < 8 -> x &&& 15 = x := fun x hx => by
    have : ∀ y : Fin 8, y.val &&& 15 = y.val := by decide
    exact this ⟨x, hx⟩
  have haca_lt7 : get4 s.acCnt a.val < 7 := by
    have h1 := hs.hacCnt_eq a
    have h2 : popc6 (get6 s.aMask a.val ||| (1 <<< j.val)) ≤ 6 := by
      rw [p6c (show _ < 2 ^ 6 from ol64 (g6l _ _) (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ 5)).trans_lt (by decide)))]
      exact (card_le_univ _).trans_eq (by decide)
    rw [popc6_or_bit (g6l _ _) j.isLt hama_f] at h2; omega
  have hacb_lt7 : get4 s.acCnt b.val < 7 := by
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
      rw [hm_eq v, get4_set4 b.isLt v.isLt]
      by_cases hvb : v = b
      . subst hvb; rw [if_pos rfl, if_pos rfl, hand7 _ (by omega), hs.hacCnt_eq v, popc6_or_bit (g6l _ _) j.isLt hamb_f]
      . rw [if_neg (fun h => hvb (Fin.ext h)), if_neg hvb, get4_set4 a.isLt v.isLt]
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {cur : State}
    (hcur : Snd hL hM hc maxRd minU0 m vmap cmap A cur)
    {af wcf : Fin 12} (hwc_nea : wcf ≠ af)
    (hno_step : ∀ vmap' : Fin 12 ≃ V, Snd hL hM hc maxRd minU0 m vmap' cmap A cur -> ({vmap' af, vmap' wcf} : B) ∉ remaining M A) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (setRNoSameW cur af.val wcf.val) := by
  unfold setRNoSameW; dsimp only; have hbase := hcur.orRNo_sound (a := af) (b := wcf) (hno_step vmap hcur)
  split_ifs with hwm
  . exact hbase
  . have hgo : ∀ (k rn : Nat), k ≤ 12 -> Snd hL hM hc maxRd minU0 m vmap cmap A { cur with rNo := rn } -> Snd hL hM hc maxRd minU0 m vmap cmap A { cur with rNo := setRNoSameW.go cur af.val wcf.val k rn } := by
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {a : Fin 12} {bits : Nat}
    (hbits : ∀ j : Fin 6, bits.testBit j.val = true -> cmap j ∉ pc A (vmap a)) :
    Snd hL hM hc maxRd minU0 m vmap cmap A { s with aNo := or6 s.aNo a.val bits } :=
  { hs with
    haNo := fun v j hvj => by
      rw [tb6 a.isLt v.isLt j.isLt] at hvj
      split_ifs at hvj with hva
      . rcases Bool.or_eq_true_iff.mp hvj with h1 | h2
        . exact hs.haNo v j h1
        . rw [show v = a from Fin.ext hva]; exact hbits j h2
      . exact hs.haNo v j hvj }
private lemma Snd.orAForb_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {a b : Fin 12}
    (hnot : ({vmap a, vmap b} : B) ∉ A.image Prod.fst) :
    Snd hL hM hc maxRd minU0 m vmap cmap A { s with aForb := or12 s.aForb a.val b.val } :=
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {af : Fin 12} {cf : Fin 6}
    (hno_c : ∀ cmap' : Fin 6 ≃ I, Snd hL hM hc maxRd minU0 m vmap cmap' A s -> cmap' cf ∉ pc A (vmap af)) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (setANoSameC s af.val cf.val) := by
  unfold setANoSameC; dsimp only
  have hbase : Snd hL hM hc maxRd minU0 m vmap cmap A { s with aNo := or6 s.aNo af.val (1 <<< cf.val) } :=
    hs.orANo_sound (a := af) (bits := 1 <<< cf.val) fun j hj => by rw [tb1s] at hj; rw [show j = cf from Fin.ext (of_decide_eq_true hj).symm]; exact hno_c cmap hs
  have hgo : ∀ (k an : Nat), k ≤ 6 -> Snd hL hM hc maxRd minU0 m vmap cmap A { s with aNo := an } -> Snd hL hM hc maxRd minU0 m vmap cmap A { s with aNo := setANoSameC.go s af.val cf.val k an } := by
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

private lemma setUYesSameC_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {a : Fin 12} {col : Fin 6}
    (hno : ∀ cmap' : Fin 6 ≃ I, Snd hL hM hc maxRd minU0 m vmap cmap' A { s with uNo := or6 s.uNo a.val (1 <<< col.val) } -> False) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (setUYesSameC s a.val col.val) := by
  have hcol_in : cmap col ∈ used c A (vmap a) := by
    by_contra hnot
    exact hno cmap (hs.orUNo_sound (a := a) (bits := 1 <<< col.val) (fun j hj => by
      rw [tb1s, decide_eq_true_eq] at hj
      have : j = col := Fin.ext hj.symm; subst this; exact hnot))
  have hgo : ∀ k uy, k ≤ 6 ->
      (∀ (v : Fin 12) (j : Fin 6), (get6 uy v.val).testBit j.val = true -> cmap j ∈ used c A (vmap v)) ->
      ∀ (v : Fin 12) (j : Fin 6), (get6 (setUYesSameC.go s a.val col.val k uy) v.val).testBit j.val = true -> cmap j ∈ used c A (vmap v) := by
    intro k; induction k with
    | zero => intro uy _ h; exact h
    | succ k ih =>
      intro uy hk h; unfold setUYesSameC.go; split_ifs with hsame
      . apply ih _ (by omega)
        intro v j hj; rw [tb6 a.isLt v.isLt j.isLt] at hj
        by_cases hva : v.val = a.val
        . rw [if_pos hva, Bool.or_eq_true] at hj; rcases hj with hj1 | hj2
          . exact h v j hj1
          . have hva' : v = a := Fin.ext hva; subst hva'
            have hjk : j.val = k := by rw [tb1s, decide_eq_true_eq] at hj2; exact hj2.symm
            have hjeq : j = ⟨k, by omega⟩ := Fin.ext hjk; rw [hjeq]
            by_contra hnot
            have hsw := hs.swap_sameC (c1 := col) (c2 := ⟨k, by omega⟩) hsame
            refine hno ((Equiv.swap col ⟨k, by omega⟩).trans cmap) (hsw.orUNo_sound (a := v) (bits := 1 <<< col.val) fun j' hj' => ?_)
            rw [tb1s, decide_eq_true_eq] at hj'
            have : j' = col := Fin.ext hj'.symm; subst this
            simpa [Equiv.trans_apply] using hnot
        . rw [if_neg hva] at hj; exact h v j hj
      . exact ih _ (by omega) h
  refine { hs with huYes := hgo 6 (or6 s.uYes a.val (1 <<< col.val)) (le_refl _) (fun v j hj => ?_) }
  rw [tb6 a.isLt v.isLt j.isLt] at hj
  by_cases hva : v.val = a.val
  . rw [if_pos hva, Bool.or_eq_true] at hj; rcases hj with hj1 | hj2
    . exact hs.huYes v j hj1
    . have hva' : v = a := Fin.ext hva; subst hva'
      have hjc : j = col := Fin.ext (by rw [tb1s, decide_eq_true_eq] at hj2; exact hj2.symm)
      subst hjc; exact hcol_in
  . rw [if_neg hva] at hj; exact hs.huYes v j hj




set_option maxHeartbeats 800000 in
private lemma Snd.vUpdAll_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (vUpdAll s) := by
  have hgo : ∀ (rem : Nat) (cur : State), rem ≤ 12 ->
      Snd hL hM hc maxRd minU0 m vmap cmap A cur ->
      Snd hL hM hc maxRd minU0 m vmap cmap A (vUpdAll.go rem cur) := by
    intro rem; induction rem with
    | zero => intro cur _ hcur; exact hcur
    | succ rem ih =>
      intro cur hrem hcur; unfold vUpdAll.go; dsimp only; let a : Nat := 11 - rem
      have ha12 : a < 12 := by omega
      let af : Fin 12 := ⟨a, ha12⟩
      have hlo1 := hcur.hrdLo af; have hlo2 := hcur.ry_le_rdeg af; have hhi1 := hcur.hrdHi af
      have hhi2 := hcur.hmaxRd (vmap af); have hcmr := hcur.hs_maxRd
      have hhi3 := hcur.rdeg_le_twelve_sub_rn af; have hhi4 := hcur.sumCap_bound af
      have huy := hcur.effU_le_used af; have hun := hcur.used_le_six_sub_un af
      have hpm := hcur.pdMax_bound af; have hac := hcur.hacCnt af; have htd := hcur.tdLo_le_td af
      have hres := residual_split hcur.hA (vmap af); have hdb := d_bound_quad hM (vmap af)
      have haf : af.val = a := rfl
      rw [haf] at hlo1 hlo2 hhi1 hhi3 hhi4 huy hun hpm hac htd
      have hno_bad : ¬ (decide (max (get4 cur.rdLo a) (popc12 (get12 cur.rYes a)) > min (get4 cur.rdHi a) (min cur.maxRd (min (12 - popc12 (get12 cur.rNo a)) (min (sumCap cur a - effU cur a) (min (pdMax cur a - get4 cur.acCnt a) (11 - get4 cur.acCnt a - 2 * popc6 (get6 cur.uYes a &&& get6 cur.aNo a))))))) || decide (effU cur a > min (6 - popc6 (get6 cur.uNo a)) (sumCap cur a - max (get4 cur.rdLo a) (popc12 (get12 cur.rYes a))))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]
        exact ⟨le_min (max_le (by omega) (by omega)) (le_min (by omega) (le_min (by omega) (le_min (by omega) (le_min (by omega) (by omega))))), le_min (by omega) (by omega)⟩
      rw [if_neg hno_bad]
      let s1 := setRdHi (setRdLo cur a (popc12 (get12 cur.rYes a))) a
          (min (get4 cur.rdHi a) (min cur.maxRd (min (12 - popc12 (get12 cur.rNo a)) (min (sumCap cur a - effU cur a) (min (pdMax cur a - get4 cur.acCnt a) (11 - get4 cur.acCnt a - 2 * popc6 (get6 cur.uYes a &&& get6 cur.aNo a)))))))
      have hs1 : Snd hL hM hc maxRd minU0 m vmap cmap A s1 :=
        (hcur.setRdLo_sound (a := af) hlo2).setRdHi_sound (a := af) (le_min hhi1 (le_min (by rw [hcmr]; exact hhi2) (le_min hhi3 (le_min (by omega) (le_min (by omega) (by omega))))))
      have hs1_uy : s1.uYes = cur.uYes := by dsimp only [s1, setRdHi, setRdLo]; split_ifs <;> rfl
      have hs1_un : s1.uNo = cur.uNo := by dsimp only [s1, setRdHi, setRdLo]; split_ifs <;> rfl
      have hs1_ry : s1.rYes = cur.rYes := by dsimp only [s1, setRdHi, setRdLo]; split_ifs <;> rfl
      have hs1_rn : s1.rNo = cur.rNo := by dsimp only [s1, setRdHi, setRdLo]; split_ifs <;> rfl
      let s2 := if popc6 (get6 s1.uYes a) == min (6 - popc6 (get6 cur.uNo a)) (sumCap cur a - max (get4 cur.rdLo a) (popc12 (get12 cur.rYes a)))
           then { s1 with uNo := or6 s1.uNo a (0x3f - get6 s1.uYes a) } else s1
      have hs2 : Snd hL hM hc maxRd minU0 m vmap cmap A s2 := by
        dsimp only [s2]; split_ifs with heq
        . have hu_eq : popc6 (get6 s1.uYes a) = (used c A (vmap af)).card := by
            have h1 := hs1.uy_le_used af; rw [haf] at h1
            have hbeq := beq_iff_eq.mp heq; omega
          have hsub : (univ.filter fun j : Fin 6 => (get6 s1.uYes a).testBit j.val = true).image cmap ⊆ used c A (vmap af) := by
            intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hs1.huYes af j (mem_filter.mp hj).2
          have hcard : ((univ.filter fun j : Fin 6 => (get6 s1.uYes a).testBit j.val = true).image cmap).card = (used c A (vmap af)).card := by
            rw [card_image_of_injective _ cmap.injective, ← p6c (g6l s1.uYes a), hu_eq]
          have hEq := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          exact hs1.orUNo_sound (a := af) (bits := 0x3f - get6 s1.uYes a) fun j hj hmem => by
            rw [tbc6 (g6l s1.uYes a) j.isLt, Bool.not_eq_true'] at hj; rw [← hEq] at hmem
            obtain ⟨j', hj', he⟩ := mem_image.mp hmem; have : j' = j := cmap.injective he; subst this
            rw [(mem_filter.mp hj').2] at hj; exact Bool.noConfusion hj
        . exact hs1
      have hs2_ry : s2.rYes = cur.rYes := by dsimp only [s2]; split_ifs <;> exact hs1_ry
      have hs2_rn : s2.rNo = cur.rNo := by dsimp only [s2]; split_ifs <;> exact hs1_rn
      let s2b := if effU s2 a == 6 - popc6 (get6 s2.uNo a) then { s2 with uYes := or6 s2.uYes a (0x3f - get6 s2.uNo a) } else s2
      have hs2b : Snd hL hM hc maxRd minU0 m vmap cmap A s2b := by
        dsimp only [s2b]; split_ifs with heq
        . have hbeq := beq_iff_eq.mp heq
          have heff := hs2.effU_le_used af; have hun2 := hs2.used_le_six_sub_un af; rw [haf] at heff hun2
          have hu_eq : (used c A (vmap af)).card = 6 - popc6 (get6 s2.uNo a) := by omega
          have hsub : used c A (vmap af) ⊆ (univ.filter fun j : Fin 6 => (0x3f - get6 s2.uNo a).testBit j.val = true).image cmap := by
            intro col hcol; let j := cmap.symm col; have hjc : cmap j = col := cmap.apply_symm_apply col
            refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, hjc⟩
            rw [tbc6 (g6l s2.uNo a) j.isLt, Bool.not_eq_true']
            exact Bool.eq_false_iff.mpr fun h => hs2.huNo af j h (hjc ▸ hcol)
          have hcomp_card : (univ.filter fun j : Fin 6 => (0x3f - get6 s2.uNo a).testBit j.val = true).card = 6 - popc6 (get6 s2.uNo a) := by
            have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (fun j => (get6 s2.uNo a).testBit j.val = true)
            rw [card_univ, Fintype.card_fin, ← p6c (g6l s2.uNo a)] at h1
            have heq_f : (univ.filter fun j : Fin 6 => (0x3f - get6 s2.uNo a).testBit j.val = true) =
                (univ.filter fun j : Fin 6 => ¬ (get6 s2.uNo a).testBit j.val = true) := by
              ext j; simp only [mem_filter, mem_univ, true_and, tbc6 (g6l s2.uNo a) j.isLt, Bool.not_eq_true']
              cases (get6 s2.uNo a).testBit j.val <;> decide
            rw [heq_f]; omega
          have hcard : ((univ.filter fun j : Fin 6 => (0x3f - get6 s2.uNo a).testBit j.val = true).image cmap).card = (used c A (vmap af)).card := by
            rw [card_image_of_injective _ cmap.injective, hcomp_card, hu_eq]
          have hEq := eq_of_subset_of_card_le hsub (le_of_eq hcard)
          exact hs2.orUYes_sound (a := af) (bits := 0x3f - get6 s2.uNo a) fun j hj => by
            rw [hEq]; exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
        . exact hs2
      have hs2b_ry : s2b.rYes = cur.rYes := by dsimp only [s2b]; split_ifs <;> exact hs2_ry
      have hs2b_rn : s2b.rNo = cur.rNo := by dsimp only [s2b]; split_ifs <;> exact hs2_rn
      let s3 := if get4 s2b.rdLo a + get4 s2b.acCnt a == pdMax cur a then { s2b with aNo := or6 s2b.aNo a (0x3f - get6 s2b.aMask a) } else s2b
      have hs3 : Snd hL hM hc maxRd minU0 m vmap cmap A s3 := by
        dsimp only [s3]; split_ifs with heq
        . have hbeq := beq_iff_eq.mp heq
          have hlo3 := hs2b.hrdLo af; have hac3 := hs2b.hacCnt af; have hpm3 := hs2b.pdMax_bound af
          have hres3 := residual_split hs2b.hA (vmap af)
          have hpm_eq : pdMax s2b a = pdMax cur a := by
            dsimp only [pdMax, s2b, s2, s1, setRdHi, setRdLo]; split_ifs <;> rfl
          rw [haf] at hlo3 hac3 hpm3; rw [hpm_eq] at hpm3
          have hac_eq : ac A (vmap af) = get4 s2b.acCnt a := by omega
          have hsub : (univ.filter fun j : Fin 6 => (get6 s2b.aMask a).testBit j.val = true).image cmap ⊆ pc A (vmap af) := by
            intro col hcol; obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol; exact hs2b.haMask af j (mem_filter.mp hj).2
          have hpc_card : (pc A (vmap af)).card = ac A (vmap af) := by
            unfold pc; exact card_image_of_injOn fun x hx y hy he => by
              by_contra hn; exact disjoint_left.mp ((hs2b.hA.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hn).2 he)
                (mem_filter.mp hx).2 (mem_filter.mp hy).2
          have hcard : ((univ.filter fun j : Fin 6 => (get6 s2b.aMask a).testBit j.val = true).image cmap).card = (pc A (vmap af)).card := by
            rw [card_image_of_injective _ cmap.injective, ← p6c (g6l s2b.aMask a), ← hs2b.hacCnt_eq af, haf, hpc_card, hac_eq]
          have hEq := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          exact hs2b.orANo_sound (a := af) (bits := 0x3f - get6 s2b.aMask a) fun j hj hmem => by
            rw [tbc6 (g6l s2b.aMask a) j.isLt, Bool.not_eq_true'] at hj; rw [← hEq] at hmem
            obtain ⟨j', hj', he⟩ := mem_image.mp hmem; have : j' = j := cmap.injective he; subst this
            rw [(mem_filter.mp hj').2] at hj; exact Bool.noConfusion hj
        . exact hs2b
      have hs3_ry : s3.rYes = cur.rYes := by dsimp only [s3]; split_ifs <;> exact hs2b_ry
      have hs3_rn : s3.rNo = cur.rNo := by dsimp only [s3]; split_ifs <;> exact hs2b_rn
      let s4 := if get4 s3.rdLo a == 12 - popc12 (get12 cur.rNo a)
           then { s3 with rYes := orMaskRYes s3.rYes a (0xfff - get12 s3.rNo a) } else s3
      have hs4 : Snd hL hM hc maxRd minU0 m vmap cmap A s4 := by
        dsimp only [s4]; split_ifs with heq
        . have hbeq := beq_iff_eq.mp heq
          have hlo3 := hs3.hrdLo af; have hrn3 := hs3.rdeg_le_twelve_sub_rn af; rw [haf] at hlo3 hrn3; rw [hs3_rn] at hrn3
          have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
          let S_no : B := (univ.filter fun w : Fin 12 => (get12 s3.rNo a).testBit w.val = true).image vmap
          have hdisj : Disjoint (nb (remaining M A) (vmap af)) S_no := disjoint_left.mpr fun y h1 h2 => by
            obtain ⟨w, hw, rfl⟩ := mem_image.mp h2; exact hs3.hrNo af w (mem_filter.mp hw).2 (mem_nb.mp h1)
          have hpc12 : popc12 (get12 cur.rNo a) ≤ 12 := by
            rw [p12c (g12l cur.rNo a)]; exact (card_filter_le _ _).trans (by simp)
          have hcard : (nb (remaining M A) (vmap af) ∪ S_no).card = 12 := by
            rw [card_union_of_disjoint hdisj, nb_card hrem2, ← rdeg, card_image_of_injective _ vmap.injective, ← p12c (g12l s3.rNo a), hs3_rn]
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
      let s5 := if popc12 (get12 cur.rYes a) == get4 s4.rdHi a then { s4 with rNo := orMaskRYes s4.rNo a (0xfff - get12 s4.rYes a) } else s4
      have hs5 : Snd hL hM hc maxRd minU0 m vmap cmap A s5 := by
        dsimp only [s5]; split_ifs with heq
        . have hry_le : popc12 (get12 cur.rYes a) ≤ popc12 (get12 s4.rYes a) := by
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
            rw [card_image_of_injective _ vmap.injective, ← p12c (g12l s4.rYes a), nb_card hrem2, ← rdeg]
            have := beq_iff_eq.mp heq; have hry4 := hs4.ry_le_rdeg af; have hhi4 := hs4.hrdHi af; rw [haf] at hry4 hhi4; omega
          have hEq := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          have hall_no : ∀ w : Fin 12, (0xfff - get12 s4.rYes a).testBit w.val = true -> ({vmap af, vmap w} : B) ∉ remaining M A := by
            intro w hw hmem; rw [tbc12 (g12l s4.rYes a) w.isLt, Bool.not_eq_true'] at hw
            have hnb : vmap w ∈ nb (remaining M A) (vmap af) := mem_nb.mpr hmem; rw [← hEq] at hnb
            obtain ⟨w', hw', he⟩ := mem_image.mp hnb; have : w' = w := vmap.injective he; subst this
            rw [(mem_filter.mp hw').2] at hw; exact Bool.noConfusion hw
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

private lemma Snd.sumSlackUpd_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (hle : sumRdUy s ≤ 100) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (sumSlackUpd s (100 - sumRdUy s)) := by
  have hsum_le : ∑ v : Fin 12, (rdeg M A (vmap v) + (used c A (vmap v)).card) ≤ 100 := by
    have h1 := sum_rdeg_add_used_le_100 hL hM hc hs.hA
    rw [sum_add_distrib, Equiv.sum_comp vmap (rdeg M A), Equiv.sum_comp vmap (fun x => (used c A x).card)]; exact h1
  have hgap : ∀ a : Fin 12, (rdeg M A (vmap a) + (used c A (vmap a)).card) - (get4 s.rdLo a.val + effU s a.val) ≤ 100 - sumRdUy s := by
    intro a; rw [sumRdUy_eq]
    have h1 : ∑ v ∈ (univ : Finset (Fin 12)).erase a, (get4 s.rdLo v.val + effU s v.val) ≤
        ∑ v ∈ (univ : Finset (Fin 12)).erase a, (rdeg M A (vmap v) + (used c A (vmap v)).card) :=
      sum_le_sum fun v _ => Nat.add_le_add (hs.hrdLo v) (hs.effU_le_used v)
    have h2 := add_sum_erase (univ : Finset (Fin 12)) (fun v => get4 s.rdLo v.val + effU s v.val) (mem_univ a)
    have h3 := add_sum_erase (univ : Finset (Fin 12)) (fun v => rdeg M A (vmap v) + (used c A (vmap v)).card) (mem_univ a)
    omega
  have hgo : ∀ (rem : Nat) (cur : State), rem ≤ 12 ->
      cur.rdLo = s.rdLo -> cur.uYes = s.uYes -> cur.uLo = s.uLo ->
      Snd hL hM hc maxRd minU0 m vmap cmap A cur ->
      Snd hL hM hc maxRd minU0 m vmap cmap A (sumSlackUpd.go (100 - sumRdUy s) rem cur) := by
    intro rem; induction rem with
    | zero => intro cur _ _ _ _ hcur; exact hcur
    | succ rem ih =>
      intro cur hrem hrdl huy hulo hcur; unfold sumSlackUpd.go; dsimp only
      let a : Nat := 11 - rem
      have ha12 : a < 12 := by omega
      let af : Fin 12 := ⟨a, ha12⟩
      have hga := hgap af; have hrl := hcur.hrdLo af; have huf := hcur.effU_le_used af
      have haf : af.val = a := rfl; rw [haf] at hga hrl huf
      have hcur_eq : get4 cur.rdLo a = get4 s.rdLo a /\ effU cur a = effU s a := by simp [effU, hrdl, huy, hulo]
      have hs1 := hcur.setRdHi_sound (a := af) (val := get4 cur.rdLo a + (100 - sumRdUy s)) (by have := hcur_eq.2; rw [hcur_eq.1]; omega)
      set s1 := setRdHi cur a (get4 cur.rdLo a + (100 - sumRdUy s))
      have hs1_rdLo : s1.rdLo = s.rdLo := by dsimp only [s1, setRdHi]; split_ifs <;> exact hrdl
      have hs1_uYes : s1.uYes = s.uYes := by dsimp only [s1, setRdHi]; split_ifs <;> exact huy
      have hs1_uLo : s1.uLo = s.uLo := by dsimp only [s1, setRdHi]; split_ifs <;> exact hulo
      by_cases hc0 : ((100 - sumRdUy s) == 0 && popc6 (get6 s1.uYes a) == effU s1 a) = true
      . rw [if_pos hc0]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc0
        have hcard_eq : (used c A (vmap af)).card = popc6 (get6 s1.uYes a) := by
          have h1 := hs1.uy_le_used af; have h2 : effU s1 a = effU s a := by simp [effU, hs1_uYes, hs1_uLo]
          have h3 : get4 s1.rdLo a = get4 s.rdLo a := by rw [hs1_rdLo]
          have h4 := hs1.hrdLo af; rw [haf] at h1 h4; rw [h3] at h4; have := hc0.1; have := hc0.2; omega
        have hs2 : Snd hL hM hc maxRd minU0 m vmap cmap A { s1 with uNo := or6 s1.uNo a (0x3f - get6 s1.uYes a) } := by
          refine hs1.orUNo_sound (a := af) (bits := 0x3f - get6 s1.uYes a) fun j hj => ?_
          rw [tbc6 (g6l s1.uYes a) j.isLt, Bool.not_eq_true'] at hj; intro hmem
          let S1 : Finset (Fin 6) := univ.filter fun k => (get6 s1.uYes a).testBit k.val = true
          have hsub : (insert j S1).image cmap ⊆ used c A (vmap af) := by
            intro col hcol; obtain ⟨k, hk, rfl⟩ := mem_image.mp hcol
            rcases mem_insert.mp hk with rfl | hk1; exact hmem; exact hs1.huYes af k (mem_filter.mp hk1).2
          have hnot : j ∉ S1 := by simp [S1, hj]
          have hle := card_le_card hsub
          rw [card_image_of_injective _ cmap.injective, card_insert_of_notMem hnot, ← p6c (g6l s1.uYes a)] at hle
          omega
        exact ih _ (by omega) hs1_rdLo hs1_uYes hs1_uLo hs2
      . rw [if_neg hc0]
        exact ih _ (by omega) hs1_rdLo hs1_uYes hs1_uLo hs1
  exact hgo 12 s (le_refl _) rfl rfl rfl hs

private lemma Snd.applyL3All_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {uf vf wf : Fin 12} {cf : Fin 6}
    (hp : (({vmap vf, vmap wf} : B), cmap cf) ∈ A)
    (hvuR : ({vmap vf, vmap uf} : B) ∈ remaining M A)
    (hcuN : cmap cf ∉ used c A (vmap uf)) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (applyL3All s uf.val vf.val wf.val cf.val) := by
  have hgo : ∀ (rem : Nat) (cur : State), rem ≤ 12 -> Snd hL hM hc maxRd minU0 m vmap cmap A cur -> Snd hL hM hc maxRd minU0 m vmap cmap A (applyL3All.go uf.val vf.val wf.val (1 <<< cf.val) rem cur) := by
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
      have hs1 : Snd hL hM hc maxRd minU0 m vmap cmap A
          (if (get12 cur.rYes wf.val &&& (1 <<< zf.val)) != 0 then { cur with uYes := or6 cur.uYes zf.val (1 <<< cf.val) } else cur) := by
        split_ifs with hwz
        . rw [bzs] at hwz; have hcz := no_two_add_after_drop hcur.hA hcur.hmin hp hvuR hcuN (hcur.hrYes wf zf hwz) hzu_ne
          exact hcur.orUYes_sound (a := zf) (bits := 1 <<< cf.val) fun j hj => by rw [tb1s] at hj; rw [show j = cf from Fin.ext (of_decide_eq_true hj).symm]; exact hcz
        . exact hcur
      set s1 := if (get12 cur.rYes wf.val &&& (1 <<< zf.val)) != 0
           then { cur with uYes := or6 cur.uYes zf.val (1 <<< cf.val) } else cur
      have hs2 : Snd hL hM hc maxRd minU0 m vmap cmap A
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {v u w : Fin 12} {j : Fin 6}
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
private lemma Snd.op7_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) (h5 : popc12 (mkMustD9 s) = 5) :
    Snd hL hM hc maxRd minU0 m vmap cmap A { s with cap8 := s.cap8 ||| (0xfff - mkMustD9 s) } := by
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {af bf : Fin 12}
    (habR : ({vmap af, vmap bf} : B) ∈ remaining M A) :
    let ov := popc6 (get6 s.uYes af.val &&& get6 s.uYes bf.val); let lim := sumCap s af.val + sumCap s bf.val - 6; let s1 := { s with uYes := or6 (or6 s.uYes af.val (get6 s.uNo bf.val)) bf.val (get6 s.uNo af.val) }; let s2 := if lim ≥ ov + get4 s1.rdLo bf.val then setRdHi s1 af.val (lim - ov - get4 s1.rdLo bf.val) else s1; let s3 := if lim ≥ ov + get4 s2.rdLo af.val then setRdHi s2 bf.val (lim - ov - get4 s2.rdLo af.val) else s2
    Snd hL hM hc maxRd minU0 m vmap cmap A s3 := by
  intro ov lim s1 s2 s3
  have huniv : used c A (vmap af) ∪ used c A (vmap bf) = univ := by
    apply eq_univ_of_forall; intro j; by_contra hnj; rw [mem_union, not_or] at hnj
    exact disjoint_left.mp (free_disj_of_rem hs.hA hs.hmin habR)
      (mem_sdiff.mpr ⟨mem_univ j, hnj.1⟩) (mem_sdiff.mpr ⟨mem_univ j, hnj.2⟩)
  have hs1a := hs.orUYes_sound (a := af) (bits := get6 s.uNo bf.val) fun j hj =>
    (mem_union.mp (huniv ▸ mem_univ (cmap j))).resolve_right (hs.huNo bf j hj)
  have hs1 : Snd hL hM hc maxRd minU0 m vmap cmap A s1 :=
    hs1a.orUYes_sound (a := bf) (bits := get6 s.uNo af.val) fun j hj =>
      (mem_union.mp (huniv ▸ mem_univ (cmap j))).resolve_left (hs.huNo af j hj)
  have hcap := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin habR (hs.sumCap_bound af) (hs.sumCap_bound bf); have hov := hs.inter_uYes_le af bf
  have hs2 : Snd hL hM hc maxRd minU0 m vmap cmap A s2 := by
    dsimp only [s2]; split_ifs with hge
    . have hrb := hs1.hrdLo bf; exact hs1.setRdHi_sound (a := af) (by omega)
    . exact hs1
  dsimp only [s3]; split_ifs with hge
  . have hra := hs2.hrdLo af; exact hs2.setRdHi_sound (a := bf) (by omega)
  . exact hs2
private lemma Snd.op12_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {uf vf wf : Fin 12} {cf : Fin 6}
    (hp : (({vmap vf, vmap wf} : B), cmap cf) ∈ A)
    (hvuR : ({vmap vf, vmap uf} : B) ∈ remaining M A)
    (hcuN : cmap cf ∉ used c A (vmap uf)) :
    let s1 := { s with uYes := or6 (or6 s.uYes wf.val (get6 s.uNo vf.val)) vf.val (get6 s.uNo wf.val) }; let rlu := get4 s1.rdLo uf.val; let s2 := if rlu > 0 then setRdLo s1 wf.val (rlu - 1) else s1
    Snd hL hM hc maxRd minU0 m vmap cmap A (applyL3All s2 uf.val vf.val wf.val cf.val) := by
  intro s1 rlu s2; have huvR : ({vmap uf, vmap vf} : B) ∈ remaining M A := Finset.pair_comm (vmap vf) (vmap uf) ▸ hvuR; have huniv := recolor_used_univ hs.hA hs.hmin huvR hp hcuN; have hrge := (swap_rdeg_ge hs.hA hs.hmin huvR hp hcuN).2
  have hs1a := hs.orUYes_sound (a := wf) (bits := get6 s.uNo vf.val) fun j hj =>
    (mem_union.mp (huniv ▸ mem_univ (cmap j))).resolve_left (hs.huNo vf j hj)
  have hs1 : Snd hL hM hc maxRd minU0 m vmap cmap A s1 :=
    hs1a.orUYes_sound (a := vf) (bits := get6 s.uNo wf.val) fun j hj =>
      (mem_union.mp (huniv ▸ mem_univ (cmap j))).resolve_right (hs.huNo wf j hj)
  have hs2 : Snd hL hM hc maxRd minU0 m vmap cmap A s2 := by
    dsimp only [s2]; split_ifs with hpos
    . have hlu := hs1.hrdLo uf; exact hs1.setRdLo_sound (a := wf) (by omega)
    . exact hs1
  exact hs2.applyL3All_sound hp hvuR hcuN
private lemma runBranchAW_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {step : State -> List Nat -> Option (List Nat)}
    (hstep : ∀ vmap cmap A t ts rest, Snd hL hM hc maxRd minU0 m vmap cmap A t -> step t ts = some rest -> False)
    {s : State} {af : Fin 12} {cf : Fin 6} {ts rest : List Nat}
    (hnot_bad_a : ((get6 s.uNo af.val ||| get6 s.aMask af.val ||| get6 s.aNo af.val) &&& (1 <<< cf.val)) = 0)
    (hrun : runBranchAW step s af.val cf.val 12 0 ts = some rest) :
    ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), Snd hL hM hc maxRd minU0 m vmap cmap A s -> cmap cf ∉ pc A (vmap af) := by
  have hgo : ∀ (rem seenW : Nat) (ts0 rest0 : List Nat), rem ≤ 12 -> seenW.testBit af.val = false -> runBranchAW step s af.val cf.val rem seenW ts0 = some rest0 -> (∀ (w : Fin 12), seenW.testBit w.val = true -> ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), Snd hL hM hc maxRd minU0 m vmap cmap A s -> (({vmap af, vmap w} : B), cmap cf) ∉ A) -> ∀ (w : Fin 12), 12 - rem ≤ w.val -> ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign),
          Snd hL hM hc maxRd minU0 m vmap cmap A s -> (({vmap af, vmap w} : B), cmap cf) ∉ A := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _ w hw; omega
    | succ rem ih =>
      intro seenW ts0 rest0 hrem hseen_a hrun hseen; unfold runBranchAW at hrun; dsimp only at hrun
      let wf : Fin 12 := ⟨11 - rem, by omega⟩
      have hstep_w : (∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), Snd hL hM hc maxRd minU0 m vmap cmap A s -> (({vmap af, vmap wf} : B), cmap cf) ∉ A) /\ ∃ seenW' ts', seenW'.testBit af.val = false /\ runBranchAW step s af.val cf.val rem seenW' ts' = some rest0 /\ (∀ (u : Fin 12), seenW'.testBit u.val = true -> ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), Snd hL hM hc maxRd minU0 m vmap cmap A s -> (({vmap af, vmap u} : B), cmap cf) ∉ A) := by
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
              have hnot_wf : ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign), Snd hL hM hc maxRd minU0 m vmap cmap A s -> (({vmap af, vmap wf} : B), cmap cf) ∉ A :=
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
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {step : State -> List Nat -> Option (List Nat)}
    (hstep : ∀ vmap cmap A t ts rest, Snd hL hM hc maxRd minU0 m vmap cmap A t -> step t ts = some rest -> False)
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    {af : Fin 12} {ts rest : List Nat}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    (hneed : popc12 (get12 s.rYes af.val) < get4 s.rdLo af.val)
    (hrun : runBranchE step af.val 12 s ts = some rest) : False := by
  have hgo : ∀ (rem : Nat) (cur : State) (ts0 : List Nat), rem ≤ 12 -> Snd hL hM hc maxRd minU0 m vmap cmap A cur -> (∀ w : Fin 12, w.val < 12 - rem -> (get12 cur.rYes af.val).testBit w.val = false -> (get12 cur.rNo af.val).testBit w.val = true) -> runBranchE step af.val rem cur ts0 = some rest -> ∃ final : State, Snd hL hM hc maxRd minU0 m vmap cmap A final /\ final.rYes = cur.rYes /\ final.rdLo = cur.rdLo /\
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
          have hno_step : ∀ vmap' : Fin 12 ≃ V, Snd hL hM hc maxRd minU0 m vmap' cmap A cur -> ({vmap' af, vmap' wf} : B) ∉ remaining M A :=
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

private lemma ex_bit_of_ne_zero {x : Nat} (hx : x ≠ 0) : ∃ k, x.testBit k = true := by
  by_contra hall; push Not at hall
  have h0 : x = 0 := Nat.eq_of_testBit_eq fun k => by
    have hk := hall k; rw [Nat.zero_testBit]; cases h : x.testBit k; rfl; exact (hk h).elim
  exact hx h0

set_option maxHeartbeats 600000 in
private lemma op0_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) {tok : Nat} {tl rest : List Nat}
    (hrun : (let a := (tok >>> 5) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 s.rYes a); let rn := popc12 (get12 s.rNo a)
      let uy := effU s a; let un := popc6 (get6 s.uNo a)
      let tdLo := popc6 (get6 s.uYes a &&& get6 s.aNo a)
      let sCap := sumCap s a; let pMax := pdMax s a; let acA := get4 s.acCnt a
      let nLo := max (get4 s.rdLo a) ry
      let nHi := min (get4 s.rdHi a) (min s.maxRd (min (12 - rn) (min (sCap - uy) (min (pMax - acA) (11 - acA - 2 * tdLo)))))
      let uHi := min (6 - un) (sCap - nLo)
      let needA := if 2 * uy + nLo > 11 then 2 * uy + nLo - 11 else 0
      let avACnt := popc6 (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a))
      let pdLo := nLo + max acA needA
      if (get12 s.rYes a &&& get12 s.rNo a) != 0 ||
         (get6 s.uYes a &&& get6 s.uNo a) != 0 ||
         (get6 s.aMask a &&& (get6 s.uNo a ||| get6 s.aNo a)) != 0 ||
         (get12 s.aNbr a &&& (get12 s.rYes a ||| get12 s.aForb a)) != 0 ||
         nLo > nHi || uy > uHi || avACnt + acA < needA || pdLo > pMax
      then some tl else none) = some rest) : False := by
  dsimp only at hrun; set a := (tok >>> 5) &&& 15
  by_cases ha12 : a ≥ 12
  . rw [if_pos ha12] at hrun; exact nomatch hrun
  rw [if_neg ha12] at hrun
  let af : Fin 12 := ⟨a, by omega⟩
  have haf : af.val = a := rfl
  by_cases hdead : ((get12 s.rYes a &&& get12 s.rNo a) != 0 || (get6 s.uYes a &&& get6 s.uNo a) != 0 || (get6 s.aMask a &&& (get6 s.uNo a ||| get6 s.aNo a)) != 0 || (get12 s.aNbr a &&& (get12 s.rYes a ||| get12 s.aForb a)) != 0 || decide (max (get4 s.rdLo a) (popc12 (get12 s.rYes a)) > min (get4 s.rdHi a) (min s.maxRd (min (12 - popc12 (get12 s.rNo a)) (min (sumCap s a - effU s a) (min (pdMax s a - get4 s.acCnt a) (11 - get4 s.acCnt a - 2 * popc6 (get6 s.uYes a &&& get6 s.aNo a))))))) || decide (effU s a > min (6 - popc6 (get6 s.uNo a)) (sumCap s a - max (get4 s.rdLo a) (popc12 (get12 s.rYes a)))) || decide (popc6 (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)) + get4 s.acCnt a < (if 2 * effU s a + max (get4 s.rdLo a) (popc12 (get12 s.rYes a)) > 11 then 2 * effU s a + max (get4 s.rdLo a) (popc12 (get12 s.rYes a)) - 11 else 0)) || decide (max (get4 s.rdLo a) (popc12 (get12 s.rYes a)) + max (get4 s.acCnt a) (if 2 * effU s a + max (get4 s.rdLo a) (popc12 (get12 s.rYes a)) > 11 then 2 * effU s a + max (get4 s.rdLo a) (popc12 (get12 s.rYes a)) - 11 else 0) > pdMax s a)) = true
  swap
  . rw [if_neg hdead] at hrun; exact nomatch hrun
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hdead
  rcases hdead with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  . have ⟨j, hj⟩ : ∃ j, j < 12 /\ (get12 s.rYes a &&& get12 s.rNo a).testBit j = true := by
      by_contra hall; push_neg at hall; apply h1; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < 12
      . exact Bool.eq_false_iff.mpr (hall j hj)
      . exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 12 from al4k (g12l _ _)) (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.not_lt.mp hj)))
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact hs.hrNo af ⟨j, hj.1⟩ hj.2.2 (hs.hrYes af ⟨j, hj.1⟩ hj.2.1)
  . have ⟨j, hj⟩ : ∃ j, j < 6 /\ (get6 s.uYes a &&& get6 s.uNo a).testBit j = true := by
      by_contra hall; push_neg at hall; apply h2; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < 6
      . exact Bool.eq_false_iff.mpr (hall j hj)
      . exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 6 from al64 (g6l _ _)) (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.not_lt.mp hj)))
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact hs.huNo af ⟨j, hj.1⟩ hj.2.2 (hs.huYes af ⟨j, hj.1⟩ hj.2.1)
  . have ⟨j, hj⟩ : ∃ j, j < 6 /\ (get6 s.aMask a &&& (get6 s.uNo a ||| get6 s.aNo a)).testBit j = true := by
      by_contra hall; push_neg at hall; apply h3; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < 6
      . exact Bool.eq_false_iff.mpr (hall j hj)
      . exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 6 from al64 (ol64 (g6l _ _) (g6l _ _))) (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.not_lt.mp hj)))
    rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true] at hj
    rcases Bool.or_eq_true_iff.mp hj.2.2 with hu | ha
    . exact hs.huNo af ⟨j, hj.1⟩ hu (mem_union_right _ (hs.haMask af ⟨j, hj.1⟩ hj.2.1))
    . exact hs.haNo af ⟨j, hj.1⟩ ha (hs.haMask af ⟨j, hj.1⟩ hj.2.1)
  . have ⟨j, hj⟩ : ∃ j, j < 12 /\ (get12 s.aNbr a &&& (get12 s.rYes a ||| get12 s.aForb a)).testBit j = true := by
      by_contra hall; push_neg at hall; apply h4; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < 12
      . exact Bool.eq_false_iff.mpr (hall j hj)
      . exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 12 from al4k (ol4k (g12l _ _) (g12l _ _))) (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.not_lt.mp hj)))
    rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true] at hj
    rcases Bool.or_eq_true_iff.mp hj.2.2 with hr | hf
    . exact (mem_sdiff.mp (hs.hrYes af ⟨j, hj.1⟩ hr)).2 (hs.haNbr af ⟨j, hj.1⟩ hj.2.1)
    . exact hs.haForb af ⟨j, hj.1⟩ hf (hs.haNbr af ⟨j, hj.1⟩ hj.2.1)
  . have h1 := hs.hrdLo af; have h2 := hs.ry_le_rdeg af; have h3 := hs.hrdHi af; have h4 := hs.hmaxRd (vmap af); have hcmr := hs.hs_maxRd; have h5 := hs.rdeg_le_twelve_sub_rn af; have h6 := hs.sumCap_bound af; have h7 := hs.effU_le_used af; have h8 := residual_split hs.hA (vmap af); have h9 := hs.pdMax_bound af; have h10 := hs.hacCnt af; have h11 := hs.tdLo_le_td af; have h12 := d_bound_quad hM (vmap af); rw [haf] at h1 h2 h3 h5 h6 h7 h9 h10 h11; omega
  . have h1 := hs.hrdLo af; have h2 := hs.ry_le_rdeg af; have h3 := hs.effU_le_used af; have h4 := hs.used_le_six_sub_un af; have h5 := hs.sumCap_bound af; rw [haf] at h1 h2 h3 h4 h5; omega
  . have hlo1 := hs.hrdLo af; have hlo2 := hs.ry_le_rdeg af; have huy := hs.effU_le_used af; have hna := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap af)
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
        popc6 (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)) + get4 s.acCnt a := by
      calc ac A (vmap af) = (pc A (vmap af)).card := hpc_card.symm
        _ ≤ ((univ.filter fun j : Fin 6 => (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)).testBit j.val = true).image cmap).card + ((univ.filter fun j : Fin 6 => (get6 s.aMask a).testBit j.val = true).image cmap).card := (card_le_card hsub).trans (card_union_le _ _)
        _ = (univ.filter fun j : Fin 6 => (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)).testBit j.val = true).card + (univ.filter fun j : Fin 6 => (get6 s.aMask a).testBit j.val = true).card := by rw [card_image_of_injective _ cmap.injective, card_image_of_injective _ cmap.injective]
        _ = popc6 (0x3f - (get6 s.uNo a ||| get6 s.aMask a ||| get6 s.aNo a)) + get4 s.acCnt a := by rw [← p6c (sl64 _), ← p6c (g6l _ _), ← hs.hacCnt_eq af, haf]
    rw [haf] at hlo1 hlo2 huy; split_ifs at h7 <;> omega
  . have hlo1 := hs.hrdLo af; have hlo2 := hs.ry_le_rdeg af; have huy := hs.effU_le_used af; have hac := hs.hacCnt af; have hpm := hs.pdMax_bound af; have hna := ac_ge_of_rdeg_used_pd9 hM hc hs.hA (vmap af); have hres := residual_split hs.hA (vmap af); rw [haf] at hlo1 hlo2 huy hac hpm; split_ifs at h8 <;> omega

set_option maxHeartbeats 2400000 in
private theorem runStep_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat} {okLeaf : State -> Bool}
    (hok : ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign) (s : State),
      Snd hL hM hc maxRd minU0 m vmap cmap A s -> okLeaf s = true -> False) :
    ∀ (fuel : Nat) (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign) (s : State)
      (toks rest : List Nat),
      Snd hL hM hc maxRd minU0 m vmap cmap A s ->
      runStep okLeaf fuel s toks = some rest -> False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ hrun; simp [runStep] at hrun
  | succ fuel ih =>
    intro vmap cmap A s toks rest hs hrun
    cases toks with
    | nil => simp [runStep] at hrun
    | cons tok tl =>
      unfold runStep at hrun; dsimp only at hrun
      split at hrun
      · exact op0_sound hs hrun
      · split_ifs at hrun with hgt
        have hle : sumRdUy s ≤ ∑ v : Fin 12, (rdeg M A (vmap v) + (used c A (vmap v)).card) := by
          rw [sumRdUy_eq]; exact sum_le_sum fun v _ => Nat.add_le_add (hs.hrdLo v) (hs.effU_le_used v)
        have h100 := sum_rdeg_add_used_le_100 hL hM hc hs.hA
        rw [sum_add_distrib, Equiv.sum_comp vmap (rdeg M A), Equiv.sum_comp vmap (fun x => (used c A x).card)] at hle; omega
      · split_ifs at hrun with hgt
        have hsub : (univ.filter fun v : Fin 12 => (mkMustD9 s).testBit v.val = true).image vmap ⊆
            univ.filter fun x : V => pd M x = 9 := by
          intro x hx; obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact mem_filter.mpr ⟨mem_univ _, hs.mustD9_pd9 v (mem_filter.mp hv).2⟩
        have hle := (card_le_card hsub).trans (card_D9_le_five hL hM)
        rw [card_image_of_injective _ vmap.injective, ← p12c (mkMustD9_lt s)] at hle; omega
      · set a := (tok >>> 5) &&& 15; set b := (tok >>> 9) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (b ≥ 12)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        split_ifs at hrun with hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; rw [bzs] at hp
        let af : Fin 12 := ⟨a, hbad.1⟩; let bf : Fin 12 := ⟨b, hbad.2⟩
        have hcap := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin (hs.hrYes af bf hp.1) (hs.sumCap_bound af) (hs.sumCap_bound bf)
        have hov := hs.inter_uYes_le af bf; have hla := hs.hrdLo af; have hlb := hs.hrdLo bf
        dsimp only [af, bf] at hov hla hlb hcap; omega
      · exact ih vmap cmap A (vUpdAll s) tl rest hs.vUpdAll_sound hrun
      · split_ifs at hrun with hne
        have h5 : popc12 (mkMustD9 s) = 5 := by by_contra h; exact hne (bne_iff_ne.mpr h)
        exact ih vmap cmap A _ tl rest (hs.op7_sound h5) hrun
      · set a := (tok >>> 5) &&& 15; set b := (tok >>> 9) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (b ≥ 12) || (get12 s.rYes a &&& (1 <<< b)) == 0) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le] at hbad
        let af : Fin 12 := ⟨a, hbad.1.1⟩; let bf : Fin 12 := ⟨b, hbad.1.2⟩
        have habR := hs.hrYes af bf (by rw [← bzs]; exact bne_iff_ne.mpr hbad.2)
        exact ih vmap cmap A _ tl rest (hs.op10_sound habR) hrun
      · set a := (tok >>> 5) &&& 15; set b := (tok >>> 9) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (b ≥ 12)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        let af : Fin 12 := ⟨a, hbad.1⟩; let bf : Fin 12 := ⟨b, hbad.2⟩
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
          . have hcap := inter_used_add_rdeg_le_cap hM hc hs.hA hs.hmin habR (hs.sumCap_bound af) (hs.sumCap_bound bf)
            have hi := hs.inter_uYes_le af bf; have hla := hs.hrdLo af; have hlb := hs.hrdLo bf
            have haf : af.val = a := rfl; have hbf : bf.val = b := rfl
            rw [haf] at hi hla hcap; rw [hbf] at hi hlb hcap; have := of_decide_eq_true hov; omega
        exact ih vmap cmap A _ tl rest (hs.orRNo_sound (a := af) (b := bf) hnot) hrun
      · set k := (tok >>> 5) &&& 31; set dir := (tok >>> 10) &&& 1; set u := (tok >>> 11) &&& 15
        by_cases hu12 : u ≥ 12
        . rw [if_pos hu12] at hrun; exact nomatch hrun
        rw [if_neg hu12] at hrun
        cases hget : getAEdge s.aEdges k with
        | none => rw [hget] at hrun; exact nomatch hrun
        | some edge =>
          rcases edge with ⟨eu, ev, col⟩
          rw [hget] at hrun; dsimp only at hrun
          obtain ⟨heu, hev, hcol, hmemA, _⟩ := hs.haEdges _ (getAEdge_mem hget)
          set v := if dir == 0 then eu else ev; set w := if dir == 0 then ev else eu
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
      · set a := (tok >>> 5) &&& 15; set col := (tok >>> 9) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (col ≥ 6)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        cases h1 : runStep okLeaf fuel { s with uNo := or6 s.uNo a (1 <<< col) } tl with
        | none => rw [h1] at hrun; exact nomatch hrun
        | some ts' =>
          rw [h1] at hrun
          have hno : ∀ cmap' : Fin 6 ≃ I, Snd hL hM hc maxRd minU0 m vmap cmap' A
              { s with uNo := or6 s.uNo a (1 <<< col) } -> False := fun cmap' hs' =>
            ih vmap cmap' A _ tl ts' hs' h1
          exact ih vmap cmap A _ ts' rest (setUYesSameC_sound hs (a := ⟨a, hbad.1⟩) (col := ⟨col, hbad.2⟩) hno) hrun
      · split_ifs at hrun with hgt
        . have hle : sumRdUy s ≤ ∑ v : Fin 12, (rdeg M A (vmap v) + (used c A (vmap v)).card) := by
            rw [sumRdUy_eq]; exact sum_le_sum fun v _ => Nat.add_le_add (hs.hrdLo v) (hs.effU_le_used v)
          have h100 := sum_rdeg_add_used_le_100 hL hM hc hs.hA
          rw [sum_add_distrib, Equiv.sum_comp vmap (rdeg M A), Equiv.sum_comp vmap (fun x => (used c A x).card)] at hle; omega
        . exact ih vmap cmap A _ tl rest (hs.sumSlackUpd_sound (by omega)) hrun
      · set k := (tok >>> 5) &&& 31; set dir := (tok >>> 10) &&& 1
        by_cases hm0 : (s.minU0 == 0) = true
        . rw [if_pos hm0] at hrun; exact nomatch hrun
        rw [if_neg hm0] at hrun
        cases hget : getAEdge s.aEdges k with
        | none => rw [hget] at hrun; exact nomatch hrun
        | some edge =>
          rcases edge with ⟨eu, ev, col⟩
          rw [hget] at hrun; dsimp only at hrun
          obtain ⟨heu, hev, hcol, hmemA, _⟩ := hs.haEdges _ (getAEdge_mem hget)
          set y := if dir == 0 then eu else ev; set w := if dir == 0 then ev else eu
          let yf : Fin 12 := ⟨y, by dsimp [y]; split_ifs <;> assumption⟩
          let wf : Fin 12 := ⟨w, by dsimp [w]; split_ifs <;> assumption⟩
          let cf : Fin 6 := ⟨col, hcol⟩
          have hp : (({vmap yf, vmap wf} : B), cmap cf) ∈ A := by
            by_cases hd0 : (dir == 0) = true
            . simpa [yf, wf, y, w, hd0, cf] using hmemA
            . have hd0f := Bool.eq_false_iff.mpr hd0; rw [Finset.pair_comm]; simpa [yf, wf, y, w, hd0f, cf] using hmemA
          by_cases hbad : (((get12 s.rYes 0 &&& (1 <<< y)) == 0) || ((get6 s.uNo 0 &&& (1 <<< col)) == 0)) = true
          . rw [if_pos hbad] at hrun; exact nomatch hrun
          rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
          have hpos : minU0 > 0 := by have hne : s.minU0 ≠ 0 := fun h => hm0 (beq_iff_eq.mpr h); rw [← hs.hs_minU0]; omega
          have hrem := hs.hrYes 0 yf (by rw [← bzs]; exact bne_iff_ne.mpr hbad.1)
          have hfree := hs.huNo 0 cf (by rw [← bzs]; exact bne_iff_ne.mpr hbad.2)
          have hle := hs.hminU0 yf wf cf hpos hrem hfree hp
          exact ih vmap cmap A _ tl rest (hs.setULo_sound (a := wf) (by rw [hs.hs_minU0]; exact hle)) hrun
      · set a := (tok >>> 5) &&& 15; set col := (tok >>> 9) &&& 15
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
          have hno_c : ∀ cmap' : Fin 6 ≃ I, Snd hL hM hc maxRd minU0 m vmap cmap' A s -> cmap' cf ∉ pc A (vmap af) :=
            fun cmap' hs' => runBranchAW_sound (fun v' c' A' t ts r ht hr => ih v' c' A' t ts r ht hr) hnb0 hbr vmap cmap' A hs'
          exact ih vmap cmap A (setANoSameC s a col) ts' rest (setANoSameC_sound hs hno_c) hrun
      · set a := (tok >>> 5) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (popc12 (get12 s.rYes a) ≥ get4 s.rdLo a)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        exact runBranchE_sound (fun v' c' A' t ts r ht hr => ih v' c' A' t ts r ht hr) (af := ⟨a, hbad.1⟩) hs hbad.2 hrun
      · split_ifs at hrun with hok'
        exact hok vmap cmap A s hs hok'
      · set a := (tok >>> 5) &&& 15; set b := (tok >>> 9) &&& 15
        by_cases hbad : (decide (a ≥ 12) || decide (b ≥ 12)) = true
        . rw [if_pos hbad] at hrun; exact nomatch hrun
        rw [if_neg hbad] at hrun; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        let af : Fin 12 := ⟨a, hbad.1⟩; let bf : Fin 12 := ⟨b, hbad.2⟩
        cases h1 : runStep okLeaf fuel { s with rYes := or12 s.rYes a b } tl with
        | none => rw [h1] at hrun; exact nomatch hrun
        | some ts' =>
          rw [h1] at hrun
          by_cases hrem : ({vmap af, vmap bf} : B) ∈ remaining M A
          . exact ih vmap cmap A _ tl ts' (hs.orRYes_sound (a := af) (b := bf) hrem) h1
          . exact ih vmap cmap A _ ts' rest (hs.orRNo_sound (a := af) (b := bf) hrem) hrun
      · exact nomatch hrun

private theorem checkStream_sound {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat} {okLeaf : State -> Bool}
    (hok : ∀ (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign) (s : State),
      Snd hL hM hc maxRd minU0 m vmap cmap A s -> okLeaf s = true -> False)
    {fuel : Nat} {s : State} {nToks : Nat} {words : List Nat}
    (hchk : checkStream okLeaf fuel s nToks words = true)
    (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign)
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s) : False := by
  obtain ⟨rest, hrest⟩ := Option.isSome_iff_exists.mp hchk
  exact runStep_sound hok fuel vmap cmap A s (unpackStream nToks words) rest hs hrest


-- ============================================================
-- Shared Forest, Matching, Absorption & Counting Lemmas
-- ============================================================

private def IsForestOn (E' : S) (Z : B) : Prop :=
  ∀ X ⊆ Z, X.Nonempty → ∃ v ∈ X, ((E'.filter fun e => v ∈ e).filter fun e => (e ∩ X).card = 2).card ≤ 1

private lemma deg_in_eq_nb_inter {E' : S} (h2 : ∀ e ∈ E', e.card = 2) {X : B} {v : V} (hvX : v ∈ X) :
    ((E'.filter fun e => v ∈ e).filter fun e => (e ∩ X).card = 2).card = (nb E' v ∩ X).card := by
  have heq : (E'.filter fun e => v ∈ e).filter (fun e => (e ∩ X).card = 2) =
      (nb E' v ∩ X).image (fun u => ({v, u} : B)) := by
    ext e; simp only [mem_filter, mem_image, mem_inter, mem_nb]
    constructor
    · rintro ⟨⟨heE, hve⟩, heX2⟩
      obtain ⟨u, huv, hpeq⟩ := ends (h2 e heE) hve
      have huX : u ∈ X := by
        have heq_sub : e ∩ X = e := eq_of_subset_of_card_le inter_subset_left (by rw [h2 e heE, heX2])
        exact (mem_inter.mp (heq_sub.symm ▸ (by simp [hpeq] : u ∈ e))).2
      exact ⟨u, ⟨hpeq ▸ heE, huX⟩, hpeq.symm⟩
    · rintro ⟨u, ⟨heE, huX⟩, rfl⟩
      refine ⟨⟨heE, by simp⟩, ?_⟩
      have hne : v ≠ u := fun h => by subst h; have := h2 _ heE; simp at this
      rw [inter_eq_left.mpr (fun w hw => by rcases (show w = v ∨ w = u by simpa using hw) with rfl | rfl <;> assumption),
        card_pair hne]
  rw [heq, card_image_of_injOn]
  intro a ha b hb hab
  dsimp only at hab
  have hae : ({v, a} : B) ∈ E' := mem_nb.mp (mem_inter.mp ha).1
  have hva : v ≠ a := fun h => by subst h; have := h2 _ hae; simp at this
  have : a ∈ ({v, b} : B) := hab ▸ by simp
  rcases (show a = v ∨ a = b by simpa using this) with h | h
  · exact (hva h.symm).elim
  · exact h

private lemma pair_mem_of_inter_card_two {a b : V} (hab : a ≠ b) {Z : B}
    (h : (({a, b} : B) ∩ Z).card = 2) : a ∈ Z ∧ b ∈ Z := by
  have heq : ({a, b} : B) ∩ Z = {a, b} := eq_of_subset_of_card_le inter_subset_left (by rw [card_pair hab, h])
  exact ⟨(mem_inter.mp (heq.symm ▸ (by simp : a ∈ ({a, b} : B)))).2,
         (mem_inter.mp (heq.symm ▸ (by simp : b ∈ ({a, b} : B)))).2⟩

private lemma forest_of_star {E' : S} (h2 : ∀ e ∈ E', e.card = 2) {Z : B} {c : V}
    (hstar : ∀ e ∈ E', (e ∩ Z).card = 2 → c ∈ e) : IsForestOn E' Z := by
  intro X hXZ hne
  by_cases hex : ∃ v ∈ X, v ≠ c
  · obtain ⟨v, hvX, hvc⟩ := hex
    refine ⟨v, hvX, ?_⟩
    rw [deg_in_eq_nb_inter h2 hvX]
    have hsub : nb E' v ∩ X ⊆ ({c} : B) := fun u hu => by
      have heE := mem_nb.mp (mem_inter.mp hu).1
      have huX := (mem_inter.mp hu).2
      have hvu : v ≠ u := fun h => by subst h; have := h2 _ heE; simp at this
      have hcard2 : (({v, u} : B) ∩ Z).card = 2 := by
        rw [inter_eq_left.mpr (fun w hw => by rcases (show w = v ∨ w = u by simpa using hw) with rfl | rfl; exact hXZ hvX; exact hXZ huX),
          card_pair hvu]
      have hc_in := hstar _ heE hcard2
      rcases (show c = v ∨ c = u by simpa using hc_in) with h | h
      · exact (hvc h.symm).elim
      · exact mem_singleton.mpr h.symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    obtain ⟨v, hvX⟩ := hne
    refine ⟨v, hvX, ?_⟩
    rw [deg_in_eq_nb_inter h2 hvX]
    have hempty : nb E' v ∩ X = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
      have heE := mem_nb.mp (mem_inter.mp hu).1
      have hvc := hex v hvX; have huc := hex u (mem_inter.mp hu).2
      have h := h2 _ heE; rw [hvc, huc] at h; simp at h
    rw [hempty]; simp

private lemma forest_insert_deg_le1 {E' : S} (h2 : ∀ e ∈ E', e.card = 2) {Z : B} {a : V}
    (hZ : IsForestOn E' Z) (hdeg : (nb E' a ∩ Z).card ≤ 1) : IsForestOn E' (insert a Z) := by
  intro X hX hne
  by_cases haX : a ∈ X
  · refine ⟨a, haX, ?_⟩
    rw [deg_in_eq_nb_inter h2 haX]
    have hsub : nb E' a ∩ X ⊆ nb E' a ∩ Z := fun u hu => by
      have heE := mem_nb.mp (mem_inter.mp hu).1
      have hau : u ≠ a := fun h => by subst h; have := h2 _ heE; simp at this
      exact mem_inter.mpr ⟨(mem_inter.mp hu).1, (mem_insert.mp (hX (mem_inter.mp hu).2)).resolve_left hau⟩
    exact (card_le_card hsub).trans hdeg
  · exact hZ X (fun v hv => (mem_insert.mp (hX hv)).resolve_left (fun e => haX (e ▸ hv))) hne

private lemma forest_of_bipartite_deg_le1 {E' : S} (h2 : ∀ e ∈ E', e.card = 2) {A_set B_set : B}
    (hA : IsForestOn E' A_set)
    (hBind : ∀ u ∈ B_set, ∀ v ∈ B_set, ({u, v} : B) ∉ E')
    (hBdeg : ∀ u ∈ B_set, (nb E' u ∩ A_set).card ≤ 1) : IsForestOn E' (A_set ∪ B_set) := by
  intro X hX hne
  by_cases hex : ∃ u ∈ X, u ∈ B_set
  · obtain ⟨u, huX, huB⟩ := hex
    refine ⟨u, huX, ?_⟩
    rw [deg_in_eq_nb_inter h2 huX]
    have hsub : nb E' u ∩ X ⊆ nb E' u ∩ A_set := fun v hv => by
      have heE := mem_nb.mp (mem_inter.mp hv).1
      rcases mem_union.mp (hX (mem_inter.mp hv).2) with hvA | hvB
      · exact mem_inter.mpr ⟨(mem_inter.mp hv).1, hvA⟩
      · exact (hBind u huB v hvB heE).elim
    exact (card_le_card hsub).trans (hBdeg u huB)
  · push Not at hex
    exact hA X (fun v hv => (mem_union.mp (hX hv)).resolve_right (hex v hv)) hne

private def IsMatchIn (E : S) (R : B) (M6 : S) : Prop :=
  M6 ⊆ E ∧ (∀ e ∈ M6, e ⊆ R) ∧ (∀ e ∈ M6, ∀ f ∈ M6, e ≠ f → Disjoint e f)

private def IsMaxMatchIn (E : S) (R : B) (M6 : S) : Prop :=
  IsMatchIn E R M6 ∧ ∀ e ∈ E, e ⊆ R → ¬ Disjoint e (M6.biUnion id)

private lemma extend_maximal_matching (E : S) (h2 : ∀ e ∈ E, e.card = 2) (R : B) (M0 : S)
    (hM0 : IsMatchIn E R M0) :
    ∃ M6 : S, M0 ⊆ M6 ∧ IsMaxMatchIn E R M6 := by
  classical
  let Cand := E.powerset.filter fun M6 => M0 ⊆ M6 ∧ IsMatchIn E R M6
  have hne : Cand.Nonempty := ⟨M0, mem_filter.mpr ⟨mem_powerset.mpr hM0.1, Subset.refl _, hM0⟩⟩
  obtain ⟨M6, hM6C, hmax⟩ := exists_max_image Cand Finset.card hne
  obtain ⟨hM0sub, hM6⟩ := (mem_filter.mp hM6C).2
  refine ⟨M6, hM0sub, hM6, fun e heE heR hdisj => ?_⟩
  have he_not : e ∉ M6 := fun h => by
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [h2 e heE]; omega)
    exact disjoint_left.mp hdisj hv (mem_biUnion.mpr ⟨e, h, hv⟩)
  have hM6' : IsMatchIn E R (insert e M6) := by
    refine ⟨insert_subset heE hM6.1, fun f hf => ?_, fun f hf g hg hfg => ?_⟩
    · rcases mem_insert.mp hf with rfl | hfM; exact heR; exact hM6.2.1 f hfM
    · rcases mem_insert.mp hf with rfl | hfM <;> rcases mem_insert.mp hg with rfl | hgM
      · exact (hfg rfl).elim
      · exact disjoint_left.mpr fun v hvf hvg => disjoint_left.mp hdisj hvf (mem_biUnion.mpr ⟨g, hgM, hvg⟩)
      · exact (disjoint_left.mpr fun v hvg hvf => disjoint_left.mp hdisj hvg (mem_biUnion.mpr ⟨f, hfM, hvf⟩)).symm
      · exact hM6.2.2 f hfM g hgM hfg
  have hC' : insert e M6 ∈ Cand := mem_filter.mpr ⟨mem_powerset.mpr hM6'.1, hM0sub.trans (subset_insert e M6), hM6'⟩
  have hle := hmax (insert e M6) hC'
  rw [card_insert_of_notMem he_not] at hle; omega


private lemma csz_pos_of_exists_ge2 {M : S} {c : Paint M 6} (hc : Proper c)
    (hbal : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    {i₀ : I} (hge2 : 2 ≤ csz c i₀) (j : I) : 1 ≤ csz c j := by
  by_contra h0; push Not at h0
  obtain ⟨T, hT⟩ := card_pos.mp (show 0 < (cblk c i₀).card by change 0 < csz c i₀; omega)
  have hcT : c T = i₀ := (mem_filter.mp hT).2
  obtain ⟨U, hU, _⟩ := rebalance_one hc hbal (T := T) (j := j) (by rw [hcT]; omega)
  have hpos : 0 < csz c j := card_pos.mpr ⟨U, hU⟩
  omega

private lemma absorb_one_block {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    {i0 : I} {T : ↑(Triples M)} (hT_blk : T ∈ cblk c i0)
    {Mi0 M6 : S}
    (hMi0 : IsMatchIn (remaining M A) univ Mi0)
    (hMi0_ok : ∀ e ∈ Mi0, ∀ v ∈ e, v ∈ T.1 ∨ i0 ∉ used c A v)
    (hM6 : IsMatchIn (remaining M A) (univ \ T.1) M6)
    (hdeg_le5 : ∀ v : V, PairDegree (remaining M A \ (Mi0 ∪ M6)) v ≤ 5)
    (hfor : IsForestOn (remaining M A \ (Mi0 ∪ M6))
      (univ.filter fun v => PairDegree (remaining M A \ (Mi0 ∪ M6)) v = 5)) : False := by
  let E := remaining M A
  let E' := E \ (Mi0 ∪ M6)
  have hTc : c T = i0 := (mem_filter.mp hT_blk).2
  let c7 : Paint M 7 := fun B => if B = T then (6 : Fin 7) else (c B).castSucc
  let P7 : Fin 7 → S := fun i =>
    if h : i.val < 6 then
      let j : I := ⟨i.val, h⟩
      if j = i0 then Mi0 ∪ classes A j else classes A j
    else M6
  have hP7_6 : P7 (6 : Fin 7) = M6 := by simp [P7]
  have hP7_cast : ∀ j : I, P7 j.castSucc = if j = i0 then Mi0 ∪ classes A j else classes A j := by
    intro j; simp [P7, j.isLt]
  have hc7 : Proper c7 := by
    intro a b hab hmeet heq; dsimp only [c7] at heq; split_ifs at heq with ha hb hb
    . exact hab (ha.trans hb.symm)
    . have := congrArg Fin.val heq; simp at this; exact absurd this (by omega)
    . have := congrArg Fin.val heq; simp at this; exact absurd this (by omega)
    . exact hc a b hab hmeet (Fin.castSucc_injective _ heq)
  have hP7_pairs : ∀ i : Fin 7, ∀ e ∈ P7 i, e ∈ Pairs M := by
    intro i e he
    by_cases hi : i.val < 6
    . have hi_eq : i = (⟨i.val, hi⟩ : I).castSucc := Fin.ext rfl
      rw [hi_eq, hP7_cast] at he; split_ifs at he with hj
      . rcases mem_union.mp he with heM | hec
        . exact (mem_sdiff.mp (hMi0.1 heM)).1
        . exact (hA.1 _ (class_mem.mp hec)).1
      . exact (hA.1 _ (class_mem.mp he)).1
    . have hi6 : i = (6 : Fin 7) := Fin.ext (by omega)
      rw [hi6, hP7_6] at he; exact (mem_sdiff.mp (hM6.1 he)).1
  have hP7_disj : ∀ i : Fin 7, ∀ e ∈ P7 i, ∀ f ∈ P7 i, e ≠ f → Disjoint e f := by
    intro i e he f hf hef
    by_cases hi : i.val < 6
    . have hi_eq : i = (⟨i.val, hi⟩ : I).castSucc := Fin.ext rfl
      rw [hi_eq, hP7_cast] at he hf; split_ifs at he hf with hj
      . have hdisj_mc : ∀ e' ∈ Mi0, ∀ g ∈ classes A i0, Disjoint e' g := fun e' he' g hg => by
          have hgA := class_mem.mp hg
          refine disjoint_left.mpr fun v hve hvg => ?_
          rcases hMi0_ok e' he' v hve with hvT | hvfree
          . exact disjoint_left.mp ((hA.1 _ hgA).2 T hTc) hvT hvg
          . exact hvfree (mem_union_right _ (mem_pc.mpr ⟨(g, i0), hgA, hvg, rfl⟩))
        rcases mem_union.mp he with heM | hec <;> rcases mem_union.mp hf with hfM | hfc
        . exact hMi0.2.2 e heM f hfM hef
        . exact hdisj_mc e heM f (hj ▸ hfc)
        . exact (hdisj_mc f hfM e (hj ▸ hec)).symm
        . exact (hA.2 _ (class_mem.mp hec) _ (class_mem.mp hfc) (fun eq => hef (congrArg Prod.fst eq))).2 rfl
      . exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf) (fun eq => hef (congrArg Prod.fst eq))).2 rfl
    . have hi6 : i = (6 : Fin 7) := Fin.ext (by omega)
      rw [hi6, hP7_6] at he hf; exact hM6.2.2 e he f hf hef
  have hP7_blk : ∀ B : ↑(Triples M), ∀ e ∈ P7 (c7 B), Disjoint B.1 e := by
    intro B e he; dsimp only [c7] at he; split_ifs at he with hBT
    . rw [hP7_6] at he; rw [hBT]
      exact disjoint_left.mpr fun v hvT hve => (mem_sdiff.mp (hM6.2.1 e he hve)).2 hvT
    . rw [hP7_cast] at he; split_ifs at he with hci0
      . rcases mem_union.mp he with heM | hec
        . refine disjoint_left.mpr fun v hvB hve => ?_
          rcases hMi0_ok e heM v hve with hvT | hvfree
          . exact hc B T hBT ⟨v, mem_inter.mpr ⟨hvB, hvT⟩⟩ (hci0.trans hTc.symm)
          . exact hvfree (mem_union_left _ (mem_tc.mpr ⟨B, hvB, hci0⟩))
        . exact (hA.1 _ (class_mem.mp hec)).2 B rfl
      . exact (hA.1 _ (class_mem.mp he)).2 B rfl
  have hun_P7 : univ.biUnion P7 = A.image Prod.fst ∪ (Mi0 ∪ M6) := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, mem_image]
    constructor
    . rintro ⟨i, hi⟩
      by_cases hlt : i.val < 6
      . have hi_eq : i = (⟨i.val, hlt⟩ : I).castSucc := Fin.ext rfl
        rw [hi_eq, hP7_cast] at hi; split_ifs at hi with hj
        . rcases mem_union.mp hi with heM | hec
          . exact Or.inr (Or.inl heM)
          . exact Or.inl ⟨(e, ⟨i.val, hlt⟩), class_mem.mp hec, rfl⟩
        . exact Or.inl ⟨(e, ⟨i.val, hlt⟩), class_mem.mp hi, rfl⟩
      . have hi6 : i = (6 : Fin 7) := Fin.ext (by omega)
        rw [hi6, hP7_6] at hi; exact Or.inr (Or.inr hi)
    . rintro (⟨⟨e', j⟩, hpA, rfl⟩ | heM | he6)
      . refine ⟨j.castSucc, ?_⟩; rw [hP7_cast]; split_ifs
        . exact mem_union_right _ (class_mem.mpr hpA)
        . exact class_mem.mpr hpA
      . refine ⟨i0.castSucc, ?_⟩; rw [hP7_cast]; simp [heM]
      . refine ⟨(6 : Fin 7), ?_⟩; rw [hP7_6]; exact he6
  have hrem_eq : ∀ v : V,
      (M.filter (fun e : Block => e.card = 2 ∧ v ∈ e)) \ univ.biUnion P7 = E'.filter fun e => v ∈ e := by
    intro v; ext e; simp only [mem_sdiff, mem_filter, hun_P7, mem_union, E', remaining, Pairs, E]; tauto
  apply QuadCore.noAbsorption hM
  refine ⟨7, by decide, c7, P7, hc7, hP7_pairs, hP7_disj, hP7_blk, ?_, ?_⟩
  . intro v; rw [hrem_eq]; have h5 : PairDegree E' v ≤ 5 := hdeg_le5 v; change 7 + PairDegree E' v ≤ 12; omega
  . intro X hX hne
    have hX_sub : X ⊆ univ.filter fun v => PairDegree E' v = 5 := fun v hv => by
      have h := (mem_filter.mp (hX hv)).2; rw [hrem_eq] at h
      change 7 + PairDegree E' v = 12 at h
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    obtain ⟨v, hvX, hdeg1⟩ := hfor X hX_sub hne
    refine ⟨v, hvX, ?_⟩
    have heq_f : ((M.filter fun b => b.card = 2) \ univ.biUnion P7).filter (fun e => v ∈ e ∧ e ⊆ X) =
        (E'.filter fun e => v ∈ e).filter fun e => (e ∩ X).card = 2 := by
      ext e; simp only [mem_filter, mem_sdiff, E', remaining, Pairs, E, hun_P7, mem_union]
      constructor
      . rintro ⟨⟨⟨heM, he2⟩, hnot⟩, hve, heX⟩
        refine ⟨⟨⟨⟨⟨heM, he2⟩, fun h => hnot (Or.inl h)⟩, fun h => hnot (Or.inr h)⟩, hve⟩, ?_⟩
        rw [inter_eq_left.mpr heX, he2]
      . rintro ⟨⟨⟨⟨⟨heM, he2⟩, hnot1⟩, hnot2⟩, hve⟩, heX2⟩
        refine ⟨⟨⟨heM, he2⟩, fun h => h.elim hnot1 hnot2⟩, hve, ?_⟩
        have hsub : e ∩ X = e := eq_of_subset_of_card_le inter_subset_left (by rw [he2, heX2])
        exact hsub ▸ inter_subset_right
    rw [heq_f]; exact hdeg1

private lemma good_blocks_lower_bound {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x0 : V} (hrx0 : rdeg M A x0 = 7)
    (hS6Y : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) :
    let F := (univ : Finset I) \ used c A x0
    let Y := nb (remaining M A) x0
    let W := (univ : B) \ insert x0 Y
    let S6W := W.filter fun w => 6 ≤ rdeg M A w
    let R_good := (Triples M).attach.filter fun b => c b ∈ F ∧ (b.1 ∩ Y).Nonempty ∧ Disjoint b.1 S6W
    F.card * Y.card ≤ 4 * R_good.card + ∑ w ∈ S6W, (2 * (F ∩ tc c w).card + (M.filter fun b => b.card = 4 ∧ w ∈ b).card + (F ∩ pc A w).card) := by
  intro F Y W S6W R_good
  have hY_sub : ∀ y ∈ Y, F ⊆ used c A y := fun y hy i hi => by
    have hdisj := free_disj_of_rem hA hmin (mem_nb.mp hy)
    by_contra hnot
    exact disjoint_left.mp hdisj hi (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
  have hdisj_tp : ∀ v : V, Disjoint (tc c v) (pc A v) := fun v => disjoint_left.mpr fun i hti hpi => by
    obtain ⟨b, hvb, rfl⟩ := mem_tc.mp hti
    obtain ⟨⟨e, j⟩, heA, hve, rfl⟩ := mem_pc.mp hpi
    exact disjoint_left.mp ((hA.1 _ heA).2 b rfl) hvb hve
  have hlhs : F.card * Y.card = (∑ y ∈ Y, (F ∩ tc c y).card) + (∑ y ∈ Y, (F ∩ pc A y).card) := by
    rw [← sum_add_distrib]
    have heq : ∀ y ∈ Y, (F ∩ tc c y).card + (F ∩ pc A y).card = F.card := fun y hy => by
      rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right (hdisj_tp y)),
        ← inter_union_distrib_left]
      change (F ∩ used c A y).card = F.card
      rw [inter_eq_left.mpr (hY_sub y hy)]
    rw [sum_congr rfl heq, sum_const, smul_eq_mul, mul_comm]
  let R_F := (Triples M).attach.filter fun b => c b ∈ F
  have hdc_tc : ∀ Z : B, ∑ v ∈ Z, (F ∩ tc c v).card = ∑ b ∈ R_F, (b.1 ∩ Z).card := fun Z => by
    have h1 : ∀ v : V, (F ∩ tc c v).card = (R_F.filter fun b => v ∈ b.1).card := fun v => by
      have hbi : F ∩ tc c v = (R_F.filter fun b => v ∈ b.1).image c := by
        ext i; simp only [mem_inter, mem_tc, mem_image, mem_filter, R_F, mem_attach, true_and]
        exact ⟨fun ⟨hiF, b, hvb, hcb⟩ => ⟨b, ⟨hcb.symm ▸ hiF, hvb⟩, hcb⟩,
               fun ⟨b, ⟨hiF, hvb⟩, hcb⟩ => ⟨hcb ▸ hiF, b, hvb, hcb⟩⟩
      rw [hbi, card_image_of_injOn]
      intro a ha b hb hab; by_contra hne
      exact hc a b hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ hab
    simp_rw [h1]
    have h2 : ∑ v ∈ Z, (R_F.filter fun b => v ∈ b.1).card = ∑ v ∈ Z, ∑ b ∈ R_F, if v ∈ b.1 then 1 else 0 :=
      sum_congr rfl fun v _ => by rw [card_filter]
    rw [h2, sum_comm]
    refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext v; simp [and_comm]
  have hdc_q : ∑ w ∈ S6W, (M.filter fun b => b.card = 4 ∧ w ∈ b).card =
      ∑ b ∈ M.filter (fun b => b.card = 4), (b ∩ S6W).card := by
    have h1 : ∀ w ∈ S6W, (M.filter fun b => b.card = 4 ∧ w ∈ b).card =
        ((M.filter fun b => b.card = 4).filter fun b => w ∈ b).card := fun w _ => by
      congr 1; ext b; simp [and_assoc]
    rw [sum_congr rfl h1]
    have h2 : ∑ w ∈ S6W, ((M.filter fun b => b.card = 4).filter fun b => w ∈ b).card =
        ∑ w ∈ S6W, ∑ b ∈ M.filter (fun b => b.card = 4), if w ∈ b then 1 else 0 :=
      sum_congr rfl fun w _ => by rw [card_filter]
    rw [h2, sum_comm]
    refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext w; simp [and_comm]
  have hq_sub : ∑ b ∈ R_F.filter (fun b => b.1.card = 4), (b.1 ∩ S6W).card ≤
      ∑ b ∈ M.filter (fun b => b.card = 4), (b ∩ S6W).card := by
    have hmap : ∑ b ∈ R_F.filter (fun b => b.1.card = 4), (b.1 ∩ S6W).card =
        ∑ b ∈ (R_F.filter (fun b => b.1.card = 4)).image Subtype.val, (b ∩ S6W).card := by
      rw [sum_image (fun a _ b _ h => Subtype.ext h)]
    rw [hmap]
    refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨(mem_filter.mp x.2).1, (mem_filter.mp hx).2⟩
  have htc_bound : ∑ y ∈ Y, (F ∩ tc c y).card ≤ 4 * R_good.card + 2 * ∑ w ∈ S6W, (F ∩ tc c w).card +
      ∑ w ∈ S6W, (M.filter fun b => b.card = 4 ∧ w ∈ b).card := by
    rw [hdc_tc Y, hdc_tc S6W, hdc_q, mul_sum]
    have hpt : ∀ b ∈ R_F, (b.1 ∩ Y).card ≤ (if (b.1 ∩ Y).Nonempty ∧ Disjoint b.1 S6W then 4 else 0) +
        2 * (b.1 ∩ S6W).card + (if b.1.card = 4 then (b.1 ∩ S6W).card else 0) := by
      intro b hb
      have hb4 : b.1.card ≤ 4 := QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1)
      have hb3 : 3 ≤ b.1.card := (mem_filter.mp b.2).2
      split_ifs with hgd h4 h4
      . have := card_le_card (inter_subset_left : b.1 ∩ Y ⊆ b.1); omega
      . have := card_le_card (inter_subset_left : b.1 ∩ Y ⊆ b.1); omega
      . by_cases hneY : (b.1 ∩ Y).Nonempty
        . have hnd : ¬ Disjoint b.1 S6W := fun hd => hgd ⟨hneY, hd⟩
          rw [not_disjoint_iff] at hnd; obtain ⟨w, hwb, hwS⟩ := hnd
          have hw_notY : w ∉ Y := fun hwY => (mem_sdiff.mp (mem_filter.mp hwS).1).2 (mem_insert_of_mem hwY)
          have hsubY : b.1 ∩ Y ⊆ b.1.erase w := fun z hz => mem_erase.mpr ⟨fun e => hw_notY (e ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
          have hle3 : (b.1 ∩ Y).card ≤ 3 := by have := card_le_card hsubY; rw [card_erase_of_mem hwb, h4] at this; exact this
          have hge1 : 1 ≤ (b.1 ∩ S6W).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwb, hwS⟩⟩
          omega
        . rw [not_nonempty_iff_eq_empty.mp hneY]; simp
      . by_cases hneY : (b.1 ∩ Y).Nonempty
        . have hnd : ¬ Disjoint b.1 S6W := fun hd => hgd ⟨hneY, hd⟩
          rw [not_disjoint_iff] at hnd; obtain ⟨w, hwb, hwS⟩ := hnd
          have hw_notY : w ∉ Y := fun hwY => (mem_sdiff.mp (mem_filter.mp hwS).1).2 (mem_insert_of_mem hwY)
          have hsubY : b.1 ∩ Y ⊆ b.1.erase w := fun z hz => mem_erase.mpr ⟨fun e => hw_notY (e ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
          have hb3' : b.1.card = 3 := by omega
          have hle2 : (b.1 ∩ Y).card ≤ 2 := by have := card_le_card hsubY; rw [card_erase_of_mem hwb, hb3'] at this; exact this
          have hge1 : 1 ≤ (b.1 ∩ S6W).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwb, hwS⟩⟩
          omega
        . rw [not_nonempty_iff_eq_empty.mp hneY]; simp
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib] at hsum
    have hrg : ∑ b ∈ R_F, (if (b.1 ∩ Y).Nonempty ∧ Disjoint b.1 S6W then 4 else 0) = 4 * R_good.card := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
      congr 1; congr 1; ext b; simp only [mem_filter, R_F, R_good, mem_attach, true_and]
    have hq_eq : ∑ b ∈ R_F, (if b.1.card = 4 then (b.1 ∩ S6W).card else 0) =
        ∑ b ∈ R_F.filter (fun b => b.1.card = 4), (b.1 ∩ S6W).card := by
      rw [sum_ite, sum_const_zero, add_zero]
    omega
  let P_F := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hpc_bound : ∑ y ∈ Y, (F ∩ pc A y).card ≤ ∑ w ∈ S6W, (F ∩ pc A w).card := by
    have h1 : ∀ y ∈ Y, (F ∩ pc A y).card = (P_F.filter fun p => y ∈ p.1).card := fun y hy => by
      have hbi : F ∩ pc A y = (P_F.filter fun p => y ∈ p.1).image Prod.snd := by
        ext i; simp only [mem_inter, mem_pc, mem_image, mem_filter, P_F]
        constructor
        . rintro ⟨hiF, p, hpA, hyp, rfl⟩; exact ⟨p, ⟨⟨hpA, hiF, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, rfl⟩
        . rintro ⟨p, ⟨⟨hpA, hiF, _⟩, hyp⟩, rfl⟩; exact ⟨hiF, p, hpA, hyp, rfl⟩
      rw [hbi, card_image_of_injOn]
      intro p hp q hq hpq; by_contra hne
      exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 hpq)
        (mem_filter.mp hp).2 (mem_filter.mp hq).2
    have h2 : ∑ y ∈ Y, (F ∩ pc A y).card = ∑ p ∈ P_F, (p.1 ∩ Y).card := by
      rw [sum_congr rfl h1]
      have h2' : ∑ y ∈ Y, (P_F.filter fun p => y ∈ p.1).card = ∑ y ∈ Y, ∑ p ∈ P_F, if y ∈ p.1 then 1 else 0 :=
        sum_congr rfl fun y _ => by rw [card_filter]
      rw [h2', sum_comm]
      refine sum_congr rfl fun p _ => ?_; rw [← card_filter]; congr 1; ext y; simp [and_comm]
    have h3 : ∑ p ∈ P_F, (p.1 ∩ Y).card ≤ ∑ p ∈ P_F, (p.1 ∩ S6W).card := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpA, hpF, y, hy⟩ := mem_filter.mp hp
      have hyp : y ∈ p.1 := (mem_inter.mp hy).1
      have hyY : y ∈ Y := (mem_inter.mp hy).2
      obtain ⟨w, hyw, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
      have hp_eq : p = ({y, w}, p.2) := Prod.ext hpeq rfl
      have hfree0 : p.2 ∉ used c A x0 := (mem_sdiff.mp hpF).2
      have hrg := swap_rdeg_ge hA hmin (mem_nb.mp hyY) (by rw [← hp_eq]; exact hpA) hfree0
      have hw_notY : w ∉ Y := fun hwY => by have := hS6Y w hwY; omega
      have hwS6W : w ∈ S6W := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hrg.1.symm, hw_notY]⟩, by omega⟩
      have hcardY : (p.1 ∩ Y).card = 1 := by
        have hsub : p.1 ∩ Y = {y} := by
          ext z; simp only [mem_inter, mem_singleton, hpeq, mem_insert]
          exact ⟨fun ⟨hz, hzY⟩ => hz.elim id (fun h => (hw_notY (h ▸ hzY)).elim), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
        rw [hsub]; simp
      have hge1 : 1 ≤ (p.1 ∩ S6W).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨by rw [hpeq]; simp, hwS6W⟩⟩
      omega
    have h4 : ∑ p ∈ P_F, (p.1 ∩ S6W).card ≤ ∑ w ∈ S6W, (F ∩ pc A w).card := by
      have hswap : ∑ p ∈ P_F, (p.1 ∩ S6W).card = ∑ w ∈ S6W, (P_F.filter fun p => w ∈ p.1).card := by
        have ha : ∀ p ∈ P_F, (p.1 ∩ S6W).card = ∑ w ∈ S6W, if w ∈ p.1 then 1 else 0 := fun p _ => by
          rw [← card_filter]; congr 1; ext w; simp [and_comm]
        rw [sum_congr rfl ha, sum_comm]; exact sum_congr rfl fun w _ => (card_filter _ _).symm
      rw [hswap]; refine sum_le_sum fun w _ => ?_
      have hsub : (P_F.filter fun p => w ∈ p.1).image Prod.snd ⊆ F ∩ pc A w := by
        intro i hi; obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        obtain ⟨hpF, hwp⟩ := mem_filter.mp hp; obtain ⟨hpA, hpiF, _⟩ := mem_filter.mp hpF
        exact mem_inter.mpr ⟨hpiF, mem_pc.mpr ⟨p, hpA, hwp, rfl⟩⟩
      have hinj : Set.InjOn Prod.snd ((P_F.filter fun p => w ∈ p.1) : Set (B × I)) := by
        intro p hp q hq hpq; by_contra hne
        exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 hpq)
          (mem_filter.mp hp).2 (mem_filter.mp hq).2
      rw [← card_image_of_injOn hinj]; exact card_le_card hsub
    exact h2 ▸ h3.trans h4
  have hrhs_eq : ∑ w ∈ S6W, (2 * (F ∩ tc c w).card + (M.filter fun b => b.card = 4 ∧ w ∈ b).card + (F ∩ pc A w).card) =
      2 * (∑ w ∈ S6W, (F ∩ tc c w).card) + (∑ w ∈ S6W, (M.filter fun b => b.card = 4 ∧ w ∈ b).card) + (∑ w ∈ S6W, (F ∩ pc A w).card) := by
    rw [sum_add_distrib, sum_add_distrib, mul_sum]
  omega

private lemma min_u0_swap {L M : S} {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x0 : V} (hx0 : rdeg M A x0 = 7)
    (huniq : ∀ v, v ≠ x0 → rdeg M A v ≤ 6)
    (hminU : ∀ (D : Assign) (x' : V), Valid c D → phi M D = phi M A →
      rdeg M D x' = 7 → (∀ v, v ≠ x' → rdeg M D v ≤ 6) →
      (used c A x0).card ≤ (used c D x').card)
    {y w : V} {col : I}
    (hrem : ({x0, y} : B) ∈ remaining M A) (hfree0 : col ∉ used c A x0)
    (hmemA : (({y, w} : B), col) ∈ A) :
    (used c A x0).card + 1 ≤ (used c A w).card := by
  have hx0_ne_y : x0 ≠ y := mem_pair_ne (mem_sdiff.mp hrem).1
  have hy_ne_w : y ≠ w := mem_pair_ne (hA.1 _ hmemA).1
  have hrg := swap_rdeg_ge hA hmin hrem hmemA hfree0
  have hx0_ne_w : x0 ≠ w := hrg.1
  let D : Assign := insert (({x0, y} : B), col) (A.erase (({y, w} : B), col))
  have hD_val : Valid c D := swap_valid hA hmemA hfree0 (mem_sdiff.mp hrem).1 (mem_sdiff.mp hrem).2
  have hrw_eq6 : rdeg M A w = 6 := by have := huniq w hx0_ne_w.symm; omega
  obtain ⟨_, hDx, hDw, hDother⟩ := swap_rdeg hA hx0_ne_y hx0_ne_w hy_ne_w hmemA hfree0 hrem
  have hDx6 : rdeg M D x0 = 6 := by change rdeg M D x0 + 1 = rdeg M A x0 at hDx; omega
  have hDw7 : rdeg M D w = 7 := by change rdeg M D w = rdeg M A w + 1 at hDw; rw [hDw, hrw_eq6]
  have hphi_eq : phi M D = phi M A := by
    have := phi_swap_eq (D := D) hx0_ne_w hDother
    rw [hx0, hrw_eq6, hDx6, hDw7] at this; omega
  have hDuniq : ∀ v, v ≠ w → rdeg M D v ≤ 6 := fun v hvw => by
    by_cases hvx0 : v = x0
    . subst hvx0; omega
    . rw [hDother v hvx0 hvw]; exact huniq v hvx0
  have hmin_w := hminU D w hD_val hphi_eq hDw7 hDuniq
  have hcol_in_pcA : col ∈ pc A w := mem_pc.mpr ⟨(({y, w} : B), col), hmemA, by simp, rfl⟩
  have hcol_in_uA : col ∈ used c A w := mem_union_right _ hcol_in_pcA
  have hcol_not_tc : col ∉ tc c w := fun htc => by
    obtain ⟨b, hwb, rfl⟩ := mem_tc.mp htc
    exact disjoint_left.mp ((hA.1 _ hmemA).2 b rfl) hwb (by simp)
  have hcol_not_pcD : col ∉ pc D w := fun hpc => by
    obtain ⟨⟨e, j⟩, heD, hwe, rfl⟩ := mem_pc.mp hpc
    rcases mem_insert.mp heD with heq | he_er
    . have he_pair : e = {x0, y} := congrArg Prod.fst heq
      rw [he_pair] at hwe
      rcases (show w = x0 ∨ w = y by simpa using hwe) with rfl | rfl
      . exact hx0_ne_w rfl
      . exact hy_ne_w rfl
    . obtain ⟨hne, heA⟩ := mem_erase.mp he_er
      exact disjoint_left.mp ((hA.2 _ heA _ hmemA hne).2 rfl) hwe (by simp)
  have huD_sub : used c D w ⊆ (used c A w).erase col := by
    intro j hj
    have hj_ne : j ≠ col := fun e => by
      subst e; rcases mem_union.mp hj with htc | hpc; exact hcol_not_tc htc; exact hcol_not_pcD hpc
    refine mem_erase.mpr ⟨hj_ne, ?_⟩
    rcases mem_union.mp hj with htc | hpc
    . exact mem_union_left _ htc
    . obtain ⟨⟨e, j'⟩, heD, hwe, rfl⟩ := mem_pc.mp hpc
      rcases mem_insert.mp heD with heq | he_er
      . exact (hj_ne (congrArg Prod.snd heq)).elim
      . exact mem_union_right _ (mem_pc.mpr ⟨(e, j'), (mem_erase.mp he_er).2, hwe, rfl⟩)
  have hcard_le := card_le_card huD_sub
  rw [card_erase_of_mem hcol_in_uA] at hcard_le
  have hpos : 1 ≤ (used c A w).card := card_pos.mpr ⟨col, hcol_in_uA⟩
  omega

private lemma sum_choose_two_inter_le_H1 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) (Y : B) :
    ∑ b ∈ Triples M, (b ∩ Y).card.choose 2 ≤ Y.card.choose 2 := by
  classical
  let P (A : B) := A.powersetCard 2
  have hdisj : (Triples M : Set B).PairwiseDisjoint (fun b => P (b ∩ Y)) := by
    intro a ha b hb hab
    exact disjoint_left.mpr fun e hea heb => by
      have hae : e ⊆ a ∩ b := subset_inter ((mem_powersetCard.mp hea).1.trans inter_subset_left)
        ((mem_powersetCard.mp heb).1.trans inter_subset_left)
      have hcard := (card_le_card hae).trans
        (QuadFrame.linear hL a (QuadCore.subset hM (mem_filter.mp ha).1) b (QuadCore.subset hM (mem_filter.mp hb).1) hab)
      have h2 := (mem_powersetCard.mp hea).2; omega
  have hsub : (Triples M).biUnion (fun b => P (b ∩ Y)) ⊆ P Y := fun e he => by
    obtain ⟨b, _, heb⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp heb).1.trans inter_subset_right, (mem_powersetCard.mp heb).2⟩
  calc ∑ b ∈ Triples M, (b ∩ Y).card.choose 2
      = ∑ b ∈ Triples M, (P (b ∩ Y)).card := sum_congr rfl fun b _ => (card_powersetCard 2 (b ∩ Y)).symm
    _ = ((Triples M).biUnion fun b => P (b ∩ Y)).card := (card_biUnion hdisj).symm
    _ ≤ (P Y).card := card_le_card hsub
    _ = Y.card.choose 2 := card_powersetCard 2 Y

private lemma rdeg_le_eight {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D) :
    ∀ x : V, rdeg M A x ≤ 8 := by
  intro x
  have hle9 : rdeg M A x ≤ 9 := by have := residual_split hA x; have := pd_le_nine hM x; omega
  by_contra hgt; push Not at hgt
  have h9 : rdeg M A x = 9 := by omega
  have hsp := residual_split hA x; have hdb := d_bound hM x; have hpd := pd_le_nine hM x
  have hac0 : ac A x = 0 := by omega
  have htd_le1 : td M x ≤ 1 := by omega
  have hu_le1 : (used c A x).card ≤ 1 := by have := used_card hc hA x; omega
  let F := (univ : Finset I) \ used c A x
  let Y := nb (remaining M A) x
  let W := (univ : B) \ insert x Y
  have hYcard : Y.card = 9 := by dsimp only [Y]; rw [nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1)]; exact h9
  have hWcard : W.card = 2 := by
    have hxY : x ∉ Y := not_self_nb (fun e he => pair2 (mem_sdiff.mp he).1) x
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_insert_of_notMem hxY, hYcard]; simp
  have hF_ge5 : 5 ≤ F.card := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _)]; simp; omega
  have hY_sub : ∀ y ∈ Y, F ⊆ used c A y := fun y hy i hi => by
    have hdisj := free_disj_of_rem hA hmin (mem_nb.mp hy)
    by_contra hnot
    exact disjoint_left.mp hdisj hi (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
  have hY_rd5 : ∀ y ∈ Y, rdeg M A y ≤ 5 := fun y hy => by
    have h5 : 5 ≤ (used c A y).card := hF_ge5.trans (card_le_card (hY_sub y hy))
    have hdb' := d_bound hM y; have hsp' := residual_split hA y; have huc' := used_card hc hA y; have hpd' := pd_le_nine hM y
    omega
  have hY_rd1 : ∀ y ∈ Y, 1 ≤ rdeg M A y := fun y hy =>
    card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩⟩
  have hpc_eq_ac : ∀ v : V, (pc A v).card = ac A v := fun v => by
    unfold pc ac
    exact card_image_of_injOn fun p hp q hq hpq => by
      by_contra hne
      exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).2 hpq)
        (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have hdisj_tp : ∀ v : V, Disjoint (tc c v) (pc A v) := fun v => disjoint_left.mpr fun i hti hpi => by
    obtain ⟨b, hvb, rfl⟩ := mem_tc.mp hti
    obtain ⟨⟨e, j⟩, heA, hve, rfl⟩ := mem_pc.mp hpi
    exact disjoint_left.mp ((hA.1 _ heA).2 b rfl) hvb hve
  have hsum_FY : F.card * 9 = (∑ y ∈ Y, (F ∩ tc c y).card) + (∑ y ∈ Y, (F ∩ pc A y).card) := by
    rw [← sum_add_distrib, ← hYcard]
    have heq : ∀ y ∈ Y, (F ∩ tc c y).card + (F ∩ pc A y).card = F.card := fun y hy => by
      rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right (hdisj_tp y)),
        ← inter_union_distrib_left]
      change (F ∩ used c A y).card = F.card
      rw [inter_eq_left.mpr (hY_sub y hy)]
    rw [sum_congr rfl heq, sum_const, smul_eq_mul, mul_comm]
  -- Count P_F = A.filter (fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty)
  let P_F := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hP_to_W : ∀ p ∈ P_F, ∃ w ∈ W, w ∈ p.1 ∧ (p.1 ∩ Y).card = 1 ∧ 8 ≤ rdeg M A w ∧ pd M w = 9 ∧ ac A w = 1 := by
    intro p hp; obtain ⟨hpA, hpF, y, hy⟩ := mem_filter.mp hp
    have hyp := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
    obtain ⟨w, hyw, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp_eq : p = ({y, w}, p.2) := Prod.ext hpeq rfl
    have hrg := swap_rdeg_ge hA hmin (mem_nb.mp hyY) (by rw [← hp_eq]; exact hpA) (mem_sdiff.mp hpF).2
    have hw_notY : w ∉ Y := fun hwY => by have := hY_rd5 w hwY; omega
    have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hrg.1.symm, hw_notY]⟩
    have hsp' := residual_split hA w; have hpd' := pd_le_nine hM w
    have hac_ge1 : 1 ≤ ac A w := by
      rw [← hpc_eq_ac w]; exact card_pos.mpr ⟨p.2, mem_pc.mpr ⟨p, hpA, by rw [hpeq]; simp, rfl⟩⟩
    have hcard1 : (p.1 ∩ Y).card = 1 := by
      have hsub : p.1 ∩ Y = {y} := by
        ext z; simp only [mem_inter, mem_singleton, hpeq, mem_insert]
        exact ⟨fun ⟨hz, hzY⟩ => hz.elim id (fun h => (hw_notY (h ▸ hzY)).elim), fun h => ⟨Or.inl h, h ▸ hyY⟩⟩
      rw [hsub]; simp
    exact ⟨w, hwW, by rw [hpeq]; simp, hcard1, by omega, by omega, by omega⟩
  have hpc_eq_PF : ∑ y ∈ Y, (F ∩ pc A y).card = P_F.card := by
    have h1 : ∀ y ∈ Y, (F ∩ pc A y).card = (P_F.filter fun p => y ∈ p.1).card := fun y hy => by
      have hbi : F ∩ pc A y = (P_F.filter fun p => y ∈ p.1).image Prod.snd := by
        ext i; simp only [mem_inter, mem_pc, mem_image, mem_filter, P_F]
        constructor
        . rintro ⟨hiF, p, hpA, hyp, rfl⟩; exact ⟨p, ⟨⟨hpA, hiF, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, rfl⟩
        . rintro ⟨p, ⟨⟨hpA, hiF, _⟩, hyp⟩, rfl⟩; exact ⟨hiF, p, hpA, hyp, rfl⟩
      rw [hbi, card_image_of_injOn]
      intro p hp q hq hpq; by_contra hne
      exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 hpq)
        (mem_filter.mp hp).2 (mem_filter.mp hq).2
    rw [sum_congr rfl h1]
    have h2 : ∑ y ∈ Y, (P_F.filter fun p => y ∈ p.1).card = ∑ y ∈ Y, ∑ p ∈ P_F, if y ∈ p.1 then 1 else 0 :=
      sum_congr rfl fun y _ => by rw [card_filter]
    rw [h2, sum_comm]
    have h3 : ∀ p ∈ P_F, (∑ y ∈ Y, if y ∈ p.1 then 1 else 0) = 1 := fun p hp => by
      rw [← card_filter]; obtain ⟨_, _, _, hc1, _, _, _⟩ := hP_to_W p hp
      have heq : Y.filter (fun y => y ∈ p.1) = p.1 ∩ Y := by ext z; simp [and_comm]
      rw [heq]; exact hc1
    rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_one]
  have hPF_le2 : P_F.card ≤ 2 := by
    have h1 : P_F.card ≤ ∑ w ∈ W, (P_F.filter fun p => w ∈ p.1).card := by
      have hsub : P_F ⊆ W.biUnion (fun w => P_F.filter fun p => w ∈ p.1) := fun p hp => by
        obtain ⟨w, hwW, hwp, _, _, _, _⟩ := hP_to_W p hp
        exact mem_biUnion.mpr ⟨w, hwW, mem_filter.mpr ⟨hp, hwp⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    have h2 : ∀ w ∈ W, (P_F.filter fun p => w ∈ p.1).card ≤ 1 := fun w hwW => by
      by_cases hne : (P_F.filter fun p => w ∈ p.1).Nonempty
      . obtain ⟨p0, hp0⟩ := hne
        have hw_ac1 : ac A w = 1 := by
          obtain ⟨hp0A, hp0F, y0, hy0⟩ := mem_filter.mp (mem_filter.mp hp0).1
          have hy0p := (mem_inter.mp hy0).1; have hy0Y := (mem_inter.mp hy0).2
          have hwy0 : w ≠ y0 := fun e => (mem_sdiff.mp hwW).2 (mem_insert_of_mem (e ▸ hy0Y))
          obtain ⟨u, hyu, hpu⟩ := ends (pair2 (hA.1 p0 hp0A).1) hy0p
          have hwu : w = u := by
            have : w ∈ ({y0, u} : B) := hpu ▸ (mem_filter.mp hp0).2
            rcases (show w = y0 ∨ w = u by simpa using this) with h | h; exact (hwy0 h).elim; exact h
          have hp0_eq : p0 = ({y0, w}, p0.2) := Prod.ext (hwu ▸ hpu) rfl
          have hrg := swap_rdeg_ge hA hmin (mem_nb.mp hy0Y) (by rw [← hp0_eq]; exact hp0A) (mem_sdiff.mp hp0F).2
          have hsp' := residual_split hA w; have hpd' := pd_le_nine hM w
          have hac_ge1 : 1 ≤ ac A w := by
            rw [← hpc_eq_ac w]; exact card_pos.mpr ⟨p0.2, mem_pc.mpr ⟨p0, hp0A, (mem_filter.mp hp0).2, rfl⟩⟩
          omega
        have hinj : Set.InjOn Prod.snd ((P_F.filter fun p => w ∈ p.1) : Set (B × I)) := by
          intro p hp q hq hpq; by_contra hne'
          exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne').2 hpq)
            (mem_filter.mp hp).2 (mem_filter.mp hq).2
        have hsub : (P_F.filter fun p => w ∈ p.1).image Prod.snd ⊆ pc A w := fun i hi => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
          exact mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2, rfl⟩
        rw [← card_image_of_injOn hinj]
        exact (card_le_card hsub).trans (by rw [hpc_eq_ac w]; exact hw_ac1.le)
      . rw [not_nonempty_iff_eq_empty.mp hne]; simp
    exact h1.trans ((sum_le_sum h2).trans (by rw [sum_const, smul_eq_mul, mul_one, hWcard]))
  -- Double count R_F = (Triples M).attach.filter (fun b => c b ∈ F)
  let R_F := (Triples M).attach.filter fun b => c b ∈ F
  have htc_eq : ∑ y ∈ Y, (F ∩ tc c y).card = ∑ b ∈ R_F, (b.1 ∩ Y).card := by
    have h1 : ∀ y ∈ Y, (F ∩ tc c y).card = (R_F.filter fun b => y ∈ b.1).card := fun y _ => by
      have hbi : F ∩ tc c y = (R_F.filter fun b => y ∈ b.1).image c := by
        ext i; simp only [mem_inter, mem_tc, mem_image, mem_filter, R_F, mem_attach, true_and]
        exact ⟨fun ⟨hiF, b, hvb, hcb⟩ => ⟨b, ⟨hcb.symm ▸ hiF, hvb⟩, hcb⟩,
               fun ⟨b, ⟨hiF, hvb⟩, hcb⟩ => ⟨hcb ▸ hiF, b, hvb, hcb⟩⟩
      rw [hbi, card_image_of_injOn]
      intro a ha b hb hab; by_contra hne
      exact hc a b hne ⟨y, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ hab
    rw [sum_congr rfl h1]
    have h2 : ∑ y ∈ Y, (R_F.filter fun b => y ∈ b.1).card = ∑ y ∈ Y, ∑ b ∈ R_F, if y ∈ b.1 then 1 else 0 :=
      sum_congr rfl fun y _ => by rw [card_filter]
    rw [h2, sum_comm]
    refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext y; simp [and_comm]
  have hmass_RF : 2 * ∑ b ∈ R_F, (b.1 ∩ Y).card ≤ 36 + 3 * R_F.card := by
    have hlin : ∀ b ∈ R_F, 2 * (b.1 ∩ Y).card ≤ (b.1 ∩ Y).card.choose 2 + 3 := fun b _ => by
      have hle4 : (b.1 ∩ Y).card ≤ 4 := (card_le_card inter_subset_left).trans
        (QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1))
      interval_cases (b.1 ∩ Y).card <;> decide
    have htot := sum_le_sum hlin
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hch : ∑ b ∈ R_F, (b.1 ∩ Y).card.choose 2 ≤ 36 := by
      have h1 := sum_le_sum_of_subset_of_nonneg (filter_subset (fun b => c b ∈ F) (Triples M).attach)
        (fun b _ _ => Nat.zero_le ((b.1 ∩ Y).card.choose 2))
      have h2 : ∑ b ∈ (Triples M).attach, (b.1 ∩ Y).card.choose 2 = ∑ b ∈ Triples M, (b ∩ Y).card.choose 2 :=
        sum_attach (Triples M) (fun b : B => (b ∩ Y).card.choose 2)
      have h3 := sum_choose_two_inter_le_H1 hL hM Y
      rw [hYcard] at h3; exact h1.trans (h2 ▸ h3)
    omega
  -- Now compare R_F.card + td M x ≤ (Triples M).card with sum_pd_add_6m_6q_le_132!
  have hT_ge : R_F.card + td M x ≤ (Triples M).card := by
    let R_x := (Triples M).attach.filter fun b => x ∈ b.1
    have hdisj_Rx : Disjoint R_F R_x := disjoint_left.mpr fun b hbF hbx =>
      (mem_sdiff.mp (mem_filter.mp hbF).2).2 (mem_union_left _ (mem_tc.mpr ⟨b, (mem_filter.mp hbx).2, rfl⟩))
    have hsub_att : R_F ∪ R_x ⊆ (Triples M).attach := subset_univ _
    have hle := card_le_card hsub_att
    rw [card_union_of_disjoint hdisj_Rx, card_attach] at hle
    have hRx_eq : R_x.card = td M x := by
      have hbi : R_x.image Subtype.val = (Triples M).filter (fun b => x ∈ b) := by
        ext b; simp only [mem_image, mem_filter, R_x, mem_attach, true_and]
        exact ⟨fun ⟨a, hxa, hab⟩ => ⟨mem_filter.mp (hab ▸ a.2), hab ▸ hxa⟩, fun ⟨hb, hxb⟩ => ⟨⟨b, mem_filter.mpr hb⟩, hxb, rfl⟩⟩
      rw [← card_image_of_injective R_x Subtype.val_injective, hbi]
    omega
  have h132 := sum_pd_add_6m_6q_le_132 hL hM
  have htr_le_large : (Triples M).card ≤ (large L).card := card_le_card (filter_subset_filter (fun b => 3 ≤ b.card) (QuadCore.subset hM))
  have hq1 := one_le_quad_card hL
  have hsum_pd_base : 18 ≤ ∑ v : V, pd M v := by
    have hsub : insert x Y ⊆ (univ : Finset V) := subset_univ _
    have h1 := sum_le_sum_of_subset_of_nonneg (f := pd M) hsub (fun _ _ _ => Nat.zero_le _)
    have hxY : x ∉ Y := not_self_nb (fun e he => pair2 (mem_sdiff.mp he).1) x
    rw [sum_insert hxY] at h1
    have h2 : 9 ≤ ∑ y ∈ Y, pd M y := by
      have h2' := sum_le_sum (s := Y) (f := fun _ => 1) (g := pd M) fun y hy => by have := hY_rd1 y hy; have := residual_split hA y; omega
      rw [sum_const, smul_eq_mul, hYcard, mul_one] at h2'; exact h2'
    omega
  by_cases hPF0 : P_F.card = 0
  . -- If P_F = 0: ∑ b ∈ R_F, |b ∩ Y| = F.card * 9 >= 45
    -- If td M x = 0: F.card = 6 => 54 => 108 <= 36 + 3*R_F => R_F >= 24 => 18 + 6*24 + 6 > 132!
    -- If td M x = 1: F.card = 5 => 45 => 90 <= 36 + 3*R_F => R_F >= 18 => Triples >= 19 => 18 + 6*19 + 6 = 138 > 132!
    have hF_td : F.card + td M x = 6 := by
      have hu_eq : (used c A x).card = td M x := by have := used_card hc hA x; omega
      have := card_sdiff_add_card_eq_card (subset_univ (used c A x))
      simp only [card_univ, Fintype.card_fin] at this
      change F.card + (used c A x).card = 6 at this; omega
    omega
  . -- P_F.card >= 1: pick w ∈ W with pd M w = 9 => sum_pd >= 9 + 9 + 9 = 27!
    obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < P_F.card)
    obtain ⟨w, hwW, _, _, _, hpdw9, _⟩ := hP_to_W p0 hp0
    have hsum_pd_27 : 27 ≤ ∑ v : V, pd M v := by
      have hsub : insert w (insert x Y) ⊆ (univ : Finset V) := subset_univ _
      have h1 := sum_le_sum_of_subset_of_nonneg (f := pd M) hsub (fun _ _ _ => Nat.zero_le _)
      have hw_not : w ∉ insert x Y := (mem_sdiff.mp hwW).2
      have hxY : x ∉ Y := not_self_nb (fun e he => pair2 (mem_sdiff.mp he).1) x
      rw [sum_insert hw_not, sum_insert hxY] at h1
      have h2 : 9 ≤ ∑ y ∈ Y, pd M y := by
        have h2' := sum_le_sum (s := Y) (f := fun _ => 1) (g := pd M) fun y hy => by have := hY_rd1 y hy; have := residual_split hA y; omega
        rw [sum_const, smul_eq_mul, hYcard, mul_one] at h2'; exact h2'
      omega
    have hF_td : F.card + td M x = 6 := by
      have hu_eq : (used c A x).card = td M x := by have := used_card hc hA x; omega
      have := card_sdiff_add_card_eq_card (subset_univ (used c A x))
      simp only [card_univ, Fintype.card_fin] at this
      change F.card + (used c A x).card = 6 at this; omega
    omega

end E19K6H1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1

open E19K6

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) ∧
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A)

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    3 ≤ (univ.filter fun v : V => rdeg M A v = 7).card → False

def H3 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 2 → False

def H4 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 L M hL hM htwo h7 c hc hbal A hA hmin2 x hx
  have hmin : ∀ D, Valid c D → phi M A ≤ phi M D := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  obtain ⟨hle7, hind⟩ := h1 L M hL hM htwo h7 c hc hbal A hA hmin
  have hx7 : rdeg M A x = 7 := le_antisymm (hle7 x) hx
  have hge1 : 1 ≤ (univ.filter fun v : V => rdeg M A v = 7).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hx7⟩⟩
  have hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7 := fun D hD hle =>
    (h1 L M hL hM htwo h7 c hc hbal D hD (fun D' hD' => hle.trans (hmin D' hD'))).1
  by_cases hge3 : 3 ≤ (univ.filter fun v : V => rdeg M A v = 7).card
  . exact h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7 hind hge3
  . have hle2 : (univ.filter fun v : V => rdeg M A v = 7).card ≤ 2 := by omega
    interval_cases hc7 : (univ.filter fun v : V => rdeg M A v = 7).card
    . exact h4 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hc7
    . exact h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7 hind hc7

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1

