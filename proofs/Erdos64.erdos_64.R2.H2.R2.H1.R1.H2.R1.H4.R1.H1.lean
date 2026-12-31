import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Proof of step Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.H4.R1.H1 (subcase B3a). -/

-- PROVENANCE by Odysseus, source erdos64/proofs/Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.H4.R1.H1.lean, 2026-12-30


open SimpleGraph Finset

namespace DagSoundness

/- ## Fast kernel-reducible verifier (zero ite / Decidable / BEq / List.brecOn) -/

def dec88 (c : Nat) : Nat :=
  match Nat.blt c 92 with
  | true => Nat.sub c 36
  | false => match Nat.blt c 124 with | true => Nat.sub c 37 | false => 87

def dec85 (c : Nat) : Nat :=
  let d := dec88 c
  match Nat.blt d 60 with | true => d | false => Nat.sub d 3

def u8ListToNat : List UInt8 → List Nat
  | [] => []
  | b :: bs => b.toNat :: u8ListToNat bs

def strToBytes (s : String) : List Nat :=
  u8ListToNat s.toByteArray.data.toList

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with | true => true | false => memNat x ys

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match Nat.beq x y with
    | true => y :: ys
    | false => match Nat.blt x y with
      | true => x :: y :: ys
      | false => y :: insertSorted x ys

def getRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: rs, n => match n with | 0 => r | k + 1 => getRow rs k

def getNth : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, n => match n with | 0 => some x | k + 1 => getNth xs k

def isAdj (adj : List (List Nat)) (u v : Nat) : Bool :=
  memNat v (getRow adj u)

def addDir (v : Nat) : List (List Nat) → Nat → List (List Nat)
  | [], _ => []
  | r :: rs, u => match u with
    | 0 => insertSorted v r :: rs
    | k + 1 => r :: addDir v rs k

def addEdge (adj : List (List Nat)) (u v : Nat) : List (List Nat) :=
  addDir v (addDir u adj v) u

def mkEmpty : Nat → List (List Nat)
  | 0 => []
  | n + 1 => [] :: mkEmpty n

def appendRow (r : List Nat) : List (List Nat) → List (List Nat)
  | [] => [r]
  | x :: xs => x :: appendRow r xs

def decStep (m : Nat) (st : List (List Nat) × Option Nat) (x : Nat) : List (List Nat) × Option Nat :=
  match Nat.beq x 25 with
  | true => st
  | false => match Nat.blt x m with
    | false => (st.1, none)
    | true => match st.2 with
      | none => (st.1, some x)
      | some u => (addEdge st.1 u x, none)

def decEdgesAux (m : Nat) (adj : List (List Nat)) (prev : Option Nat) : List Nat → List (List Nat) × List Nat
  | [] => (adj, [])
  | c0 :: rest0 =>
    match Nat.beq c0 124 with
    | true => (adj, rest0)
    | false => match rest0 with
      | c1 :: c2 :: rest =>
        let v := Nat.add (Nat.mul (Nat.add (Nat.mul (dec88 c0) 88) (dec88 c1)) 88) (dec88 c2)
        let d := Nat.mod v 26; let v1 := Nat.div v 26
        let c := Nat.mod v1 26; let v2 := Nat.div v1 26
        let b := Nat.mod v2 26; let a := Nat.div v2 26
        let st := decStep m (decStep m (decStep m (decStep m (adj, prev) a) b) c) d
        decEdgesAux m st.1 st.2 rest
      | _ => (adj, rest0)

def decNaAux (m : Nat) (na : List (List Nat)) : List Nat → List (List Nat) × List Nat
  | [] => (na, [])
  | c0 :: rest0 =>
    match Nat.beq c0 124 with
    | true => (na, rest0)
    | false => match rest0 with
      | c1 :: rest =>
        let u := Nat.sub c0 65; let v := Nat.sub c1 65
        let na' := match Nat.blt u m with | true => (match Nat.blt v m with | true => addEdge na u v | false => na) | false => na
        decNaAux m na' rest
      | _ => (na, rest0)

def parseHdr (bs : List Nat) : Nat × List (List Nat) × List (List Nat) :=
  match bs with
  | mc :: rest =>
    let m := Nat.sub mc 65
    let (adj, rest1) := decEdgesAux m (mkEmpty m) none rest
    let (na, _) := decNaAux m (mkEmpty m) rest1
    (m, adj, na)
  | [] => (0, [], [])

def decPiAux : Nat → List Nat → List Nat → Option (List Nat × List Nat)
  | 0, cs, acc => some (acc.reverse, cs)
  | rem, c0 :: c1 :: c2 :: rest, acc =>
    let v := Nat.add (Nat.mul (Nat.add (Nat.mul (dec88 c0) 88) (dec88 c1)) 88) (dec88 c2)
    let d := Nat.mod v 26; let v1 := Nat.div v 26
    let c := Nat.mod v1 26; let v2 := Nat.div v1 26
    let b := Nat.mod v2 26; let a := Nat.div v2 26
    match rem with
    | 0 => some (acc.reverse, c0 :: c1 :: c2 :: rest)
    | 1 => some ((a :: acc).reverse, rest)
    | 2 => some ((b :: a :: acc).reverse, rest)
    | 3 => some ((c :: b :: a :: acc).reverse, rest)
    | 4 => some ((d :: c :: b :: a :: acc).reverse, rest)
    | r + 5 => decPiAux (Nat.add r 1) rest (d :: c :: b :: a :: acc)
  | _, _, _ => none

def hasCommon (nv : List Nat) (u x : Nat) : List Nat → Bool
  | [] => false
  | w :: ws =>
    match Nat.beq w u with
    | true => hasCommon nv u x ws
    | false => match Nat.beq w x with
      | true => hasCommon nv u x ws
      | false => match memNat w nv with | true => true | false => hasCommon nv u x ws

def c4EdgeGo (adj : List (List Nat)) (nv : List Nat) (u v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs =>
    match Nat.beq x v with
    | true => c4EdgeGo adj nv u v xs
    | false => match hasCommon nv u x (getRow adj x) with | true => true | false => c4EdgeGo adj nv u v xs

def createsC4Edge (adj : List (List Nat)) (u v : Nat) : Bool :=
  c4EdgeGo adj (getRow adj v) u v (getRow adj u)

def anyIn (nd : List Nat) : List Nat → Bool
  | [] => false
  | x :: xs => match memNat x nd with | true => true | false => anyIn nd xs

def createsC4Dom (adj : List (List Nat)) (u d : Nat) : Bool :=
  anyIn (getRow adj d) (getRow adj u)

def findCommonAux (rv forb : List Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    match memNat x rv with
    | false => findCommonAux rv forb xs
    | true => match memNat x forb with | true => findCommonAux rv forb xs | false => some x

def findCommon (adj : List (List Nat)) (u v : Nat) (forb : List Nat) : Option Nat :=
  findCommonAux (getRow adj v) forb (getRow adj u)

def neAll (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => match Nat.beq x y with | true => false | false => neAll x ys

def checkC8Edge (adj : List (List Nat)) (u v b c e : Nat) : Bool :=
  match neAll b [u, v] with
  | false => false
  | true => match neAll c [u, v, b] with
    | false => false
    | true => match neAll e [u, v, b, c] with
      | false => false
      | true =>
        let forb0 := [u, v, b, c, e]
        match findCommon adj u b forb0 with
        | none => false
        | some a =>
          let forb1 := a :: forb0
          match findCommon adj c e forb1 with
          | none => false
          | some d =>
            match findCommon adj e v (d :: forb1) with
            | none => false
            | some _ => true

def checkC8Dom (adj : List (List Nat)) (u dom b d : Nat) : Bool :=
  match neAll b [u, dom] with
  | false => false
  | true => match neAll d [u, dom, b] with
    | false => false
    | true =>
      let forb0 := [u, dom, b, d]
      match findCommon adj u b forb0 with
      | none => false
      | some a =>
        let forb1 := a :: forb0
        match findCommon adj b d forb1 with
        | none => false
        | some c =>
          match findCommon adj d dom (c :: forb1) with
          | none => false
          | some _ => true

def checkPairs (adj : List (List Nat)) (forb : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (x, y) :: ps =>
    match findCommon adj x y forb with
    | none => false
    | some z => checkPairs adj (z :: forb) ps

def allDistinctFrom : List Nat → List Nat → Option (List Nat)
  | forb, [] => some forb
  | forb, x :: xs =>
    match memNat x forb with
    | true => none
    | false => allDistinctFrom (x :: forb) xs

def checkC16Edge (adj : List (List Nat)) (u v w0 w1 w2 w3 w4 w5 w6 : Nat) : Bool :=
  match isAdj adj w5 w6 with
  | false => false
  | true =>
    match allDistinctFrom [u, v] [w0, w1, w2, w3, w4, w5, w6] with
    | none => false
    | some forb => checkPairs adj forb [(u, w0), (w0, w1), (w1, w2), (w2, w3), (w3, w4), (w4, w5), (w6, v)]

def checkC16Dom (adj : List (List Nat)) (u dom w0 w1 w2 w3 w4 w5 : Nat) : Bool :=
  match allDistinctFrom [u, dom] [w0, w1, w2, w3, w4, w5] with
  | none => false
  | some forb => checkPairs adj forb [(u, w0), (w0, w1), (w1, w2), (w2, w3), (w3, w4), (w4, w5), (w5, dom)]

def filterOut (x y : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => match Nat.beq a x with
    | true => filterOut x y as
    | false => match Nat.beq a y with
      | true => filterOut x y as
      | false => a :: filterOut x y as

def listEqNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => match Nat.beq a b with | true => listEqNat as bs | false => false
  | _, _ => false

def eqWithout (x y : Nat) (as bs : List Nat) : Bool :=
  listEqNat (filterOut x y as) (filterOut x y bs)

def isSym (adj na : List (List Nat)) (x y : Nat) : Bool :=
  match Bool.xor (Nat.blt x 6) (Nat.blt y 6) with
  | true => false
  | false => match eqWithout x y (getRow adj x) (getRow adj y) with
    | false => false
    | true => eqWithout x y (getRow na x) (getRow na y)

def checkPiInj (n : Nat) : Nat → List Nat → List Nat → Bool
  | _, _, [] => true
  | idx, seen, p :: ps =>
    match Nat.blt p n with
    | false => false
    | true => match Bool.xor (Nat.blt idx 6) (Nat.blt p 6) with
      | true => false
      | false => match memNat p seen with
        | true => false
        | false => checkPiInj n (Nat.add idx 1) (p :: seen) ps

def checkRowMap (mat : List (List Nat)) (pi : List Nat) (piu : Nat) : List Nat → Bool
  | [] => true
  | v :: vs =>
    match getNth pi v with
    | none => false
    | some piv => match isAdj mat piu piv with | true => checkRowMap mat pi piu vs | false => false

def checkEdgesMap (mat : List (List Nat)) (pi : List Nat) : Nat → List (List Nat) → Bool
  | _, [] => true
  | u, r :: rs =>
    match getNth pi u with
    | none => false
    | some piu => match checkRowMap mat pi piu r with | true => checkEdgesMap mat pi (Nat.add u 1) rs | false => false

def rowSubset (big : List Nat) : List Nat → Bool
  | [] => true
  | x :: xs => match memNat x big with | true => rowSubset big xs | false => false

def checkEmbedId (adj na : List (List Nat)) : Nat → List (List Nat) → List (List Nat) → Bool
  | _, [], [] => true
  | u, ra :: ras, rn :: rns =>
    match rowSubset (getRow adj u) ra with
    | false => false
    | true => match rowSubset (getRow na u) rn with
      | false => false
      | true => checkEmbedId adj na (Nat.add u 1) ras rns
  | _, _, _ => false

inductive LTree where
  | leaf (hdr : List Nat) (body : List Nat)
  | node (leftSize : Nat) (l r : LTree)

def LTree.getHdr : LTree → Nat → List Nat
  | .leaf h _, _ => h
  | .node ls l r, idx => match Nat.blt idx ls with | true => l.getHdr idx | false => r.getHdr (Nat.sub idx ls)

def LTree.getPair : LTree → Nat → List Nat × List Nat
  | .leaf h b, _ => (h, b)
  | .node ls l r, idx => match Nat.blt idx ls with | true => l.getPair idx | false => r.getPair (Nat.sub idx ls)

def verifyDeadV (adj na : List (List Nat)) (ignNa : Bool) (u : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, cs => some cs
  | rem + 1, v, cs =>
    let skip :=
      match Nat.beq v u with
      | true => true
      | false => match isAdj adj u v with
        | true => true
        | false => match ignNa with
          | true => createsC4Edge adj u v
          | false => match isAdj na u v with | true => true | false => createsC4Edge adj u v
    match skip with
    | true => verifyDeadV adj na ignNa u rem (Nat.add v 1) cs
    | false => match cs with
      | c0 :: r0 =>
        match Nat.beq c0 97 with
        | true => match r0 with
          | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: r =>
            match checkC16Edge adj u v (Nat.sub w0 65) (Nat.sub w1 65) (Nat.sub w2 65) (Nat.sub w3 65) (Nat.sub w4 65) (Nat.sub w5 65) (Nat.sub w6 65) with
            | true => verifyDeadV adj na ignNa u rem (Nat.add v 1) r
            | false => none
          | _ => none
        | false => match r0 with
          | c1 :: r =>
            let val := Nat.add (Nat.mul (dec85 c0) 88) (dec88 c1)
            let idx := Nat.mod val 11; let be := Nat.div val 11; let b := Nat.div be 25; let e := Nat.mod be 25
            match getNth (getRow adj b) idx with
            | none => none
            | some c => match checkC8Edge adj u v b c e with
              | true => verifyDeadV adj na ignNa u rem (Nat.add v 1) r
              | false => none
          | _ => none
      | [] => none

def checkC16DomList (adj : List (List Nat)) (u d : Nat) (cs : List Nat) : Option (List Nat) :=
  match cs with
  | w0 :: r1 => match r1 with
    | w1 :: r2 => match r2 with
      | w2 :: r3 => match r3 with
        | w3 :: r4 => match r4 with
          | w4 :: r5 => match r5 with
            | w5 :: r =>
              match checkC16Dom adj u d (Nat.sub w0 65) (Nat.sub w1 65) (Nat.sub w2 65) (Nat.sub w3 65) (Nat.sub w4 65) (Nat.sub w5 65) with
              | true => some r
              | false => none
            | [] => none
          | [] => none
        | [] => none
      | [] => none
    | [] => none
  | [] => none

def verifyDeadDStep (adj : List (List Nat)) (u d : Nat) (cs : List Nat) : Option (List Nat) :=
  match createsC4Dom adj u d with
  | true => some cs
  | false => match cs with
    | c0 :: r0 =>
      match Nat.beq c0 97 with
      | true => checkC16DomList adj u d r0
      | false => match r0 with
        | c1 :: r => match checkC8Dom adj u d (Nat.sub c0 65) (Nat.sub c1 65) with
          | true => some r
          | false => none
        | [] => none
    | [] => none

def verifyDeadD (adj : List (List Nat)) (u : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, cs => some cs
  | rem + 1, d, cs =>
    match verifyDeadDStep adj u d cs with
    | some cs' => verifyDeadD adj u rem (Nat.add d 1) cs'
    | none => none

def hasSymEdge (adj : List (List Nat)) (v0 v : Nat) : List (Nat × List (List Nat)) → Bool
  | [] => false
  | (tv, tna) :: ts =>
    match Nat.beq tv v0 with
    | false => hasSymEdge adj v0 v ts
    | true => match isSym adj tna v0 v with | true => true | false => hasSymEdge adj v0 v ts

def hasSymDom (adj cna : List (List Nat)) (d0 d : Nat) : List Nat → Bool
  | [] => false
  | td :: ts =>
    match Nat.beq td d0 with
    | false => hasSymDom adj cna d0 d ts
    | true => match isSym adj cna d0 d with | true => true | false => hasSymDom adj cna d0 d ts

def verifyExpV (recNode : List (List Nat) → List (List Nat) → Nat → List Nat → Option (List Nat))
    (adj : List (List Nat)) (ignNa : Bool) (u n : Nat) :
    Nat → Nat → List (List Nat) → List (Nat × List (List Nat)) → List Nat → Option (List (List Nat) × List Nat)
  | 0, _, cna, _, cs => some (cna, cs)
  | rem + 1, v, cna, tried, cs =>
    let skip :=
      match Nat.beq v u with
      | true => true
      | false => match isAdj adj u v with
        | true => true
        | false => match ignNa with | true => false | false => isAdj cna u v
    match skip with
    | true => verifyExpV recNode adj ignNa u n rem (Nat.add v 1) cna tried cs
    | false => match createsC4Edge adj u v with
      | true => verifyExpV recNode adj ignNa u n rem (Nat.add v 1) (addEdge cna u v) tried cs
      | false => match cs with
        | c0 :: r0 =>
          match Nat.beq c0 97 with
          | true => match r0 with
            | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: r =>
              match checkC16Edge adj u v (Nat.sub w0 65) (Nat.sub w1 65) (Nat.sub w2 65) (Nat.sub w3 65) (Nat.sub w4 65) (Nat.sub w5 65) (Nat.sub w6 65) with
              | true => verifyExpV recNode adj ignNa u n rem (Nat.add v 1) (addEdge cna u v) tried r
              | false => none
            | _ => none
          | false => match Nat.beq c0 98 with
            | true => match r0 with
              | cv0 :: r =>
                match hasSymEdge adj (Nat.sub cv0 65) v tried with
                | true => verifyExpV recNode adj ignNa u n rem (Nat.add v 1) (addEdge cna u v) tried r
                | false => none
              | _ => none
            | false => match Nat.beq c0 99 with
              | true => match recNode (addEdge adj u v) cna n r0 with
                | none => none
                | some r' => verifyExpV recNode adj ignNa u n rem (Nat.add v 1) (addEdge cna u v) ((v, cna) :: tried) r'
              | false => match r0 with
                | c1 :: r =>
                  let val := Nat.add (Nat.mul (dec85 c0) 88) (dec88 c1)
                  let idx := Nat.mod val 11; let be := Nat.div val 11; let b := Nat.div be 25; let e := Nat.mod be 25
                  match getNth (getRow adj b) idx with
                  | none => none
                  | some c => match checkC8Edge adj u v b c e with
                    | true => verifyExpV recNode adj ignNa u n rem (Nat.add v 1) (addEdge cna u v) tried r
                    | false => none
                | _ => none
        | [] => none

def verifyExpDStep (recNode : List (List Nat) → List (List Nat) → Nat → List Nat → Option (List Nat))
    (adj cna : List (List Nat)) (u n d : Nat) (triedD cs : List Nat) : Option (List Nat × List Nat) :=
  match createsC4Dom adj u d with
  | true => some (triedD, cs)
  | false => match cs with
    | c0 :: r0 =>
      match Nat.beq c0 97 with
      | true => match checkC16DomList adj u d r0 with
        | some r => some (triedD, r)
        | none => none
      | false => match Nat.beq c0 98 with
        | true => match r0 with
          | cd0 :: r => match hasSymDom adj cna (Nat.sub cd0 65) d triedD with
            | true => some (triedD, r)
            | false => none
          | [] => none
        | false => match Nat.beq c0 99 with
          | true =>
            let a2 := appendRow (insertSorted d [u]) (addDir n (addDir n adj u) d)
            let n2 := appendRow [] cna
            match recNode a2 n2 (Nat.add n 1) r0 with
            | none => none
            | some r' => some (d :: triedD, r')
          | false => match r0 with
            | c1 :: r => match checkC8Dom adj u d (Nat.sub c0 65) (Nat.sub c1 65) with
              | true => some (triedD, r)
              | false => none
            | [] => none
    | [] => none

def verifyExpD (recNode : List (List Nat) → List (List Nat) → Nat → List Nat → Option (List Nat))
    (adj cna : List (List Nat)) (u n : Nat) :
    Nat → Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _, cs => some cs
  | rem + 1, d, triedD, cs =>
    match verifyExpDStep recNode adj cna u n d triedD cs with
    | some (triedD', cs') => verifyExpD recNode adj cna u n rem (Nat.add d 1) triedD' cs'
    | none => none

def verifyNode (tree : LTree) (curId : Nat) : Nat → List (List Nat) → List (List Nat) → Nat → List Nat → Option (List Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, adj, na, n, cs =>
    match cs with
    | [] => none
    | tag :: rest =>
      match Nat.beq tag 35 with
      | true => match rest with
        | c0 :: c1 :: r =>
          let ref := Nat.add (Nat.mul (dec88 c0) 88) (dec88 c1)
          match Nat.blt ref curId with
          | false => none
          | true =>
            let (m, hAdj, hNa) := parseHdr (tree.getHdr ref)
            match Nat.ble m n with
            | false => none
            | true => match checkEmbedId adj na 0 hAdj hNa with | true => some r | false => none
        | _ => none
      | false => match Nat.beq tag 33 with
        | true => match rest with
          | c0 :: c1 :: r =>
            let ref := Nat.add (Nat.mul (dec88 c0) 88) (dec88 c1)
            match Nat.blt ref curId with
            | false => none
            | true =>
              let (m, hAdj, hNa) := parseHdr (tree.getHdr ref)
              match decPiAux m r [] with
              | none => none
              | some (pi, rest1) =>
                match checkPiInj n 0 [] pi with
                | false => none
                | true => match checkEdgesMap adj pi 0 hAdj with
                  | false => none
                  | true => match checkEdgesMap na pi 0 hNa with | true => some rest1 | false => none
          | _ => none
        | false =>
          let isDead := match Nat.beq tag 122 with | true => true | false => match Nat.ble 97 tag with | true => Nat.ble tag 121 | false => false
          match isDead with
          | true =>
            let (ignNa, u, rest1) := match Nat.beq tag 122 with
              | true => match rest with | t2 :: r2 => (true, Nat.sub t2 97, r2) | [] => (true, 99, [])
              | false => (false, Nat.sub tag 97, rest)
            match Nat.blt u 6 with
            | true => none
            | false => match Nat.blt u n with
              | false => none
              | true => match Nat.blt (getRow adj u).length 3 with
                | false => none
                | true => match verifyDeadV adj na ignNa u n 0 rest1 with
                  | none => none
                  | some rest2 => verifyDeadD adj u 6 0 rest2
          | false =>
            let isExp := match Nat.beq tag 90 with | true => true | false => match Nat.ble 65 tag with | true => Nat.ble tag 89 | false => false
            match isExp with
            | false => none
            | true =>
              let (ignNa, u, rest1) := match Nat.beq tag 90 with
                | true => match rest with | t2 :: r2 => (true, Nat.sub t2 65, r2) | [] => (true, 99, [])
                | false => (false, Nat.sub tag 65, rest)
              match Nat.blt u n with
              | false => none
              | true => match Nat.blt (getRow adj u).length 3 with
                | false => none
                | true =>
                  let recN := verifyNode tree curId fuel
                  match verifyExpV recN adj ignNa u n n 0 na [] rest1 with
                  | none => none
                  | some (cna, rest2) =>
                    match Nat.blt u 6 with
                    | true =>
                      let a2 := appendRow [u] (addDir n adj u)
                      let n2 := appendRow [] cna
                      recN a2 n2 (Nat.add n 1) rest2
                    | false => verifyExpD recN adj cna u n 6 0 [] rest2

def verifyOne (tree : LTree) (id : Nat) : Bool :=
  let (h, b) := tree.getPair id
  let (m, adj, na) := parseHdr h
  match Nat.ble 6 m with
  | false => false
  | true => match verifyNode tree id 60 adj na m b with
    | some [] => true
    | _ => false

def verifyRange (tree : LTree) (start : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => match verifyOne tree start with | false => false | true => verifyRange tree (Nat.add start 1) n

/- ## Soundness of the verifier -/

def HasPow2Cycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (k : ℕ) (v : Fin n) (γ : G.Walk v v), 2 ≤ k ∧ γ.IsCycle ∧ γ.length = 2 ^ k

private lemma nat_beq_true {x y : Nat} (h : Nat.beq x y = true) : x = y := by
  simpa using h

private lemma nat_beq_false {x y : Nat} (h : Nat.beq x y = false) : x ≠ y := by
  intro heq; subst heq; exact Bool.false_ne_true (h.symm.trans (by simp))

private lemma nat_blt_true {x y : Nat} (h : Nat.blt x y = true) : x < y := by
  unfold Nat.blt at h; exact Nat.le_of_ble_eq_true h

private lemma nat_blt_false {x y : Nat} (h : Nat.blt x y = false) : y ≤ x := by
  unfold Nat.blt at h
  by_contra hlt
  have hle : x + 1 ≤ y := by omega
  have htrue : Nat.ble (x + 1) y = true := Nat.ble_eq_true_of_le hle
  exact Bool.false_ne_true (h.symm.trans htrue)

private lemma nat_ble_true {x y : Nat} (h : Nat.ble x y = true) : x ≤ y := Nat.le_of_ble_eq_true h

private lemma walk_of_chain {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (x : Fin n) (xs : List (Fin n)) (t : Fin n),
      List.IsChain G.Adj (x :: xs ++ [t]) →
      ∃ p : G.Walk x t, p.support = x :: xs ++ [t] ∧ p.length = xs.length + 1
  | x, [], t, hc => by
    simp only [List.singleton_append, List.isChain_cons_cons] at hc
    exact ⟨Walk.cons hc.1 Walk.nil, rfl, rfl⟩
  | x, y :: ys, t, hc => by
    simp only [List.cons_append, List.isChain_cons_cons] at hc
    obtain ⟨p, hsup, hlen⟩ := walk_of_chain y ys t hc.2
    refine ⟨Walk.cons hc.1 p, ?_, ?_⟩
    · simp only [Walk.support_cons, hsup, List.cons_append]
    · simp only [Walk.length_cons, hlen, List.length_cons]

private lemma not_mem_edges_of_nodup_gt_one {n : ℕ} {G : SimpleGraph (Fin n)}
    {x0 x1 : Fin n} (q : G.Walk x1 x0) (hnd : q.support.Nodup) (hlen : 2 ≤ q.length) :
    s(x0, x1) ∉ q.edges := by
  cases q with
  | nil => simp at hlen
  | @cons _ y _ hxy q' =>
    simp only [Walk.edges_cons, List.mem_cons, not_or]
    constructor
    · intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact G.loopless.irrefl _ hxy
      · cases q' with
        | nil => simp at hlen
        | cons _ _ =>
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support _)
    · intro hmem
      have h1 : x1 ∈ q'.support := Walk.fst_mem_support_of_mem_edges q' (by rwa [Sym2.eq_swap])
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 h1

lemma hasPow2Cycle_of_list {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} (hk : 2 ≤ k)
    (x0 : Fin n) (xs : List (Fin n))
    (hlen : xs.length + 1 = 2 ^ k)
    (hnd : (x0 :: xs).Nodup)
    (hch : List.IsChain G.Adj (x0 :: xs ++ [x0])) :
    HasPow2Cycle G := by
  have hlen4 : 4 ≤ xs.length + 1 := by
    have : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  cases xs with
  | nil => simp at hlen4
  | cons x1 ys =>
    simp only [List.cons_append, List.isChain_cons_cons] at hch
    obtain ⟨q, hqsup, hqlen⟩ := walk_of_chain x1 ys x0 hch.2
    let p : G.Walk x0 x0 := Walk.cons hch.1 q
    have hqnd : q.support.Nodup := by
      rw [hqsup]
      rw [List.nodup_cons] at hnd
      rw [List.nodup_append]
      refine ⟨hnd.2, List.nodup_singleton x0, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hnd.1 ha
    have hqpath : q.IsPath := Walk.IsPath.mk' hqnd
    have hqlen2 : 2 ≤ q.length := by simp at hlen4; omega
    have hptrail : p.IsTrail := by
      rw [Walk.isTrail_def]
      simp only [p, Walk.edges_cons, List.nodup_cons]
      exact ⟨not_mem_edges_of_nodup_gt_one q hqnd hqlen2, hqpath.isTrail.edges_nodup⟩
    refine ⟨k, x0, p, hk, ?_, ?_⟩
    · rw [Walk.isCycle_def]
      refine ⟨hptrail, by simp [p], ?_⟩
      simp only [p, Walk.support_cons, List.tail_cons]
      exact hqnd
    · simp only [p, Walk.length_cons, hqlen, List.length_cons] at *; omega

/- ### Basic list/bool helper lemmas -/

lemma memNat_iff (x : Nat) : ∀ l : List Nat, memNat x l = true ↔ x ∈ l
  | [] => by simp [memNat]
  | y :: ys => by
    unfold memNat
    cases h : Nat.beq x y
    · simp [nat_beq_false h, memNat_iff x ys]
    · simp [nat_beq_true h]

lemma mem_insertSorted (x : Nat) : ∀ l : List Nat, ∀ z, z ∈ insertSorted x l ↔ z = x ∨ z ∈ l
  | [], z => by simp [insertSorted]
  | y :: ys, z => by
    unfold insertSorted
    cases h1 : Nat.beq x y
    · cases h2 : Nat.blt x y
      · simp [mem_insertSorted x ys z]; tauto
      · simp
    · have hxy : x = y := nat_beq_true h1
      subst hxy; simp

lemma getRow_addDir (v : Nat) : ∀ (adj : List (List Nat)) (u w : Nat),
    getRow (addDir v adj u) w = if w = u ∧ u < adj.length then insertSorted v (getRow adj w) else getRow adj w
  | [], u, w => by simp [addDir, getRow]
  | r :: rs, 0, 0 => by simp [addDir, getRow]
  | r :: rs, 0, w + 1 => by simp [addDir, getRow]
  | r :: rs, u + 1, 0 => by simp [addDir, getRow]
  | r :: rs, u + 1, w + 1 => by
    simp only [addDir, getRow, List.length_cons]
    rw [getRow_addDir v rs u w]
    by_cases h : w = u ∧ u < rs.length
    · simp [h]
    · simp [h]

lemma length_addDir (v : Nat) : ∀ (adj : List (List Nat)) (u : Nat), (addDir v adj u).length = adj.length
  | [], _ => rfl
  | _ :: rs, 0 => rfl
  | _ :: rs, u + 1 => by simp [addDir, length_addDir v rs u]

lemma length_addEdge (adj : List (List Nat)) (u v : Nat) : (addEdge adj u v).length = adj.length := by
  simp [addEdge, length_addDir]

lemma length_appendRow (r : List Nat) : ∀ (adj : List (List Nat)), (appendRow r adj).length = adj.length + 1
  | [] => rfl
  | _ :: rs => by simp [appendRow, length_appendRow r rs]

lemma getRow_appendRow (r : List Nat) : ∀ (adj : List (List Nat)) (w : Nat),
    getRow (appendRow r adj) w = if w = adj.length then r else getRow adj w
  | [], 0 => rfl
  | [], w + 1 => by simp [appendRow, getRow]
  | x :: xs, 0 => by simp [appendRow, getRow]
  | x :: xs, w + 1 => by
    simp only [appendRow, getRow, List.length_cons]
    rw [getRow_appendRow r xs w]
    by_cases h : w = xs.length <;> simp [h]

lemma isAdj_addEdge_iff (adj : List (List Nat)) (u v x y : Nat)
    (hu : u < adj.length) (hv : v < adj.length) :
    isAdj (addEdge adj u v) x y = true ↔ isAdj adj x y = true ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold isAdj addEdge
  rw [memNat_iff, memNat_iff, getRow_addDir, length_addDir]
  by_cases hxu : x = u
  · subst hxu; simp only [hu, and_self, ↓reduceIte, mem_insertSorted, getRow_addDir]
    by_cases huv : x = v
    · subst huv; simp only [hu, and_self, ↓reduceIte, mem_insertSorted]; tauto
    · simp only [huv, false_and, ↓reduceIte]; tauto
  · simp only [hxu, false_and, ↓reduceIte, getRow_addDir]
    by_cases hxv : x = v
    · subst hxv; simp only [hv, and_self, ↓reduceIte, mem_insertSorted]; tauto
    · simp only [hxv, false_and, ↓reduceIte]; tauto

lemma getRow_out_of_bounds : ∀ (adj : List (List Nat)) (u : Nat), adj.length ≤ u → getRow adj u = []
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: rs, u + 1, h => getRow_out_of_bounds rs u (by simp at h; omega)

lemma getNth_mem : ∀ (l : List Nat) (i x : Nat), getNth l i = some x → x ∈ l
  | [], _, _, h => by simp [getNth] at h
  | y :: ys, 0, x, h => by simp [getNth] at h; subst h; exact List.mem_cons_self
  | y :: ys, i + 1, x, h => List.mem_cons_of_mem y (getNth_mem ys i x h)

lemma neAll_true (x : Nat) : ∀ l : List Nat, neAll x l = true → x ∉ l
  | [], _ => List.not_mem_nil
  | y :: ys, h => by
    unfold neAll at h
    cases hb : Nat.beq x y
    · rw [hb] at h
      rw [List.mem_cons]; push Not
      exact ⟨nat_beq_false hb, neAll_true x ys h⟩
    · rw [hb] at h; simp at h

lemma allDistinctFrom_sound : ∀ (forb xs out : List Nat),
    allDistinctFrom forb xs = some out →
    forb.Nodup → out.Nodup ∧ (∀ z, z ∈ out ↔ z ∈ xs ∨ z ∈ forb)
  | forb, [], out, h, hnd => by
    simp [allDistinctFrom] at h; subst h; exact ⟨hnd, by simp⟩
  | forb, x :: xs, out, h, hnd => by
    unfold allDistinctFrom at h
    cases hm : memNat x forb
    · rw [hm] at h
      have hx : x ∉ forb := by intro hmem; exact Bool.false_ne_true (hm.symm.trans ((memNat_iff x forb).mpr hmem))
      have ⟨hnd', hmem'⟩ := allDistinctFrom_sound (x :: forb) xs out h (List.nodup_cons.mpr ⟨hx, hnd⟩)
      refine ⟨hnd', fun z => ?_⟩
      rw [hmem']; simp; tauto
    · rw [hm] at h; simp at h

lemma findCommonAux_sound (rv forb : List Nat) : ∀ (ru : List Nat) (z : Nat),
    findCommonAux rv forb ru = some z → z ∈ ru ∧ z ∈ rv ∧ z ∉ forb
  | [], _, h => by simp [findCommonAux] at h
  | x :: xs, z, h => by
    unfold findCommonAux at h
    cases h1 : memNat x rv
    · rw [h1] at h
      have ⟨ha, hb, hc⟩ := findCommonAux_sound rv forb xs z h
      exact ⟨List.mem_cons_of_mem x ha, hb, hc⟩
    · rw [h1] at h
      cases h2 : memNat x forb
      · rw [h2] at h; simp at h; subst h
        refine ⟨List.mem_cons_self, (memNat_iff x rv).mp h1, ?_⟩
        intro hm; exact Bool.false_ne_true (h2.symm.trans ((memNat_iff x forb).mpr hm))
      · rw [h2] at h
        have ⟨ha, hb, hc⟩ := findCommonAux_sound rv forb xs z h
        exact ⟨List.mem_cons_of_mem x ha, hb, hc⟩

lemma findCommon_sound (adj : List (List Nat)) (u v : Nat) (forb : List Nat) (z : Nat)
    (h : findCommon adj u v forb = some z) :
    isAdj adj u z = true ∧ isAdj adj v z = true ∧ z ∉ forb := by
  have ⟨h1, h2, h3⟩ := findCommonAux_sound (getRow adj v) forb (getRow adj u) z h
  exact ⟨(memNat_iff z _).mpr h1, (memNat_iff z _).mpr h2, h3⟩

lemma hasCommon_sound (nv : List Nat) (u x : Nat) : ∀ (rx : List Nat),
    hasCommon nv u x rx = true → ∃ w, w ∈ rx ∧ w ∈ nv ∧ w ≠ u ∧ w ≠ x
  | [], h => by simp [hasCommon] at h
  | w :: ws, h => by
    unfold hasCommon at h
    cases h1 : Nat.beq w u
    · rw [h1] at h
      cases h2 : Nat.beq w x
      · rw [h2] at h
        cases h3 : memNat w nv
        · rw [h3] at h
          obtain ⟨w', ha, hb, hc, hd⟩ := hasCommon_sound nv u x ws h
          exact ⟨w', List.mem_cons_of_mem w ha, hb, hc, hd⟩
        · exact ⟨w, List.mem_cons_self, (memNat_iff w nv).mp h3, nat_beq_false h1, nat_beq_false h2⟩
      · rw [h2] at h
        obtain ⟨w', ha, hb, hc, hd⟩ := hasCommon_sound nv u x ws h
        exact ⟨w', List.mem_cons_of_mem w ha, hb, hc, hd⟩
    · rw [h1] at h
      obtain ⟨w', ha, hb, hc, hd⟩ := hasCommon_sound nv u x ws h
      exact ⟨w', List.mem_cons_of_mem w ha, hb, hc, hd⟩

lemma c4EdgeGo_sound (adj : List (List Nat)) (nv : List Nat) (u v : Nat) : ∀ (ru : List Nat),
    c4EdgeGo adj nv u v ru = true →
    ∃ x w, x ∈ ru ∧ x ≠ v ∧ isAdj adj x w = true ∧ w ∈ nv ∧ w ≠ u ∧ w ≠ x
  | [], h => by simp [c4EdgeGo] at h
  | x :: xs, h => by
    unfold c4EdgeGo at h
    cases h1 : Nat.beq x v
    · rw [h1] at h
      cases h2 : hasCommon nv u x (getRow adj x)
      · rw [h2] at h
        obtain ⟨x', w', ha, hb, hc, hd, he, hf⟩ := c4EdgeGo_sound adj nv u v xs h
        exact ⟨x', w', List.mem_cons_of_mem x ha, hb, hc, hd, he, hf⟩
      · obtain ⟨w, ha, hb, hc, hd⟩ := hasCommon_sound nv u x (getRow adj x) h2
        exact ⟨x, w, List.mem_cons_self, nat_beq_false h1,
          (memNat_iff w _).mpr ha, hb, hc, hd⟩
    · rw [h1] at h
      obtain ⟨x', w', ha, hb, hc, hd, he, hf⟩ := c4EdgeGo_sound adj nv u v xs h
      exact ⟨x', w', List.mem_cons_of_mem x ha, hb, hc, hd, he, hf⟩

lemma anyIn_sound (nd : List Nat) : ∀ (ru : List Nat),
    anyIn nd ru = true → ∃ x, x ∈ ru ∧ x ∈ nd
  | [], h => by simp [anyIn] at h
  | x :: xs, h => by
    unfold anyIn at h
    cases h1 : memNat x nd
    · rw [h1] at h
      obtain ⟨y, ha, hb⟩ := anyIn_sound nd xs h
      exact ⟨y, List.mem_cons_of_mem x ha, hb⟩
    · exact ⟨x, List.mem_cons_self, (memNat_iff x nd).mp h1⟩

private lemma mem_filterOut (x y z : Nat) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∀ l : List Nat, z ∈ filterOut x y l ↔ z ∈ l
  | [] => Iff.rfl
  | a :: as => by
    unfold filterOut
    cases hax : Nat.beq a x
    · cases hay : Nat.beq a y
      · simp [mem_filterOut x y z hzx hzy as]
      · have : a = y := nat_beq_true hay
        simp [this, hzy, mem_filterOut x y z hzx hzy as]
    · have : a = x := nat_beq_true hax
      simp [this, hzx, mem_filterOut x y z hzx hzy as]

private lemma listEqNat_eq : ∀ (l1 l2 : List Nat), listEqNat l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    unfold listEqNat at h
    cases hab : Nat.beq a b <;> rw [hab] at h
    · simp at h
    · rw [nat_beq_true hab, listEqNat_eq as bs h]
  | [], _ :: _, h => by simp [listEqNat] at h
  | _ :: _, [], h => by simp [listEqNat] at h

lemma eqWithout_mem (x y : Nat) (l1 l2 : List Nat) (h : eqWithout x y l1 l2 = true) :
    ∀ z, z ≠ x → z ≠ y → (z ∈ l1 ↔ z ∈ l2) := by
  intro z hzx hzy
  have heq := listEqNat_eq _ _ h
  rw [← mem_filterOut x y z hzx hzy l1, ← mem_filterOut x y z hzx hzy l2, heq]

/- ### Realizability and soundness of all verifier rules -/

structure Realizes {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (m : Nat) (adj na : List (List Nat)) where
  hm6 : 6 ≤ m
  hadj_len : adj.length = m
  hna_len : na.length = m
  hadj_sym : ∀ u v, isAdj adj u v = true → isAdj adj v u = true
  hna_sym : ∀ u v, isAdj na u v = true → isAdj na v u = true
  hadj_lt : ∀ u v, isAdj adj u v = true → u < m ∧ v < m
  φ : Nat → Fin n
  hinj : ∀ u v, u < m → v < m → φ u = φ v → u = v
  hdom : ∀ u, u < 6 → φ u ∈ D
  hadj : ∀ u v, isAdj adj u v = true → G.Adj (φ u) (φ v)
  hna : ∀ u v, isAdj na u v = true → ¬ G.Adj (φ u) (φ v)

private lemma realizes_dom_surj {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hD : D.card = 6) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na) :
    ∀ d ∈ D, ∃ i, i < 6 ∧ R.φ i = d := by
  have hm6 := R.hm6
  let S : Finset (Fin n) := (Finset.range 6).image R.φ
  have hSsub : S ⊆ D := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact R.hdom i (Finset.mem_range.mp hi)
  have hScard : S.card = 6 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range 6
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      exact R.hinj a b (by omega) (by omega) hab
  have hSeq : S = D := Finset.eq_of_subset_of_card_le hSsub (by omega)
  intro d hd
  rw [← hSeq, Finset.mem_image] at hd
  rcases hd with ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_range.mp hi, rfl⟩

private lemma realizes_not_in_D {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hD : D.card = 6) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {w : Fin n} (hw : ∀ v, v < m → R.φ v ≠ w) : w ∉ D := by
  have hm6 := R.hm6
  intro hwD
  obtain ⟨i, hi, rfl⟩ := realizes_dom_surj hD R w hwD
  exact hw i (by omega) rfl

private lemma reals_inj_nodup {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {l : List Nat} (hlt : ∀ x ∈ l, x < m) (hnd : l.Nodup) : (l.map R.φ).Nodup := by
  rw [List.nodup_map_iff_inj_on hnd]
  intro a ha b hb hab
  exact R.hinj a b (hlt a ha) (hlt b hb) hab

private lemma createsC4Edge_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u v : Nat} (_hu : u < m) (hv : v < m) (huv : u ≠ v)
    (hc4 : createsC4Edge adj u v = true) : ¬ G.Adj (R.φ u) (R.φ v) := by
  intro hGuv
  obtain ⟨x, w, hxu, hxv, hxw, hwv, hwu, hwx⟩ := c4EdgeGo_sound adj (getRow adj v) u v (getRow adj u) hc4
  have hux : isAdj adj u x = true := (memNat_iff x _).mpr hxu
  have hvw : isAdj adj v w = true := (memNat_iff w _).mpr hwv
  have hlt_x : x < m := (R.hadj_lt u x hux).2
  have hlt_w : w < m := (R.hadj_lt v w hvw).2
  have hxu_ne : x ≠ u := fun h => by rw [h] at hux; exact G.loopless.irrefl _ (R.hadj u u hux)
  have hwv_ne : w ≠ v := fun h => by rw [h] at hvw; exact G.loopless.irrefl _ (R.hadj v v hvw)
  have hnd : ([u, x, w, v].map R.φ).Nodup := by
    apply reals_inj_nodup R
    · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      tauto
  apply hNoC
  refine hasPow2Cycle_of_list (k := 2) le_rfl (R.φ u) [R.φ x, R.φ w, R.φ v] rfl hnd ?_
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨R.hadj u x hux, R.hadj x w hxw, (R.hadj v w hvw).symm, hGuv.symm⟩

private lemma createsC4Dom_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u d : Nat} (hu : u < m) (hd : d < m) (hud : u ≠ d)
    (hc4 : createsC4Dom adj u d = true)
    {w : Fin n} (hw_new : ∀ v, v < m → R.φ v ≠ w)
    (hwu : G.Adj (R.φ u) w) (hwd : G.Adj w (R.φ d)) : False := by
  obtain ⟨x, hxu, hxd⟩ := anyIn_sound (getRow adj d) (getRow adj u) hc4
  have hux : isAdj adj u x = true := (memNat_iff x _).mpr hxu
  have hdx : isAdj adj d x = true := (memNat_iff x _).mpr hxd
  have hlt_x : x < m := (R.hadj_lt u x hux).2
  have hxu_ne : x ≠ u := fun h => by rw [h] at hux; exact G.loopless.irrefl _ (R.hadj u u hux)
  have hxd_ne : x ≠ d := fun h => by rw [h] at hdx; exact G.loopless.irrefl _ (R.hadj d d hdx)
  have hnd3 : ([u, x, d].map R.φ).Nodup := by
    apply reals_inj_nodup R
    · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      tauto
  have hnd : (w :: [u, x, d].map R.φ).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd3⟩
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(hw_new u hu).symm, (hw_new x hlt_x).symm, (hw_new d hd).symm⟩
  apply hNoC
  refine hasPow2Cycle_of_list (k := 2) le_rfl w [R.φ u, R.φ x, R.φ d] rfl hnd ?_
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨hwu.symm, R.hadj u x hux, (R.hadj d x hdx).symm, hwd.symm⟩

private lemma checkC8Edge_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u v b c e : Nat} (_hu : u < m) (hv : v < m) (huv : u ≠ v)
    (hbc : isAdj adj b c = true) (hchk : checkC8Edge adj u v b c e = true) :
    ¬ G.Adj (R.φ u) (R.φ v) := by
  intro hGuv
  unfold checkC8Edge at hchk
  cases hb : neAll b [u, v] <;> rw [hb] at hchk
  · simp at hchk
  cases hc : neAll c [u, v, b] <;> rw [hc] at hchk
  · simp at hchk
  cases he : neAll e [u, v, b, c] <;> rw [he] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hfa : findCommon adj u b [u, v, b, c, e] with
  | none => simp [hfa] at hchk
  | some a =>
    rw [hfa] at hchk; dsimp only at hchk
    cases hfd : findCommon adj c e (a :: [u, v, b, c, e]) with
    | none => simp [hfd] at hchk
    | some d =>
      rw [hfd] at hchk; dsimp only at hchk
      cases hff : findCommon adj e v (d :: a :: [u, v, b, c, e]) with
      | none => simp [hff] at hchk
      | some f =>
        have ⟨hua, hba, ha_forb⟩ := findCommon_sound adj u b _ a hfa
        have ⟨hcd, hed, hd_forb⟩ := findCommon_sound adj c e _ d hfd
        have ⟨hef, hvf, hf_forb⟩ := findCommon_sound adj e v _ f hff
        have hb_lt : b < m := (R.hadj_lt b c hbc).1
        have hc_lt : c < m := (R.hadj_lt b c hbc).2
        have ha_lt : a < m := (R.hadj_lt u a hua).2
        have hd_lt : d < m := (R.hadj_lt c d hcd).2
        have he_lt : e < m := (R.hadj_lt e d hed).1
        have hf_lt : f < m := (R.hadj_lt v f hvf).2
        have hb_ne := neAll_true b [u, v] hb
        have hc_ne := neAll_true c [u, v, b] hc
        have he_ne := neAll_true e [u, v, b, c] he
        have hnd8 : ([u, a, b, c, d, e, f, v].map R.φ).Nodup := by
          apply reals_inj_nodup R
          · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb_ne hc_ne he_ne ha_forb hd_forb hf_forb
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            tauto
        apply hNoC
        refine hasPow2Cycle_of_list (k := 3) (by omega) (R.φ u) [R.φ a, R.φ b, R.φ c, R.φ d, R.φ e, R.φ f, R.φ v] rfl hnd8 ?_
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨R.hadj u a hua, (R.hadj b a hba).symm, R.hadj b c hbc, R.hadj c d hcd,
          (R.hadj e d hed).symm, R.hadj e f hef, (R.hadj v f hvf).symm, hGuv.symm⟩

private lemma checkC8Dom_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u dom b d : Nat} (hu : u < m) (hdom_lt : dom < m) (hud : u ≠ dom)
    (hchk : checkC8Dom adj u dom b d = true)
    {w : Fin n} (hw_new : ∀ v, v < m → R.φ v ≠ w)
    (hwu : G.Adj (R.φ u) w) (hwd : G.Adj w (R.φ dom)) : False := by
  unfold checkC8Dom at hchk
  cases hb : neAll b [u, dom] <;> rw [hb] at hchk
  · simp at hchk
  cases hd_ne : neAll d [u, dom, b] <;> rw [hd_ne] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hfa : findCommon adj u b [u, dom, b, d] with
  | none => simp [hfa] at hchk
  | some a =>
    rw [hfa] at hchk; dsimp only at hchk
    cases hfc : findCommon adj b d (a :: [u, dom, b, d]) with
    | none => simp [hfc] at hchk
    | some c =>
      rw [hfc] at hchk; dsimp only at hchk
      cases hfe : findCommon adj d dom (c :: a :: [u, dom, b, d]) with
      | none => simp [hfe] at hchk
      | some e =>
        have ⟨hua, hba, ha_forb⟩ := findCommon_sound adj u b _ a hfa
        have ⟨hbc, hdc, hc_forb⟩ := findCommon_sound adj b d _ c hfc
        have ⟨hde, hdome, he_forb⟩ := findCommon_sound adj d dom _ e hfe
        have hb_lt : b < m := (R.hadj_lt b a hba).1
        have ha_lt : a < m := (R.hadj_lt u a hua).2
        have hc_lt : c < m := (R.hadj_lt b c hbc).2
        have hd_lt : d < m := (R.hadj_lt d c hdc).1
        have he_lt : e < m := (R.hadj_lt d e hde).2
        have hb' := neAll_true b [u, dom] hb
        have hd' := neAll_true d [u, dom, b] hd_ne
        have hnd7 : ([u, a, b, c, d, e, dom].map R.φ).Nodup := by
          apply reals_inj_nodup R
          · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb' hd' ha_forb hc_forb he_forb
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            tauto
        have hnd8 : (w :: [u, a, b, c, d, e, dom].map R.φ).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, hnd7⟩
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨(hw_new u hu).symm, (hw_new a ha_lt).symm, (hw_new b hb_lt).symm, (hw_new c hc_lt).symm,
            (hw_new d hd_lt).symm, (hw_new e he_lt).symm, (hw_new dom hdom_lt).symm⟩
        apply hNoC
        refine hasPow2Cycle_of_list (k := 3) (by omega) w [R.φ u, R.φ a, R.φ b, R.φ c, R.φ d, R.φ e, R.φ dom] rfl hnd8 ?_
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hwu.symm, R.hadj u a hua, (R.hadj b a hba).symm, R.hadj b c hbc,
          (R.hadj d c hdc).symm, R.hadj d e hde, (R.hadj dom e hdome).symm, hwd.symm⟩

private lemma checkPairs_7 {adj : List (List Nat)} {forb : List Nat}
    {p0 p1 p2 p3 p4 p5 p6 : Nat × Nat}
    (h : checkPairs adj forb [p0, p1, p2, p3, p4, p5, p6] = true) :
    ∃ z0 z1 z2 z3 z4 z5 z6,
      (isAdj adj p0.1 z0 = true ∧ isAdj adj p0.2 z0 = true ∧ z0 ∉ forb) ∧
      (isAdj adj p1.1 z1 = true ∧ isAdj adj p1.2 z1 = true ∧ z1 ∉ z0 :: forb) ∧
      (isAdj adj p2.1 z2 = true ∧ isAdj adj p2.2 z2 = true ∧ z2 ∉ z1 :: z0 :: forb) ∧
      (isAdj adj p3.1 z3 = true ∧ isAdj adj p3.2 z3 = true ∧ z3 ∉ z2 :: z1 :: z0 :: forb) ∧
      (isAdj adj p4.1 z4 = true ∧ isAdj adj p4.2 z4 = true ∧ z4 ∉ z3 :: z2 :: z1 :: z0 :: forb) ∧
      (isAdj adj p5.1 z5 = true ∧ isAdj adj p5.2 z5 = true ∧ z5 ∉ z4 :: z3 :: z2 :: z1 :: z0 :: forb) ∧
      (isAdj adj p6.1 z6 = true ∧ isAdj adj p6.2 z6 = true ∧ z6 ∉ z5 :: z4 :: z3 :: z2 :: z1 :: z0 :: forb) := by
  unfold checkPairs at h
  cases h0 : findCommon adj p0.1 p0.2 forb with
  | none => simp [h0] at h
  | some z0 =>
    rw [h0] at h; dsimp only at h; unfold checkPairs at h
    cases h1 : findCommon adj p1.1 p1.2 (z0 :: forb) with
    | none => simp [h1] at h
    | some z1 =>
      rw [h1] at h; dsimp only at h; unfold checkPairs at h
      cases h2 : findCommon adj p2.1 p2.2 (z1 :: z0 :: forb) with
      | none => simp [h2] at h
      | some z2 =>
        rw [h2] at h; dsimp only at h; unfold checkPairs at h
        cases h3 : findCommon adj p3.1 p3.2 (z2 :: z1 :: z0 :: forb) with
        | none => simp [h3] at h
        | some z3 =>
          rw [h3] at h; dsimp only at h; unfold checkPairs at h
          cases h4 : findCommon adj p4.1 p4.2 (z3 :: z2 :: z1 :: z0 :: forb) with
          | none => simp [h4] at h
          | some z4 =>
            rw [h4] at h; dsimp only at h; unfold checkPairs at h
            cases h5 : findCommon adj p5.1 p5.2 (z4 :: z3 :: z2 :: z1 :: z0 :: forb) with
            | none => simp [h5] at h
            | some z5 =>
              rw [h5] at h; dsimp only at h; unfold checkPairs at h
              cases h6 : findCommon adj p6.1 p6.2 (z5 :: z4 :: z3 :: z2 :: z1 :: z0 :: forb) with
              | none => simp [h6] at h
              | some z6 =>
                exact ⟨z0, z1, z2, z3, z4, z5, z6,
                  findCommon_sound _ _ _ _ _ h0, findCommon_sound _ _ _ _ _ h1,
                  findCommon_sound _ _ _ _ _ h2, findCommon_sound _ _ _ _ _ h3,
                  findCommon_sound _ _ _ _ _ h4, findCommon_sound _ _ _ _ _ h5,
                  findCommon_sound _ _ _ _ _ h6⟩

private lemma checkC16Edge_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u v w0 w1 w2 w3 w4 w5 w6 : Nat} (hu : u < m) (hv : v < m) (huv : u ≠ v)
    (hchk : checkC16Edge adj u v w0 w1 w2 w3 w4 w5 w6 = true) : ¬ G.Adj (R.φ u) (R.φ v) := by
  intro hGuv
  unfold checkC16Edge at hchk
  cases h56 : isAdj adj w5 w6 <;> rw [h56] at hchk
  · simp at hchk
  cases hall : allDistinctFrom [u, v] [w0, w1, w2, w3, w4, w5, w6] with
  | none => simp [hall] at hchk
  | some forb =>
    rw [hall] at hchk; dsimp only at hchk
    have hnd0 : ([u, v] : List Nat).Nodup := by simp [huv]
    have ⟨hforb_nd, hforb_mem⟩ := allDistinctFrom_sound [u, v] [w0, w1, w2, w3, w4, w5, w6] forb hall hnd0
    obtain ⟨z0, z1, z2, z3, z4, z5, z6,
      ⟨ha0, hb0, hn0⟩, ⟨ha1, hb1, hn1⟩, ⟨ha2, hb2, hn2⟩, ⟨ha3, hb3, hn3⟩,
      ⟨ha4, hb4, hn4⟩, ⟨ha5, hb5, hn5⟩, ⟨ha6, hb6, hn6⟩⟩ := checkPairs_7 hchk
    have hlt : ∀ x ∈ [u, z0, w0, z1, w1, z2, w2, z3, w3, z4, w4, z5, w5, w6, z6, v], x < m := by
      intro x hx
      have := R.hadj_lt _ _ ha0; have := R.hadj_lt _ _ hb0
      have := R.hadj_lt _ _ ha1; have := R.hadj_lt _ _ hb1
      have := R.hadj_lt _ _ ha2; have := R.hadj_lt _ _ hb2
      have := R.hadj_lt _ _ ha3; have := R.hadj_lt _ _ hb3
      have := R.hadj_lt _ _ ha4; have := R.hadj_lt _ _ hb4
      have := R.hadj_lt _ _ ha5; have := R.hadj_lt _ _ hb5
      have := R.hadj_lt _ _ ha6; have := R.hadj_lt _ _ hb6
      simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hperm : [u, z0, w0, z1, w1, z2, w2, z3, w3, z4, w4, z5, w5, w6, z6, v].Nodup := by
      have hnd_all : (z6 :: z5 :: z4 :: z3 :: z2 :: z1 :: z0 :: forb).Nodup := by
        simp only [List.nodup_cons]; exact ⟨hn6, hn5, hn4, hn3, hn2, hn1, hn0, hforb_nd⟩
      have hlen_forb : forb.length = 9 := by
        -- Count from allDistinctFrom directly
        clear hchk h56 hlt ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4 ha5 hb5 ha6 hb6
        unfold allDistinctFrom at hall
        split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        simp [allDistinctFrom] at hall; subst hall; rfl
      -- Better: all 9 elements [u, v, w0..w6] are in forb and distinct because forb = w6::w5::w4::w3::w2::w1::w0::u::v
      have hforb_eq : forb = [w6, w5, w4, w3, w2, w1, w0, u, v] := by
        clear hchk h56 hlt hlen_forb hnd_all ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4 ha5 hb5 ha6 hb6
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        simp [allDistinctFrom] at hall; exact hall.symm
      rw [hforb_eq] at hnd_all
      refine (List.Perm.nodup_iff ?_).mp hnd_all
      rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
    apply hNoC
    refine hasPow2Cycle_of_list (k := 4) (by omega) (R.φ u)
      ([z0, w0, z1, w1, z2, w2, z3, w3, z4, w4, z5, w5, w6, z6, v].map R.φ) rfl
      (reals_inj_nodup R hlt hperm) ?_
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨R.hadj _ _ ha0, (R.hadj _ _ hb0).symm, R.hadj _ _ ha1, (R.hadj _ _ hb1).symm,
      R.hadj _ _ ha2, (R.hadj _ _ hb2).symm, R.hadj _ _ ha3, (R.hadj _ _ hb3).symm,
      R.hadj _ _ ha4, (R.hadj _ _ hb4).symm, R.hadj _ _ ha5, (R.hadj _ _ hb5).symm,
      R.hadj _ _ h56, R.hadj _ _ ha6, (R.hadj _ _ hb6).symm, hGuv.symm⟩



private lemma checkC16Dom_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u dom w0 w1 w2 w3 w4 w5 : Nat} (hu : u < m) (hdom_lt : dom < m) (hud : u ≠ dom)
    (hchk : checkC16Dom adj u dom w0 w1 w2 w3 w4 w5 = true)
    {w : Fin n} (hw_new : ∀ v, v < m → R.φ v ≠ w)
    (hwu : G.Adj (R.φ u) w) (hwd : G.Adj w (R.φ dom)) : False := by
  unfold checkC16Dom at hchk
  cases hall : allDistinctFrom [u, dom] [w0, w1, w2, w3, w4, w5] with
  | none => simp [hall] at hchk
  | some forb =>
    rw [hall] at hchk; dsimp only at hchk
    have hnd0 : ([u, dom] : List Nat).Nodup := by simp [hud]
    have ⟨hforb_nd, _⟩ := allDistinctFrom_sound [u, dom] [w0, w1, w2, w3, w4, w5] forb hall hnd0
    obtain ⟨z0, z1, z2, z3, z4, z5, z6,
      ⟨ha0, hb0, hn0⟩, ⟨ha1, hb1, hn1⟩, ⟨ha2, hb2, hn2⟩, ⟨ha3, hb3, hn3⟩,
      ⟨ha4, hb4, hn4⟩, ⟨ha5, hb5, hn5⟩, ⟨ha6, hb6, hn6⟩⟩ := checkPairs_7 hchk
    have hlt : ∀ x ∈ [u, z0, w0, z1, w1, z2, w2, z3, w3, z4, w4, z5, w5, z6, dom], x < m := by
      intro x hx
      have := R.hadj_lt _ _ ha0; have := R.hadj_lt _ _ hb0
      have := R.hadj_lt _ _ ha1; have := R.hadj_lt _ _ hb1
      have := R.hadj_lt _ _ ha2; have := R.hadj_lt _ _ hb2
      have := R.hadj_lt _ _ ha3; have := R.hadj_lt _ _ hb3
      have := R.hadj_lt _ _ ha4; have := R.hadj_lt _ _ hb4
      have := R.hadj_lt _ _ ha5; have := R.hadj_lt _ _ hb5
      have := R.hadj_lt _ _ ha6; have := R.hadj_lt _ _ hb6
      simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hperm : [u, z0, w0, z1, w1, z2, w2, z3, w3, z4, w4, z5, w5, z6, dom].Nodup := by
      have hnd_all : (z6 :: z5 :: z4 :: z3 :: z2 :: z1 :: z0 :: forb).Nodup := by
        simp only [List.nodup_cons]; exact ⟨hn6, hn5, hn4, hn3, hn2, hn1, hn0, hforb_nd⟩
      have hforb_eq : forb = [w5, w4, w3, w2, w1, w0, u, dom] := by
        clear hchk hlt hnd_all ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4 ha5 hb5 ha6 hb6
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        unfold allDistinctFrom at hall; split at hall <;> try contradiction
        simp [allDistinctFrom] at hall; exact hall.symm
      rw [hforb_eq] at hnd_all
      refine (List.Perm.nodup_iff ?_).mp hnd_all
      rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; ring
    have hnd15 : ([u, z0, w0, z1, w1, z2, w2, z3, w3, z4, w4, z5, w5, z6, dom].map R.φ).Nodup :=
      reals_inj_nodup R hlt hperm
    have hnd16 : (w :: [u, z0, w0, z1, w1, z2, w2, z3, w3, z4, w4, z5, w5, z6, dom].map R.φ).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, hnd15⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨x, hx, hfx⟩
      exact hw_new x (hlt x hx) hfx
    apply hNoC
    refine hasPow2Cycle_of_list (k := 4) (by omega) w
      ([u, z0, w0, z1, w1, z2, w2, z3, w3, z4, w4, z5, w5, z6, dom].map R.φ) rfl hnd16 ?_
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hwu.symm, R.hadj _ _ ha0, (R.hadj _ _ hb0).symm, R.hadj _ _ ha1, (R.hadj _ _ hb1).symm,
      R.hadj _ _ ha2, (R.hadj _ _ hb2).symm, R.hadj _ _ ha3, (R.hadj _ _ hb3).symm,
      R.hadj _ _ ha4, (R.hadj _ _ hb4).symm, R.hadj _ _ ha5, (R.hadj _ _ hb5).symm,
      R.hadj _ _ ha6, (R.hadj _ _ hb6).symm, hwd.symm⟩

/- ### Symmetry, embedding, and graph extension -/

private lemma swap_mat_preserves {mat : List (List Nat)}
    (hsym_mat : ∀ a b, isAdj mat a b = true → isAdj mat b a = true)
    {x y : Nat} (heq : eqWithout x y (getRow mat x) (getRow mat y) = true)
    {a b : Nat} (hab : isAdj mat a b = true) (hne : a ≠ b) :
    let sw := fun z => if z = x then y else if z = y then x else z
    isAdj mat (sw a) (sw b) = true := by
  intro sw
  have hba := hsym_mat a b hab
  have hmem_ab : b ∈ getRow mat a := (memNat_iff b _).mp hab
  have hmem_ba : a ∈ getRow mat b := (memNat_iff a _).mp hba
  by_cases hax : a = x
  · by_cases hbx : b = x
    · exact absurd (hax.trans hbx.symm) hne
    · by_cases hby : b = y
      · have h1 : sw a = y := by dsimp only [sw]; rw [if_pos hax]
        have h2 : sw b = x := by dsimp only [sw]; rw [if_neg hbx, if_pos hby]
        rw [h1, h2, ← hby, ← hax]; exact hba
      · have h1 : sw a = y := by dsimp only [sw]; rw [if_pos hax]
        have h2 : sw b = b := by dsimp only [sw]; rw [if_neg hbx, if_neg hby]
        rw [h1, h2]; rw [hax] at hmem_ab
        exact (memNat_iff b _).mpr ((eqWithout_mem x y _ _ heq b hbx hby).mp hmem_ab)
  · by_cases hay : a = y
    · by_cases hbx : b = x
      · have h1 : sw a = x := by dsimp only [sw]; rw [if_neg hax, if_pos hay]
        have h2 : sw b = y := by dsimp only [sw]; rw [if_pos hbx]
        rw [h1, h2, ← hbx, ← hay]; exact hba
      · by_cases hby : b = y
        · exact absurd (hay.trans hby.symm) hne
        · have h1 : sw a = x := by dsimp only [sw]; rw [if_neg hax, if_pos hay]
          have h2 : sw b = b := by dsimp only [sw]; rw [if_neg hbx, if_neg hby]
          rw [h1, h2]; rw [hay] at hmem_ab
          exact (memNat_iff b _).mpr ((eqWithout_mem x y _ _ heq b hbx hby).mpr hmem_ab)
    · have h1 : sw a = a := by dsimp only [sw]; rw [if_neg hax, if_neg hay]
      by_cases hbx : b = x
      · have h2 : sw b = y := by dsimp only [sw]; rw [if_pos hbx]
        rw [h1, h2]; rw [hbx] at hmem_ba
        exact hsym_mat y a ((memNat_iff a _).mpr ((eqWithout_mem x y _ _ heq a hax hay).mp hmem_ba))
      · by_cases hby : b = y
        · have h2 : sw b = x := by dsimp only [sw]; rw [if_neg hbx, if_pos hby]
          rw [h1, h2]; rw [hby] at hmem_ba
          exact hsym_mat x a ((memNat_iff a _).mpr ((eqWithout_mem x y _ _ heq a hax hay).mpr hmem_ba))
        · have h2 : sw b = b := by dsimp only [sw]; rw [if_neg hbx, if_neg hby]
          rw [h1, h2]; exact hab

private lemma realizes_swap {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {x y : Nat} (hx : x < m) (hy : y < m) (hsym : isSym adj na x y = true) :
    ∃ R' : Realizes G D m adj na,
      (∀ z, z ≠ x → z ≠ y → R'.φ z = R.φ z) ∧ R'.φ x = R.φ y ∧ R'.φ y = R.φ x := by
  unfold isSym at hsym
  cases hbx : Bool.xor (Nat.blt x 6) (Nat.blt y 6) <;> rw [hbx] at hsym
  · dsimp only at hsym
    cases ha : eqWithout x y (getRow adj x) (getRow adj y) <;> rw [ha] at hsym
    · simp at hsym
    dsimp only at hsym
    have hdom_eq : (x < 6 ↔ y < 6) := by
      cases hx6 : Nat.blt x 6 <;> cases hy6 : Nat.blt y 6 <;> simp [hx6, hy6] at hbx
      · have hx' := nat_blt_false hx6; have hy' := nat_blt_false hy6; omega
      · have hx' := nat_blt_true hx6; have hy' := nat_blt_true hy6; omega
    let sw : Nat → Nat := fun z => if z = x then y else if z = y then x else z
    have hsw_inv : ∀ z, sw (sw z) = z := by
      intro z; dsimp only [sw]; split_ifs <;> subst_vars <;> simp_all
    have hsw_lt : ∀ z, z < m → sw z < m := by
      intro z hz; dsimp only [sw]; split_ifs <;> assumption
    refine ⟨{
      hm6 := R.hm6, hadj_len := R.hadj_len, hna_len := R.hna_len,
      hadj_sym := R.hadj_sym, hna_sym := R.hna_sym, hadj_lt := R.hadj_lt,
      φ := fun z => R.φ (sw z),
      hinj := fun a b ha' hb' hab => by
        have h1 := R.hinj (sw a) (sw b) (hsw_lt a ha') (hsw_lt b hb') hab
        have h2 := congrArg sw h1; rwa [hsw_inv, hsw_inv] at h2,
      hdom := fun z hz => by
        apply R.hdom; dsimp only [sw]; split_ifs with h1 h2
        · exact hdom_eq.mp (h1 ▸ hz)
        · exact hdom_eq.mpr (h2 ▸ hz)
        · exact hz,
      hadj := fun a b hab => by
        have hne : a ≠ b := fun h => by rw [h] at hab; exact G.loopless.irrefl _ (R.hadj b b hab)
        exact R.hadj (sw a) (sw b) (swap_mat_preserves R.hadj_sym ha hab hne),
      hna := fun a b hab => by
        by_cases hne : a = b
        · rw [hne]; exact G.loopless.irrefl _
        · exact R.hna (sw a) (sw b) (swap_mat_preserves R.hna_sym hsym hab hne)
    }, ?_, ?_, ?_⟩
    · intro z hzx hzy; dsimp only [sw]; rw [if_neg hzx, if_neg hzy]
    · dsimp only [sw]; rw [if_pos rfl]
    · dsimp only [sw]; by_cases hxy : y = x
      · rw [if_pos hxy, hxy]
      · rw [if_neg hxy, if_pos rfl]
  · simp at hsym

private def realizes_addEdge {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u v : Nat} (hu : u < m) (hv : v < m) (hGuv : G.Adj (R.φ u) (R.φ v)) :
    Realizes G D m (addEdge adj u v) na :=
  let hu' : u < adj.length := R.hadj_len ▸ hu
  let hv' : v < adj.length := R.hadj_len ▸ hv
  { hm6 := R.hm6
    hadj_len := by rw [length_addEdge, R.hadj_len]
    hna_len := R.hna_len
    hadj_sym := fun x y h => by
      rw [isAdj_addEdge_iff adj u v x y hu' hv'] at h
      rw [isAdj_addEdge_iff adj u v y x hu' hv']
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (R.hadj_sym x y h)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    hna_sym := R.hna_sym
    hadj_lt := fun x y h => by
      rw [isAdj_addEdge_iff adj u v x y hu' hv'] at h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact R.hadj_lt x y h
      · exact ⟨hu, hv⟩
      · exact ⟨hv, hu⟩
    φ := R.φ, hinj := R.hinj, hdom := R.hdom
    hadj := fun x y h => by
      rw [isAdj_addEdge_iff adj u v x y hu' hv'] at h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact R.hadj x y h
      · exact hGuv
      · exact hGuv.symm
    hna := R.hna }

private def realizes_addNa {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u v : Nat} (hu : u < m) (hv : v < m) (hnot : ¬ G.Adj (R.φ u) (R.φ v)) :
    Realizes G D m adj (addEdge na u v) :=
  let hu' : u < na.length := R.hna_len ▸ hu
  let hv' : v < na.length := R.hna_len ▸ hv
  { hm6 := R.hm6, hadj_len := R.hadj_len
    hna_len := by rw [length_addEdge, R.hna_len]
    hadj_sym := R.hadj_sym
    hna_sym := fun x y h => by
      rw [isAdj_addEdge_iff na u v x y hu' hv'] at h
      rw [isAdj_addEdge_iff na u v y x hu' hv']
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (R.hna_sym x y h)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    hadj_lt := R.hadj_lt, φ := R.φ, hinj := R.hinj, hdom := R.hdom, hadj := R.hadj
    hna := fun x y h => by
      rw [isAdj_addEdge_iff na u v x y hu' hv'] at h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact R.hna x y h
      · exact hnot
      · exact fun h' => hnot h'.symm }

private def realizes_weaken_na {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {m : Nat} {adj na na' : List (List Nat)} (R : Realizes G D m adj na)
    (hlen : na'.length = m)
    (hsym : ∀ u v, isAdj na' u v = true → isAdj na' v u = true)
    (hsub : ∀ u v, isAdj na' u v = true → isAdj na u v = true) :
    Realizes G D m adj na' :=
  { hm6 := R.hm6, hadj_len := R.hadj_len, hna_len := hlen,
    hadj_sym := R.hadj_sym, hna_sym := hsym, hadj_lt := R.hadj_lt,
    φ := R.φ, hinj := R.hinj, hdom := R.hdom, hadj := R.hadj,
    hna := fun u v h => R.hna u v (hsub u v h) }

private def realizes_ext_u {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u : Nat} (hu : u < m) {w : Fin n} (hw_new : ∀ v, v < m → R.φ v ≠ w)
    (hGuw : G.Adj (R.φ u) w) :
    Realizes G D (m + 1) (appendRow [u] (addDir m adj u)) (appendRow [] na) :=
  let a2 := appendRow [u] (addDir m adj u)
  let n2 := appendRow [] na
  have ha2_iff : ∀ x y, isAdj a2 x y = true ↔ isAdj adj x y = true ∨ (x = m ∧ y = u) ∨ (x = u ∧ y = m) := by
    intro x y; unfold isAdj a2
    rw [memNat_iff, memNat_iff, getRow_appendRow, length_addDir, R.hadj_len]
    by_cases hxm : x = m
    · rw [hxm]; simp only [↓reduceIte, List.mem_singleton]
      rw [getRow_out_of_bounds adj m R.hadj_len.le]; simp; omega
    · simp only [hxm, ↓reduceIte, getRow_addDir, R.hadj_len]
      by_cases hxu : x = u
      · rw [hxu]; simp only [hu, and_self, ↓reduceIte, mem_insertSorted]; tauto
      · simp only [hxu, false_and, ↓reduceIte]; tauto
  have hn2_iff : ∀ x y, isAdj n2 x y = true ↔ isAdj na x y = true := by
    intro x y; unfold isAdj n2
    rw [memNat_iff, memNat_iff, getRow_appendRow, R.hna_len]
    by_cases hxm : x = m
    · rw [hxm]; simp [getRow_out_of_bounds na m R.hna_len.le]
    · simp [hxm]
  let φ' : Nat → Fin n := fun z => if z = m then w else R.φ z
  { hm6 := by have := R.hm6; omega
    hadj_len := by simp [length_appendRow, length_addDir, R.hadj_len]
    hna_len := by simp [length_appendRow, R.hna_len]
    hadj_sym := fun x y h => by
      rw [ha2_iff] at h ⊢
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (R.hadj_sym x y h)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    hna_sym := fun x y h => by rw [hn2_iff] at h ⊢; exact R.hna_sym x y h
    hadj_lt := fun x y h => by
      rw [ha2_iff] at h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := R.hadj_lt x y h; omega
      · omega
      · omega
    φ := φ'
    hinj := fun x y hx hy hxy => by
      dsimp only [φ'] at hxy
      by_cases hxm : x = m <;> by_cases hym : y = m
      · omega
      · simp [hxm, hym] at hxy; exact absurd hxy.symm (hw_new y (by omega))
      · simp [hxm, hym] at hxy; exact absurd hxy (hw_new x (by omega))
      · simp [hxm, hym] at hxy; exact R.hinj x y (by omega) (by omega) hxy
    hdom := fun x hx => by
      dsimp only [φ']; have := R.hm6; rw [if_neg (by omega)]; exact R.hdom x hx
    hadj := fun x y h => by
      rw [ha2_iff] at h; dsimp only [φ']
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ⟨h1, h2⟩ := R.hadj_lt x y h; rw [if_neg (by omega), if_neg (by omega)]; exact R.hadj x y h
      · rw [if_pos rfl, if_neg (by omega)]; exact hGuw.symm
      · rw [if_neg (by omega), if_pos rfl]; exact hGuw
    hna := fun x y h => by
      rw [hn2_iff] at h; dsimp only [φ']
      by_cases hxm : x = m
      · rw [hxm] at h; unfold isAdj at h; rw [getRow_out_of_bounds na m R.hna_len.le] at h; simp [memNat] at h
      · by_cases hym : y = m
        · have := R.hna_sym x y h; rw [hym] at this; unfold isAdj at this
          rw [getRow_out_of_bounds na m R.hna_len.le] at this; simp [memNat] at this
        · rw [if_neg hxm, if_neg hym]; exact R.hna x y h }

private def realizes_ext_ud {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u d : Nat} (hu : u < m) (hd : d < m) {w : Fin n} (hw_new : ∀ v, v < m → R.φ v ≠ w)
    (hGuw : G.Adj (R.φ u) w) (hGdw : G.Adj (R.φ d) w) :
    Realizes G D (m + 1) (appendRow (insertSorted d [u]) (addDir m (addDir m adj u) d)) (appendRow [] na) :=
  let a2 := appendRow (insertSorted d [u]) (addDir m (addDir m adj u) d)
  let n2 := appendRow [] na
  have ha2_iff : ∀ x y, isAdj a2 x y = true ↔
      isAdj adj x y = true ∨ (x = m ∧ (y = u ∨ y = d)) ∨ ((x = u ∨ x = d) ∧ y = m) := by
    intro x y; unfold isAdj a2
    rw [memNat_iff, memNat_iff, getRow_appendRow, length_addDir, length_addDir, R.hadj_len]
    by_cases hxm : x = m
    · rw [hxm]; simp only [↓reduceIte, mem_insertSorted, List.mem_singleton]
      rw [getRow_out_of_bounds adj m R.hadj_len.le]; simp; omega
    · simp only [hxm, ↓reduceIte, getRow_addDir, length_addDir, R.hadj_len]
      by_cases hxd : x = d
      · rw [hxd]; simp only [hd, and_self, ↓reduceIte, mem_insertSorted]
        by_cases hxu : d = u
        · rw [hxu]; simp only [hu, and_self, ↓reduceIte, mem_insertSorted]; tauto
        · simp only [hxu, false_and, ↓reduceIte]; tauto
      · simp only [hxd, false_and, ↓reduceIte]
        by_cases hxu : x = u
        · rw [hxu]; simp only [hu, and_self, ↓reduceIte, mem_insertSorted]; tauto
        · simp only [hxu, false_and, ↓reduceIte]; tauto
  have hn2_iff : ∀ x y, isAdj n2 x y = true ↔ isAdj na x y = true := by
    intro x y; unfold isAdj n2
    rw [memNat_iff, memNat_iff, getRow_appendRow, R.hna_len]
    by_cases hxm : x = m
    · rw [hxm]; simp [getRow_out_of_bounds na m R.hna_len.le]
    · simp [hxm]
  let φ' : Nat → Fin n := fun z => if z = m then w else R.φ z
  { hm6 := by have := R.hm6; omega
    hadj_len := by simp [length_appendRow, length_addDir, R.hadj_len]
    hna_len := by simp [length_appendRow, R.hna_len]
    hadj_sym := fun x y h => by
      rw [ha2_iff] at h ⊢
      rcases h with h | ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
      · exact Or.inl (R.hadj_sym x y h)
      · exact Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
    hna_sym := fun x y h => by rw [hn2_iff] at h ⊢; exact R.hna_sym x y h
    hadj_lt := fun x y h => by
      rw [ha2_iff] at h
      rcases h with h | ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
      · have := R.hadj_lt x y h; omega
      · omega
      · omega
      · omega
      · omega
    φ := φ'
    hinj := fun x y hx hy hxy => by
      dsimp only [φ'] at hxy
      by_cases hxm : x = m <;> by_cases hym : y = m
      · omega
      · simp [hxm, hym] at hxy; exact absurd hxy.symm (hw_new y (by omega))
      · simp [hxm, hym] at hxy; exact absurd hxy (hw_new x (by omega))
      · simp [hxm, hym] at hxy; exact R.hinj x y (by omega) (by omega) hxy
    hdom := fun x hx => by
      dsimp only [φ']; have := R.hm6; rw [if_neg (by omega)]; exact R.hdom x hx
    hadj := fun x y h => by
      rw [ha2_iff] at h; dsimp only [φ']
      rcases h with h | ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
      · have ⟨h1, h2⟩ := R.hadj_lt x y h; rw [if_neg (by omega), if_neg (by omega)]; exact R.hadj x y h
      · rw [if_pos rfl, if_neg (by omega)]; exact hGuw.symm
      · rw [if_pos rfl, if_neg (by omega)]; exact hGdw.symm
      · rw [if_neg (by omega), if_pos rfl]; exact hGuw
      · rw [if_neg (by omega), if_pos rfl]; exact hGdw
    hna := fun x y h => by
      rw [hn2_iff] at h; dsimp only [φ']
      by_cases hxm : x = m
      · rw [hxm] at h; unfold isAdj at h; rw [getRow_out_of_bounds na m R.hna_len.le] at h; simp [memNat] at h
      · by_cases hym : y = m
        · have := R.hna_sym x y h; rw [hym] at this; unfold isAdj at this
          rw [getRow_out_of_bounds na m R.hna_len.le] at this; simp [memNat] at this
        · rw [if_neg hxm, if_neg hym]; exact R.hna x y h }



/- ### Header parsing well-formedness & DAG embedding soundness -/

private def MatWf (m : Nat) (mat : List (List Nat)) : Prop :=
  mat.length = m ∧
  (∀ u v, isAdj mat u v = true → isAdj mat v u = true) ∧
  (∀ u v, isAdj mat u v = true → u < m ∧ v < m)

private lemma mkEmpty_wf (m : Nat) : MatWf m (mkEmpty m) := by
  have hlen : ∀ k, (mkEmpty k).length = k := by
    intro k; induction k with | zero => rfl | succ k ih => simp [mkEmpty, ih]
  have hget : ∀ k u, getRow (mkEmpty k) u = [] := by
    intro k; induction k with | zero => intro _; rfl | succ k ih => intro u; cases u with | zero => rfl | succ u => exact ih u
  refine ⟨hlen m, ?_, ?_⟩
  · intro u v h; unfold isAdj at h; rw [hget] at h; simp [memNat] at h
  · intro u v h; unfold isAdj at h; rw [hget] at h; simp [memNat] at h

private lemma addEdge_wf {m : Nat} {mat : List (List Nat)} (hwf : MatWf m mat)
    {u v : Nat} (hu : u < m) (hv : v < m) : MatWf m (addEdge mat u v) := by
  rcases hwf with ⟨hlen, hsym, hlt⟩
  have hu' : u < mat.length := hlen ▸ hu
  have hv' : v < mat.length := hlen ▸ hv
  refine ⟨by rw [length_addEdge, hlen], ?_, ?_⟩
  · intro x y h
    rw [isAdj_addEdge_iff mat u v x y hu' hv'] at h
    rw [isAdj_addEdge_iff mat u v y x hu' hv']
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (hsym x y h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · intro x y h
    rw [isAdj_addEdge_iff mat u v x y hu' hv'] at h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlt x y h
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩

private lemma decStep_wf {m : Nat} (st : List (List Nat) × Option Nat) (x : Nat)
    (hwf : MatWf m st.1) (hopt : ∀ u, st.2 = some u → u < m) :
    MatWf m (decStep m st x).1 ∧ (∀ u, (decStep m st x).2 = some u → u < m) := by
  unfold decStep
  cases Nat.beq x 25
  · dsimp only
    cases hx : Nat.blt x m
    · exact ⟨hwf, fun _ h => by simp at h⟩
    · dsimp only
      have hxm : x < m := nat_blt_true hx
      cases hst : st.2 with
      | none => exact ⟨hwf, fun u hu => by simp at hu; subst hu; exact hxm⟩
      | some u => exact ⟨addEdge_wf hwf (hopt u hst) hxm, fun _ h => by simp at h⟩
  · exact ⟨hwf, hopt⟩

private lemma decEdgesAux_wf (m : Nat) : ∀ (cs : List Nat) (adj : List (List Nat)) (prev : Option Nat),
    MatWf m adj → (∀ u, prev = some u → u < m) → MatWf m (decEdgesAux m adj prev cs).1
  | [], adj, _, hwf, _ => hwf
  | c0 :: rest0, adj, prev, hwf, hopt => by
    unfold decEdgesAux
    cases Nat.beq c0 124
    · dsimp only
      cases rest0 with
      | nil => exact hwf
      | cons c1 rest1 =>
        cases rest1 with
        | nil => exact hwf
        | cons c2 rest =>
          dsimp only
          let v := Nat.add (Nat.mul (Nat.add (Nat.mul (dec88 c0) 88) (dec88 c1)) 88) (dec88 c2)
          let d := Nat.mod v 26; let v1 := Nat.div v 26
          let c := Nat.mod v1 26; let v2 := Nat.div v1 26
          let b := Nat.mod v2 26; let a := Nat.div v2 26
          have s1 := decStep_wf (adj, prev) a hwf hopt
          have s2 := decStep_wf _ b s1.1 s1.2
          have s3 := decStep_wf _ c s2.1 s2.2
          have s4 := decStep_wf _ d s3.1 s3.2
          exact decEdgesAux_wf m rest _ _ s4.1 s4.2
    · exact hwf

private lemma decNaAux_wf (m : Nat) : ∀ (cs : List Nat) (na : List (List Nat)),
    MatWf m na → MatWf m (decNaAux m na cs).1
  | [], na, hwf => hwf
  | c0 :: rest0, na, hwf => by
    unfold decNaAux
    cases Nat.beq c0 124
    · dsimp only
      cases rest0 with
      | nil => exact hwf
      | cons c1 rest =>
        dsimp only
        have hwf' : MatWf m (match Nat.blt (Nat.sub c0 65) m with
          | true => (match Nat.blt (Nat.sub c1 65) m with | true => addEdge na (Nat.sub c0 65) (Nat.sub c1 65) | false => na)
          | false => na) := by
          cases hu : Nat.blt (Nat.sub c0 65) m
          · exact hwf
          · cases hv : Nat.blt (Nat.sub c1 65) m
            · exact hwf
            · exact addEdge_wf hwf (nat_blt_true hu) (nat_blt_true hv)
        exact decNaAux_wf m rest _ hwf'
    · exact hwf

private lemma parseHdr_wf (s : List Nat) :
    let (m, adj, na) := parseHdr s
    MatWf m adj ∧ MatWf m na := by
  unfold parseHdr
  cases s with
  | nil => exact ⟨mkEmpty_wf 0, mkEmpty_wf 0⟩
  | cons mc rest =>
    dsimp only
    exact ⟨decEdgesAux_wf _ rest (mkEmpty _) none (mkEmpty_wf _) (fun _ h => by simp at h),
           decNaAux_wf _ _ (mkEmpty _) (mkEmpty_wf _)⟩

private lemma rowSubset_sound (big : List Nat) : ∀ (small : List Nat),
    rowSubset big small = true → ∀ v, v ∈ small → v ∈ big
  | [], _, _, hv => by simp at hv
  | x :: xs, h, v, hv => by
    unfold rowSubset at h
    cases hm : memNat x big <;> rw [hm] at h
    · simp at h
    · simp only [List.mem_cons] at hv
      rcases hv with hxv | hv'
      · rw [hxv]; exact (memNat_iff x big).mp hm
      · exact rowSubset_sound big xs h v hv'

private lemma checkEmbedId_sound (adj na : List (List Nat)) :
    ∀ (u : Nat) (hAdj hNa : List (List Nat)),
      checkEmbedId adj na u hAdj hNa = true →
      (∀ i v, v ∈ getRow hAdj i → v ∈ getRow adj (u + i)) ∧
      (∀ i v, v ∈ getRow hNa i → v ∈ getRow na (u + i))
  | _, [], [], _ => ⟨fun _ _ h => by simp [getRow] at h, fun _ _ h => by simp [getRow] at h⟩
  | _, _ :: _, [], h => by simp [checkEmbedId] at h
  | _, [], _ :: _, h => by simp [checkEmbedId] at h
  | u, ra :: ras, rn :: rns, h => by
    unfold checkEmbedId at h
    cases h1 : rowSubset (getRow adj u) ra <;> rw [h1] at h
    · simp at h
    cases h2 : rowSubset (getRow na u) rn <;> rw [h2] at h
    · simp at h
    dsimp only at h
    have ⟨iha, ihn⟩ := checkEmbedId_sound adj na (Nat.add u 1) ras rns h
    refine ⟨?_, ?_⟩
    · intro i v hv; cases i with
      | zero => simpa [getRow] using rowSubset_sound _ _ h1 v hv
      | succ k =>
        have : u + (k + 1) = Nat.add u 1 + k := by change u + (k + 1) = (u + 1) + k; omega
        rw [this]; exact iha k v hv
    · intro i v hv; cases i with
      | zero => simpa [getRow] using rowSubset_sound _ _ h2 v hv
      | succ k =>
        have : u + (k + 1) = Nat.add u 1 + k := by change u + (k + 1) = (u + 1) + k; omega
        rw [this]; exact ihn k v hv

private lemma checkPiInj_sound (n : Nat) :
    ∀ (idx : Nat) (seen pi : List Nat),
      checkPiInj n idx seen pi = true →
      (∀ i p, getNth pi i = some p → p < n ∧ (idx + i < 6 ↔ p < 6) ∧ p ∉ seen) ∧
      (∀ i j p, getNth pi i = some p → getNth pi j = some p → i = j)
  | _, _, [], _ => ⟨fun _ _ h => by simp [getNth] at h, fun _ _ _ h _ => by simp [getNth] at h⟩
  | idx, seen, p :: ps, h => by
    unfold checkPiInj at h
    cases hlt : Nat.blt p n <;> rw [hlt] at h
    · simp at h
    cases hxor : Bool.xor (Nat.blt idx 6) (Nat.blt p 6) <;> rw [hxor] at h
    · dsimp only at h
      cases hmem : memNat p seen <;> rw [hmem] at h
      · dsimp only at h
        have ⟨ih1, ih2⟩ := checkPiInj_sound n (Nat.add idx 1) (p :: seen) ps h
        have hp_lt : p < n := nat_blt_true hlt
        have hp_dom : idx < 6 ↔ p < 6 := by
          cases h1 : Nat.blt idx 6 <;> cases h2 : Nat.blt p 6 <;> simp [h1, h2] at hxor
          · have := nat_blt_false h1; have := nat_blt_false h2; omega
          · have := nat_blt_true h1; have := nat_blt_true h2; omega
        have hp_not : p ∉ seen := fun hm => Bool.false_ne_true (hmem.symm.trans ((memNat_iff p seen).mpr hm))
        refine ⟨?_, ?_⟩
        · intro i q hq; cases i with
          | zero => simp [getNth] at hq; subst hq; exact ⟨hp_lt, hp_dom, hp_not⟩
          | succ k =>
            have ⟨a, b, c⟩ := ih1 k q hq
            have hidx : idx + (k + 1) = Nat.add idx 1 + k := by change idx + (k + 1) = (idx + 1) + k; omega
            rw [hidx]; exact ⟨a, b, fun hm => c (List.mem_cons_of_mem p hm)⟩
        · intro i j q hi hj
          cases i with
          | zero =>
            simp [getNth] at hi; rw [← hi] at hj
            cases j with
            | zero => rfl
            | succ k =>
              have ⟨_, _, hnot⟩ := ih1 k p hj
              exact absurd List.mem_cons_self hnot
          | succ ki =>
            cases j with
            | zero =>
              simp [getNth] at hj; rw [← hj] at hi
              have ⟨_, _, hnot⟩ := ih1 ki p hi
              exact absurd List.mem_cons_self hnot
            | succ kj => exact congrArg Nat.succ (ih2 ki kj q hi hj)
      · simp at h
    · simp at h

private lemma checkRowMap_sound (mat : List (List Nat)) (pi : List Nat) (piu : Nat) :
    ∀ (r : List Nat), checkRowMap mat pi piu r = true →
      ∀ v, v ∈ r → ∃ piv, getNth pi v = some piv ∧ isAdj mat piu piv = true
  | [], _, _, hv => by simp at hv
  | v :: vs, h, x, hx => by
    unfold checkRowMap at h
    cases hp : getNth pi v with
    | none => simp [hp] at h
    | some piv =>
      rw [hp] at h; dsimp only at h
      cases ha : isAdj mat piu piv <;> rw [ha] at h
      · simp at h
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨piv, hp, ha⟩
        · exact checkRowMap_sound mat pi piu vs h x hx'

private lemma checkEdgesMap_sound (mat : List (List Nat)) (pi : List Nat) :
    ∀ (u : Nat) (rows : List (List Nat)),
      checkEdgesMap mat pi u rows = true →
      ∀ i v, v ∈ getRow rows i → ∃ piu piv, getNth pi (u + i) = some piu ∧ getNth pi v = some piv ∧ isAdj mat piu piv = true
  | _, [], _, _, _, hv => by simp [getRow] at hv
  | u, r :: rs, h, i, v, hv => by
    unfold checkEdgesMap at h
    cases hp : getNth pi u with
    | none => simp [hp] at h
    | some piu =>
      rw [hp] at h; dsimp only at h
      cases hr : checkRowMap mat pi piu r <;> rw [hr] at h
      · simp at h
      · cases i with
        | zero =>
          obtain ⟨piv, hpv, hadj⟩ := checkRowMap_sound mat pi piu r hr v hv
          exact ⟨piu, piv, by simpa using hp, hpv, hadj⟩
        | succ k =>
          have : u + (k + 1) = Nat.add u 1 + k := by change u + (k + 1) = (u + 1) + k; omega
          rw [this]; exact checkEdgesMap_sound mat pi (Nat.add u 1) rs h k v hv

private lemma decPiAux_len : ∀ (rem : Nat) (cs acc pi rest : List Nat),
    decPiAux rem cs acc = some (pi, rest) → pi.length = acc.length + rem
  | 0, cs, acc, pi, rest, h => by simp [decPiAux] at h; rcases h with ⟨rfl, _⟩; simp
  | rem + 1, [], acc, pi, rest, h => by simp [decPiAux] at h
  | rem + 1, [_], acc, pi, rest, h => by simp [decPiAux] at h
  | rem + 1, [_, _], acc, pi, rest, h => by simp [decPiAux] at h
  | rem + 1, c0 :: c1 :: c2 :: cs, acc, pi, rest, h => by
    unfold decPiAux at h; dsimp only at h
    match rem with
    | 0 => simp at h; rcases h with ⟨rfl, _⟩; simp
    | 1 => simp at h; rcases h with ⟨rfl, _⟩; simp
    | 2 => simp at h; rcases h with ⟨rfl, _⟩; simp
    | 3 => simp at h; rcases h with ⟨rfl, _⟩; simp
    | r + 4 =>
      have ih := decPiAux_len (Nat.add r 1) cs _ pi rest h
      simp at ih ⊢; omega

private lemma getNth_some_of_lt : ∀ (l : List Nat) (i : Nat), i < l.length → ∃ x, getNth l i = some x
  | [], _, h => by simp at h
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, i + 1, h => getNth_some_of_lt xs i (by simp at h; omega)

/- ### Main induction: verifyDead, verifyExp, verifyNode, verifyRange -/

private lemma exists_new_or_old_nbr {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Finset (Fin n)} (hdeg : ∀ x, 3 ≤ G.degree x)
    {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u : Nat} (hdeg_lt : (getRow adj u).length < 3) :
    ∃ w : Fin n, G.Adj (R.φ u) w ∧ ∀ v, isAdj adj u v = true → R.φ v ≠ w := by
  let S : Finset (Fin n) := (getRow adj u).toFinset.image R.φ
  have hScard : S.card ≤ 2 := by
    calc S.card ≤ (getRow adj u).toFinset.card := Finset.card_image_le
      _ ≤ (getRow adj u).length := List.toFinset_card_le _
      _ ≤ 2 := by omega
  have hnot : ¬ G.neighborFinset (R.φ u) ⊆ S := by
    intro hsub
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    have := hdeg (R.φ u)
    omega
  rw [Finset.not_subset] at hnot
  rcases hnot with ⟨w, hwN, hwS⟩
  refine ⟨w, (SimpleGraph.mem_neighborFinset G _ _).mp hwN, ?_⟩
  intro v hv hEq
  apply hwS
  rw [Finset.mem_image]
  exact ⟨v, List.mem_toFinset.mpr ((memNat_iff v _).mp hv), hEq⟩

private lemma verifyDeadV_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    (ignNa : Bool) {u : Nat} (hu : u < m) :
    ∀ (rem v : Nat) (cs rest : List Nat),
      v + rem ≤ m →
      verifyDeadV adj na ignNa u rem v cs = some rest →
      ∀ x, v ≤ x → x < v + rem → G.Adj (R.φ u) (R.φ x) → isAdj adj u x = true
  | 0, _, _, _, _, _, x, h1, h2, _ => by omega
  | rem + 1, v, cs, rest, hle, h, x, hx1, hx2, hG => by
    unfold verifyDeadV at h; dsimp only at h
    have hv_lt : v < m := by omega
    by_cases hxv : x = v
    · rw [hxv] at hG ⊢
      have hne_vu : v ≠ u := fun heq => by rw [heq] at hG; exact G.loopless.irrefl _ hG
      have hbeq : Nat.beq v u = false := by
        cases hb : Nat.beq v u
        · rfl
        · exact absurd (nat_beq_true hb) hne_vu
      cases hadj_uv : isAdj adj u v
      · simp only [hbeq, hadj_uv] at h
        have hc4_false : createsC4Edge adj u v = false := by
          cases hc4 : createsC4Edge adj u v
          · rfl
          · exact absurd hG (createsC4Edge_sound hNoC R hu hv_lt hne_vu.symm hc4)
        have hna_false : isAdj na u v = false := by
          cases hna_uv : isAdj na u v
          · rfl
          · exact absurd hG (R.hna u v hna_uv)
        have hskip_false : (match (generalizing := false) ignNa with
            | true => createsC4Edge adj u v
            | false => match isAdj na u v with | true => true | false => createsC4Edge adj u v) = false := by
          cases ignNa <;> simp only [hc4_false, hna_false]
        rw [hskip_false] at h; dsimp only at h
        cases cs with
        | nil => simp at h
        | cons c0 r0 =>
          dsimp only at h
          cases h97 : Nat.beq c0 97 <;> rw [h97] at h <;> dsimp only at h
          · cases r0 with
            | nil => simp at h
            | cons c1 r =>
              dsimp only at h
              split at h
              · simp at h
              · rename_i c hnth
                split at h
                · rename_i hchk
                  have hbc : isAdj adj _ c = true := (memNat_iff c _).mpr (getNth_mem _ _ c hnth)
                  exact absurd hG (checkC8Edge_sound hNoC R hu hv_lt hne_vu.symm hbc hchk)
                · simp at h
          · cases r0 with
            | nil => simp at h
            | cons w0 r1 => cases r1 with
              | nil => simp at h
              | cons w1 r2 => cases r2 with
                | nil => simp at h
                | cons w2 r3 => cases r3 with
                  | nil => simp at h
                  | cons w3 r4 => cases r4 with
                    | nil => simp at h
                    | cons w4 r5 => cases r5 with
                      | nil => simp at h
                      | cons w5 r6 => cases r6 with
                        | nil => simp at h
                        | cons w6 r =>
                          dsimp only at h
                          cases hchk : checkC16Edge adj u v _ _ _ _ _ _ _ <;> rw [hchk] at h
                          · simp at h
                          · exact absurd hG (checkC16Edge_sound hNoC R hu hv_lt hne_vu.symm hchk)
      · rfl
    · -- x > v: advance to recursive call
      have hx_ge : Nat.add v 1 ≤ x := by change v + 1 ≤ x; omega
      have hx_lt : x < Nat.add v 1 + rem := by change x < (v + 1) + rem; omega
      have hle' : Nat.add v 1 + rem ≤ m := by change (v + 1) + rem ≤ m; omega
      split at h
      · exact verifyDeadV_sound hNoC R ignNa hu rem (Nat.add v 1) cs rest hle' h x hx_ge hx_lt hG
      · cases cs with
        | nil => simp at h
        | cons c0 r0 =>
          dsimp only at h
          cases h97 : Nat.beq c0 97 <;> rw [h97] at h <;> dsimp only at h
          · cases r0 with
            | nil => simp at h
            | cons c1 r =>
              dsimp only at h
              split at h
              · simp at h
              · split at h
                · exact verifyDeadV_sound hNoC R ignNa hu rem (Nat.add v 1) r rest hle' h x hx_ge hx_lt hG
                · simp at h
          · cases r0 with
            | nil => simp at h
            | cons w0 r1 => cases r1 with
              | nil => simp at h
              | cons w1 r2 => cases r2 with
                | nil => simp at h
                | cons w2 r3 => cases r3 with
                  | nil => simp at h
                  | cons w3 r4 => cases r4 with
                    | nil => simp at h
                    | cons w4 r5 => cases r5 with
                      | nil => simp at h
                      | cons w5 r6 => cases r6 with
                        | nil => simp at h
                        | cons w6 r =>
                          dsimp only at h
                          cases hchk : checkC16Edge adj u v _ _ _ _ _ _ _ <;> rw [hchk] at h
                          · simp at h
                          · exact verifyDeadV_sound hNoC R ignNa hu rem (Nat.add v 1) r rest hle' h x hx_ge hx_lt hG

private lemma checkC16DomList_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u dom : Nat} (hu : u < m) (hdom_lt : dom < m) (hud : u ≠ dom)
    {r0 r : List Nat} (h : checkC16DomList adj u dom r0 = some r)
    {w : Fin n} (hw_new : ∀ v, v < m → R.φ v ≠ w)
    (hwu : G.Adj (R.φ u) w) (hwd : G.Adj w (R.φ dom)) : False := by
  unfold checkC16DomList at h
  cases r0 with
  | nil => simp at h
  | cons w0 r1 => cases r1 with
    | nil => simp at h
    | cons w1 r2 => cases r2 with
      | nil => simp at h
      | cons w2 r3 => cases r3 with
        | nil => simp at h
        | cons w3 r4 => cases r4 with
          | nil => simp at h
          | cons w4 r5 => cases r5 with
            | nil => simp at h
            | cons w5 r' =>
              dsimp only at h
              cases hchk : checkC16Dom adj u dom (Nat.sub w0 65) (Nat.sub w1 65) (Nat.sub w2 65) (Nat.sub w3 65) (Nat.sub w4 65) (Nat.sub w5 65)
              · rw [hchk] at h; simp at h
              · exact checkC16Dom_sound hNoC R hu hdom_lt hud hchk hw_new hwu hwd

private lemma verifyDeadDStep_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u : Nat} (hu6 : 6 ≤ u) (hu : u < m)
    {w : Fin n} (hw_new : ∀ v, v < m → R.φ v ≠ w) (hGuw : G.Adj (R.φ u) w)
    {d : Nat} {cs cs' : List Nat} (hd6 : d < 6)
    (h : verifyDeadDStep adj u d cs = some cs') :
    ¬ G.Adj w (R.φ d) := by
  unfold verifyDeadDStep at h
  have hm6 := R.hm6
  have hd_lt : d < m := by omega
  cases hc4 : createsC4Dom adj u d
  · rw [hc4] at h; dsimp only at h
    cases cs with
    | nil => simp at h
    | cons c0 r0 =>
      dsimp only at h
      cases h97 : Nat.beq c0 97
      · rw [h97] at h; dsimp only at h
        cases r0 with
        | nil => simp at h
        | cons c1 r =>
          dsimp only at h
          cases hchk : checkC8Dom adj u d (Nat.sub c0 65) (Nat.sub c1 65)
          · rw [hchk] at h; simp at h
          · exact checkC8Dom_sound hNoC R hu hd_lt (by omega) hchk hw_new hGuw
      · rw [h97] at h; dsimp only at h
        exact checkC16DomList_sound hNoC R hu hd_lt (by omega) h hw_new hGuw
  · exact createsC4Dom_sound hNoC R hu hd_lt (by omega) hc4 hw_new hGuw

private lemma verifyDeadD_step {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u : Nat} (hu6 : 6 ≤ u) (hu : u < m)
    {w : Fin n} (hw_new : ∀ v, v < m → R.φ v ≠ w) (hGuw : G.Adj (R.φ u) w)
    {rem d : Nat} {cs rest : List Nat} (hd6 : d < 6)
    (h : verifyDeadD adj u (rem + 1) d cs = some rest) :
    ¬ G.Adj w (R.φ d) ∧ ∃ cs', verifyDeadD adj u rem (Nat.add d 1) cs' = some rest := by
  unfold verifyDeadD at h
  cases hs : verifyDeadDStep adj u d cs with
  | none => rw [hs] at h; simp at h
  | some cs' =>
    rw [hs] at h; dsimp only at h
    exact ⟨verifyDeadDStep_sound hNoC R hu6 hu hw_new hGuw hd6 hs, cs', h⟩

private lemma verifyDeadD_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G) {m : Nat} {adj na : List (List Nat)} (R : Realizes G D m adj na)
    {u : Nat} (hu6 : 6 ≤ u) (hu : u < m)
    {w : Fin n} (hw_new : ∀ v, v < m → R.φ v ≠ w) (hGuw : G.Adj (R.φ u) w) :
    ∀ (rem d : Nat) (cs rest : List Nat),
      d + rem ≤ 6 →
      verifyDeadD adj u rem d cs = some rest →
      ∀ x, d ≤ x → x < d + rem → ¬ G.Adj w (R.φ x)
  | 0, _, _, _, _, _, x, h1, h2, _ => by omega
  | rem + 1, d, cs, rest, hle, h, x, hx1, hx2, hGwd => by
    obtain ⟨hnd, cs', h'⟩ := verifyDeadD_step hNoC R hu6 hu hw_new hGuw (by omega) h
    by_cases hxd : x = d
    · rw [hxd] at hGwd; exact hnd hGwd
    · exact verifyDeadD_sound hNoC R hu6 hu hw_new hGuw rem (Nat.add d 1) cs' rest
        (by change (d + 1) + rem ≤ 6; omega) h' x (by change d + 1 ≤ x; omega) (by change x < (d + 1) + rem; omega) hGwd

private lemma hasSymEdge_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {m : Nat} {adj : List (List Nat)} {u v0 v : Nat} (_hu : u < m) (hv : v < m)
    {tried : List (Nat × List (List Nat))}
    (htried : ∀ p ∈ tried, p.1 < m ∧ p.1 ≠ u ∧ p.2.length = m ∧
      (∀ a b, isAdj p.2 a b = true → isAdj p.2 b a = true) ∧
      (∀ R' : Realizes G D m adj p.2, ¬ G.Adj (R'.φ u) (R'.φ p.1)))
    (hsym : hasSymEdge adj v0 v tried = true)
    {cna : List (List Nat)} (R : Realizes G D m adj cna)
    (hsub : ∀ p ∈ tried, ∀ a b, isAdj p.2 a b = true → isAdj cna a b = true) :
    ¬ G.Adj (R.φ u) (R.φ v) := by
  induction tried with
  | nil => simp [hasSymEdge] at hsym
  | cons p ps ih =>
    unfold hasSymEdge at hsym
    cases htv : Nat.beq p.1 v0 <;> rw [htv] at hsym <;> dsimp only at hsym
    · exact ih (fun q hq => htried q (List.mem_cons_of_mem p hq)) hsym (fun q hq => hsub q (List.mem_cons_of_mem p hq))
    · cases his : isSym adj p.2 v0 v <;> rw [his] at hsym
      · exact ih (fun q hq => htried q (List.mem_cons_of_mem p hq)) hsym (fun q hq => hsub q (List.mem_cons_of_mem p hq))
      · have hp0 : p.1 = v0 := nat_beq_true htv
        have ⟨hp_lt, hp_neu, hp_len, hp_sym, hp_ref⟩ := htried p List.mem_cons_self
        rw [hp0] at hp_lt hp_neu hp_ref
        let R0 : Realizes G D m adj p.2 := realizes_weaken_na R hp_len hp_sym (hsub p List.mem_cons_self)
        obtain ⟨R', hfix, hfx, _⟩ := realizes_swap R0 hp_lt hv his
        intro hGuv
        by_cases huv : u = v
        · subst huv; exact G.loopless.irrefl _ hGuv
        · have hfu : R'.φ u = R.φ u := hfix u hp_neu.symm huv
          have hfx' : R'.φ v0 = R.φ v := hfx
          rw [← hfu, ← hfx'] at hGuv
          exact hp_ref R' hGuv

private lemma hasSymDom_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {m : Nat} {adj cna : List (List Nat)} (R : Realizes G D m adj cna)
    {u d0 d : Nat} (hu6 : 6 ≤ u) (hd : d < 6)
    {w : Fin n} (hw_new : ∀ v, v < m → R.φ v ≠ w) (hGuw : G.Adj (R.φ u) w)
    {triedD : List Nat}
    (htried : ∀ td ∈ triedD, td < 6 ∧
      ∀ R' : Realizes G D m adj cna, ∀ w' : Fin n,
        (∀ v, v < m → R'.φ v ≠ w') → G.Adj (R'.φ u) w' → ¬ G.Adj w' (R'.φ td))
    (hsym : hasSymDom adj cna d0 d triedD = true) :
    ¬ G.Adj w (R.φ d) := by
  induction triedD with
  | nil => simp [hasSymDom] at hsym
  | cons td tds ih =>
    unfold hasSymDom at hsym
    cases htd : Nat.beq td d0 <;> rw [htd] at hsym <;> dsimp only at hsym
    · exact ih (fun q hq => htried q (List.mem_cons_of_mem td hq)) hsym
    · cases his : isSym adj cna d0 d <;> rw [his] at hsym
      · exact ih (fun q hq => htried q (List.mem_cons_of_mem td hq)) hsym
      · have htd0 : td = d0 := nat_beq_true htd
        have ⟨hd0_lt, href⟩ := htried td List.mem_cons_self
        rw [htd0] at hd0_lt href
        have hm6 := R.hm6
        obtain ⟨R', hfix, hfx, hfy⟩ := realizes_swap R (by omega) (by omega) his
        have hfu : R'.φ u = R.φ u := hfix u (by omega) (by omega)
        have hw_new' : ∀ v, v < m → R'.φ v ≠ w := by
          intro v hv
          by_cases h1 : v = d0
          · rw [h1, hfx]; exact hw_new d (by omega)
          · by_cases h2 : v = d
            · rw [h2, hfy]; exact hw_new d0 (by omega)
            · rw [hfix v h1 h2]; exact hw_new v hv
        intro hGwd
        rw [← hfu] at hGuw
        rw [← hfx] at hGwd
        exact href R' w hw_new' hGuw hGwd

private lemma verifyExpV_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G)
    {recNode : List (List Nat) → List (List Nat) → Nat → List Nat → Option (List Nat)}
    (hrec : ∀ adj na m cs rest, recNode adj na m cs = some rest → Realizes G D m adj na → False)
    {m : Nat} {adj : List (List Nat)} (ignNa : Bool) {u : Nat} (hu : u < m) :
    ∀ (rem v : Nat) (cna cnaOut : List (List Nat)) (tried : List (Nat × List (List Nat))) (cs rest : List Nat),
      v + rem ≤ m →
      verifyExpV recNode adj ignNa u m rem v cna tried cs = some (cnaOut, rest) →
      (∀ p ∈ tried, p.1 < m ∧ p.1 ≠ u ∧ p.2.length = m ∧
        (∀ a b, isAdj p.2 a b = true → isAdj p.2 b a = true) ∧
        (∀ R' : Realizes G D m adj p.2, ¬ G.Adj (R'.φ u) (R'.φ p.1))) →
      (∀ p ∈ tried, ∀ a b, isAdj p.2 a b = true → isAdj cna a b = true) →
      ∀ (R : Realizes G D m adj cna),
        (∀ x, v ≤ x → x < v + rem → G.Adj (R.φ u) (R.φ x) → isAdj adj u x = true) ∧
        ∃ R' : Realizes G D m adj cnaOut, R'.φ = R.φ
  | 0, _, cna, cnaOut, _, cs, rest, _, h, _, _, R => by
    simp [verifyExpV] at h; rcases h with ⟨rfl, _⟩
    exact ⟨fun x h1 h2 _ => by omega, ⟨R, rfl⟩⟩
  | rem + 1, v, cna, cnaOut, tried, cs, rest, hle, h, htried, hsub, R => by
    unfold verifyExpV at h; dsimp only at h
    have hv_lt : v < m := by omega
    have hle' : Nat.add v 1 + rem ≤ m := by change (v + 1) + rem ≤ m; omega
    -- First handle skip = true vs skip = false
    by_cases hskip : (match (generalizing := false) Nat.beq v u with
      | true => true
      | false => match isAdj adj u v with
        | true => true
        | false => match (generalizing := false) ignNa with | true => false | false => isAdj cna u v) = true
    · rw [hskip] at h; dsimp only at h
      have ⟨ih1, ih2⟩ := verifyExpV_sound hNoC hrec ignNa hu rem (Nat.add v 1) cna cnaOut tried cs rest hle' h htried hsub R
      refine ⟨fun x hx1 hx2 hGx => ?_, ih2⟩
      by_cases hxv : x = v
      · rw [hxv] at hGx ⊢
        cases hvu : Nat.beq v u
        · rw [hvu] at hskip; dsimp only at hskip
          cases huv : isAdj adj u v
          · rw [huv] at hskip; dsimp only at hskip
            cases ignNa
            · exact absurd hGx (R.hna u v hskip)
            · simp at hskip
          · rfl
        · exact absurd hGx (by rw [nat_beq_true hvu]; exact G.loopless.irrefl _)
      · exact ih1 x (by change v + 1 ≤ x; omega) (by change x < (v + 1) + rem; omega) hGx
    · have hskipF : (match (generalizing := false) Nat.beq v u with
        | true => true
        | false => match isAdj adj u v with
          | true => true
          | false => match (generalizing := false) ignNa with | true => false | false => isAdj cna u v) = false :=
        Bool.eq_false_iff.mpr hskip
      rw [hskipF] at h; dsimp only at h
      have hvu_ne : v ≠ u := by
        intro heq; subst heq; simp at hskipF
      have hsub_add : ∀ p ∈ tried, ∀ a b, isAdj p.2 a b = true → isAdj (addEdge cna u v) a b = true := by
        intro p hp a b hab
        rw [isAdj_addEdge_iff cna u v a b (R.hna_len ▸ hu) (R.hna_len ▸ hv_lt)]
        exact Or.inl (hsub p hp a b hab)
      -- Helper to close after proving ¬ G.Adj (R.φ u) (R.φ v)
      have finish_with : ∀ (hnot : ¬ G.Adj (R.φ u) (R.φ v)) (tried' : List (Nat × List (List Nat))) (cs' : List Nat),
          verifyExpV recNode adj ignNa u m rem (Nat.add v 1) (addEdge cna u v) tried' cs' = some (cnaOut, rest) →
          (∀ p ∈ tried', p.1 < m ∧ p.1 ≠ u ∧ p.2.length = m ∧
            (∀ a b, isAdj p.2 a b = true → isAdj p.2 b a = true) ∧
            (∀ R' : Realizes G D m adj p.2, ¬ G.Adj (R'.φ u) (R'.φ p.1))) →
          (∀ p ∈ tried', ∀ a b, isAdj p.2 a b = true → isAdj (addEdge cna u v) a b = true) →
          (∀ x, v ≤ x → x < v + (rem + 1) → G.Adj (R.φ u) (R.φ x) → isAdj adj u x = true) ∧
          ∃ R' : Realizes G D m adj cnaOut, R'.φ = R.φ := by
        intro hnot tried' cs' h' ht' hs'
        let R1 := realizes_addNa R hu hv_lt hnot
        have ⟨ih1, ⟨R2, hφ2⟩⟩ := verifyExpV_sound hNoC hrec ignNa hu rem (Nat.add v 1) (addEdge cna u v) cnaOut tried' cs' rest hle' h' ht' hs' R1
        refine ⟨fun x hx1 hx2 hGx => ?_, ⟨R2, hφ2⟩⟩
        by_cases hxv : x = v
        · rw [hxv] at hGx; exact absurd hGx hnot
        · exact ih1 x (by change v + 1 ≤ x; omega) (by change x < (v + 1) + rem; omega) hGx
      cases hc4 : createsC4Edge adj u v <;> rw [hc4] at h <;> dsimp only at h
      · cases cs with
        | nil => simp at h
        | cons c0 r0 =>
          dsimp only at h
          cases h97 : Nat.beq c0 97 <;> rw [h97] at h <;> dsimp only at h
          · cases h98 : Nat.beq c0 98 <;> rw [h98] at h <;> dsimp only at h
            · cases h99 : Nat.beq c0 99 <;> rw [h99] at h <;> dsimp only at h
              · cases r0 with
                | nil => simp at h
                | cons c1 r =>
                  dsimp only at h
                  split at h
                  · simp at h
                  · rename_i c hnth
                    split at h
                    · rename_i hchk
                      have hbc : isAdj adj _ c = true := (memNat_iff c _).mpr (getNth_mem _ _ c hnth)
                      exact finish_with (checkC8Edge_sound hNoC R hu hv_lt hvu_ne.symm hbc hchk) tried r h htried hsub_add
                    · simp at h
              · cases hrn : recNode (addEdge adj u v) cna m r0 with
                | none => simp [hrn] at h
                | some r' =>
                  rw [hrn] at h; dsimp only at h
                  have hnot_all : ∀ R' : Realizes G D m adj cna, ¬ G.Adj (R'.φ u) (R'.φ v) := by
                    intro R' hGuv
                    exact hrec (addEdge adj u v) cna m r0 r' hrn (realizes_addEdge R' hu hv_lt hGuv)
                  refine finish_with (hnot_all R) ((v, cna) :: tried) r' h ?_ ?_
                  · intro p hp; simp only [List.mem_cons] at hp
                    rcases hp with rfl | hp'
                    · exact ⟨hv_lt, hvu_ne, R.hna_len, R.hna_sym, hnot_all⟩
                    · exact htried p hp'
                  · intro p hp a b hab; simp only [List.mem_cons] at hp
                    rcases hp with rfl | hp'
                    · rw [isAdj_addEdge_iff cna u v a b (R.hna_len ▸ hu) (R.hna_len ▸ hv_lt)]; exact Or.inl hab
                    · exact hsub_add p hp' a b hab
            · cases r0 with
              | nil => simp at h
              | cons cv0 r =>
                dsimp only at h
                cases hse : hasSymEdge adj (Nat.sub cv0 65) v tried <;> rw [hse] at h
                · simp at h
                · exact finish_with (hasSymEdge_sound hu hv_lt htried hse R hsub) tried r h htried hsub_add
          · cases r0 with
            | nil => simp at h
            | cons w0 r1 => cases r1 with
              | nil => simp at h
              | cons w1 r2 => cases r2 with
                | nil => simp at h
                | cons w2 r3 => cases r3 with
                  | nil => simp at h
                  | cons w3 r4 => cases r4 with
                    | nil => simp at h
                    | cons w4 r5 => cases r5 with
                      | nil => simp at h
                      | cons w5 r6 => cases r6 with
                        | nil => simp at h
                        | cons w6 r =>
                          dsimp only at h
                          split at h
                          · rename_i hchk
                            exact finish_with (checkC16Edge_sound hNoC R hu hv_lt hvu_ne.symm hchk) tried r h htried hsub_add
                          · simp at h
      · exact finish_with (createsC4Edge_sound hNoC R hu hv_lt hvu_ne.symm hc4) tried cs h htried hsub_add

private lemma verifyExpDStep_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G)
    {recNode : List (List Nat) → List (List Nat) → Nat → List Nat → Option (List Nat)}
    (hrec : ∀ adj na m cs rest, recNode adj na m cs = some rest → Realizes G D m adj na → False)
    {m : Nat} {adj cna : List (List Nat)} {u d : Nat} (hu6 : 6 ≤ u) (hu : u < m) (hd6 : d < 6)
    {triedD cs triedD' cs' : List Nat}
    (h : verifyExpDStep recNode adj cna u m d triedD cs = some (triedD', cs'))
    (htried : ∀ td ∈ triedD, td < 6 ∧ ∀ R' : Realizes G D m adj cna, ∀ w' : Fin n,
        (∀ v, v < m → R'.φ v ≠ w') → G.Adj (R'.φ u) w' → ¬ G.Adj w' (R'.φ td)) :
    (∀ R : Realizes G D m adj cna, ∀ w : Fin n,
        (∀ v, v < m → R.φ v ≠ w) → G.Adj (R.φ u) w → ¬ G.Adj w (R.φ d)) ∧
    (∀ td ∈ triedD', td < 6 ∧ ∀ R' : Realizes G D m adj cna, ∀ w' : Fin n,
        (∀ v, v < m → R'.φ v ≠ w') → G.Adj (R'.φ u) w' → ¬ G.Adj w' (R'.φ td)) := by
  unfold verifyExpDStep at h
  cases hc4 : createsC4Dom adj u d
  · rw [hc4] at h; dsimp only at h
    cases cs with
    | nil => simp at h
    | cons c0 r0 =>
      dsimp only at h
      cases h97 : Nat.beq c0 97
      · rw [h97] at h; dsimp only at h
        cases h98 : Nat.beq c0 98
        · rw [h98] at h; dsimp only at h
          cases h99 : Nat.beq c0 99
          · rw [h99] at h; dsimp only at h
            cases r0 with
            | nil => simp at h
            | cons c1 r =>
              dsimp only at h
              cases hchk : checkC8Dom adj u d (Nat.sub c0 65) (Nat.sub c1 65)
              · rw [hchk] at h; simp at h
              · rw [hchk] at h; simp at h; rcases h with ⟨rfl, _⟩
                refine ⟨fun R w hw h1 h2 => checkC8Dom_sound hNoC R hu (by have := R.hm6; omega) (by omega) hchk hw h1 h2, htried⟩
          · rw [h99] at h; dsimp only at h
            cases hrn : recNode _ _ (Nat.add m 1) r0 with
            | none => rw [hrn] at h; simp at h
            | some r' =>
              rw [hrn] at h; simp at h; rcases h with ⟨rfl, _⟩
              have hnot_d : ∀ R' : Realizes G D m adj cna, ∀ w' : Fin n,
                  (∀ v, v < m → R'.φ v ≠ w') → G.Adj (R'.φ u) w' → ¬ G.Adj w' (R'.φ d) := fun R' w' hw' h1 h2 =>
                hrec _ _ (Nat.add m 1) r0 r' hrn (realizes_ext_ud R' hu (by have := R'.hm6; omega) hw' h1 h2.symm)
              refine ⟨hnot_d, fun td htd => ?_⟩
              simp only [List.mem_cons] at htd
              rcases htd with rfl | htd'
              · exact ⟨hd6, hnot_d⟩
              · exact htried td htd'
        · rw [h98] at h; dsimp only at h
          cases r0 with
          | nil => simp at h
          | cons cd0 r =>
            dsimp only at h
            cases hsym : hasSymDom adj cna (Nat.sub cd0 65) d triedD
            · rw [hsym] at h; simp at h
            · rw [hsym] at h; simp at h; rcases h with ⟨rfl, _⟩
              exact ⟨fun R w hw h1 => hasSymDom_sound R hu6 hd6 hw h1 htried hsym, htried⟩
      · rw [h97] at h; dsimp only at h
        cases hcl : checkC16DomList adj u d r0 with
        | none => rw [hcl] at h; simp at h
        | some r =>
          rw [hcl] at h; simp at h; rcases h with ⟨rfl, _⟩
          exact ⟨fun R w hw h1 h2 => checkC16DomList_sound hNoC R hu (by have := R.hm6; omega) (by omega) hcl hw h1 h2, htried⟩
  · rw [hc4] at h; simp at h; rcases h with ⟨rfl, _⟩
    exact ⟨fun R w hw h1 h2 => createsC4Dom_sound hNoC R hu (by have := R.hm6; omega) (by omega) hc4 hw h1 h2, htried⟩

private lemma verifyExpD_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hNoC : ¬ HasPow2Cycle G)
    {recNode : List (List Nat) → List (List Nat) → Nat → List Nat → Option (List Nat)}
    (hrec : ∀ adj na m cs rest, recNode adj na m cs = some rest → Realizes G D m adj na → False)
    {m : Nat} {adj cna : List (List Nat)} {u : Nat} (hu6 : 6 ≤ u) (hu : u < m) :
    ∀ (rem d : Nat) (triedD cs rest : List Nat),
      d + rem ≤ 6 →
      verifyExpD recNode adj cna u m rem d triedD cs = some rest →
      (∀ td ∈ triedD, td < 6 ∧ ∀ R' : Realizes G D m adj cna, ∀ w' : Fin n,
          (∀ v, v < m → R'.φ v ≠ w') → G.Adj (R'.φ u) w' → ¬ G.Adj w' (R'.φ td)) →
      ∀ (R : Realizes G D m adj cna) (w : Fin n),
        (∀ v, v < m → R.φ v ≠ w) → G.Adj (R.φ u) w →
        ∀ x, d ≤ x → x < d + rem → ¬ G.Adj w (R.φ x)
  | 0, _, _, _, _, _, _, _, _, _, _, _, x, h1, h2, _ => by omega
  | rem + 1, d, triedD, cs, rest, hle, h, htried, R, w, hw_new, hGuw, x, hx1, hx2, hGwd => by
    unfold verifyExpD at h
    cases hs : verifyExpDStep recNode adj cna u m d triedD cs with
    | none => rw [hs] at h; simp at h
    | some p =>
      rw [hs] at h; dsimp only at h
      obtain ⟨hnot_d, htried'⟩ := verifyExpDStep_sound hNoC hrec hu6 hu (by omega) hs htried
      by_cases hxd : x = d
      · rw [hxd] at hGwd; exact hnot_d R w hw_new hGuw hGwd
      · exact verifyExpD_sound hNoC hrec hu6 hu rem (Nat.add d 1) p.1 p.2 rest
          (by change (d + 1) + rem ≤ 6; omega) h htried' R w hw_new hGuw x
          (by change d + 1 ≤ x; omega) (by change x < (d + 1) + rem; omega) hGwd

private lemma verifyNode_sound {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Finset (Fin n)} (hdeg : ∀ x, 3 ≤ G.degree x) (hD : D.card = 6)
    (hdom : ∀ v ∉ D, ∃ d ∈ D, G.Adj v d) (hNoC : ¬ HasPow2Cycle G)
    (tree : LTree) (curId : Nat)
    (hprev : ∀ ref, ref < curId →
      let (m, hAdj, hNa) := parseHdr (tree.getHdr ref)
      6 ≤ m → Realizes G D m hAdj hNa → False)
    (hprev6 : ∀ ref, ref < curId → 6 ≤ (parseHdr (tree.getHdr ref)).1) :
    ∀ (fuel : Nat) (adj na : List (List Nat)) (m : Nat) (cs rest : List Nat),
      verifyNode tree curId fuel adj na m cs = some rest →
      Realizes G D m adj na → False
  | 0, _, _, _, _, _, h, _ => by simp [verifyNode] at h
  | fuel + 1, adj, na, m, [], _, h, _ => by simp [verifyNode] at h
  | fuel + 1, adj, na, m, tag :: rest0, rest, h, R => by
    unfold verifyNode at h; dsimp only at h
    cases h35 : Nat.beq tag 35 <;> rw [h35] at h <;> dsimp only at h
    · cases h33 : Nat.beq tag 33 <;> rw [h33] at h <;> dsimp only at h
      · -- Dead or Expand
        by_cases hdead : (match Nat.beq tag 122 with | true => true | false => match Nat.ble 97 tag with | true => Nat.ble tag 121 | false => false) = true
        · rw [hdead] at h; dsimp only at h
          set p := (match Nat.beq tag 122 with
            | true => match rest0 with | t2 :: r2 => (true, Nat.sub t2 97, r2) | [] => (true, 99, [])
            | false => (false, Nat.sub tag 97, rest0))
          cases hu6 : Nat.blt p.2.1 6 <;> rw [hu6] at h <;> dsimp only at h
          · cases hun : Nat.blt p.2.1 m <;> rw [hun] at h <;> dsimp only at h
            · simp at h
            · cases hd3 : Nat.blt (getRow adj p.2.1).length 3 <;> rw [hd3] at h <;> dsimp only at h
              · simp at h
              · cases hdv : verifyDeadV adj na p.1 p.2.1 m 0 p.2.2 with
                | none => simp [hdv] at h
                | some rest2 =>
                  rw [hdv] at h; dsimp only at h
                  have hu_lt : p.2.1 < m := nat_blt_true hun
                  have hu_ge6 : 6 ≤ p.2.1 := nat_blt_false hu6
                  obtain ⟨w, hGuw, hw_notadj⟩ := exists_new_or_old_nbr hdeg R (nat_blt_true hd3)
                  by_cases hw_old : ∃ v, v < m ∧ R.φ v = w
                  · rcases hw_old with ⟨v, hv_lt, rfl⟩
                    have hadj_uv := verifyDeadV_sound hNoC R p.1 hu_lt m 0 p.2.2 rest2 (by omega) hdv v (by omega) (by omega) hGuw
                    exact hw_notadj v hadj_uv rfl
                  · push Not at hw_old
                    have hwD : w ∉ D := realizes_not_in_D hD R hw_old
                    obtain ⟨d_v, hd_in, hwd⟩ := hdom w hwD
                    obtain ⟨d, hd6, rfl⟩ := realizes_dom_surj hD R d_v hd_in
                    exact verifyDeadD_sound hNoC R hu_ge6 hu_lt hw_old hGuw 6 0 rest2 rest (by omega) h d (by omega) (by omega) hwd
          · simp at h
        · have hdeadF : (match Nat.beq tag 122 with | true => true | false => match Nat.ble 97 tag with | true => Nat.ble tag 121 | false => false) = false := by
            cases hb : (match Nat.beq tag 122 with | true => true | false => match Nat.ble 97 tag with | true => Nat.ble tag 121 | false => false)
            · rfl
            · exact absurd hb hdead
          rw [hdeadF] at h; dsimp only at h
          cases hexp : (match Nat.beq tag 90 with | true => true | false => match Nat.ble 65 tag with | true => Nat.ble tag 89 | false => false) <;> rw [hexp] at h <;> dsimp only at h
          · simp at h
          · set p := (match Nat.beq tag 90 with
              | true => match rest0 with | t2 :: r2 => (true, Nat.sub t2 65, r2) | [] => (true, 99, [])
              | false => (false, Nat.sub tag 65, rest0))
            cases hun : Nat.blt p.2.1 m <;> rw [hun] at h <;> dsimp only at h
            · simp at h
            · cases hd3 : Nat.blt (getRow adj p.2.1).length 3 <;> rw [hd3] at h <;> dsimp only at h
              · simp at h
              · have hrec := verifyNode_sound hdeg hD hdom hNoC tree curId hprev hprev6 fuel
                cases hev : verifyExpV (verifyNode tree curId fuel) adj p.1 p.2.1 m m 0 na [] p.2.2 with
                | none => simp [hev] at h
                | some res1 =>
                  rw [hev] at h; dsimp only at h
                  have hu_lt : p.2.1 < m := nat_blt_true hun
                  have ⟨hno_old, ⟨Rcna, hφEq⟩⟩ := verifyExpV_sound hNoC hrec p.1 hu_lt m 0 na res1.1 [] p.2.2 res1.2 (by omega) hev (by simp) (by simp) R
                  obtain ⟨w, hGuw, hw_notadj⟩ := exists_new_or_old_nbr hdeg R (nat_blt_true hd3)
                  by_cases hw_old : ∃ v, v < m ∧ R.φ v = w
                  · rcases hw_old with ⟨v, hv_lt, rfl⟩
                    exact hw_notadj v (hno_old v (by omega) (by omega) hGuw) rfl
                  · push Not at hw_old
                    have hGuw' : G.Adj (Rcna.φ p.2.1) w := by rw [hφEq]; exact hGuw
                    have hw_old' : ∀ v, v < m → Rcna.φ v ≠ w := by intro v hv; rw [hφEq]; exact hw_old v hv
                    cases hu6 : Nat.blt p.2.1 6 <;> rw [hu6] at h <;> dsimp only at h
                    · have hwD : w ∉ D := realizes_not_in_D hD Rcna hw_old'
                      obtain ⟨d_v, hd_in, hwd⟩ := hdom w hwD
                      obtain ⟨d, hd6, rfl⟩ := realizes_dom_surj hD Rcna d_v hd_in
                      exact verifyExpD_sound hNoC hrec (nat_blt_false hu6) hu_lt 6 0 [] res1.2 rest (by omega) h (by simp) Rcna w hw_old' hGuw' d (by omega) (by omega) hwd
                    · exact hrec _ _ (Nat.add m 1) res1.2 rest h (realizes_ext_u Rcna hu_lt hw_old' hGuw')
      · -- '!' non-identity ref
        cases rest0 with
        | nil => simp at h
        | cons c0 r1 => cases r1 with
          | nil => simp at h
          | cons c1 r =>
            dsimp only at h
            cases href : Nat.blt _ curId <;> rw [href] at h <;> dsimp only at h
            · simp at h
            · set ref := Nat.add (Nat.mul (dec88 c0) 88) (dec88 c1)
              have hwfBoth := parseHdr_wf (tree.getHdr ref)
              have h6' := hprev6 ref (nat_blt_true href)
              have hprev' := hprev ref (nat_blt_true href)
              rcases hhdr : parseHdr (tree.getHdr ref) with ⟨hm, ⟨hAdj, hNa⟩⟩
              rw [hhdr] at h hwfBoth h6' hprev'
              dsimp only at h hwfBoth h6' hprev'
              rcases hwfBoth with ⟨hwfA, hwfN⟩
              cases hpi : decPiAux hm r [] with
              | none => simp [hpi] at h
              | some pRes =>
                rw [hpi] at h; dsimp only at h
                cases hinj : checkPiInj m 0 [] pRes.1 <;> rw [hinj] at h <;> dsimp only at h
                · simp at h
                · cases hma : checkEdgesMap adj pRes.1 0 hAdj <;> rw [hma] at h <;> dsimp only at h
                  · simp at h
                  · cases hmn : checkEdgesMap na pRes.1 0 hNa <;> rw [hmn] at h <;> dsimp only at h
                    · simp at h
                    · have hpi_len : pRes.1.length = hm := by simpa using decPiAux_len hm r [] pRes.1 pRes.2 hpi
                      have ⟨hpi1, hpi2⟩ := checkPiInj_sound m 0 [] pRes.1 hinj
                      have hma' := checkEdgesMap_sound adj pRes.1 0 hAdj hma
                      have hmn' := checkEdgesMap_sound na pRes.1 0 hNa hmn
                      apply hprev' h6'
                      exact {
                        hm6 := h6', hadj_len := hwfA.1, hna_len := hwfN.1,
                        hadj_sym := hwfA.2.1, hna_sym := hwfN.2.1, hadj_lt := hwfA.2.2,
                        φ := fun i => match getNth pRes.1 i with | some p => R.φ p | none => R.φ 0,
                        hinj := fun a b ha hb hab => by
                          obtain ⟨pa, hpa⟩ := getNth_some_of_lt pRes.1 a (by omega)
                          obtain ⟨pb, hpb⟩ := getNth_some_of_lt pRes.1 b (by omega)
                          simp only [hpa, hpb] at hab
                          have hpa_lt := (hpi1 a pa hpa).1
                          have hpb_lt := (hpi1 b pb hpb).1
                          have heq := R.hinj pa pb hpa_lt hpb_lt hab
                          subst heq; exact hpi2 a b pa hpa hpb,
                        hdom := fun a ha => by
                          obtain ⟨pa, hpa⟩ := getNth_some_of_lt pRes.1 a (by omega)
                          simp only [hpa]
                          exact R.hdom pa ((hpi1 a pa hpa).2.1.mp (by omega)),
                        hadj := fun a b hab => by
                          obtain ⟨pa, pb, hpa, hpb, hadj_p⟩ := hma' a b ((memNat_iff b _).mp hab)
                          simp only [Nat.zero_add] at hpa
                          simp only [hpa, hpb]; exact R.hadj pa pb hadj_p,
                        hna := fun a b hna => by
                          obtain ⟨pa, pb, hpa, hpb, hna_p⟩ := hmn' a b ((memNat_iff b _).mp hna)
                          simp only [Nat.zero_add] at hpa
                          simp only [hpa, hpb]; exact R.hna pa pb hna_p
                      }
    · -- '#' identity ref
      cases rest0 with
      | nil => simp at h
      | cons c0 r1 => cases r1 with
        | nil => simp at h
        | cons c1 r =>
          dsimp only at h
          cases href : Nat.blt _ curId <;> rw [href] at h <;> dsimp only at h
          · simp at h
          · set ref := Nat.add (Nat.mul (dec88 c0) 88) (dec88 c1)
            have hwfBoth := parseHdr_wf (tree.getHdr ref)
            have h6' := hprev6 ref (nat_blt_true href)
            have hprev' := hprev ref (nat_blt_true href)
            rcases hhdr : parseHdr (tree.getHdr ref) with ⟨hm, ⟨hAdj, hNa⟩⟩
            rw [hhdr] at h hwfBoth h6' hprev'
            dsimp only at h hwfBoth h6' hprev'
            rcases hwfBoth with ⟨hwfA, hwfN⟩
            cases hmn : Nat.ble hm m <;> rw [hmn] at h <;> dsimp only at h
            · simp at h
            · cases hemb : checkEmbedId adj na 0 hAdj hNa <;> rw [hemb] at h <;> dsimp only at h
              · simp at h
              · have ⟨ha_sub, hn_sub⟩ := checkEmbedId_sound adj na 0 hAdj hNa hemb
                have hle : hm ≤ m := nat_ble_true hmn
                apply hprev' h6'
                exact {
                  hm6 := h6', hadj_len := hwfA.1, hna_len := hwfN.1,
                  hadj_sym := hwfA.2.1, hna_sym := hwfN.2.1, hadj_lt := hwfA.2.2,
                  φ := R.φ,
                  hinj := fun a b ha hb hab => R.hinj a b (by omega) (by omega) hab,
                  hdom := R.hdom,
                  hadj := fun a b hab => R.hadj a b ((memNat_iff b _).mpr (by simpa using ha_sub a b ((memNat_iff b _).mp hab))),
                  hna := fun a b hna => R.hna a b ((memNat_iff b _).mpr (by simpa using hn_sub a b ((memNat_iff b _).mp hna)))
                }


private lemma LTree.getPair_fst (t : LTree) (idx : Nat) : (t.getPair idx).1 = t.getHdr idx := by
  induction t generalizing idx with
  | leaf h b => rfl
  | node ls l r ihl ihr =>
    unfold LTree.getPair LTree.getHdr
    cases Nat.blt idx ls
    · exact ihr _
    · exact ihl _

private lemma verifyRange_get (tree : LTree) :
    ∀ (cnt start : Nat), verifyRange tree start cnt = true →
      ∀ id, start ≤ id → id < start + cnt → verifyOne tree id = true
  | 0, _, _, id, h1, h2 => by omega
  | cnt + 1, start, h, id, h1, h2 => by
    unfold verifyRange at h
    cases h0 : verifyOne tree start <;> rw [h0] at h
    · simp at h
    · by_cases hid : id = start
      · rw [hid]; exact h0
      · exact verifyRange_get tree cnt (Nat.add start 1) h id (by change start + 1 ≤ id; omega) (by change id < (start + 1) + cnt; omega)

lemma verifyRange_sound {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Finset (Fin n)} (hdeg : ∀ x, 3 ≤ G.degree x) (hD : D.card = 6)
    (hdom : ∀ v ∉ D, ∃ d ∈ D, G.Adj v d) (hNoC : ¬ HasPow2Cycle G)
    (tree : LTree) (N : Nat) (hver : verifyRange tree 0 N = true) :
    ∀ id, id < N →
      let (m, adj, na) := parseHdr (tree.getHdr id)
      6 ≤ m ∧ (Realizes G D m adj na → False) := by
  intro id
  induction id using Nat.strong_induction_on with
  | h id ih =>
    intro hid
    have hone := verifyRange_get tree N 0 hver id (by omega) (by omega)
    unfold verifyOne at hone
    have hfst := LTree.getPair_fst tree id
    rcases hp : tree.getPair id with ⟨hdrStr, bodyStr⟩
    rw [hp] at hone hfst; dsimp only at hone hfst
    rw [← hfst]
    rcases hph : parseHdr hdrStr with ⟨m, ⟨adj, na⟩⟩
    rw [hph] at hone; dsimp only at hone
    cases h6 : Nat.ble 6 m <;> rw [h6] at hone <;> dsimp only at hone
    · simp at hone
    · have hm6 : 6 ≤ m := nat_ble_true h6
      cases hvn : verifyNode tree id 60 adj na m bodyStr with
      | none => simp [hvn] at hone
      | some rem =>
        cases rem with
        | nil =>
          refine ⟨hm6, fun R => ?_⟩
          have hprev : ∀ ref, ref < id → let (m', a', n') := parseHdr (tree.getHdr ref); 6 ≤ m' → Realizes G D m' a' n' → False := by
            intro ref href
            have := ih ref href (by omega)
            rcases hpr : parseHdr (tree.getHdr ref) with ⟨m', ⟨a', n'⟩⟩
            rw [hpr] at this; exact fun _ => this.2
          have hprev6 : ∀ ref, ref < id → 6 ≤ (parseHdr (tree.getHdr ref)).1 := by
            intro ref href
            have := ih ref href (by omega)
            rcases hpr : parseHdr (tree.getHdr ref) with ⟨m', ⟨a', n'⟩⟩
            rw [hpr] at this; exact this.1
          exact verifyNode_sound hdeg hD hdom hNoC tree id hprev hprev6 60 adj na m bodyStr [] hvn R
        | cons _ _ => simp [hvn] at hone


lemma verifyRange_append (tree : LTree) :
    ∀ (c1 c2 s : Nat), verifyRange tree s c1 = true → verifyRange tree (s + c1) c2 = true →
      verifyRange tree s (c1 + c2) = true
  | 0, c2, s, _, h2 => by simpa using h2
  | c1 + 1, c2, s, h1, h2 => by
    unfold verifyRange at h1
    cases h0 : verifyOne tree s <;> rw [h0] at h1
    · simp at h1
    · rw [Nat.succ_add]
      unfold verifyRange
      rw [h0]
      exact verifyRange_append tree c1 c2 (Nat.add s 1) h1 (by
        have heq : Nat.add s 1 + c1 = s + (c1 + 1) := by change (s + 1) + c1 = s + (c1 + 1); omega
        rw [heq]; exact h2)

lemma getRow_ge : ∀ (g : List (List Nat)) (i : Nat), g.length ≤ i → getRow g i = []
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: rs, i + 1, h => by simp only [List.length_cons] at h; exact getRow_ge rs i (by omega)

lemma isAdj_lt_of_list {m : Nat} {g : List (List Nat)} (hlen : g.length = m)
    (h : (List.range m).all (fun a => (getRow g a).all (fun b => Nat.blt b m)) = true) :
    ∀ a b, isAdj g a b = true → a < m ∧ b < m := by
  intro a b hab
  by_cases ha : a < m
  · have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
    exact ⟨ha, nat_blt_true (List.all_eq_true.mp h1 b ((memNat_iff b _).mp hab))⟩
  · have : getRow g a = [] := getRow_ge g a (hlen ▸ Nat.le_of_not_lt ha)
    simp [isAdj, this, memNat] at hab

lemma isAdj_sym_of_list {m : Nat} {g : List (List Nat)} (hlen : g.length = m)
    (h : (List.range m).all (fun a => (getRow g a).all (fun b => isAdj g b a)) = true) :
    ∀ a b, isAdj g a b = true → isAdj g b a = true := by
  intro a b hab
  by_cases ha : a < m
  · have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
    exact List.all_eq_true.mp h1 b ((memNat_iff b _).mp hab)
  · have : getRow g a = [] := getRow_ge g a (hlen ▸ Nat.le_of_not_lt ha)
    simp [isAdj, this, memNat] at hab

lemma exists_three_rem {n : ℕ} {D : Finset (Fin n)} (hD : D.card = 6)
    {a b d2 : Fin n} (ha : a ∈ D) (hb : b ∈ D) (hd2 : d2 ∈ D)
    (hab : a ≠ b) (hd2a : d2 ≠ a) (hd2b : d2 ≠ b) :
    ∃ d3 d4 d5 : Fin n, d3 ∈ D ∧ d4 ∈ D ∧ d5 ∈ D ∧
      d3 ≠ a ∧ d3 ≠ b ∧ d3 ≠ d2 ∧
      d4 ≠ a ∧ d4 ≠ b ∧ d4 ≠ d2 ∧ d4 ≠ d3 ∧
      d5 ≠ a ∧ d5 ≠ b ∧ d5 ≠ d2 ∧ d5 ≠ d3 ∧ d5 ≠ d4 := by
  have hsub : ({a, b, d2} : Finset (Fin n)) ⊆ D := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, d2} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hd2b.symm]
    · simp [hab, hd2a.symm]
  have hcard_sdiff : (D \ {a, b, d2}).card = 3 := by
    rw [Finset.card_sdiff_of_subset hsub, hD, hcard3]
  obtain ⟨d3, d4, d5, h34, h35, h45, heq⟩ := Finset.card_eq_three.mp hcard_sdiff
  have hmem : ∀ x ∈ ({d3, d4, d5} : Finset (Fin n)), x ∈ D ∧ x ≠ a ∧ x ≠ b ∧ x ≠ d2 := by
    intro x hx
    rw [← heq, Finset.mem_sdiff] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩
  obtain ⟨h3D, h3a, h3b, h32⟩ := hmem d3 (by simp)
  obtain ⟨h4D, h4a, h4b, h42⟩ := hmem d4 (by simp)
  obtain ⟨h5D, h5a, h5b, h52⟩ := hmem d5 (by simp)
  exact ⟨d3, d4, d5, h3D, h4D, h5D, h3a, h3b, h32, h4a, h4b, h42, h34.symm, h5a, h5b, h52, h35.symm, h45.symm⟩

lemma exists_two_rem {n : ℕ} {D : Finset (Fin n)} (hD : D.card = 6)
    {a b d2 d3 : Fin n} (ha : a ∈ D) (hb : b ∈ D) (hd2 : d2 ∈ D) (hd3 : d3 ∈ D)
    (hab : a ≠ b) (hd2a : d2 ≠ a) (hd2b : d2 ≠ b) (hd3a : d3 ≠ a) (hd3b : d3 ≠ b) (hd32 : d3 ≠ d2) :
    ∃ d4 d5 : Fin n, d4 ∈ D ∧ d5 ∈ D ∧
      d4 ≠ a ∧ d4 ≠ b ∧ d4 ≠ d2 ∧ d4 ≠ d3 ∧
      d5 ≠ a ∧ d5 ≠ b ∧ d5 ≠ d2 ∧ d5 ≠ d3 ∧ d5 ≠ d4 := by
  have hsub : ({a, b, d2, d3} : Finset (Fin n)) ⊆ D := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a, b, d2, d3} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hd32.symm]
    · simp [hd2b.symm, hd3b.symm]
    · simp [hab, hd2a.symm, hd3a.symm]
  have hcard_sdiff : (D \ {a, b, d2, d3}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hD, hcard4]
  obtain ⟨d4, d5, h45, heq⟩ := Finset.card_eq_two.mp hcard_sdiff
  have hmem : ∀ x ∈ ({d4, d5} : Finset (Fin n)), x ∈ D ∧ x ≠ a ∧ x ≠ b ∧ x ≠ d2 ∧ x ≠ d3 := by
    intro x hx
    rw [← heq, Finset.mem_sdiff] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
  obtain ⟨h4D, h4a, h4b, h42, h43⟩ := hmem d4 (by simp)
  obtain ⟨h5D, h5a, h5b, h52, h53⟩ := hmem d5 (by simp)
  exact ⟨d4, d5, h4D, h5D, h4a, h4b, h42, h43, h5a, h5b, h52, h53, h45.symm⟩

end DagSoundness


section LeafProof
open DagSoundness

private def lf_0 : LTree := LTree.leaf ([76,36,43,103,36,98,109,39,41,79,41,49,117,41,65,85,43,98,60,48,57,63,124] : List Nat) ([106,36,70,68,71,65,72,71,67,71,68] : List Nat)
private def lb_1_0 : List Nat := [76,40,36,55,36,36,59,36,59,65,72,65,72,71,67,99,77,76,93,77,70,76,93,76,93,77,70,40,36,78,66,66,71,66,71,66,65,99,110,73,81,74,59,73,81,73,81,74,59,40,36,77,66,66,71,66,71,66,65,66]
private def lb_1_1 : List Nat := [77]
private def lf_1 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,61,40,108,51,41,57,114,43,98,60,48,72,96,57,72,111,124] : List Nat) (List.append lb_1_0 lb_1_1)
private def lf_2 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,65,40,108,51,41,57,114,43,105,123,46,48,73,48,87,111,50,58,90,57,104,90,59,106,50,124] : List Nat) ([113,81,37,80,104,40,69,80,104,40,36,39,70,40,36,40,69,40,69,79,75,79,75,66,71,66,73,97,80,65,72,67,75,77] : List Nat)
private def lb_3_0 : List Nat := [75,43,36,36,114,99,90,74,99,106,55,105,55,105,68,71,65,72,71,73,71,73,55,36,55,105,55,105,36,59,36,59,99,122,106,40,36,55,36,55,105,55,105,36,59,36,59,65,72,65,72,71,73,71,73,65,72,65,72,71]
private def lb_3_1 : List Nat := [73,71,73,43,36,36,114,67,72,65,71,99,90,69,61,115,61,103,99,109,68,48,68,37,67,93,67,70,68,37,68,48,73,72,75,65,73,71,75,67,67,93,67,70,61,104,61,114,77,68,48,68,37,99,90,74,99,122,106,56]
private def lb_3_2 : List Nat := [36,36,82,56,36,37,82,68,71,65,72,65,75,65,75,55,36,56,36,36,82,36,59,36,59,56,36,37,82,99,122,106,40,36,55,36,56,36,36,82,36,59,36,59,56,36,37,82,65,72,65,72,65,75,65,75,65,72,65,72]
private def lb_3_3 : List Nat := [65,75,65,75,67,93,67,70,68,37,68,48,73,72,75,65,73,71,75,67,99,90,74,99,122,106,56,36,37,82,56,36,37,82,36,82,68,71,65,72,65,75,73,77,55,36,56,36,37,82,36,59,36,59,56,36,37,82,36,82]
private def lb_3_4 : List Nat := [99,90,74,40,36,55,36,56,36,37,82,36,59,36,59,56,36,37,82,36,82,65,72,65,72,65,75,99,35,36,38,65,72,65,72,65,75,99,90,74,52,114,55,36,56,36,37,82,36,59,36,59,56,36,37,82,99,33,36,38]
private def lb_3_5 : List Nat := [36,44,63,45,83,51,54,123,39,64,72,117,72,63,91,65,72,65,72,65,75,99,90,74,99,106,55,105,56,36,55,105,68,71,65,72,71,73,65,75,55,36,55,105,56,36,36,59,36,59,55,105,99,122,106,40,36,55,36,55]
private def lb_3_6 : List Nat := [105,56,36,36,59,36,59,55,105,65,72,65,72,71,73,65,75,65,72,65,72,71,73,65,75]
private def lf_3 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,79,41,49,117,43,73,122,45,122,87,55,46,63,124] : List Nat) (List.append (List.append lb_3_0 (List.append lb_3_1 lb_3_2)) (List.append (List.append lb_3_3 lb_3_4) (List.append lb_3_5 lb_3_6)))
private def lb_4_0 : List Nat := [76,40,48,36,60,36,59,36,59,71,73,65,67,65,72,99,77,76,93,77,70,76,93,76,93,77,70,39,69,78,66,66,71,66,71,66,73,99,110,73,81,74,59,73,81,73,81,74,59,39,69,77,66,66,71,66,71,66,73,66]
private def lb_4_1 : List Nat := [77]
private def lf_4 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,61,40,115,112,41,57,114,45,106,95,48,72,96,57,72,111,124] : List Nat) (List.append lb_4_0 lb_4_1)
private def lf_5 : LTree := LTree.leaf ([77,36,43,103,36,98,86,38,107,55,40,115,112,41,57,114,43,98,37,48,49,91,55,46,63,124] : List Nat) ([76,57,114,58,116,58,38,67,71,57,114,57,116,72,73,72,73,72,65,99,122,108,57,114,58,116,58,38,57,114,72,73,72,73,72,65,75,73,72,66,75,73,72,66] : List Nat)
private def lb_6_0 : List Nat := [77,36,71,36,61,36,117,36,116,65,68,65,67,65,72,99,78,79,104,79,104,40,36,79,104,79,104,79,104,40,36,79,66,66,71,66,71,66,73,99,111,76,93,76,93,40,36,76,93,76,93,76,93,40,36,78,66,66,71,66]
private def lb_6_1 : List Nat := [71,66,73,66,78]
private def lf_6 : LTree := LTree.leaf ([79,36,43,103,36,98,86,38,107,55,39,64,84,41,49,117,43,73,121,43,106,63,50,58,90,57,80,83,124] : List Nat) (List.append lb_6_0 lb_6_1)
private def lb_7_0 : List Nat := [68,99,74,36,71,36,61,36,117,36,116,99,122,106,36,71,36,61,36,117,36,116,65,68,65,67,65,72,65,72,65,68,65,67,65,72,65,72,43,38,90,74,36,71,36,61,36,117,99,35,36,41,36,116,99,74,65,68,65,67]
private def lb_7_1 : List Nat := [65,72,99,35,36,42,65,68,65,67,65,72,99,74,99,33,36,42,36,44,63,45,83,51,54,123,39,66,93,63,65,68,65,67,65,72]
private def lf_7 : LTree := LTree.leaf ([76,36,43,103,36,98,86,38,107,55,40,115,112,41,57,114,43,98,112,55,46,63,124] : List Nat) (List.append lb_7_0 lb_7_1)
private def lf_8 : LTree := LTree.leaf ([76,36,43,103,36,98,86,38,107,55,40,115,112,41,57,114,48,57,63,55,46,63,124] : List Nat) ([74,99,106,55,103,55,105,73,65,71,75,65,67,71,73,36,61,55,103,55,105,99,122,106,40,70,36,61,55,103,55,105,71,75,65,67,65,72,71,73,71,75,65,67,65,72,71,73] : List Nat)
private def lf_9 : LTree := LTree.leaf ([77,36,43,103,36,98,86,38,107,55,40,115,112,41,57,114,48,64,125,55,41,100,124] : List Nat) ([74,99,106,55,103,56,36,55,105,73,65,71,75,65,67,65,75,36,61,55,103,56,36,55,105,99,122,106,40,70,36,61,55,103,56,36,55,105,71,75,65,67,65,72,65,75,71,75,65,67,65,72,65,75] : List Nat)
private def lf_10 : LTree := LTree.leaf ([76,36,43,103,36,98,109,39,41,60,41,49,117,41,65,83,43,74,56,50,58,117,124] : List Nat) ([107,55,36,36,59,36,116,65,67,71,67,65,72] : List Nat)
private def lf_11 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,60,41,49,117,41,65,85,43,105,99,45,82,88,50,58,117,124] : List Nat) ([122,107,55,36,36,59,55,105,36,116,36,116,65,67,71,67,71,73] : List Nat)
private def lf_12 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,60,41,49,117,41,65,85,43,105,99,45,106,98,46,64,40,50,58,117,62,44,112,124] : List Nat) ([122,108,58,36,57,114,57,116,58,36,58,36,57,114,57,114,58,116,58,116,72,74,72,73,72,65,72,65,72,74] : List Nat)
private def lb_13_0 : List Nat := [90,75,55,36,36,59,99,90,76,58,36,57,114,57,116,58,36,99,122,108,57,116,58,36,57,114,58,116,58,116,72,74,72,73,72,65,72,74,58,36,57,114,57,114,99,35,36,48,58,116,58,116,72,74,72,73,72,65,99,33]
private def lb_13_1 : List Nat := [36,48,36,44,63,45,83,51,54,123,39,71,56,53,72,65,72,74,36,116,36,116,55,105,55,105,65,67,71,67,99,80,39,69,39,70,40,48,40,36,40,36,40,36,40,48,40,48,66,67,66,71,66,71,66,65,99,81,83,37]
private def lb_13_2 : List Nat := [82,115,83,93,82,115,83,37,82,115,83,93,68,47,68,47,68,58,68,58,80,66,99,114,55,36,36,59,36,116,36,116,55,105,55,105,70,75,70,75,65,67,71,67,80,66,75,71,75,65]
private def lf_13 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,60,41,49,117,41,65,85,43,105,99,45,106,98,46,64,63,57,70,39,124] : List Nat) (List.append lb_13_0 (List.append lb_13_1 lb_13_2))
private def lf_14 : LTree := LTree.leaf ([76,36,43,103,36,98,109,39,41,83,41,57,89,41,73,55,43,74,56,50,58,117,124] : List Nat) ([107,61,114,67,71,73,71,72,65,66,72] : List Nat)
private def lf_15 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,57,89,41,73,57,43,105,99,45,82,88,50,58,117,124] : List Nat) ([107,58,116,61,114,61,114,67,71,73,71,72,65,66,73] : List Nat)
private def lf_16 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,89,41,73,57,43,105,99,45,106,98,46,64,40,50,58,117,62,44,112,124] : List Nat) ([122,108,58,36,57,114,57,116,59,38,58,36,57,114,58,38,58,116,58,116,72,74,72,73,72,65,72,65,72,74] : List Nat)
private def lf_17 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,57,89,41,73,57,43,105,99,45,106,98,46,64,45,50,58,117,60,39,115,124] : List Nat) ([122,108,58,36,57,114,57,116,59,47,58,36,57,114,58,38,58,116,58,116,59,38,72,74,72,73,72,65,72,65,72,75] : List Nat)
private def lb_18_0 : List Nat := [75,99,90,76,58,36,57,114,57,116,59,38,99,122,108,57,116,59,38,58,116,58,116,72,74,72,73,72,65,72,74,58,36,57,114,58,38,99,35,36,52,58,116,58,116,72,74,72,73,72,65,99,33,36,52,36,44,63,45,83]
private def lb_18_1 : List Nat := [51,54,123,39,71,56,53,72,65,72,74,61,114,61,114,58,116,58,116,67,71,73,71,72,65,99,90,76,58,36,57,114,57,116,59,47,99,122,108,57,116,59,47,58,116,58,116,59,38,72,74,72,73,72,65,72,75,58,36,57]
private def lb_18_2 : List Nat := [114,58,38,99,35,36,53,58,116,58,116,59,38,72,74,72,73,72,65,99,33,36,53,36,44,63,45,83,51,54,123,39,73,79,108,72,65,72,75]
private def lf_18 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,89,41,73,57,43,105,99,45,106,98,46,64,63,57,70,39,124] : List Nat) (List.append lb_18_0 (List.append lb_18_1 lb_18_2))
private def lb_19_0 : List Nat := [76,58,36,57,114,57,116,59,38,99,122,108,57,116,59,38,58,38,72,74,72,73,72,65,72,74,58,36,57,114,58,38,72,74,72,73,72,65,99,122,108,58,36,57,114,57,116,59,38,58,36,57,114,58,38,72,74,72,73,72]
private def lb_19_1 : List Nat := [65,72,65,72,74,72,65,72,74]
private def lf_19 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,41,57,89,43,73,122,45,106,121,50,58,117,124] : List Nat) (List.append lb_19_0 lb_19_1)
private def lb_20_0 : List Nat := [76,42,59,40,70,39,69,99,107,55,37,55,116,55,116,39,70,66,67,71,74,71,74,39,70,67,71,66,71,99,90,75,55,37,56,48,99,109,71,59,71,48,70,70,71,70,70,70,70,70,70,70,76,66,74,72,74,65,76,67]
private def lb_20_1 : List Nat := [74,65,39,70,56,48,66,67,66,76,99,90,77,71,59,71,48,65,69,71,70,70,70,70,70,70,70,70,70,76,66,74,72,74,65,76,67,99,78,36,58,37,69,80,115,36,114,36,59,37,69,79,76,79,76,65,71,65,74,99]
private def lb_20_2 : List Nat := [111,48,91,76,93,76,104,77,70,76,93,76,104,48,91,80,75,78,65,78,65,76,67,97,69,74,65,72,73,78,99,122,107,55,37,55,116,56,48,39,70,55,116,66,67,71,74,66,76]
private def lf_20 : LTree := LTree.leaf ([77,36,43,103,36,98,86,38,107,55,41,49,117,41,65,85,46,41,59,55,41,73,124] : List Nat) (List.append lb_20_0 (List.append lb_20_1 lb_20_2))
private def lb_21_0 : List Nat := [76,42,61,40,48,39,69,99,107,59,38,59,38,67,71,73,71,65,74,65,74,67,71,66,71,99,75,59,38,99,109,71,59,71,48,71,70,71,70,70,70,71,48,70,70,76,66,74,72,74,65,76,67,76,67,59,38,67,71,73]
private def lb_21_1 : List Nat := [71,65,74,99,122,109,71,59,71,48,71,93,71,70,70,70,71,48,70,70,71,70,76,66,74,72,74,65,76,67,74,75,99,107,59,38,37,69,59,38,67,71,73,71,65,74,67,76]
private def lf_21 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,41,57,89,41,73,57,46,41,59,55,41,73,124] : List Nat) (List.append lb_21_0 lb_21_1)
private def lb_22_0 : List Nat := [73,99,74,99,68,42,60,42,70,75,58,36,57,114,57,116,58,38,99,122,107,57,116,58,38,72,74,72,73,72,65,72,66,58,36,57,114,72,74,72,73,72,65,99,122,107,58,36,57,114,57,116,58,38,58,36,57,114,72,74]
private def lb_22_1 : List Nat := [72,73,72,65,72,65,72,66,72,65,72,66,99,90,68,56,36,42,60,99,35,36,46,42,71,42,70,68,90,69,42,71,37,59,36,58,99,35,36,47,36,59,36,114,36,114,69,35,36,49,99,90,68,55,114,42,60,99,35,36]
private def lb_22_2 : List Nat := [50,42,72,68,90,69,42,72,37,48,36,58,99,35,36,51,36,114,36,114,69,35,36,54,65,67,71,67,99,68,42,60,55,114,42,70,35,36,55,98,69,99,74,99,90,68,56,37,42,70,99,33,36,46,38,60,67,45,83,51]
private def lb_22_3 : List Nat := [57,50,57,42,59,42,60,68,90,69,42,59,40,70,39,69,99,33,36,47,38,60,67,45,83,51,57,50,43,65,80,75,39,70,40,36,40,36,69,33,36,49,38,60,67,45,83,51,57,50,43,64,73,37,98,69,73,65,71,75]
private def lb_22_4 : List Nat := [65,67,99,35,36,56,98,69,99,74,99,90,68,55,104,42,70,99,33,36,50,38,60,67,45,83,51,57,50,57,42,61,68,90,69,42,61,40,48,39,69,99,33,36,51,38,60,67,45,83,51,57,50,43,65,80,75,40,36,40]
private def lb_22_5 : List Nat := [36,69,33,36,54,38,60,67,45,83,51,57,50,43,64,73,37,98,69,75,65,71,73,65,67,99,35,36,57,98,69,66,67,99,74,55,105,99,68,55,104,42,70,42,60,33,36,55,38,60,67,47,100,55,57,50,43,99,33,36]
private def lb_22_6 : List Nat := [56,38,60,67,45,83,51,57,50,68,99,33,36,57,38,60,67,45,83,51,57,50,68,65,67,71,73,99,68,55,104,55,114,42,60,42,70,77,58,36,57,114,58,116,59,38,99,122,109,58,116,59,38,57,116,58,38,72,74,72]
private def lb_22_7 : List Nat := [73,72,73,72,74,58,36,57,114,57,116,58,38,72,74,72,73,72,65,99,122,109,58,36,57,114,58,116,59,38,58,36,57,114,57,116,58,38,72,74,72,73,72,65,72,73,72,74,72,73,72,74,98,69]
private def lf_22 : LTree := LTree.leaf ([75,36,43,103,36,98,109,39,41,83,41,57,89,43,74,108,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,68,71,69,71,70,71] : List Nat) (List.append (List.append (List.append lb_22_0 lb_22_1) (List.append lb_22_2 lb_22_3)) (List.append (List.append lb_22_4 lb_22_5) (List.append lb_22_6 lb_22_7)))
private def lb_23_0 : List Nat := [78,58,36,57,114,58,36,57,116,99,122,110,58,36,57,116,57,114,59,36,59,36,72,75,72,73,72,75,72,65,58,36,57,114,57,114,59,36,59,36,72,75,72,73,72,65,99,122,110,58,36,57,114,58,36,57,116,58,36,57]
private def lb_23_1 : List Nat := [114,57,114,59,36,59,36,72,75,72,73,72,65,72,75,72,65,72,75,72,65]
private def lf_23 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,60,41,49,117,41,73,57,43,121,65,46,40,101,48,41,120,57,70,39,124] : List Nat) (List.append lb_23_0 lb_23_1)
private def lf_24 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,60,41,49,117,41,73,57,45,114,67,46,48,95,50,58,117,124] : List Nat) ([90,68,55,114,42,70,42,60,42,71,42,70,43,71,43,71,35,36,59] : List Nat)
private def lf_25 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,57,90,43,74,57,46,40,101,48,41,120,57,70,39,124] : List Nat) ([90,75,99,35,36,60,58,38,40,48,40,36,99,110,39,71,62,48,62,48,67,71,74,71,73,75,71,67,66,71,73,71,72,65] : List Nat)
private def lf_26 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,57,90,43,74,57,46,40,101,48,41,120,57,77,100,124] : List Nat) ([76,64,114,64,114,64,47,65,47,65,36,65,47,99,110,49,58,49,58,65,47,69,66,74,65,74,71,71,67,74,65,74,71,74,65] : List Nat)
private def lf_27 : LTree := LTree.leaf ([76,36,43,103,36,98,109,39,41,83,41,57,90,43,58,85,45,114,116,55,46,63,124] : List Nat) ([107,58,38,61,114,42,58,67,71,73,71,72,66,65,72] : List Nat)
private def lf_28 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,57,90,43,73,122,43,113,89,45,114,116,55,46,63,124] : List Nat) ([107,58,38,59,38,42,58,61,114,61,114,67,71,73,71,72,66,65,74] : List Nat)
private def lf_29 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,90,43,73,122,43,113,94,46,56,46,48,57,63,55,42,38,124] : List Nat) ([122,108,46,91,57,114,58,38,58,116,45,80,57,114,58,116,59,38,59,38,72,75,72,73,72,65,72,66,72,73] : List Nat)
private def lf_30 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,57,90,43,73,122,43,113,94,46,56,46,48,96,100,55,41,104,62,44,112,124] : List Nat) ([122,108,46,91,57,114,58,38,59,47,45,80,57,114,58,116,59,38,59,38,58,116,72,75,72,73,72,65,72,66,72,75] : List Nat)
private def lb_31_0 : List Nat := [90,75,58,38,99,90,76,99,122,108,58,38,39,70,39,70,61,116,59,38,59,38,72,75,72,65,73,67,72,66,71,67,57,114,58,38,58,116,99,122,108,58,38,58,116,57,114,59,38,59,38,72,75,72,73,72,66,72,73,99]
private def lb_31_1 : List Nat := [122,108,68,36,58,38,57,114,36,114,59,38,59,38,72,73,65,71,72,66,72,73,57,114,58,116,99,35,36,65,59,38,59,38,72,75,72,73,72,65,99,33,36,65,36,44,63,45,83,51,54,123,39,71,56,53,72,66,72,73]
private def lb_31_2 : List Nat := [42,58,61,114,61,114,59,38,59,38,67,71,73,71,72,66,99,90,76,99,122,108,58,38,56,38,39,70,61,116,59,38,59,38,39,70,72,75,72,65,73,67,72,66,73,75,57,114,58,38,59,47,99,122,108,58,38,59,47,57]
private def lb_31_3 : List Nat := [114,59,38,59,38,58,116,72,75,72,73,72,66,72,75,99,122,108,68,36,58,38,59,47,57,114,36,114,59,38,59,38,72,73,65,71,72,66,72,75,57,114,58,116,99,35,36,66,59,38,59,38,58,116,72,75,72,73,72,65]
private def lb_31_4 : List Nat := [99,33,36,66,36,44,63,45,83,51,54,123,39,73,79,108,72,66,72,75]
private def lf_31 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,90,43,73,122,43,113,94,46,56,46,50,58,90,124] : List Nat) (List.append (List.append lb_31_0 lb_31_1) (List.append lb_31_2 (List.append lb_31_3 lb_31_4)))
private def lb_32_0 : List Nat := [90,75,57,115,58,38,99,77,57,114,58,38,70,91,70,82,57,114,58,116,57,116,72,73,72,73,72,65,99,122,109,57,114,58,38,70,91,57,114,58,116,72,73,72,73,72,65,72,66,76,67,72,66,76,67,61,49,57,116,57]
private def lb_32_1 : List Nat := [115,59,60,72,76,72,76,99,75,72,76,72,76,72,65,72,66,99,90,77,57,114,58,38,59,47,70,82,57,114,58,116,57,116,58,116,70,91,72,73,72,73,72,65,99,122,109,57,114,58,38,59,47,57,114,58,116,58,116,70]
private def lb_32_2 : List Nat := [91,72,73,72,73,72,65,72,66,72,75,72,66,72,75,72,65,72,66,99,90,77,57,114,58,38,71,94,70,82,57,114,58,116,57,116,70,91,72,73,72,73,72,65,99,122,109,57,114,58,38,71,94,57,114,58,116,70,91,72]
private def lb_32_3 : List Nat := [73,72,73,72,65,72,66,72,75,72,66,72,75]
private def lf_32 : LTree := LTree.leaf ([78,36,43,103,36,98,87,38,107,55,41,49,117,41,73,57,43,105,99,45,114,116,55,53,125,124] : List Nat) (List.append (List.append lb_32_0 lb_32_1) (List.append lb_32_2 lb_32_3))
private def lb_33_0 : List Nat := [90,75,99,107,55,105,61,105,73,65,71,76,65,67,72,66,71,73,58,38,58,116,61,49,57,116,61,105,99,122,107,58,38,58,116,61,49,61,105,73,65,65,71,73,71,72,66,72,65,73,65,99,122,107,42,59,58,38,58,116]
private def lb_33_1 : List Nat := [61,105,67,71,73,65,73,71,72,66,72,65,73,71,72,66,72,65]
private def lf_33 : LTree := LTree.leaf ([77,36,43,103,36,98,87,38,107,55,41,49,117,41,73,57,45,114,94,50,58,91,124] : List Nat) (List.append lb_33_0 lb_33_1)
private def lb_34_0 : List Nat := [90,75,99,107,56,47,61,105,55,105,73,65,71,76,65,67,72,66,65,76,58,38,59,60,61,49,57,116,61,105,58,116,99,122,107,58,38,59,60,61,49,61,105,58,116,73,65,65,71,73,71,72,66,73,76,73,65,99,122,107]
private def lb_34_1 : List Nat := [42,59,58,38,59,60,61,105,58,116,67,71,73,65,73,71,72,66,73,76,73,71,72,66,73,76]
private def lf_34 : LTree := LTree.leaf ([78,36,43,103,36,98,87,38,107,55,41,49,117,41,73,57,45,114,95,50,58,91,62,44,112,124] : List Nat) (List.append lb_34_0 lb_34_1)
private def lh_35_0 : List Nat := [78,36,43,103,36,98,109,39,41,83,41,57,90,43,73,122,43,113,94,50,58,91,124,65,67,65,68,65,69,65,70,65,72,65,74,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,67,74,68,69,68]
private def lh_35_1 : List Nat := [70,68,71,68,73,68,74,68,75,69,71,69,73,70,71,70,73,71,73,72,73,73,74,73,75]
private def lb_35_0 : List Nat := [76,99,35,36,68,58,38,99,75,58,115,58,38,58,116,99,122,107,58,38,58,116,43,37,72,76,67,65,72,66,71,73,99,122,107,58,115,58,38,58,116,40,80,40,36,61,114,72,76,66,71,73,71,66,73,61,114,72,76,99]
private def lb_35_1 : List Nat := [122,107,58,115,58,38,58,116,40,80,40,36,61,114,72,76,66,71,73,71,72,66,66,73,99,122,107,58,115,58,38,58,116,42,58,61,114,72,76,67,71,73,71,72,66,67,68,73,71,72,66,99,122,107,58,115,58,38,58,116]
private def lb_35_2 : List Nat := [51,91,52,80,51,91,61,114,72,76,70,73,70,68,73,71,72,66,57,114,36,114,72,73,65,71,72,66,99,75,58,115,58,38,99,122,107,58,115,58,38,76,93,77,81,76,93,61,114,58,116,72,76,78,73,78,68,73,71,72]
private def lb_35_3 : List Nat := [66,72,76,99,122,107,58,38,56,47,43,37,58,116,72,76,67,65,72,66,72,76,99,122,107,58,115,58,38,40,80,40,80,40,36,61,114,58,116,72,76,66,71,73,71,72,76,61,114,58,116,72,76,99,122,107,58,115,58,38]
private def lb_35_4 : List Nat := [40,80,40,80,40,36,61,114,58,116,72,76,66,71,73,71,72,66,72,76,99,122,107,58,115,58,38,43,91,42,58,61,114,58,116,72,76,67,71,73,71,72,66,72,76,73,71,72,66,72,76]
private def lf_35 : LTree := LTree.leaf (List.append lh_35_0 lh_35_1) (List.append (List.append lb_35_0 lb_35_1) (List.append lb_35_2 (List.append lb_35_3 lb_35_4)))
private def lh_36_0 : List Nat := [79,36,43,103,36,98,109,39,41,83,41,57,90,43,74,57,46,48,73,48,64,125,55,53,125,124,65,67,65,68,65,69,65,70,65,72,65,74,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,67,74]
private def lh_36_1 : List Nat := [68,69,68,71,68,73,68,74,69,70,69,71,69,72,69,73,69,75,69,76,70,71,70,73,71,73,72,73,73,74,73,75]
private def lb_36_0 : List Nat := [90,76,99,90,75,99,107,55,105,61,105,59,38,59,38,73,65,71,76,65,67,72,66,71,73,58,38,58,116,61,49,57,116,61,105,59,38,59,38,99,122,107,58,38,58,116,61,49,61,105,59,38,59,38,73,65,65,71,73,71]
private def lb_36_1 : List Nat := [72,66,72,65,73,65,99,122,107,42,59,58,38,58,116,61,105,59,38,59,38,67,71,73,65,73,71,72,66,72,65,73,71,72,66,72,65,99,90,68,55,104,42,70,55,36,42,61,43,37,55,114,55,114,79,99,111,58,38,39]
private def lb_36_2 : List Nat := [70,39,70,58,116,59,38,59,38,72,76,72,65,73,67,72,66,71,67,57,114,58,38,58,116,99,122,111,58,38,58,116,57,114,59,38,59,38,72,76,72,73,72,66,72,73,99,122,111,71,47,58,38,57,114,59,38,59,38,72]
private def lb_36_3 : List Nat := [73,65,71,72,66,72,73,57,114,58,116,58,116,59,38,59,38,72,76,72,73,72,65,99,33,36,65,36,44,63,45,83,51,54,123,68,71,48,55,72,66,72,73,99,75,58,115,58,116,99,122,107,58,38,58,116,43,37,59,38]
private def lb_36_4 : List Nat := [59,38,72,76,67,65,72,66,71,73,99,122,107,58,115,58,38,58,116,40,80,40,36,72,76,66,71,73,71,66,73,59,38,59,38,72,76,99,122,107,58,115,58,38,58,116,40,80,40,36,59,38,59,38,72,76,66,71,73,71]
private def lb_36_5 : List Nat := [72,66,66,73,99,122,107,58,115,58,38,58,116,42,58,59,38,59,38,72,76,67,71,73,71,72,66,67,68,73,71,72,66,99,122,107,58,115,58,38,58,116,51,91,52,80,51,91,59,38,59,38,72,76,70,73,70,68,73,71]
private def lb_36_6 : List Nat := [72,66,42,69,42,58,37,48,37,48,67,71,65,71,65,66,99,75,99,111,71,59,71,48,70,81,71,93,70,81,71,48,71,48,62,47,62,47,73,72,76,65,73,66,76,67,73,66,58,116,99,111,71,59,71,48,70,81,71,93]
private def lb_36_7 : List Nat := [70,81,71,48,71,48,62,47,62,47,73,72,76,65,73,71,76,67,73,66,99,111,71,59,71,48,70,81,62,48,70,81,71,48,70,81,62,47,62,47,73,72,76,65,73,71,76,67,73,66,59,38,59,38,58,116,99,122,111,71]
private def lb_36_8 : List Nat := [59,71,48,70,81,62,115,70,81,71,48,61,114,62,47,62,47,61,104,73,72,76,65,73,71,76,67,73,66,99,122,111,71,59,71,48,70,81,62,115,70,81,71,48,70,81,62,47,62,47,71,48,73,72,76,65,73,71,76,67]
private def lb_36_9 : List Nat := [73,66,99,107,67,71,67,71,73,71,72,66,67,76,73,71,72,66,99,107,70,76,70,73,70,76,73,71,72,66]
private def lf_36 : LTree := LTree.leaf (List.append lh_36_0 lh_36_1) (List.append (List.append (List.append lb_36_0 lb_36_1) (List.append lb_36_2 (List.append lb_36_3 lb_36_4))) (List.append (List.append lb_36_5 lb_36_6) (List.append lb_36_7 (List.append lb_36_8 lb_36_9))))
private def lh_37_0 : List Nat := [76,36,43,103,36,98,109,39,41,83,41,57,90,43,74,57,50,63,108,124,65,67,65,68,65,69,65,70,65,72,65,74,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,67,74,68,71,68,74,69,71]
private def lh_37_1 : List Nat := [70,71]
private def lb_37_0 : List Nat := [73,58,38,99,69,39,69,39,70,40,48,40,36,69,74,36,59,99,35,36,61,99,35,36,62,98,76,99,78,99,33,36,60,36,44,63,45,83,51,54,123,118,65,80,75,55,36,36,59,40,36,66,71,65,67,71,67,99,33,36]
private def lb_37_1 : List Nat := [61,36,44,63,45,83,51,54,123,118,65,80,75,65,67,99,33,36,62,36,44,63,45,83,51,54,123,41,63,56,100,71,67,99,90,68,55,104,42,70,99,35,36,63,42,60,43,37,68,69,99,35,36,64,40,69,40,36,40,36]
private def lb_37_2 : List Nat := [40,36,69,35,36,67,99,76,99,90,68,42,70,99,33,36,41,36,44,88,47,100,55,61,105,90,43,37,35,36,68,42,69,99,35,36,69,65,71,65,66,99,35,36,70,99,90,68,55,104,42,70,99,33,36,63,36,44,63,45]
private def lb_37_3 : List Nat := [83,51,54,123,79,42,61,43,37,68,69,99,33,36,64,36,44,63,45,83,51,54,123,66,67,105,51,40,80,40,36,40,36,40,36,40,36,69,33,36,67,36,44,63,45,83,51,54,123,66,66,105,100,99,68,42,70,99,75,58]
private def lb_37_4 : List Nat := [115,58,38,61,114,99,122,107,58,38,43,37,72,76,67,65,72,66,67,76,99,122,107,58,115,58,38,61,114,40,80,40,36,72,76,66,71,73,71,66,72,72,76,99,122,107,58,115,58,38,61,114,40,80,40,36,72,76,66,71]
private def lb_37_5 : List Nat := [73,71,72,66,66,72,99,122,107,58,115,58,38,61,114,42,58,72,76,67,71,73,71,72,66,67,76,73,71,72,66,99,122,107,58,115,58,38,61,114,52,91,52,69,52,69,72,76,70,72,70,76,73,71,72,66,35,36,71,72]
private def lb_37_6 : List Nat := [66,99,69,39,69,40,48,40,48,40,36,39,70,69,35,36,72]
private def lf_37 : LTree := LTree.leaf (List.append lh_37_0 lh_37_1) (List.append (List.append lb_37_0 (List.append lb_37_1 lb_37_2)) (List.append (List.append lb_37_3 lb_37_4) (List.append lb_37_5 lb_37_6)))
private def lf_38 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,90,43,73,123,46,40,102,46,64,42,50,58,93,57,65,49,59,113,84,124] : List Nat) ([111,70,93,70,70,71,48,77,93,70,93,70,70,71,48,70,70,76,66,69,75,74,65,78,67,97,69,75,66,65,67,68] : List Nat)
private def lb_39_0 : List Nat := [73,59,38,99,76,68,36,39,69,39,70,40,48,40,36,40,36,75,72,66,71,66,71,99,90,75,99,77,70,81,70,70,71,48,70,70,70,81,70,70,71,48,76,66,99,110,55,36,36,59,69,74,69,74,65,67,71,67,76,66]
private def lb_39_1 : List Nat := [74,71,74,65,40,48,40,36,58,38,99,109,70,93,70,70,71,48,70,70,70,93,70,70,71,48,71,48,76,66,74,78,74,65,74,71,74,65,66,71,73,71,99,109,70,93,70,70,71,48,70,70,70,93,70,70,71,48,76,66]
private def lb_39_2 : List Nat := [69,75,74,65,78,67,78,67,72,65,66,65,58,38,56,38,75,66,71,74,99,90,75,58,115,99,109,59,36,59,36,59,38,57,114,58,38,72,73,65,71,65,74,65,74,40,91,40,36,58,38,72,77,66,71,73,71,99,90,76]
private def lb_39_3 : List Nat := [77,81,77,93,99,109,59,36,59,36,59,36,57,114,59,80,59,38,72,73,65,71,72,75,65,74,76,104,76,104,77,81,78,67,66,71,78,67,99,90,77,59,36,59,36,99,35,36,74,57,114,59,80,59,38,59,36,72,73,65]
private def lb_39_4 : List Nat := [71,72,75,99,122,111,70,93,70,70,71,48,97,69,75,66,65,67,68,77,70,93,70,70,71,48,70,70,77,93,76,66,69,75,74,65,78,67,97,76,75,73,66,72,77,99,122,109,59,36,59,36,37,69,57,114,59,80,59,38]
private def lb_39_5 : List Nat := [59,36,72,73,65,71,72,75,97,72,73,71,74,78,76,99,109,59,36,59,36,37,58,57,114,58,38,59,38,72,73,65,71,65,74,72,75,71,74,99,90,76,68,36,39,69,40,48,40,48,40,36,40,36,39,70,75,72,66,71]
private def lb_39_6 : List Nat := [66,71,99,90,69,65,37,64,114,64,114,65,47,65,48,65,47,65,36,64,47,90,77,42,71,37,48,99,90,75,58,115,58,116,40,91,40,36,58,38,99,33,36,74,36,44,63,45,83,51,54,123,39,64,80,71,72,77,66,71]
private def lb_39_7 : List Nat := [73,71,99,33,36,74,36,44,63,45,83,51,54,123,39,64,88,43,66,73,37,69,36,59,42,69,37,69,37,69,67,71,65,71,65,74,99,90,78,70,93,70,70,71,48,65,47,70,93,70,70,71,48,70,70,65,47,76,66,99]
private def lb_39_8 : List Nat := [122,112,74,70,74,59,62,47,62,48,73,93,74,59,73,93,73,93,73,93,97,77,65,72,75,66,78,76,74,59,73,72,77,65,73,71,77,67,97,77,65,72,75,66,78,74,65,74,71,99,112,74,70,74,59,62,47,87,48,73]
private def lb_39_9 : List Nat := [93,74,59,73,93,73,93,53,38,73,72,77,65,73,71,77,67,70,78,66,73]
private def lf_39 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,41,57,90,43,74,59,50,58,117,57,77,100,124] : List Nat) (List.append (List.append (List.append lb_39_0 lb_39_1) (List.append lb_39_2 (List.append lb_39_3 lb_39_4))) (List.append (List.append lb_39_5 lb_39_6) (List.append lb_39_7 (List.append lb_39_8 lb_39_9))))
private def lf_40 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,61,41,49,117,41,72,125,43,74,60,48,72,96,57,72,111,124] : List Nat) ([105,55,115,55,115,56,48,56,49,76,66,71,74,66,67,66,74,66,74] : List Nat)
private def lf_41 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,61,41,49,117,41,72,125,43,74,36,44,47,101,46,56,48,48,111,117,50,58,98,57,72,111,64,72,93,69,51,43,124] : List Nat) ([122,111,58,36,57,114,59,36,58,116,58,36,57,114,58,116,57,114,58,36,59,36,97,72,76,71,73,70,78,77,57,116,60,36,72,76,72,73,72,65,97,72,76,71,73,70,78,72,73] : List Nat)
private def lf_42 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,43,121,44,46,48,98,50,58,90,57,72,111,124] : List Nat) ([122,107,59,38,58,38,58,38,58,38,58,38,61,114,61,114,67,71,73,71,65,74,72,66] : List Nat)
private def lf_43 : LTree := LTree.leaf ([82,36,43,103,36,98,89,38,107,55,39,56,116,41,57,90,41,112,94,43,121,44,46,48,76,48,64,125,55,64,77,57,80,112,60,51,112,124] : List Nat) ([122,109,39,80,87,37,40,103,40,36,86,115,86,115,40,36,39,69,81,67,66,71,81,67,97,76,65,72,78,67,75,97,81,67,68,73,71,74] : List Nat)
private def lb_44_0 : List Nat := [90,75,57,115,59,38,58,38,61,49,57,116,57,115,57,115,58,38,59,82,72,78,72,78,99,90,75,57,115,59,38,58,38,57,115,57,115,58,38,59,82,72,78,72,78,72,65,99,35,36,79,72,66,72,65,99,90,75,57,115]
private def lb_44_1 : List Nat := [59,38,58,38,61,49,57,116,57,115,57,115,59,82,72,78,72,78,99,33,36,79,36,44,63,45,83,51,54,123,39,64,72,117,72,63,91,72,65,72,66,72,66]
private def lf_44 : LTree := LTree.leaf ([80,36,43,103,36,98,89,38,107,55,39,56,116,41,57,90,43,73,125,44,40,40,48,64,125,55,64,77,57,85,71,124] : List Nat) (List.append lb_44_0 lb_44_1)
private def lf_45 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,43,121,44,46,48,98,50,58,94,57,72,111,124] : List Nat) ([78,99,35,36,80,59,38,58,38,57,114,57,114,58,38,36,114,72,73,65,71,65,74,72,66] : List Nat)
private def lb_46_0 : List Nat := [73,55,115,58,38,99,35,36,78,58,38,99,35,36,81,98,78,99,80,99,33,36,80,36,44,63,45,83,51,54,123,39,64,88,43,55,115,37,48,37,70,36,114,36,114,65,71,66,74,71,74,99,33,36,78,36,44,63,45,83]
private def lb_46_1 : List Nat := [51,54,125,81,64,73,37,99,33,36,81,36,44,63,45,83,51,54,123,39,64,88,43,66,74,71,74]
private def lf_46 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,43,121,44,46,48,98,50,58,118,57,85,71,124] : List Nat) (List.append lb_46_0 lb_46_1)
private def lf_47 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,45,82,93,46,56,46,50,58,118,57,81,47,64,83,120,124] : List Nat) ([110,73,81,74,59,40,116,73,81,74,59,40,36,77,66,66,71,66,71,66,77] : List Nat)
private def lf_48 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,46,48,73,46,64,42,50,58,118,57,81,47,66,108,96,124] : List Nat) ([111,73,94,73,82,74,60,73,94,73,82,74,60,71,69,77,66,69,74,76,65,76,71,78,74] : List Nat)
private def lf_49 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,44,55,51,46,48,73,46,64,42,48,96,84,50,58,90,57,72,111,62,48,61,66,116,67,124] : List Nat) ([122,107,59,38,59,38,58,38,58,38,58,38,58,38,37,80,58,38,61,114,61,114,37,80,67,71,73,71,65,74,65,74] : List Nat)
private def lf_50 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,44,55,51,46,48,73,46,64,42,48,96,84,50,58,64,55,87,81,57,81,47,62,64,57,124] : List Nat) ([122,107,59,38,59,38,58,38,58,38,58,38,58,38,56,59,58,38,56,59,72,81,67,65,71,74,71,74] : List Nat)
private def lf_51 : LTree := LTree.leaf ([85,36,43,103,36,98,109,39,41,61,39,119,67,41,57,90,43,74,38,44,63,44,46,56,46,48,72,77,48,119,104,55,87,81,57,80,116,62,48,61,66,116,67,124] : List Nat) ([122,107,58,115,59,38,59,38,41,47,40,36,58,38,58,38,40,105,58,38,61,114,41,38,72,81,66,71,73,71,66,76,66,76] : List Nat)
private def lf_52 : LTree := LTree.leaf ([85,36,43,103,36,98,109,39,41,61,41,49,117,41,73,43,43,74,38,44,63,44,46,56,46,48,72,77,48,119,104,55,87,81,57,80,116,62,48,61,66,116,67,124] : List Nat) ([122,107,58,115,59,38,59,38,58,38,58,38,58,38,58,38,97,72,81,65,74,78,70,77,58,38,61,114,97,72,81,65,74,80,69,77,72,81,67,71,73,71,97,72,81,65,74,78,70,97,72,81,65,74,80,69] : List Nat)
private def lf_53 : LTree := LTree.leaf ([85,36,43,103,36,98,96,38,107,55,39,56,116,41,57,90,43,74,38,44,63,44,46,56,46,48,72,77,48,119,104,55,111,85,57,80,111,62,48,61,66,116,67,124] : List Nat) ([122,107,50,69,59,38,59,38,61,49,57,116,58,38,58,38,58,38,61,114,61,114,50,70,69,74,73,65,97,69,70,78,74,71,84,73,71,69,76] : List Nat)
private def lb_54_0 : List Nat := [90,75,99,122,107,64,104,64,93,65,104,36,116,36,116,66,37,73,65,71,84,65,67,74,80,74,78,59,38,59,38,61,49,57,116,58,38,58,38,58,38,58,38,99,35,36,89,58,38,61,114,61,114,99,33,36,89,36,44,63]
private def lb_54_1 : List Nat := [47,100,55,54,123,39,64,89,73,73,111,87,99,122,107,59,38,59,38,61,49,58,38,58,38,58,38,58,38,37,80,58,38,61,114,61,114,37,80,73,65,65,71,73,71,65,74,65,74,73,65,99,122,107,42,59,59,38,59,38]
private def lb_54_2 : List Nat := [58,38,58,38,58,38,58,38,97,67,84,71,74,78,70,77,58,38,61,114,61,114,97,67,84,71,74,80,69,77,67,71,73,65,73,71,97,67,84,71,74,78,70,97,67,84,71,74,80,69,73,71,99,33,36,89,36,44,63,45]
private def lb_54_3 : List Nat := [83,51,54,123,39,64,74,96,73,112,104,99,33,36,89,36,44,63,47,100,55,54,123,39,64,90,37,73,111,87]
private def lf_54 : LTree := LTree.leaf ([85,36,43,103,36,98,96,38,107,55,39,56,116,41,57,90,43,74,38,44,63,44,46,56,46,48,72,77,48,119,104,55,111,85,57,81,47,62,64,57,124] : List Nat) (List.append (List.append lb_54_0 lb_54_1) (List.append lb_54_2 lb_54_3))
private def lh_55_0 : List Nat := [84,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,44,55,51,46,48,73,46,64,42,48,96,84,50,58,118,57,81,47,62,64,57,124,65,67,65,68,65,69,65,70,65,72,65,74,65,76,65,77,65,78,65,80,66,67]
private def lh_55_1 : List Nat := [66,68,66,69,66,70,66,72,66,73,66,77,66,78,66,80,67,68,67,69,67,70,67,71,67,74,67,76,67,77,67,78,67,80,68,69,68,70,68,71,68,73,68,74,68,75,68,76,68,77,68,78,68,79,68,80,69,70,69,71]
private def lh_55_2 : List Nat := [69,72,69,73,69,74,69,75,69,76,69,80,70,71,70,72,70,73,70,74,70,75,70,76,70,78,70,79,70,81,70,82,71,74,71,76,71,78,71,80,72,74,72,76,72,78,72,80,73,74,73,76,73,78,73,80,74,75,74,78]
private def lh_55_3 : List Nat := [74,80,75,76,75,78,75,80,76,77,77,78,78,79]
private def lb_55_0 : List Nat := [90,73,41,38,40,105,99,35,36,85,40,105,39,105,40,105,39,94,99,75,58,115,99,35,36,86,58,38,97,72,81,65,74,78,70,77,61,114,97,72,81,65,74,80,69,77,72,81,99,35,36,87,99,35,36,88,73,71,97,72]
private def lb_55_1 : List Nat := [81,65,74,78,70,97,72,81,65,74,80,69,98,81,41,38,99,35,36,90,99,33,36,85,36,44,63,45,83,51,55,36,98,64,72,116,73,112,110,99,75,58,115,99,33,36,86,36,44,63,45,83,51,54,123,39,64,72,116,80]
private def lb_55_2 : List Nat := [87,65,58,38,97,72,84,65,74,78,70,77,61,114,61,114,97,72,84,65,74,80,69,77,72,84,99,33,36,87,36,44,63,45,83,51,54,123,39,64,72,116,80,87,60,99,33,36,88,36,44,63,45,83,51,54,123,39,64,72]
private def lb_55_3 : List Nat := [116,80,87,60,73,71,97,72,84,65,74,78,70,97,72,84,65,74,80,69,66,76,66,76]
private def lf_55 : LTree := LTree.leaf (List.append (List.append lh_55_0 lh_55_1) (List.append lh_55_2 lh_55_3)) (List.append (List.append lb_55_0 lb_55_1) (List.append lb_55_2 lb_55_3))
private def lf_56 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,46,48,73,46,64,45,50,58,118,57,81,47,64,80,61,124] : List Nat) ([111,73,93,73,81,74,59,75,48,73,93,73,81,74,59,65,47,77,66,69,76,74,65,74,71,74,78] : List Nat)
private def lf_57 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,46,48,73,46,64,63,57,72,111,62,48,86,124] : List Nat) ([78,73,81,74,59,99,33,36,84,36,44,63,45,83,51,55,49,69,66,89,41,73,81,74,59,40,36,77,66,66,71,66,71,66,77,99,35,36,93] : List Nat)
private def lh_58_0 : List Nat := [84,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,44,55,51,46,48,73,46,64,43,48,96,84,50,58,118,57,80,85,62,48,87,124,65,67,65,68,65,69,65,70,65,72,65,74,65,76,65,77,65,78,65,80,66,67]
private def lh_58_1 : List Nat := [66,68,66,69,66,70,66,72,66,73,66,77,66,78,66,80,67,68,67,69,67,70,67,71,67,74,67,76,67,77,67,78,67,80,68,69,68,70,68,71,68,73,68,74,68,75,68,76,68,77,68,78,68,79,68,80,69,70,69,71]
private def lh_58_2 : List Nat := [69,72,69,73,69,74,69,75,69,76,69,80,70,71,70,72,70,73,70,74,70,75,70,76,70,77,70,79,70,81,70,82,71,74,71,76,71,77,71,80,72,74,72,76,72,77,72,80,73,74,73,76,73,77,73,80,74,75,75,76]
private def lh_58_3 : List Nat := [75,77,76,77,77,78,77,79]
private def lb_58_0 : List Nat := [90,73,39,105,39,94,99,33,36,85,36,44,63,45,83,51,55,49,69,66,88,120,73,112,110,40,105,41,38,40,105,40,105,99,75,58,115,99,33,36,86,36,44,63,45,83,51,55,49,69,66,88,120,73,112,110,58,38,97,72]
private def lb_58_1 : List Nat := [81,65,74,78,80,77,58,38,61,114,97,72,81,65,74,78,77,80,72,81,99,33,36,87,36,44,63,45,83,51,55,49,69,66,88,120,73,112,104,99,33,36,88,36,44,63,45,83,51,55,49,69,66,88,120,73,112,104,73,71]
private def lb_58_2 : List Nat := [97,72,81,65,74,78,80,97,72,81,65,74,78,77,98,81,40,105,99,33,36,90,36,44,63,45,83,51,55,49,69,66,88,120,73,112,104,99,33,36,85,36,44,63,45,83,51,55,52,39,66,88,120,73,112,110,99,75,58,115]
private def lb_58_3 : List Nat := [99,33,36,86,36,44,63,45,83,51,55,49,69,66,88,120,80,87,65,58,38,97,72,84,65,74,78,80,77,58,38,61,114,61,114,97,72,84,65,74,78,77,80,72,84,99,33,36,87,36,44,63,45,83,51,55,49,69,66,88]
private def lb_58_4 : List Nat := [120,80,87,60,99,33,36,88,36,44,63,45,83,51,55,49,69,66,88,120,80,87,60,73,71,97,72,84,65,74,78,80,97,72,84,65,74,78,77,66,76,66,76]
private def lf_58 : LTree := LTree.leaf (List.append (List.append lh_58_0 lh_58_1) (List.append lh_58_2 lh_58_3)) (List.append (List.append lb_58_0 lb_58_1) (List.append lb_58_2 (List.append lb_58_3 lb_58_4)))
private def lh_59_0 : List Nat := [80,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,46,48,73,46,64,63,57,72,111,62,52,83,124,65,67,65,68,65,69,65,70,65,72,65,74,65,76,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67]
private def lh_59_1 : List Nat := [70,67,71,67,74,67,76,68,69,68,71,68,74,68,76,69,70,69,71,69,72,69,73,69,74,69,75,69,76,70,71,70,74,70,76,71,74,71,76,72,74,72,76,73,74,73,76,74,75,75,76,76,77]
private def lb_59_0 : List Nat := [77,76,93,77,70,99,78,73,82,74,60,73,82,74,60,40,36,99,35,36,84,77,66,66,71,66,71,99,33,36,84,36,44,63,45,83,51,54,123,39,64,73,63,99,80,74,114,73,82,74,60,74,114,73,82,74,60,71,69,99]
private def lb_59_1 : List Nat := [68,55,114,56,59,68,90,70,48,93,64,114,64,114,48,93,48,93,48,93,65,47,65,36,65,36,35,36,91,77,66,77,78,76,65,76,71,76,74,76,93,77,70,40,36,99,35,36,94,78,66,66,71,66,71,99,33,36,94,36]
private def lb_59_2 : List Nat := [44,63,45,83,51,54,123,39,64,73,63,99,78,73,81,74,59,99,80,77,103,76,94,77,71,77,103,76,94,77,71,99,68,55,114,56,59,68,90,70,48,91,71,47,71,47,48,91,48,91,48,91,71,69,71,58,71,58,35,36]
private def lb_59_3 : List Nat := [95,65,47,78,66,78,77,74,65,74,71,74,76,73,81,74,59,40,36,99,33,36,93,36,44,63,45,83,51,55,49,69,66,88,120,77,66,66,71,66,71,99,33,36,93,36,44,63,45,83,51,55,49,69,66,89,83,66,77]
private def lf_59 : LTree := LTree.leaf (List.append lh_59_0 lh_59_1) (List.append (List.append lb_59_0 lb_59_1) (List.append lb_59_2 lb_59_3))
private def lf_60 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,44,39,106,46,48,100,50,58,90,57,72,111,62,52,83,124] : List Nat) ([122,107,59,38,59,60,58,38,58,38,58,38,58,38,61,114,61,114,67,71,73,71,65,74,65,76] : List Nat)
private def lf_61 : LTree := LTree.leaf ([83,36,43,103,36,98,90,38,107,55,39,56,116,41,57,90,41,120,65,44,39,106,46,48,77,48,80,67,55,72,49,57,80,113,60,55,59,124] : List Nat) ([122,109,39,80,90,48,97,82,67,68,73,71,74,76,40,114,40,36,90,37,90,37,40,36,39,69,82,67,66,71,82,67,97,76,65,72,79,67,75,97,82,67,68,65,66,76] : List Nat)
private def lb_62_0 : List Nat := [90,77,39,80,87,37,97,81,67,68,73,71,74,76,40,114,40,36,86,115,86,115,39,69,81,67,66,71,81,67,99,113,73,93,44,36,73,81,73,81,74,115,73,93,42,58,89,59,73,81,44,37,77,66,82,74,67,65,97,67]
private def lb_62_1 : List Nat := [68,73,71,76,77,77,76,97,81,67,68,65,66,76]
private def lf_62 : LTree := LTree.leaf ([82,36,43,103,36,98,90,38,107,55,39,56,116,41,57,90,43,74,36,44,47,101,46,79,75,50,58,95,57,72,111,60,47,87,124] : List Nat) (List.append lb_62_0 lb_62_1)
private def lb_63_0 : List Nat := [90,75,57,115,59,38,59,60,61,49,57,116,57,115,57,115,58,38,58,38,59,94,72,79,72,79,99,90,75,57,115,59,38,59,60,57,115,57,115,58,38,58,38,59,94,72,79,72,79,72,65,99,35,36,98,99,33,36,98,36]
private def lb_63_1 : List Nat := [44,63,47,100,55,55,49,69,66,88,120,73,114,116,72,65,99,35,36,99,99,33,36,99,36,44,63,47,100,55,55,49,69,66,88,120,74,87,67]
private def lf_63 : LTree := LTree.leaf ([81,36,43,103,36,98,90,38,107,55,39,56,116,41,57,90,43,74,36,44,47,101,48,80,67,55,72,49,57,81,47,124] : List Nat) (List.append lb_63_0 lb_63_1)
private def lf_64 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,44,39,106,46,48,100,50,58,95,57,72,111,62,52,83,124] : List Nat) ([79,99,35,36,100,59,38,59,60,57,114,57,114,58,38,58,38,36,114,72,73,65,71,65,74,65,76] : List Nat)
private def lb_65_0 : List Nat := [73,55,115,56,48,99,35,36,97,58,38,58,38,99,35,36,101,98,79,99,81,99,33,36,100,36,44,63,45,83,51,54,123,39,64,73,78,55,115,56,48,37,70,37,48,36,114,36,114,65,71,66,74,66,76,99,33,36,97,36]
private def lb_65_1 : List Nat := [44,63,45,83,51,54,125,108,64,72,116,99,33,36,101,36,44,63,45,83,51,54,123,39,64,73,78,66,74,66,76]
private def lf_65 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,61,41,49,117,41,73,57,44,39,106,46,48,100,50,58,118,57,81,47,124] : List Nat) (List.append lb_65_0 lb_65_1)
private def lh_66_0 : List Nat := [84,36,43,103,36,98,109,39,41,62,41,49,117,41,73,57,44,47,78,46,40,102,46,87,45,48,87,113,50,58,118,57,81,73,64,80,60,124,65,67,65,68,65,69,65,70,65,72,65,74,65,76,65,77,65,78,65,79,66,67]
private def lh_66_1 : List Nat := [66,68,66,69,66,70,66,72,66,73,66,76,66,78,66,79,67,68,67,69,67,70,67,71,67,74,67,76,67,77,67,78,67,79,68,69,68,70,68,71,68,73,68,74,68,75,68,76,68,77,68,78,68,79,69,70,69,71,69,72]
private def lh_66_2 : List Nat := [69,73,69,74,69,75,69,77,69,79,69,80,69,81,70,71,70,72,70,73,70,74,70,75,70,77,70,78,70,80,70,81,70,82,71,74,71,77,71,78,71,79,72,74,72,77,72,78,72,79,73,74,73,77,73,78,73,79,74,75]
private def lh_66_3 : List Nat := [74,78,74,79,75,77,75,78,75,79,76,77,76,78,76,79]
private def lb_66_0 : List Nat := [90,73,40,116,40,105,99,33,36,85,36,44,63,45,83,51,54,123,40,62,50,40,71,80,73,40,105,39,105,39,94,99,75,58,115,99,33,36,86,36,44,63,45,83,51,54,123,40,62,50,40,71,80,73,58,38,61,114,97,72]
private def lb_66_1 : List Nat := [80,65,74,70,77,78,97,72,80,65,74,69,77,79,72,80,99,33,36,87,36,44,63,45,83,51,54,123,40,62,50,40,71,80,67,99,33,36,88,36,44,63,45,83,51,54,123,40,62,50,40,71,80,67,73,71,97,72,80,65]
private def lb_66_2 : List Nat := [74,70,77,97,72,80,65,74,69,77,98,80,40,105,40,116,99,33,36,90,36,44,63,45,83,51,54,123,40,62,50,40,71,80,67,99,33,36,85,36,44,63,45,83,51,55,36,99,62,50,40,71,80,73,99,75,58,115,99,33]
private def lb_66_3 : List Nat := [36,86,36,44,63,45,83,51,54,123,40,62,50,40,80,79,94,58,38,61,114,61,114,97,72,84,65,74,70,77,78,97,72,84,65,74,69,77,79,72,84,99,33,36,87,36,44,63,45,83,51,54,123,40,62,50,40,80,79,88]
private def lb_66_4 : List Nat := [99,33,36,88,36,44,63,45,83,51,54,123,40,62,50,40,80,79,88,73,71,97,72,84,65,74,70,77,97,72,84,65,74,69,77,66,77,66,77]
private def lf_66 : LTree := LTree.leaf (List.append (List.append lh_66_0 lh_66_1) (List.append lh_66_2 lh_66_3)) (List.append (List.append lb_66_0 lb_66_1) (List.append lb_66_2 (List.append lb_66_3 lb_66_4)))
private def lf_67 : LTree := LTree.leaf ([83,36,43,103,36,98,89,38,107,55,39,64,87,41,57,90,43,74,36,44,47,100,46,79,53,48,72,75,50,58,118,57,81,47,69,58,104,124] : List Nat) ([122,105,40,106,97,71,74,70,76,81,68,72,56,59,39,94,97,72,65,74,70,76,81,79,39,81,40,83,97,72,79,69,78,77,66,97,71,74,70,76,81,68,97,72,65,74,70,76,81,66,74,66,76] : List Nat)
private def lf_68 : LTree := LTree.leaf ([83,36,43,103,36,98,89,38,107,55,39,64,87,41,57,90,43,74,36,44,47,100,46,79,53,48,72,75,50,58,118,57,81,47,73,114,116,124] : List Nat) ([122,113,70,81,71,116,70,70,71,48,70,70,70,81,70,70,71,48,71,71,70,82,97,69,78,77,66,65,67,72,97,69,78,77,66,65,67,72,76,66,76,65,76,65,97,69,78,77,66,65,67,76,66] : List Nat)
private def lf_69 : LTree := LTree.leaf ([84,36,43,103,36,98,89,38,107,55,39,64,87,41,57,90,43,74,36,44,47,100,46,79,53,48,119,104,57,72,111,62,48,90,67,47,40,124] : List Nat) ([122,105,40,106,40,105,97,71,74,83,76,81,68,72,56,59,39,94,97,72,65,74,83,76,81,79,39,81,40,83,97,72,79,69,78,77,66,97,71,74,83,76,81,68,97,72,65,74,83,76,81,66,74,66,77] : List Nat)
private def lf_70 : LTree := LTree.leaf ([84,36,43,103,36,98,89,38,107,55,39,64,87,41,57,90,43,74,36,44,47,100,46,79,53,48,119,104,57,72,111,62,48,90,67,47,94,124] : List Nat) ([122,113,70,81,71,116,70,70,71,48,71,115,70,81,70,70,71,48,71,71,70,82,97,69,78,77,66,65,67,72,97,69,78,77,66,65,67,72,70,70,76,66,76,65,76,65,97,69,78,77,66,65,67,76,77] : List Nat)
private def lh_71_0 : List Nat := [83,36,43,103,36,98,89,38,107,55,39,64,87,41,57,90,43,74,36,44,47,100,46,79,53,50,58,118,57,81,47,124,65,67,65,68,65,69,65,70,65,72,65,74,65,76,66,67,66,68,66,69,66,70,66,72,66,73,66,76]
private def lh_71_1 : List Nat := [67,68,67,69,67,70,67,71,67,74,67,76,68,69,68,70,68,71,68,73,68,74,68,75,68,76,68,77,68,78,69,70,69,71,69,72,69,73,69,74,69,75,69,77,69,78,69,79,69,80,70,71,70,74,70,76,71,74,71,76]
private def lh_71_2 : List Nat := [72,74,72,76,73,74,73,76,74,75,75,76,76,77]
private def lb_71_0 : List Nat := [90,77,64,48,55,36,99,90,78,64,114,55,115,99,81,70,81,71,116,70,70,71,48,70,70,70,81,70,70,71,48,71,71,99,122,113,70,70,71,48,70,81,70,70,71,48,71,71,65,36,65,36,76,66,76,65,76,65,74,71]
private def lb_71_1 : List Nat := [76,66,70,82,99,35,36,104,98,79,99,35,36,105,76,66,76,65,76,65,99,33,36,104,36,44,63,45,83,51,54,123,39,64,74,42,73,114,116,99,33,36,105,36,44,63,45,83,51,54,123,39,64,72,116,73,122,87,76,66]
private def lb_71_2 : List Nat := [65,36,65,47,65,36,65,36,74,66,74,65,74,71,71,74,40,36,36,116,36,116,56,47,56,47,66,71,65,67,71,78,99,90,78,64,114,55,115,56,59,65,36,65,47,65,36,65,36,99,90,81,70,81,71,116,70,70,71,48]
private def lb_71_3 : List Nat := [71,115,70,81,70,70,71,48,71,71,99,122,113,70,70,71,48,71,115,70,81,70,70,71,48,71,71,65,36,65,36,76,66,76,65,76,65,74,71,76,77,70,82,99,35,36,106,98,79,99,35,36,107,70,70,76,66,76,65,76]
private def lb_71_4 : List Nat := [65,99,33,36,106,36,44,63,45,83,51,54,123,39,64,74,68,73,112,110,99,33,36,107,36,44,63,45,83,51,54,123,39,64,72,116,74,39,53,76,77,74,66,74,65,74,71,66,77]
private def lf_71 : LTree := LTree.leaf (List.append lh_71_0 (List.append lh_71_1 lh_71_2)) (List.append (List.append lb_71_0 lb_71_1) (List.append lb_71_2 (List.append lb_71_3 lb_71_4)))
private def lf_72 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,62,39,87,91,41,57,90,43,74,59,46,56,46,48,72,96,57,72,111,60,39,116,66,116,67,124] : List Nat) ([122,107,77,103,58,38,40,48,40,36,58,38,40,105,78,74,66,71,73,71,66,76,72,66] : List Nat)
private def lf_73 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,62,39,87,91,41,57,90,43,74,59,46,56,46,48,104,71,57,72,111,60,39,116,64,96,94,124] : List Nat) ([122,107,77,103,59,71,40,48,40,36,58,38,40,105,58,38,78,74,66,71,73,71,66,76,66,77] : List Nat)
private def lf_74 : LTree := LTree.leaf ([85,36,43,103,36,98,109,39,41,62,41,49,117,41,73,57,44,55,51,46,40,102,46,64,45,48,119,89,50,58,90,57,72,111,62,48,87,66,116,67,124] : List Nat) ([122,107,59,38,59,71,58,38,58,38,58,38,59,38,37,69,58,38,61,114,61,114,37,114,37,114,67,71,73,71,65,74,65,77] : List Nat)
private def lf_75 : LTree := LTree.leaf ([85,36,43,103,36,98,109,39,41,62,41,49,117,41,73,57,44,55,51,46,40,102,46,64,45,48,119,89,50,58,64,55,87,81,57,81,47,64,87,122,124] : List Nat) ([122,107,59,38,59,71,58,38,58,38,58,38,59,38,56,48,58,38,56,93,56,93,72,81,67,65,71,74,71,77] : List Nat)
private def lf_76 : LTree := LTree.leaf ([86,36,43,103,36,98,109,39,41,62,40,38,39,41,57,90,43,74,38,44,63,43,46,56,46,48,96,84,49,38,75,55,87,81,57,80,117,62,48,87,66,116,67,124] : List Nat) ([122,107,58,115,59,38,59,71,41,47,40,36,58,38,59,38,40,105,58,38,61,114,41,38,41,38,72,81,66,71,73,71,66,76,66,77] : List Nat)
private def lb_77_0 : List Nat := [122,107,58,115,59,38,59,71,58,38,58,38,58,38,59,38,97,72,81,65,66,77,78,76,58,38,61,114,97,72,81,65,77,76,78,80,97,72,81,65,77,76,78,80,72,81,67,71,73,71,97,72,81,65,66,77,78,97,72,81]
private def lb_77_1 : List Nat := [65,77,76,78]
private def lf_77 : LTree := LTree.leaf ([86,36,43,103,36,98,109,39,41,62,41,49,117,41,73,44,43,74,38,44,63,43,46,56,46,48,96,84,49,38,75,55,87,81,57,80,117,62,48,87,66,116,67,124] : List Nat) (List.append lb_77_0 lb_77_1)
private def lb_78_0 : List Nat := [122,113,46,69,57,114,59,38,59,71,57,116,57,114,58,116,58,38,57,114,59,38,97,72,73,65,66,77,78,76,58,38,97,72,73,71,77,76,78,80,97,72,73,71,77,76,78,80,57,116,72,73,72,73,72,65,97,72,73,65]
private def lb_78_1 : List Nat := [66,77,78,97,72,73,71,77,76,78]
private def lf_78 : LTree := LTree.leaf ([86,36,43,103,36,98,97,38,107,55,39,64,87,41,57,90,43,74,38,44,63,43,46,56,46,48,96,84,49,38,75,55,119,57,57,81,47,64,87,122,73,114,116,124] : List Nat) (List.append lb_78_0 lb_78_1)
private def lh_79_0 : List Nat := [85,36,43,103,36,98,109,39,41,62,41,49,117,41,73,57,44,55,51,46,40,102,46,64,45,48,119,89,50,58,118,57,81,47,64,87,122,124,65,67,65,68,65,69,65,70,65,72,65,74,65,76,65,77,65,78,66,67,66,68]
private def lh_79_1 : List Nat := [66,69,66,70,66,72,66,73,66,76,66,78,67,68,67,69,67,70,67,71,67,74,67,76,67,77,67,78,68,69,68,70,68,71,68,73,68,74,68,75,68,76,68,77,68,78,68,79,68,80,69,70,69,71,69,72,69,73,69,74]
private def lh_79_2 : List Nat := [69,75,69,77,70,71,70,72,70,73,70,74,70,75,70,76,70,77,70,78,70,79,70,81,70,82,71,74,71,76,71,77,71,78,72,74,72,76,72,77,72,78,73,74,73,76,73,77,73,78,74,75,74,78,75,76,75,77,75,78]
private def lh_79_3 : List Nat := [76,77,77,78,77,79,78,79]
private def lb_79_0 : List Nat := [90,73,41,38,40,105,99,35,36,111,41,38,40,83,40,105,39,94,99,75,58,115,99,35,36,112,97,72,81,65,66,77,78,76,58,38,61,114,97,72,81,65,77,76,78,80,97,72,81,65,77,76,78,80,72,81,99,35,36,113]
private def lb_79_1 : List Nat := [99,35,36,114,73,71,97,72,81,65,66,77,78,97,72,81,65,77,76,78,98,81,41,38,41,38,99,90,81,99,122,113,41,38,40,105,58,116,41,38,40,83,40,105,39,94,103,70,41,38,41,38,72,73,72,65,85,67,66,76]
private def lb_79_2 : List Nat := [66,77,57,114,59,38,59,71,99,122,113,59,38,59,71,57,114,58,38,57,114,59,38,56,48,58,38,56,93,56,93,57,116,72,73,72,73,71,74,71,77,57,116,57,114,58,116,58,38,57,114,59,38,97,72,73,65,66,77,78]
private def lb_79_3 : List Nat := [76,58,38,99,35,36,115,97,72,73,71,77,76,78,80,97,72,73,71,77,76,78,80,57,116,72,73,72,73,72,65,99,33,36,115,36,44,63,45,83,51,54,123,39,64,72,116,74,54,79,83,95,59,97,72,73,65,66,77,78]
private def lb_79_4 : List Nat := [97,72,73,71,77,76,78,99,33,36,111,36,44,63,45,83,51,55,36,125,64,72,116,73,112,104,99,75,58,115,99,33,36,112,36,44,63,45,83,51,54,123,39,64,72,116,82,111,125,97,72,85,65,66,77,78,76,58,38,61]
private def lb_79_5 : List Nat := [114,61,114,97,72,85,65,77,76,78,80,97,72,85,65,77,76,78,80,72,85,99,33,36,113,36,44,63,45,83,51,54,123,39,64,72,116,82,111,125,85,118,125,99,33,36,114,36,44,63,45,83,51,54,123,39,64,72,116,82]
private def lb_79_6 : List Nat := [111,125,85,118,125,73,71,97,72,85,65,66,77,78,97,72,85,65,77,76,78,66,76,66,77]
private def lf_79 : LTree := LTree.leaf (List.append (List.append lh_79_0 lh_79_1) (List.append lh_79_2 lh_79_3)) (List.append (List.append lb_79_0 (List.append lb_79_1 lb_79_2)) (List.append (List.append lb_79_3 lb_79_4) (List.append lb_79_5 lb_79_6)))
private def lh_80_0 : List Nat := [80,36,43,103,36,98,109,39,41,62,41,49,117,41,73,57,46,40,102,46,64,63,57,72,111,62,52,83,124,65,67,65,68,65,69,65,70,65,72,65,74,65,76,66,67,66,68,66,69,66,70,66,72,66,73,66,76,67,68,67]
private def lh_80_1 : List Nat := [69,67,70,67,71,67,74,67,76,68,69,68,71,68,74,68,76,69,70,69,71,69,72,69,73,69,74,69,75,69,77,70,71,70,74,70,76,71,74,71,76,72,74,72,76,73,74,73,76,74,75,75,76,76,77]
private def lb_80_0 : List Nat := [78,70,81,70,70,71,48,99,77,99,122,105,40,83,39,94,56,59,56,60,40,83,40,105,77,66,71,74,66,67,66,76,66,76,55,36,99,68,42,70,56,48,68,90,70,64,114,39,69,40,48,40,36,40,36,40,36,40,36,82]
private def lb_80_1 : List Nat := [77,103,74,58,74,58,77,103,74,80,74,69,74,80,77,103,74,114,74,114,74,69,74,69,77,66,78,76,77,65,77,71,77,74,99,122,114,77,103,74,58,74,58,77,103,74,80,74,69,74,80,74,114,74,69,74,69,77,66,78]
private def lb_80_2 : List Nat := [76,77,65,77,71,77,74,40,36,99,33,36,94,36,44,63,45,83,51,54,123,40,62,56,96,66,71,65,67,99,112,70,70,71,48,70,70,71,48,40,36,40,105,76,66,66,71,66,71,66,76,66,76,74,69,70,81,70,70,71]
private def lb_80_3 : List Nat := [48,65,47,76,66,99,77,99,90,73,40,83,99,112,55,36,36,59,50,36,69,74,69,74,65,67,71,67,56,59,56,70,40,83,40,105,77,66,71,74,66,67,66,76,99,112,55,36,55,105,50,36,36,59,69,74,69,74,65,67]
private def lb_80_4 : List Nat := [71,73,55,36,99,80,70,70,55,36,99,35,36,109,69,74,99,33,36,109,36,44,63,45,83,51,54,125,108,64,72,116,65,67,69,74,40,36,40,84,66,71,65,67,66,78,99,80,70,70,55,36,50,36,99,35,36,110,69,74]
private def lb_80_5 : List Nat := [99,33,36,110,36,44,63,45,83,51,55,36,45,64,72,116,74,87,67,65,67,76,77,74,65,74,71,99,77,99,90,73,40,83,40,105,56,59,56,60,40,83,40,105,39,94,77,66,71,74,66,67,66,76,99,80,86,115,86,115]
private def lb_80_6 : List Nat := [86,48,86,104,87,81,86,48,50,36,86,48,70,70,69,74,81,65,69,74,81,67,99,113,84,37,84,37,36,58,37,69,89,93,37,81,90,81,80,76,65,71,82,78,97,65,71,67,74,69,80,55,36,65,104,40,36,99,33,36]
private def lb_80_7 : List Nat := [94,36,44,63,45,83,51,54,123,40,62,56,96,99,68,56,58,56,48,42,70,68,90,70,77,103,74,58,74,58,77,103,74,80,74,69,74,80,77,103,74,114,74,114,74,69,74,69,90,70,77,103,74,58,74,58,77,103,74,80]
private def lb_80_8 : List Nat := [74,69,74,80,77,103,74,114,74,114,74,69,74,69,35,36,116,66,71,65,67,99,113,70,70,71,48,40,105,70,70,71,48,40,36,40,105,76,66,66,71,66,71,66,76,74,78,74,78]
private def lf_80 : LTree := LTree.leaf (List.append lh_80_0 lh_80_1) (List.append (List.append (List.append lb_80_0 lb_80_1) (List.append lb_80_2 lb_80_3)) (List.append (List.append lb_80_4 lb_80_5) (List.append lb_80_6 (List.append lb_80_7 lb_80_8))))
private def lh_81_0 : List Nat := [84,36,43,103,36,98,109,39,41,62,41,49,117,41,73,57,44,39,106,46,40,105,46,87,47,48,104,56,50,58,118,57,80,83,62,48,88,124,65,67,65,68,65,69,65,70,65,72,65,74,65,76,65,77,65,78,65,81,66,67]
private def lh_81_1 : List Nat := [66,68,66,69,66,70,66,72,66,73,66,76,66,78,66,81,67,68,67,69,67,70,67,71,67,74,67,76,67,77,67,78,67,81,68,69,68,70,68,71,68,73,68,74,68,75,68,76,68,77,68,78,68,81,69,70,69,71,69,72]
private def lh_81_2 : List Nat := [69,73,69,74,69,75,69,77,69,78,69,79,69,80,70,71,70,72,70,73,70,74,70,75,70,76,70,77,70,79,70,80,70,82,71,74,71,76,71,77,71,78,72,74,72,76,72,77,72,78,73,74,73,76,73,77,73,78,74,75]
private def lh_81_3 : List Nat := [75,76,75,77,76,77,77,78,77,79,77,80]
private def lb_81_0 : List Nat := [90,73,39,105,39,94,99,33,36,85,36,44,63,45,83,51,55,57,41,73,65,63,69,49,37,41,49,41,49,99,75,58,115,99,33,36,86,36,44,63,45,83,51,55,57,41,73,65,63,69,49,37,58,38,61,114,58,38,97,72]
private def lb_81_1 : List Nat := [79,65,74,81,78,76,97,72,79,65,74,81,76,78,72,79,99,33,36,87,36,44,63,45,83,51,55,57,41,73,65,63,69,48,120,99,33,36,88,36,44,63,45,83,51,55,57,41,73,65,63,69,48,120,73,71,97,72,79,65]
private def lb_81_2 : List Nat := [74,81,78,97,72,79,65,74,81,76,98,79,40,105,41,49,40,105,99,33,36,90,36,44,63,45,83,51,55,57,41,73,65,63,69,48,120,99,33,36,85,36,44,63,45,83,51,55,59,100,73,65,63,69,49,37,99,75,58,115]
private def lb_81_3 : List Nat := [99,33,36,86,36,44,63,45,83,51,55,57,41,73,65,63,80,71,122,58,38,61,114,61,114,58,38,97,72,84,65,74,81,78,76,97,72,84,65,74,81,76,78,72,84,99,33,36,87,36,44,63,45,83,51,55,57,41,73,65]
private def lb_81_4 : List Nat := [63,80,71,117,99,33,36,88,36,44,63,45,83,51,55,57,41,73,65,63,80,71,117,73,71,97,72,84,65,74,81,78,97,72,84,65,74,81,76,66,77,66,76]
private def lf_81 : LTree := LTree.leaf (List.append (List.append lh_81_0 lh_81_1) (List.append lh_81_2 lh_81_3)) (List.append (List.append lb_81_0 lb_81_1) (List.append lb_81_2 (List.append lb_81_3 lb_81_4)))
private def lh_82_0 : List Nat := [78,36,43,103,36,98,109,39,41,62,41,49,117,41,73,57,46,41,59,57,72,111,124,65,67,65,68,65,69,65,70,65,72,65,74,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,67,74,68,71,68]
private def lh_82_1 : List Nat := [74,69,71,69,74,70,71,70,74,71,74,72,74,73,74,74,75]
private def lb_82_0 : List Nat := [76,74,58,39,69,99,77,99,33,36,76,36,44,63,45,83,51,54,123,40,63,56,100,55,36,40,36,66,71,65,67,99,78,70,71,71,49,70,71,71,49,40,36,76,66,66,71,66,71,99,33,36,84,36,44,63,45,83,51,54]
private def lb_82_1 : List Nat := [123,40,62,49,61,99,79,71,114,70,71,71,49,71,114,70,71,71,49,74,80,99,68,55,114,55,114,68,90,69,51,104,64,114,64,114,51,104,51,104,51,104,65,47,65,36,65,36,90,70,48,93,64,114,64,114,48,93,48,93]
private def lb_82_2 : List Nat := [48,93,65,47,65,36,65,36,35,36,103,76,66,76,78,77,65,77,71,77,74,98,69,40,48,40,36,40,36,99,68,43,115,99,109,64,48,55,36,36,116,40,36,66,71,65,67,71,78,65,72,42,70,55,114,68,90,69,64,114]
private def lb_82_3 : List Nat := [64,114,99,122,109,64,48,55,36,56,47,40,36,36,116,36,116,66,71,65,67,71,78,65,76,76,114,65,47,65,36,76,103,65,47,64,116,65,36,65,36,69,35,36,108,66,71,66,71,99,90,69,70,81,64,114,64,114,99,77]
private def lb_82_4 : List Nat := [99,122,105,40,83,40,105,56,59,56,60,40,83,77,66,71,74,66,67,66,76,66,76,55,36,99,110,51,104,51,93,52,70,51,104,51,93,52,70,65,47,70,66,69,77,74,65,74,71,40,36,66,71,65,67,99,33,36,83,36]
private def lb_82_5 : List Nat := [44,63,45,83,51,54,123,40,62,56,96,74,78,70,81,65,47,65,36,65,47,35,36,117,99,68,55,114,56,48,42,70,55,114,68,90,77,99,122,105,55,115,40,83,56,59,56,60,55,115,40,39,40,39,77,66,71,74,66,67]
private def lb_82_6 : List Nat := [66,74,66,76,55,36,99,33,36,82,36,44,63,45,83,51,54,123,40,62,57,59,40,36,36,116,36,116,66,71,65,67,99,81,70,70,71,48,99,90,78,87,47,86,38,86,105,87,47,86,38,86,105,99,90,69,78,47,64,114]
private def lb_82_7 : List Nat := [64,114,78,47,65,47,65,36,65,47,65,36,65,36,90,70,71,114,64,114,64,114,71,114,65,47,65,36,65,47,65,36,65,36,35,36,118,65,47,65,36,65,36,81,66,81,76,74,65,74,71,74,77,70,70,71,48,40,36,40]
private def lb_82_8 : List Nat := [36,40,36,76,66,66,71,66,71,99,114,70,81,70,70,71,48,87,70,70,81,70,70,71,48,74,80,74,69,74,69,76,66,69,74,77,65,77,71,77,76,66,76,99,33,36,102,36,44,63,45,83,51,54,123,40,62,72,55]
private def lf_82 : LTree := LTree.leaf (List.append lh_82_0 lh_82_1) (List.append (List.append (List.append lb_82_0 lb_82_1) (List.append lb_82_2 lb_82_3)) (List.append (List.append lb_82_4 lb_82_5) (List.append lb_82_6 (List.append lb_82_7 lb_82_8))))
private def lf_83 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,90,43,73,125,44,40,39,48,72,96,55,41,73,57,85,71,124] : List Nat) ([122,107,59,38,59,38,42,58,58,38,58,38,61,114,61,114,67,71,73,71,65,74,65,74] : List Nat)
private def lf_84 : LTree := LTree.leaf ([83,36,43,103,36,98,89,38,107,55,41,49,117,41,73,39,43,73,125,44,39,107,46,40,106,48,72,96,55,64,77,57,80,112,60,56,52,124] : List Nat) ([122,111,57,114,59,47,59,38,57,114,58,116,60,36,58,38,58,116,76,114,72,73,72,73,72,65,72,75,97,72,65,67,75,69,74] : List Nat)
private def lf_85 : LTree := LTree.leaf ([82,36,43,103,36,98,89,38,107,55,41,49,117,41,73,39,43,73,125,44,40,39,46,79,74,50,58,94,57,72,111,60,40,109,124] : List Nat) ([122,107,57,115,59,38,59,38,57,115,59,115,58,38,59,82,61,69,72,78,72,78,72,65,72,79,97,72,65,78,79,69,74] : List Nat)
private def lf_86 : LTree := LTree.leaf ([81,36,43,103,36,98,89,38,107,55,41,49,117,41,73,57,43,121,44,46,40,104,48,72,96,55,64,77,57,80,112,124] : List Nat) ([90,79,57,114,59,38,59,38,76,105,57,114,58,116,59,103,58,38,57,116,76,114,72,73,72,73,72,65,99,33,36,122,36,44,88,45,83,51,66,65,112,63,122,64,72,63,91,72,75,97,72,65,73,75,69,74] : List Nat)
private def lb_87_0 : List Nat := [90,75,57,115,59,38,59,38,61,49,57,116,57,115,58,38,58,38,59,82,72,78,72,78,99,90,79,57,114,59,38,59,38,76,105,57,114,58,116,58,38,58,38,57,116,58,116,72,73,72,73,72,65,99,90,75,57,115,59,38]
private def lb_87_1 : List Nat := [59,38,57,115,58,38,58,38,59,82,59,82,72,78,72,78,72,65,99,35,36,121,99,33,36,121,36,44,63,47,100,55,54,123,40,62,49,51,73,114,116,99,35,36,122,99,33,36,122,36,44,63,47,100,55,54,123,40,62,49]
private def lb_87_2 : List Nat := [51,74,87,67,72,65,99,35,36,123,99,33,36,123,36,44,63,47,100,55,54,123,40,62,49,51]
private def lf_87 : LTree := LTree.leaf ([80,36,43,103,36,98,89,38,107,55,41,49,117,41,73,57,43,121,44,46,41,38,50,58,94,57,72,111,124] : List Nat) (List.append lb_87_0 (List.append lb_87_1 lb_87_2))
private def lf_88 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,90,43,73,125,44,40,39,48,72,96,55,64,77,57,85,71,124] : List Nat) ([78,99,35,36,125,59,38,59,38,57,114,58,38,58,38,36,114,72,73,65,71,65,74,65,74] : List Nat)
private def lb_89_0 : List Nat := [74,55,36,99,35,36,73,98,69,99,74,67,71,65,67,99,35,36,75,98,69,99,74,66,71,65,67,99,76,99,77,39,69,99,35,36,76,40,48,40,36,40,36,66,67,66,71,66,71,99,90,68,55,114,43,72,99,122,105,40]
private def lb_89_1 : List Nat := [95,40,39,56,48,56,49,40,95,76,66,71,74,66,67,66,77,66,72,42,72,42,70,42,70,43,72,68,90,69,64,69,64,114,64,114,99,122,105,40,95,40,105,56,48,56,49,40,95,40,39,40,39,76,66,71,74,66,67,66]
private def lb_89_2 : List Nat := [77,66,77,64,69,65,47,65,36,65,47,65,36,65,36,90,73,40,95,99,90,75,59,38,70,71,71,49,58,38,58,38,59,38,61,114,61,114,71,114,76,66,99,122,107,59,38,70,71,71,49,58,38,59,38,61,114,61,114,71]
private def lb_89_3 : List Nat := [114,76,66,66,71,73,71,76,74,72,65,99,122,107,59,38,58,38,59,38,61,114,61,114,71,114,76,66,67,71,73,71,76,74,72,65,73,71,76,74,72,65,56,48,56,49,40,95,40,39,40,39,40,105,76,66,71,74,66,67]
private def lb_89_4 : List Nat := [66,77,99,90,78,73,93,73,81,74,59,65,47,73,93,73,81,74,59,74,115,65,36,65,36,73,81,77,66,99,115,55,36,55,105,49,114,36,116,36,116,36,59,69,74,69,74,65,67,71,73,77,66,74,71,99,90,79,58,36]
private def lb_89_5 : List Nat := [57,114,59,36,58,116,99,122,111,59,36,58,116,57,114,58,36,59,36,43,106,57,116,60,36,72,76,72,73,67,74,72,73,58,36,57,114,58,116,57,114,58,36,59,36,99,35,36,77,97,72,76,71,73,70,78,77,57,116,60]
private def lb_89_6 : List Nat := [36,72,76,72,73,72,65,99,33,36,77,36,44,63,45,83,51,54,123,39,64,72,120,73,112,110,97,72,76,71,73,70,78,72,73,99,122,105,55,115,40,95,56,48,56,49,55,115,76,66,71,74,66,67,66,74,66,77,55,36]
private def lb_89_7 : List Nat := [99,68,55,114,42,70,42,70,68,35,36,82,40,36,66,71,65,67,99,69,64,114,99,77,76,93,77,70,99,110,73,82,74,60,51,104,51,104,40,36,70,74,66,71,66,71,66,77,76,93,77,70,40,36,78,66,66,71,66,71]
private def lb_89_8 : List Nat := [99,35,36,83,65,47,65,36,65,47,35,36,96,99,68,55,114,56,47,42,70,42,70,68,35,36,102,98,69,99,74,67,71,65,67,99,33,36,75,36,44,63,45,83,51,54,123,66,98,69,65,67,99,74,99,35,36,119,99,33]
private def lb_89_9 : List Nat := [36,75,36,44,63,45,83,51,54,123,91,65,67,99,68,55,114,55,114,42,70,42,70,68,73,59,38,59,38,99,35,36,120,58,38,58,38,99,35,37,36,98,78,99,80,99,33,36,125,36,44,63,45,83,51,54,123,39,64,88]
private def lb_89_10 : List Nat := [43,37,48,37,48,42,69,42,69,36,114,36,114,65,71,71,74,71,74,99,33,36,120,36,44,63,45,83,51,54,125,81,64,73,37,99,33,37,36,36,44,63,45,83,51,54,123,39,64,88,43,71,74,71,74,98,69]
private def lf_89 : LTree := LTree.leaf ([76,36,43,103,36,98,109,39,41,83,41,57,90,43,74,108,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,67,74,68,71,69,71,70,71] : List Nat) (List.append (List.append (List.append lb_89_0 lb_89_1) (List.append lb_89_2 (List.append lb_89_3 lb_89_4))) (List.append (List.append lb_89_5 (List.append lb_89_6 lb_89_7)) (List.append lb_89_8 (List.append lb_89_9 lb_89_10))))
private def lf_90 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,80,41,49,118,43,73,121,43,105,121,48,41,120,57,70,39,124] : List Nat) ([107,58,114,57,116,58,36,40,36,72,69,66,71,72,65,72,69] : List Nat)
private def lb_91_0 : List Nat := [76,58,36,68,48,57,116,57,116,67,59,58,36,58,38,59,38,72,74,99,122,107,43,91,57,116,57,116,58,36,58,36,72,74,66,71,72,65,72,65,72,66,99,122,108,58,36,68,48,57,116,57,116,58,36,59,38,72,74,68]
private def lb_91_1 : List Nat := [67,72,66,72,65,72,65,72,65,72,65]
private def lf_91 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,65,64,43,73,121,43,105,121,48,41,120,57,70,39,124] : List Nat) (List.append lb_91_0 lb_91_1)
private def lf_92 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,65,64,43,73,121,43,105,121,48,41,120,57,85,71,124] : List Nat) ([109,57,116,57,116,42,69,65,36,65,36,67,71,74,71,72,65,72,65] : List Nat)
private def lf_93 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,63,41,49,118,41,88,89,43,98,37,45,106,119,50,58,120,59,102,75,124] : List Nat) ([122,107,58,36,46,80,57,116,57,116,58,36,58,38,59,38,58,38,72,74,72,74,72,66,72,65,72,65] : List Nat)
private def lb_94_0 : List Nat := [90,75,58,36,99,107,57,116,57,116,77,81,59,38,72,74,72,66,78,67,72,65,72,65,57,116,57,116,99,122,107,57,116,57,116,58,36,58,38,72,74,72,74,72,65,72,65,58,36,58,38,99,35,37,41,59,38,58,38,72]
private def lb_94_1 : List Nat := [74,72,74,72,66,99,33,37,41,36,44,63,45,83,51,54,123,42,64,76,59,72,65,72,65]
private def lf_94 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,63,41,49,118,41,88,89,43,98,37,45,106,119,50,58,120,124] : List Nat) (List.append lb_94_0 lb_94_1)
private def lf_95 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,80,41,50,53,45,106,94,48,41,97,48,64,125,57,70,39,124] : List Nat) ([107,61,115,61,103,61,48,40,48,73,74,73,71,73,71,66,65] : List Nat)
private def lb_96_0 : List Nat := [76,68,59,61,103,61,103,61,48,61,48,68,37,61,47,62,47,73,74,99,122,107,49,114,61,103,61,103,61,48,61,47,73,74,73,71,73,71,66,65,73,71,73,71,73,66,99,122,108,68,59,61,103,61,103,61,48,61,48,62]
private def lb_96_1 : List Nat := [47,73,74,70,65,73,71,73,71,73,66]
private def lf_96 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,43,74,56,45,114,68,48,41,97,48,64,125,57,70,39,124] : List Nat) (List.append lb_96_0 lb_96_1)
private def lf_97 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,60,41,50,53,45,106,94,46,48,95,48,57,41,50,58,119,124] : List Nat) ([122,107,61,103,61,103,55,58,65,49,73,77,73,71,73,71,73,66,74,69] : List Nat)
private def lf_98 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,43,74,56,45,114,68,48,41,97,48,64,125,55,41,74,124] : List Nat) ([122,107,61,103,61,103,61,48,73,77,73,71,73,71] : List Nat)
private def lf_99 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,43,74,56,45,114,68,48,41,97,48,64,125,57,80,108,124] : List Nat) ([122,107,53,47,61,103,61,103,61,48,61,48,52,69,62,47,73,74,73,77,73,71,73,71,73,66] : List Nat)
private def lf_100 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,63,41,50,53,45,106,94,46,48,95,48,57,41,50,58,120,59,102,75,124] : List Nat) ([122,107,52,103,61,103,61,103,61,48,61,48,61,47,62,47,61,47,73,74,73,74,73,71,73,71,73,66] : List Nat)
private def lh_101_0 : List Nat := [78,36,43,103,36,98,109,39,41,83,43,74,56,45,114,68,48,41,97,48,64,125,124,65,67,65,68,65,69,65,70,65,72,65,74,66,67,66,68,66,69,66,70,66,72,66,73,67,69,67,70,67,71,67,73,67,74,68,69,68]
private def lh_101_1 : List Nat := [70,68,71,68,73,68,74,69,70,69,71,69,72,69,75,69,76,70,71,70,72,70,74]
private def lb_101_0 : List Nat := [90,74,61,103,61,103,99,35,37,44,98,75,99,75,99,35,37,45,61,103,61,103,61,48,61,48,99,35,37,46,99,35,37,47,62,47,73,74,73,77,73,71,73,71,73,66,99,33,37,47,36,44,63,45,83,51,54,123,41,65]
private def lb_101_1 : List Nat := [80,75,99,90,75,99,107,61,103,61,103,77,93,62,47,73,74,73,71,73,71,73,66,78,69,61,103,61,103,61,48,61,48,99,122,107,61,103,61,103,61,48,61,47,73,74,73,71,73,71,61,47,99,35,37,48,62,47,61,47]
private def lb_101_2 : List Nat := [73,74,73,74,73,71,73,71,73,66,99,33,37,48,36,44,63,45,83,51,54,123,42,64,76,59,73,71,73,71,99,75,99,33,37,45,36,44,63,45,83,51,54,123,39,67,105,51,61,103,61,103,61,48,61,48,99,33,37,46]
private def lb_101_3 : List Nat := [36,44,63,45,83,51,54,123,39,67,105,51,99,33,37,47,36,44,63,45,83,51,54,123,39,67,105,51,62,47,62,47,73,74,73,78,73,71,73,71,73,66,99,122,107,53,58,61,103,61,103,61,48,61,48,52,69,62,47,62]
private def lb_101_4 : List Nat := [47,73,74,73,78,73,71,73,71,73,66,99,33,37,44,36,44,63,45,83,51,54,123,117,65,80,75]
private def lf_101 : LTree := LTree.leaf (List.append lh_101_0 lh_101_1) (List.append (List.append lb_101_0 lb_101_1) (List.append lb_101_2 (List.append lb_101_3 lb_101_4)))
private def lf_102 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,72,125,43,73,123,43,121,64,48,41,120,52,106,97,57,85,71,124] : List Nat) ([109,68,36,57,116,57,116,58,39,40,36,40,36,72,74,66,71,66,71,72,65,72,65] : List Nat)
private def lb_103_0 : List Nat := [74,99,68,99,106,45,70,45,70,68,71,65,72,72,65,72,65,42,59,42,59,68,67,99,74,57,116,55,60,99,35,37,38,98,75,69,65,71,73,99,33,37,38,36,44,63,45,83,51,54,123,90,72,65,98,69,74,57,116,57]
private def lb_103_1 : List Nat := [116,99,35,37,39,98,75,99,35,37,40,99,35,37,42,99,33,37,40,36,44,63,45,83,51,54,123,39,67,105,51,99,33,37,39,36,44,63,45,83,51,54,123,117,65,80,75,72,65,72,65,98,67,99,70,49,59,49,59,99]
private def lb_103_2 : List Nat := [122,106,52,70,52,70,70,65,73,71,73,71,71,73,48,81,70,69,99,90,74,61,103,36,60,99,35,37,43,98,75,67,71,73,71,65,72,99,33,37,43,36,44,63,45,83,51,54,123,90,98,67,99,74,55,105,55,105,99,109]
private def lb_103_3 : List Nat := [55,58,55,58,36,81,55,105,55,105,65,69,65,69,71,69,65,69,65,69,99,109,58,117,58,117,69,71,73,71,73,71,72,65,71,69,35,37,49,98,69,99,106,66,71,66,71,66,65,66,65,99,67,64,114,64,47,64,47,68]
private def lb_103_4 : List Nat := [99,107,58,115,57,116,57,116,39,91,39,81,40,36,72,69,66,71,66,71,72,65,72,69,98,69,68,75,99,33,37,42,36,44,63,45,83,51,55,42,65,61,110,108,57,116,57,116,99,90,74,42,58,42,58,99,35,37,50,98]
private def lb_103_5 : List Nat := [77,67,71,99,33,37,50,36,44,63,45,83,51,54,123,39,68,117,39,72,65,72,65,99,90,74,61,103,36,60,61,114,61,114,67,71,73,71,99,111,61,117,61,103,61,50,61,114,61,114,61,114,73,74,73,71,73,71,66,65]
private def lb_103_6 : List Nat := [66,65,98,69,40,36,40,36,40,36,99,111,64,114,39,71,42,69,65,36,65,36,67,71,74,71,74,65,74,65,66,71,66,71,72,65,72,65,98,67,99,69,64,114,64,114,64,47,99,106,69,71,65,69,65,69,71,69,74,69]
private def lb_103_7 : List Nat := [65,99,75,74,58,61,103,99,109,58,117,57,116,58,39,58,116,72,69,66,71,66,71,72,65,72,65,74,58,40,48,61,47,77,72,73,71,73,71,66,65,66,65,98,67,99,75,73,80,61,103,61,103,73,80,99,109,67,58,61]
private def lb_103_8 : List Nat := [103,61,103,61,50,40,69,73,74,73,71,73,71,66,73,66,65,40,48,61,47,99,122,109,62,58,61,103,61,103,67,58,40,69,61,47,62,58,73,75,73,71,73,71,73,78,66,65,73,71,73,71,66,65,66,65,98,69]
private def lf_103 : LTree := LTree.leaf ([75,36,43,103,36,98,109,39,41,83,43,74,56,48,41,120,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,67,73,68,71,68,73,69,71,70,71] : List Nat) (List.append (List.append (List.append lb_103_0 lb_103_1) (List.append lb_103_2 lb_103_3)) (List.append (List.append lb_103_4 lb_103_5) (List.append lb_103_6 (List.append lb_103_7 lb_103_8))))
private def lf_104 : LTree := LTree.leaf ([81,36,43,103,36,98,86,38,107,55,41,49,118,41,73,57,43,105,99,45,106,98,46,64,45,50,58,90,57,105,50,124] : List Nat) ([122,108,58,36,57,114,57,114,59,38,58,36,57,114,58,36,58,114,58,114,58,38,72,74,72,75,72,65,72,75,72,74] : List Nat)
private def lf_105 : LTree := LTree.leaf ([79,36,43,103,36,98,86,38,107,55,39,64,87,41,72,125,43,74,56,48,80,67,55,41,74,57,94,43,124] : List Nat) ([77,40,48,36,60,56,38,56,36,71,73,65,67,71,75,99,78,79,104,80,81,79,104,79,104,79,104,79,104,40,36,79,66,66,71,66,71,66,75,99,33,36,94,36,44,63,47,100,55,59,81,107,66,105,100] : List Nat)
private def lf_106 : LTree := LTree.leaf ([76,36,43,103,36,98,86,38,107,55,40,108,51,41,65,85,45,106,121,50,58,90,124] : List Nat) ([106,45,70,45,70,68,71,65,72,71,75,71,73] : List Nat)
private def lf_107 : LTree := LTree.leaf ([81,36,43,103,36,98,86,38,107,55,41,49,118,41,80,118,43,113,71,45,106,99,46,71,101,50,58,65,55,41,74,124] : List Nat) ([122,108,59,49,58,116,57,116,57,116,58,116,58,116,67,66,72,77,72,65,72,65] : List Nat)
private def lf_108 : LTree := LTree.leaf ([82,36,43,103,36,98,86,37,71,60,39,41,83,41,65,63,43,73,123,43,121,64,46,63,108,48,57,63,55,41,74,62,75,87,124] : List Nat) ([122,108,59,37,59,49,58,116,37,80,36,114,65,36,58,116,58,116,72,77,65,71,74,71,72,65,72,65] : List Nat)
private def lf_109 : LTree := LTree.leaf ([82,36,43,103,36,98,86,38,107,55,41,49,118,41,80,101,43,73,123,43,121,64,46,63,108,48,57,63,55,41,74,62,75,87,124] : List Nat) ([122,108,59,37,59,49,58,116,57,116,57,116,65,36,58,116,58,116,67,71,72,77,74,71,72,65,72,65] : List Nat)
private def lb_110_0 : List Nat := [90,76,99,108,40,38,40,38,58,116,58,116,74,66,71,81,66,67,72,65,72,65,59,49,58,116,64,49,57,116,58,38,57,116,65,36,65,36,58,116,58,116,74,66,99,122,108,59,49,58,116,64,49,57,116,57,116,65,36,65]
private def lb_110_1 : List Nat := [36,58,116,58,116,74,66,66,71,74,71,72,65,72,65,99,122,108,42,70,59,49,58,116,57,116,57,116,65,36,65,36,58,116,58,116,74,66,67,71,74,71,72,65,72,65,74,71,72,65,72,65]
private def lf_110 : LTree := LTree.leaf ([82,36,43,103,36,98,86,38,107,55,39,96,63,41,65,63,43,73,123,43,121,64,46,63,108,48,57,63,55,41,78,124] : List Nat) (List.append lb_110_0 lb_110_1)
private def lf_111 : LTree := LTree.leaf ([82,36,43,103,36,98,86,38,107,55,41,49,118,41,80,101,43,73,123,43,121,64,46,63,108,48,57,63,55,41,78,124] : List Nat) ([113,59,49,58,116,57,116,57,116,65,36,65,36,58,116,58,116,67,71,74,71,72,65,72,65] : List Nat)
private def lh_112_0 : List Nat := [81,36,43,103,36,98,86,38,107,55,41,49,118,41,80,118,43,113,71,45,106,99,46,71,101,50,58,90,124,65,67,65,68,65,69,65,70,65,72,65,74,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67,69,67]
private def lh_112_1 : List Nat := [70,67,71,67,73,67,75,68,69,68,70,68,71,68,73,68,74,68,75,68,76,69,70,69,71,69,72,69,74,69,75,69,76,69,77,69,78,70,71,70,73,71,73,72,73,73,74]
private def lb_112_0 : List Nat := [90,74,59,49,58,116,99,33,36,67,38,60,67,45,83,51,57,50,70,66,105,100,99,76,59,37,58,116,99,35,37,55,57,116,57,116,65,36,58,116,58,116,99,35,37,56,72,77,99,35,37,57,74,71,72,65,72,65,98,77]
private def lb_112_1 : List Nat := [55,103,55,103,99,35,37,58,99,35,37,59,99,76,59,37,58,116,99,33,37,55,36,44,63,45,83,51,54,123,39,73,72,47,57,116,57,116,65,36,65,36,58,116,58,116,99,33,37,56,36,44,63,45,83,51,54,123,39,73]
private def lb_112_2 : List Nat := [72,47,76,112,43,72,81,99,33,37,57,36,44,63,45,83,51,54,123,39,73,72,47,76,112,43,74,71,72,65,72,65,71,75,71,73]
private def lf_112 : LTree := LTree.leaf (List.append lh_112_0 lh_112_1) (List.append lb_112_0 (List.append lb_112_1 lb_112_2))
private def lb_113_0 : List Nat := [90,74,61,103,61,103,99,69,68,36,68,36,67,70,76,61,103,61,103,62,49,61,49,64,47,61,105,74,75,73,65,73,71,73,71,99,122,108,61,103,61,103,62,49,61,49,74,75,73,65,73,71,73,71,73,66,73,66,73,65]
private def lb_113_1 : List Nat := [73,71,73,71,71,75,71,73]
private def lf_113 : LTree := LTree.leaf ([76,36,43,103,36,98,86,38,107,55,41,50,53,45,106,94,48,57,63,55,46,63,124] : List Nat) (List.append lb_113_0 lb_113_1)
private def lf_114 : LTree := LTree.leaf ([78,36,43,103,36,98,86,38,107,55,41,49,120,43,73,123,45,106,121,50,58,90,57,72,111,124] : List Nat) ([76,74,58,59,49,58,116,99,109,71,47,59,49,58,116,57,116,57,116,72,74,66,71,66,71,72,65,72,65,57,116,57,116,58,38,77,72,66,71,66,71,72,65,72,65] : List Nat)
private def lf_115 : LTree := LTree.leaf ([77,36,43,103,36,98,86,38,107,55,41,50,53,45,106,122,50,58,65,55,41,100,124] : List Nat) ([74,37,71,37,71,56,38,56,36,99,122,106,56,38,56,36,75,65,65,76,65,76,71,75,99,122,106,37,71,37,71,56,38,56,36,40,48,65,76,65,76,71,75,65,72,65,76,65,76,71,75,65,72] : List Nat)
private def lf_116 : LTree := LTree.leaf ([78,36,43,103,36,98,86,38,107,55,41,50,53,45,106,94,46,48,98,50,58,90,57,73,47,124] : List Nat) ([77,61,103,61,103,62,47,62,49,61,49,64,47,61,105,74,75,73,65,73,71,73,71,99,122,109,61,103,61,103,62,47,62,49,61,49,74,75,73,65,73,71,73,71,73,75,73,75] : List Nat)
private def lf_117 : LTree := LTree.leaf ([77,36,43,103,36,98,86,38,107,55,41,50,53,45,106,94,48,64,125,55,41,73,59,102,75,124] : List Nat) ([69,68,36,68,36,67,71,35,37,64] : List Nat)
private def lf_118 : LTree := LTree.leaf ([77,36,43,103,36,98,86,38,107,55,41,50,53,45,106,122,50,58,90,57,73,47,124] : List Nat) ([74,68,36,68,36,99,35,37,65,56,36,75,65,75,71,75,71,71,75] : List Nat)
private def lb_119_0 : List Nat := [69,68,36,68,36,70,81,71,48,78,73,81,61,103,61,103,99,77,77,115,61,103,61,103,77,115,61,49,61,105,78,76,73,65,73,71,73,71,99,122,110,73,81,61,103,61,103,73,81,61,49,81,37,61,105,77,75,73,65,73]
private def lb_119_1 : List Nat := [71,73,71,76,65,73,75,73,81,61,49,99,110,61,105,73,65,73,71,73,71,73,75,61,105,99,122,110,73,81,61,103,61,103,73,81,61,49,61,105,77,75,73,65,73,71,73,71,73,75,77,75,73,65,73,71,73,71,99,122]
private def lb_119_2 : List Nat := [110,73,81,61,103,61,103,49,103,73,81,61,49,61,105,77,75,73,65,73,71,73,71,73,75,73,75]
private def lf_119 : LTree := LTree.leaf ([78,36,43,103,36,98,86,38,107,55,41,50,53,45,106,97,48,64,125,55,41,100,62,44,112,124] : List Nat) (List.append lb_119_0 (List.append lb_119_1 lb_119_2))
private def lf_120 : LTree := LTree.leaf ([78,36,43,103,36,98,86,38,107,55,41,50,53,45,82,88,48,64,103,50,58,90,59,98,50,124] : List Nat) ([109,48,81,49,59,49,59,48,81,48,93,49,59,70,73,69,65,75,71,75,71] : List Nat)
private def lb_121_0 : List Nat := [69,68,36,68,36,51,91,51,91,79,74,104,61,103,61,103,74,104,61,49,74,104,61,105,62,69,62,69,77,76,73,65,73,71,73,71,99,122,111,74,104,61,103,61,103,74,104,61,49,61,105,62,69,77,76,73,65,73,71,73]
private def lb_121_1 : List Nat := [71,73,75,73,75]
private def lf_121 : LTree := LTree.leaf ([79,36,43,103,36,98,86,38,107,55,41,50,53,45,106,97,48,64,103,48,80,67,55,41,100,62,44,112,124] : List Nat) (List.append lb_121_0 lb_121_1)
private def lf_122 : LTree := LTree.leaf ([81,36,43,103,36,98,86,37,55,117,39,41,83,41,112,94,45,106,122,48,72,75,50,58,90,59,98,50,64,80,87,124] : List Nat) ([112,74,103,59,49,73,81,73,81,59,49,37,71,77,75,65,71,65,71,72,65,65,75] : List Nat)
private def lh_123_0 : List Nat := [76,36,43,103,36,98,86,38,107,55,41,50,53,45,107,55,55,46,63,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,67,73,68,71,68,73,69,71,70,71,70,73,71,73,72,73]
private def lh_123_1 : List Nat := [73,74]
private def lb_123_0 : List Nat := [75,99,67,61,103,99,33,36,44,36,44,63,47,100,55,59,81,41,99,90,68,55,104,42,59,99,106,56,38,36,117,75,65,71,73,65,67,71,75,65,72,42,60,42,59,68,90,69,36,58,99,106,56,38,55,103,36,117,36,117]
private def lb_123_1 : List Nat := [75,65,71,73,65,67,71,75,65,73,37,48,36,114,36,114,36,114,69,90,74,56,38,99,33,36,59,38,60,67,45,83,51,57,50,45,68,109,67,36,117,36,117,55,103,55,103,75,65,71,73,65,67,71,75,99,90,76,58,36]
private def lb_123_2 : List Nat := [57,114,57,114,59,38,99,122,108,57,114,59,38,58,36,58,114,58,114,58,38,72,74,72,75,72,75,72,74,58,36,57,114,58,36,99,35,37,52,58,114,58,114,58,38,72,74,72,75,72,65,99,33,37,52,36,44,63,45,83]
private def lb_123_3 : List Nat := [51,54,123,39,73,79,108,72,75,72,74,74,36,60,56,38,99,33,36,69,36,44,63,47,100,55,59,81,103,56,36,99,74,71,73,65,67,71,75,99,35,37,53,71,73,65,67,71,75,99,74,99,33,37,53,36,44,63,45,83]
private def lb_123_4 : List Nat := [51,54,123,39,66,93,63,71,73,65,67,71,75,98,67,99,74,99,67,99,35,37,54,56,37,55,104,68,42,59,42,59,68,90,69,68,36,36,58,37,48,36,114,36,114,36,114,36,114,90,69,68,36,36,58,37,48,36,114,36]
private def lb_123_5 : List Nat := [114,36,114,36,114,35,37,60,98,67,99,35,37,61,99,33,37,61,36,44,63,47,100,55,59,81,41,99,106,66,71,66,71,71,75,71,73,99,74,67,71,99,35,37,62,71,75,71,73,98,67,71,75,71,73,65,71,65,71,99]
private def lb_123_6 : List Nat := [76,61,103,61,103,99,35,37,63,99,35,37,66,99,33,37,66,36,44,63,45,83,51,55,57,43,65,71,65,71,99,35,37,67,99,90,70,70,70,68,36,68,36,99,35,37,68,70,70,67,70,68,37,77,70,70,71,48,71,48]
private def lb_123_7 : List Nat := [99,35,37,69,70,70,70,81,71,48,99,79,71,48,71,48,70,75,99,35,37,70,98,67,70,75,76,65,75,71,75,71,76,65]
private def lf_123 : LTree := LTree.leaf (List.append lh_123_0 lh_123_1) (List.append (List.append (List.append lb_123_0 lb_123_1) (List.append lb_123_2 lb_123_3)) (List.append (List.append lb_123_4 lb_123_5) (List.append lb_123_6 lb_123_7)))
private def lf_124 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,81,41,49,119,43,73,125,45,106,122,48,72,96,55,41,75,124] : List Nat) ([122,107,59,37,57,116,36,114,37,91,36,70,58,38,72,78,65,71,65,71] : List Nat)
private def lf_125 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,41,65,62,43,73,122,45,107,55,55,41,73,124] : List Nat) ([90,75,59,37,57,116,99,108,58,114,57,116,58,116,58,36,72,74,66,71,72,75,66,73,37,69,36,114,72,76,65,71,74,71,99,108,58,114,57,116,40,69,58,36,58,116,72,74,66,71,72,75,72,75] : List Nat)
private def lf_126 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,72,125,43,74,56,48,57,42,48,80,67,55,41,72,124] : List Nat) ([90,74,61,103,36,60,36,59,67,71,73,71,99,111,61,116,61,103,61,49,61,114,40,69,40,69,73,74,73,71,73,71,66,65,66,73] : List Nat)
private def lf_127 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,64,41,49,119,41,80,118,45,106,121,48,72,75,50,58,90,57,101,104,124] : List Nat) ([122,106,40,48,36,60,56,38,36,59,40,36,56,36,56,36,56,36,71,73,66,71,66,65,71,73] : List Nat)
private def lf_128 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,72,125,43,74,36,45,106,121,48,72,75,50,58,90,57,101,104,124] : List Nat) ([111,58,114,57,116,58,116,40,69,39,70,57,116,40,36,40,69,40,69,72,75,66,71,66,71,72,75,66,73] : List Nat)
private def lf_129 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,72,125,41,104,122,44,47,97,48,49,70,48,80,67,52,106,70,62,55,122,124] : List Nat) ([112,43,37,58,114,57,116,58,38,42,69,57,117,59,38,59,38,72,75,72,73,79,75,72,75,72,66] : List Nat)
private def lb_130_0 : List Nat := [77,56,36,36,60,37,59,40,36,37,59,65,72,65,75,71,75,99,78,80,81,80,81,79,104,79,104,80,81,79,104,40,36,79,66,66,71,66,71,66,65,99,111,77,70,77,70,76,93,76,93,77,70,76,93,40,36,78,66,66]
private def lb_130_1 : List Nat := [71,66,71,66,65,66,78]
private def lf_130 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,62,41,49,119,41,80,118,45,106,125,50,58,64,55,41,74,57,94,43,124] : List Nat) (List.append lb_130_0 lb_130_1)
private def lf_131 : LTree := LTree.leaf ([79,36,43,103,36,98,87,38,107,55,41,49,119,41,80,118,43,113,71,45,106,120,50,58,90,57,70,39,124] : List Nat) ([108,56,38,61,116,61,116,75,66,71,74,73,67,66,75,72,66] : List Nat)
private def lf_132 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,72,125,41,104,122,43,113,71,45,106,120,50,58,90,57,65,103,62,56,57,124] : List Nat) ([78,59,36,58,114,57,116,58,38,59,38,58,116,58,38,72,75,72,75,99,111,71,59,71,59,57,116,58,38,75,66,75,65,67,78,72,65,72,66,72,75,72,75] : List Nat)
private def lf_133 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,72,125,41,104,122,43,113,71,45,106,120,50,58,90,57,65,103,62,60,55,124] : List Nat) ([77,59,36,58,114,57,116,58,38,59,38,58,116,99,35,37,80,72,75,72,75,99,33,37,80,36,44,63,45,83,51,54,123,39,64,88,69,72,75,72,75] : List Nat)
private def lf_134 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,72,125,43,73,123,43,121,64,48,49,91,55,41,72,62,44,112,124] : List Nat) ([90,76,46,91,46,91,57,116,58,38,58,38,75,66,75,65,99,35,37,81,72,65,72,66] : List Nat)
private def lb_135_0 : List Nat := [90,68,55,114,56,37,56,36,42,59,42,70,42,59,90,68,55,114,56,37,56,36,42,59,42,70,42,59,76,99,35,37,79,99,33,37,79,38,60,67,47,100,55,57,50,43,64,76,59,57,116,58,38,67,70,58,38,99,35,37]
private def lb_135_1 : List Nat := [82,98,77,75,66,75,65,99,76,75,66,75,65,99,33,37,81,36,44,63,45,83,51,54,123,39,71,48,81,72,65,72,66,99,33,37,82,36,44,63,45,83,51,54,123,39,68,117,39,72,65,72,66]
private def lf_135 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,41,72,125,43,74,56,48,49,91,55,41,72,124] : List Nat) (List.append lb_135_0 lb_135_1)
private def lf_136 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,72,125,43,58,85,45,106,97,50,58,90,57,65,50,124] : List Nat) ([109,61,116,61,103,61,114,61,49,61,114,73,74,73,71,73,71,66,65,66,72] : List Nat)
private def lf_137 : LTree := LTree.leaf ([83,36,43,103,36,98,94,38,107,55,41,49,119,41,80,118,43,121,44,45,106,97,46,71,107,50,58,90,57,65,50,64,97,85,124] : List Nat) ([114,62,48,39,71,56,59,39,70,56,37,40,49,61,116,61,116,40,49,77,66,71,74,73,67,66,75] : List Nat)
private def lb_138_0 : List Nat := [90,80,61,116,61,103,61,103,62,82,61,49,61,49,74,59,61,114,61,47,61,114,61,114,62,82,73,74,99,122,112,61,116,61,103,61,103,62,82,61,49,74,59,61,114,61,47,61,114,61,114,62,82,73,74,73,71,73,71,66]
private def lb_138_1 : List Nat := [65,66,77,73,71,73,71,99,122,112,61,116,61,103,61,103,62,82,61,49,61,49,61,114,61,114,61,114,62,82,73,74,69,65,73,71,73,71,69,81,99,122,112,61,116,61,103,61,103,62,82,61,49,61,49,74,59,61,114,61]
private def lb_138_2 : List Nat := [47,61,114,61,114,73,74,70,77,73,71,73,71,70,81]
private def lf_138 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,83,41,72,125,43,73,125,44,40,36,46,48,75,48,104,55,50,58,90,57,65,50,64,97,85,124] : List Nat) (List.append lb_138_0 (List.append lb_138_1 lb_138_2))
private def lb_139_0 : List Nat := [90,69,68,36,68,38,99,122,109,61,116,61,103,40,48,61,49,61,114,61,114,61,114,73,74,73,71,73,71,66,65,37,58,36,114,36,114,36,114,90,77,61,116,61,103,99,80,61,116,61,103,61,103,61,49,61,49,74,60,61]
private def lb_139_1 : List Nat := [114,61,47,61,114,61,114,73,74,99,122,112,61,116,61,103,61,103,61,49,74,60,61,114,61,47,61,114,61,114,73,74,73,71,73,71,66,65,73,74,73,71,73,71,99,122,112,61,116,61,103,61,103,61,49,61,49,61,114,61]
private def lb_139_2 : List Nat := [114,61,114,73,74,69,65,73,71,73,71,73,74,73,74,61,49,61,114,61,114,61,114,40,48,73,74,73,71,73,71,66,65,99,81,49,91,49,58,49,58,64,47,48,103,48,91,49,58,65,36,65,36,65,36,99,35,37,85,69]
private def lb_139_3 : List Nat := [65,74,71,74,71,99,35,37,86]
private def lf_139 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,72,125,43,73,125,44,40,36,46,48,120,55,41,72,57,85,71,124] : List Nat) (List.append (List.append lb_139_0 lb_139_1) (List.append lb_139_2 lb_139_3))
private def lb_140_0 : List Nat := [77,68,36,68,37,99,90,68,55,114,55,114,42,104,42,59,42,70,42,59,56,36,90,68,55,114,55,114,42,104,42,59,42,70,42,59,56,36,35,37,87,40,69,40,36,40,36,75,72,66,71,66,71,66,65,99,110,65,37,74]
private def lb_140_1 : List Nat := [59,74,59,73,81,73,104,73,81,74,59,65,36,77,66,74,73,74,71,74,71,77,75]
private def lf_140 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,72,125,43,74,56,48,72,96,55,41,72,57,85,71,124] : List Nat) (List.append lb_140_0 lb_140_1)
private def lf_141 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,72,125,43,73,125,45,106,123,50,58,90,57,88,80,124] : List Nat) ([110,58,114,57,116,40,69,40,69,39,70,57,116,40,36,58,116,72,75,66,71,66,71,72,75,72,75] : List Nat)
private def lh_142_0 : List Nat := [77,36,43,103,36,98,109,39,41,83,41,72,125,43,74,56,50,58,90,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,67,73,67,74,68,71,68,73,69,71]
private def lh_142_1 : List Nat := [70,71,70,73,71,73,72,73,73,74]
private def lb_142_0 : List Nat := [75,99,74,36,60,56,38,99,33,36,69,36,44,63,47,100,55,59,81,103,56,36,99,74,71,73,65,67,71,75,99,35,37,53,71,73,65,67,71,75,99,74,99,33,37,53,36,44,63,45,83,51,54,123,39,66,93,63,71,73]
private def lb_142_1 : List Nat := [65,67,71,75,57,116,99,70,61,103,42,58,70,74,36,60,56,38,99,35,37,74,56,36,56,36,56,36,99,35,37,75,71,73,99,35,37,76,99,74,69,65,71,73,99,33,37,76,36,44,63,45,83,51,54,123,39,64,73,63]
private def lb_142_2 : List Nat := [71,73,71,73,99,90,74,56,36,36,60,37,59,99,70,40,69,40,70,40,69,40,36,70,90,76,99,122,108,58,38,59,38,59,38,75,71,66,72,73,67,71,75,72,66,57,117,57,116,58,38,57,117,59,38,59,38,75,71,72]
private def lb_142_3 : List Nat := [73,99,90,76,43,37,57,117,57,116,58,38,57,117,59,38,59,38,75,71,72,73,99,35,37,77,72,65,72,66,99,90,76,46,91,57,117,57,116,58,38,57,117,59,38,59,38,75,71,72,73,99,33,37,77,36,44,63,45,83]
private def lb_142_4 : List Nat := [51,54,123,39,64,73,52,72,65,72,66,72,65,72,66,99,74,67,71,65,75,71,75,99,77,68,36,40,69,40,70,40,36,40,36,75,72,66,71,66,71,66,65,99,110,74,70,74,59,74,59,73,81,73,104,73,81,74,59,74]
private def lb_142_5 : List Nat := [70,77,66,74,72,77,75,77,75,77,75,37,59,99,74,65,72,65,75,71,75,99,35,37,78,65,72,65,75,71,75,99,74,99,33,37,78,36,44,63,45,83,51,54,123,39,66,93,63,65,72,65,75,71,75,99,90,74,61,103]
private def lb_142_6 : List Nat := [36,60,99,35,37,83,67,71,73,71,99,90,68,55,114,55,114,99,35,37,84,42,59,42,70,42,59,56,36,68,35,37,87,99,35,37,88,36,114,99,77,61,103,36,60,99,33,37,83,36,44,63,45,83,51,55,57,43,42,58]
private def lb_142_7 : List Nat := [67,71,73,71,99,90,68,56,58,56,58,99,33,37,84,36,44,63,45,83,51,55,57,43,67,105,51,42,59,42,70,42,59,42,59,56,36,68,33,37,87,36,44,63,45,83,51,55,57,43,66,105,100,99,33,37,88,36,44,63]
private def lb_142_8 : List Nat := [45,83,51,55,57,43,67,105,51,65,71,65,71,99,74,36,60,56,38,56,36,56,36,36,59,99,122,106,40,48,36,60,56,38,56,36,40,36,56,36,36,59,71,73,66,71,66,65,65,75,71,73,99,35,37,89,99,74,69,65]
private def lb_142_9 : List Nat := [71,73,99,33,37,89,36,44,63,45,83,51,54,123,39,64,83,120,65,75,65,75]
private def lf_142 : LTree := LTree.leaf (List.append lh_142_0 lh_142_1) (List.append (List.append (List.append lb_142_0 lb_142_1) (List.append lb_142_2 (List.append lb_142_3 lb_142_4))) (List.append (List.append lb_142_5 lb_142_6) (List.append lb_142_7 (List.append lb_142_8 lb_142_9))))
private def lf_143 : LTree := LTree.leaf ([76,36,43,103,36,98,109,39,41,83,43,74,53,45,106,95,50,58,90,57,70,39,124] : List Nat) ([106,49,59,49,59,69,65,73,71,73,71,65,75] : List Nat)
private def lf_144 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,61,41,50,53,45,106,94,45,122,87,55,41,100,124] : List Nat) ([74,61,103,61,103,99,108,49,58,49,58,69,65,73,71,73,71,65,69,75,65,73,71,73,71,71,73,99,108,49,58,49,58,37,49,69,65,73,71,73,71,73,74] : List Nat)
private def lf_145 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,43,74,56,45,114,66,48,64,125,55,41,100,124] : List Nat) ([106,61,103,61,103,37,60,75,65,73,71,73,71,71,73,65,75] : List Nat)
private def lf_146 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,79,41,49,118,43,74,56,45,122,39,48,57,42,48,80,67,55,46,63,124] : List Nat) ([122,106,45,70,55,58,45,70,56,36,37,60,37,60,68,71,65,72,71,73,65,69] : List Nat)
private def lf_147 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,83,41,65,66,43,74,37,44,55,68,45,122,39,48,57,42,48,80,67,55,41,76,124] : List Nat) ([111,58,116,58,116,42,69,58,116,58,116,40,69,40,69,65,36,65,36,67,71,74,71,72,65,66,73] : List Nat)
private def lf_148 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,65,41,49,118,41,104,122,44,47,78,44,63,40,45,122,39,48,57,42,48,80,67,55,41,77,64,81,53,124] : List Nat) ([122,113,58,36,58,116,58,116,58,36,59,69,58,116,83,47,59,69,59,38,72,74,72,74,72,66,72,65,72,79] : List Nat)
private def lf_149 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,65,41,49,118,41,104,122,44,47,78,45,106,95,46,41,36,48,72,75,50,58,90,57,105,78,124] : List Nat) ([81,58,36,58,116,58,116,82,116,58,36,59,69,58,116,83,47,59,69,59,38,58,38,72,74,72,74,72,66,99,35,37,97,72,65,72,79] : List Nat)
private def lb_150_0 : List Nat := [90,76,97,73,70,79,67,80,72,71,61,103,61,103,97,73,70,79,67,68,74,66,62,47,61,47,97,73,66,72,80,67,79,83,97,73,66,72,80,67,79,83,62,47,61,47,62,114,62,47,99,122,108,52,91,61,103,52,91,62]
private def lb_150_1 : List Nat := [47,61,47,62,47,61,47,62,114,70,69,75,65,73,66,73,66,97,79,67,68,74,71,73,97,73,70,79,72,80,66,75,65,73,66,73,66,99,122,108,48,81,61,103,61,103,48,81,62,47,61,47,97,73,66,72,80,67,79,83]
private def lb_150_2 : List Nat := [97,73,66,72,80,67,79,83,62,47,61,47,62,114,62,47,97,69,73,66,72,80,67,82,97,73,70,79,72,80,66,75,65,73,66,73,66,97,73,66,72,80,67,79,97,73,66,72,80,67,79]
private def lf_150 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,65,41,49,118,41,104,106,43,74,37,44,55,68,45,122,39,48,57,42,48,80,52,50,58,90,57,106,45,69,74,47,124] : List Nat) (List.append lb_150_0 (List.append lb_150_1 lb_150_2))
private def lb_151_0 : List Nat := [90,80,58,36,58,116,58,116,89,49,58,36,60,47,58,116,60,47,60,47,59,38,99,33,37,97,36,44,63,45,83,51,54,123,39,77,120,89,71,82,79,58,38,89,69,72,74,72,74,72,66,99,122,112,58,36,58,116,58,116]
private def lb_151_1 : List Nat := [58,36,60,47,58,116,60,47,60,47,59,38,89,69,72,74,72,74,72,66,72,65,72,79,72,65,72,79]
private def lf_151 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,67,41,49,118,41,104,122,44,47,78,44,63,40,45,122,39,48,57,42,48,80,52,50,58,90,57,121,78,124] : List Nat) (List.append lb_151_0 lb_151_1)
private def lh_152_0 : List Nat := [82,36,43,103,36,98,109,39,41,83,41,65,66,43,74,37,44,55,68,45,122,39,48,57,42,48,80,67,55,46,63,124,65,67,65,68,65,69,65,70,65,72,65,74,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75]
private def lh_152_1 : List Nat := [67,68,67,69,67,70,67,71,67,73,67,75,67,76,67,77,67,78,68,69,68,70,68,71,68,73,68,74,68,75,68,76,68,77,68,78,68,79,69,70,69,71,69,72,69,74,70,71,70,72,70,73,70,74,70,76,71,73,72,73]
private def lh_152_2 : List Nat := [73,74]
private def lb_152_0 : List Nat := [90,74,58,116,55,58,58,116,56,36,37,60,37,60,99,35,37,96,99,80,99,90,79,58,37,58,116,58,116,64,49,58,37,58,38,58,116,58,116,99,35,37,98,98,77,59,105,72,80,72,80,99,79,72,80,72,80,72,66,72]
private def lb_152_1 : List Nat := [65,99,35,37,99,72,66,72,65,99,33,37,98,36,44,63,45,83,51,54,123,39,75,96,112,74,87,67,58,116,58,116,58,36,58,116,58,116,40,69,40,69,40,36,72,74,66,71,72,65,66,73,98,80,99,82,99,90,79,58]
private def lb_152_2 : List Nat := [37,58,116,58,116,64,49,58,37,58,38,58,116,58,116,99,33,37,98,36,44,63,45,83,51,54,123,39,64,72,118,72,63,91,98,77,60,38,60,38,72,82,72,82,99,79,72,82,72,82,72,66,72,65,99,33,37,99,36,44]
private def lb_152_3 : List Nat := [63,45,83,51,54,123,39,64,72,118,71,97,43,72,66,72,65,99,35,37,100,40,48,55,58,40,48,56,36,37,60,37,60,40,36,40,36,66,71,71,73,65,69,99,33,37,96,36,44,63,45,83,51,54,123,39,64,73,106,74]
private def lb_152_4 : List Nat := [87,67,99,82,99,90,79,58,37,58,116,58,116,64,49,58,37,58,38,58,116,58,116,99,33,37,98,36,44,63,45,83,51,54,123,39,64,72,118,72,63,91,98,77,60,38,60,38,72,82,72,82,99,79,72,82,72,82,72,66]
private def lb_152_5 : List Nat := [72,65,99,33,37,99,36,44,63,45,83,51,54,123,39,64,72,118,71,97,43,72,66,72,65,99,35,37,100,58,116,58,116,58,36,58,116,58,116,40,69,40,69,40,36,40,36,72,74,66,71,72,65,66,73,71,73,65,69]
private def lf_152 : LTree := LTree.leaf (List.append lh_152_0 (List.append lh_152_1 lh_152_2)) (List.append (List.append lb_152_0 (List.append lb_152_1 lb_152_2)) (List.append lb_152_3 (List.append lb_152_4 lb_152_5)))
private def lf_153 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,43,74,56,45,122,39,48,57,42,48,80,67,55,41,72,124] : List Nat) ([122,106,49,58,49,58,55,58,69,65,73,71,73,71] : List Nat)
private def lf_154 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,104,122,44,47,97,45,122,39,48,57,42,48,80,67,55,41,76,57,109,75,124] : List Nat) ([79,83,91,58,116,58,116,99,112,80,80,58,116,58,116,58,39,58,116,58,116,40,69,40,69,72,74,66,71,66,71,72,65,66,73,83,91,58,116,58,116,40,69,40,69,58,38,80,72,66,71,66,71,72,65,66,73] : List Nat)
private def lb_155_0 : List Nat := [77,37,60,37,60,37,59,40,48,37,59,65,75,65,75,65,72,99,78,80,81,80,81,79,104,79,104,80,81,79,104,40,69,79,66,66,71,66,71,66,73,99,111,77,70,77,70,76,93,76,93,77,70,76,93,40,69,78,66,66]
private def lb_155_1 : List Nat := [71,66,71,66,73,66,78]
private def lf_155 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,62,41,50,53,45,106,95,46,41,39,50,58,64,55,41,74,57,94,43,124] : List Nat) (List.append lb_155_0 lb_155_1)
private def lf_156 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,43,74,56,45,122,39,48,49,91,55,41,72,124] : List Nat) ([76,99,33,37,94,36,44,63,45,83,51,55,49,69,61,103,61,103,61,47,61,49,61,49,73,74,75,65,73,71,73,71,99,122,108,48,81,61,103,61,103,61,47,61,49,61,49,73,74,75,65,73,71,73,71,73,66,73,66] : List Nat)
private def lb_157_0 : List Nat := [76,99,33,37,93,36,44,63,45,83,51,55,49,69,61,103,61,103,62,47,61,49,61,49,61,47,73,74,75,65,73,71,73,71,99,122,108,48,81,61,103,61,103,62,47,61,49,61,49,61,47,73,74,75,65,73,71,73,71,73]
private def lb_157_1 : List Nat := [74,73,74]
private def lf_157 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,43,74,56,45,122,39,48,72,96,55,41,72,57,85,71,124] : List Nat) (List.append lb_157_0 lb_157_1)
private def lf_158 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,43,74,56,45,122,39,50,58,90,57,70,39,124] : List Nat) ([74,49,58,49,58,99,35,37,105,69,65,73,71,73,71,99,35,37,106] : List Nat)
private def lf_159 : LTree := LTree.leaf ([84,36,43,103,36,98,94,38,107,55,41,49,118,41,97,61,44,39,106,45,106,95,46,40,107,48,72,78,50,58,90,59,105,116,62,87,36,66,125,39,124] : List Nat) ([122,106,56,47,37,60,36,83,36,82,36,83,37,82,97,65,76,73,77,81,67,72,97,65,76,73,77,81,67,72,36,82,97,78,70,75,69,76,65,97,71,82,83,73,77,81,97,65,76,73,77,81,67,65,76,65,75] : List Nat)
private def lb_160_0 : List Nat := [90,81,74,115,74,81,67,70,68,37,74,81,73,81,73,81,73,81,99,35,37,108,97,77,69,76,65,66,67,72,97,77,69,76,65,66,67,72,74,81,74,37,77,69,77,73,99,33,37,108,36,44,63,45,83,51,54,123,39,64]
private def lb_160_1 : List Nat := [119,125,73,112,110,97,77,69,76,65,66,67,99,122,114,48,91,55,37,62,81,63,37,97,83,84,70,75,65,71,72,40,38,40,38,62,81,83,75,97,83,84,70,75,65,71,66,67,73,75]
private def lf_160 : LTree := LTree.leaf ([84,36,43,103,36,98,94,38,107,55,41,49,118,41,97,61,44,39,106,45,106,95,46,40,107,48,72,78,50,58,90,59,105,116,62,87,36,124] : List Nat) (List.append lb_160_0 lb_160_1)
private def lh_161_0 : List Nat := [77,36,43,103,36,98,109,39,41,83,43,74,56,45,122,39,50,58,90,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,69,67,71,67,73,68,69,68,71,68,73,69,70,69,71,69,72]
private def lh_161_1 : List Nat := [69,74,70,71,70,73,71,73,72,73,73,74]
private def lb_161_0 : List Nat := [75,61,103,61,103,99,70,49,58,49,58,48,91,49,58,70,74,99,67,99,35,37,95,56,36,56,36,56,36,68,56,36,56,36,56,36,68,35,37,101,98,67,99,35,37,102,56,36,37,60,37,60,99,106,66,71,66,71,71,73]
private def lb_161_1 : List Nat := [65,69,99,74,67,71,99,35,37,103,71,73,65,69,98,67,71,73,65,69,99,90,74,37,60,37,60,37,59,99,76,61,105,61,103,61,103,61,47,99,122,108,61,47,73,71,73,71,66,73,73,66,61,105,73,72,73,72,73,71]
private def lb_161_2 : List Nat := [73,71,99,122,108,61,105,61,103,61,103,61,47,48,81,61,105,73,72,73,72,73,71,73,71,73,66,73,66,99,74,69,65,65,75,65,75,99,76,61,105,61,103,61,103,62,47,61,49,61,47,73,72,73,72,73,71,73,71,99]
private def lb_161_3 : List Nat := [122,108,61,105,61,103,61,103,62,47,61,49,61,47,73,72,73,72,73,71,73,71,73,74,73,74,37,59,99,74,65,75,65,75,65,72,99,35,37,104,65,75,65,75,65,72,99,74,99,33,37,104,36,44,63,45,83,51,54,123]
private def lb_161_4 : List Nat := [39,66,93,63,65,75,65,75,65,72,99,35,37,107,99,33,37,107,36,44,63,45,83,51,55,57,43,73,71,73,71,99,74,99,67,99,122,106,45,70,37,60,45,70,56,36,55,58,68,71,65,72,71,73,65,75,56,36,56,36]
private def lb_161_5 : List Nat := [55,58,68,56,36,56,36,55,58,68,90,77,99,90,76,99,122,108,61,103,61,114,62,47,61,114,61,114,75,65,73,66,73,71,71,73,65,75,61,103,61,103,61,47,61,49,62,47,61,114,62,47,61,114,61,114,73,77,75,65]
private def lb_161_6 : List Nat := [73,66,73,71,99,122,108,48,81,61,103,61,103,61,47,61,49,62,47,61,114,62,47,61,114,61,114,73,77,75,65,73,66,73,71,73,66,73,66,48,91,49,58,99,90,76,61,105,61,103,61,103,61,103,99,108,62,47,62,47]
private def lb_161_7 : List Nat := [61,114,61,114,73,66,73,71,66,73,73,71,62,47,61,114,62,47,61,114,61,114,73,77,73,77,73,66,73,71,99,122,108,61,105,61,103,61,103,61,103,48,81,62,47,61,114,62,47,61,114,61,114,73,77,73,77,73,66,73]
private def lb_161_8 : List Nat := [71,73,71,73,71,48,91,49,58,62,47,61,114,61,114,99,90,76,63,38,61,103,61,103,69,59,63,38,62,47,61,114,62,47,61,114,61,114,99,90,76,61,103,61,103,62,47,61,114,62,47,61,114,61,114,75,65,73,66,73]
private def lb_161_9 : List Nat := [71,99,114,63,38,61,103,61,103,69,59,63,38,62,47,61,114,62,47,61,114,61,114,73,77,75,65,73,66,73,71,73,81,73,81,73,77,75,65,73,66,73,71,99,108,73,77,75,65,73,66,73,71,73,81,73,81,69,65,73]
private def lb_161_10 : List Nat := [66,73,71,99,90,76,99,122,108,61,103,37,60,61,114,62,47,61,114,61,114,37,60,75,65,73,66,73,71,71,73,65,75,61,103,61,103,99,122,108,74,81,61,103,61,103,74,81,62,47,61,114,62,47,61,114,61,114,77,69]
private def lb_161_11 : List Nat := [75,65,73,66,73,71,81,75,73,77,99,122,108,37,60,62,47,62,47,61,114,61,114,37,60,73,66,73,71,66,73,73,77,62,47,61,114,62,47,61,114,61,114,99,122,108,52,91,61,103,61,103,52,91,62,47,61,114,62,47]
private def lb_161_12 : List Nat := [61,114,61,114,70,75,75,65,73,66,73,71,70,75,99,90,76,61,103,61,103,37,60,62,47,61,114,62,47,61,114,61,114,37,60,75,65,73,66,73,71,99,35,37,109,73,77,75,65,73,66,73,71,99,90,76,48,81,61,103]
private def lb_161_13 : List Nat := [61,103,50,36,48,81,62,47,61,114,62,47,61,114,61,114,50,36,99,33,37,109,36,44,63,45,83,51,54,123,39,64,72,116,73,120,55,75,65,73,66,73,71,73,77,73,77,98,67,37,60,56,36,55,58,99,106,66,71,66]
private def lb_161_14 : List Nat := [71,71,73,65,75,99,74,67,71,99,78,80,80,58,116,40,69,99,90,77,99,111,77,69,58,116,58,38,59,71,58,38,58,116,72,74,66,71,66,71,72,65,72,66,49,58,49,58,99,111,77,69,58,116,40,69,59,49,58,116]
private def lb_161_15 : List Nat := [58,116,58,116,72,74,66,71,66,71,72,65,66,71,48,91,49,58,48,91,48,91,99,122,111,77,69,58,116,59,105,58,39,58,116,58,116,58,116,58,39,72,74,66,71,66,71,72,65,66,80,69,65,73,71,73,71,99,122,111]
private def lb_161_16 : List Nat := [77,69,58,116,40,69,58,39,58,116,58,116,58,116,40,69,72,74,66,71,66,71,72,65,97,72,78,66,65,69,77,80,80,58,116,58,116,58,116,58,38,79,72,66,71,66,71,72,65,99,122,109,83,104,49,58,49,58,83,37]
private def lb_161_17 : List Nat := [83,37,49,58,83,104,62,47,80,74,69,65,73,71,80,67,97,69,65,66,79,72,78,71,73,65,75,98,67,71,73,65,75]
private def lf_161 : LTree := LTree.leaf (List.append lh_161_0 lh_161_1) (List.append (List.append (List.append (List.append lb_161_0 lb_161_1) (List.append lb_161_2 lb_161_3)) (List.append (List.append lb_161_4 lb_161_5) (List.append lb_161_6 (List.append lb_161_7 lb_161_8)))) (List.append (List.append (List.append lb_161_9 lb_161_10) (List.append lb_161_11 lb_161_12)) (List.append (List.append lb_161_13 lb_161_14) (List.append lb_161_15 (List.append lb_161_16 lb_161_17)))))
private def lh_162_0 : List Nat := [81,36,43,103,36,98,86,38,107,55,41,49,118,41,80,118,43,113,71,45,106,99,46,71,101,50,58,90,124,65,67,65,68,65,69,65,70,65,72,65,74,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67]
private def lh_162_1 : List Nat := [71,67,73,67,75,68,69,68,70,68,71,68,73,68,74,68,75,68,76,69,70,69,71,69,72,69,74,69,75,69,76,69,77,69,78,70,71,70,73,71,73,72,73,73,74]
private def lb_162_0 : List Nat := [90,74,59,49,58,116,99,33,36,67,38,60,67,45,83,51,57,50,70,66,105,100,99,76,59,37,58,116,99,35,37,55,57,116,57,116,65,36,58,116,58,116,99,35,37,56,72,77,99,35,37,57,74,71,72,65,72,65,98,77]
private def lb_162_1 : List Nat := [55,103,55,103,99,35,37,58,99,35,37,59,99,76,59,37,58,116,99,33,37,55,36,44,63,45,83,51,54,123,39,73,72,47,57,116,57,116,65,36,65,36,58,116,58,116,99,33,37,56,36,44,63,45,83,51,54,123,39,73]
private def lb_162_2 : List Nat := [72,47,76,112,43,72,81,99,33,37,57,36,44,63,45,83,51,54,123,39,73,72,47,76,112,43,74,71,72,65,72,65,71,75,71,73]
private def lf_162 : LTree := LTree.leaf (List.append lh_162_0 lh_162_1) (List.append lb_162_0 (List.append lb_162_1 lb_162_2))
private def lh_163_0 : List Nat := [82,36,43,103,36,98,109,39,41,83,41,65,66,43,74,37,44,55,68,45,122,41,48,57,41,48,72,96,55,46,63,124,65,67,65,68,65,69,65,70,65,72,65,74,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75]
private def lh_163_1 : List Nat := [67,68,67,69,67,70,67,71,67,73,67,75,67,76,67,77,67,78,68,69,68,70,68,71,68,73,68,74,68,75,68,76,68,77,68,78,68,79,69,70,69,71,69,72,69,74,69,76,69,77,70,71,70,72,70,73,70,74,71,73]
private def lh_163_2 : List Nat := [72,73,73,74]
private def lb_163_0 : List Nat := [90,74,58,116,55,58,58,116,37,60,37,60,56,36,99,33,37,96,36,44,63,45,83,51,54,123,41,62,41,79,74,87,67,99,80,99,90,79,58,37,58,116,58,116,64,49,58,37,58,38,58,116,99,33,37,98,36,44,63,45]
private def lb_163_1 : List Nat := [83,51,54,123,41,62,41,79,74,87,67,98,76,58,116,59,105,72,80,72,80,99,79,72,80,72,80,72,66,72,65,99,33,37,99,36,44,63,45,83,51,54,123,41,62,41,79,73,112,110,72,66,72,65,99,33,37,98,36,44]
private def lb_163_2 : List Nat := [63,45,83,51,54,123,41,75,88,51,74,87,67,58,116,58,116,58,36,58,116,40,69,40,69,58,116,40,36,72,74,66,71,72,65,66,73,98,80,99,82,99,90,79,58,37,58,116,58,116,64,49,58,37,58,38,58,116,99,33]
private def lb_163_3 : List Nat := [37,98,36,44,63,45,83,51,54,123,41,62,41,81,72,63,91,98,76,58,116,60,38,60,38,72,82,72,82,99,79,72,82,72,82,72,66,72,65,99,33,37,99,36,44,63,45,83,51,54,123,41,62,41,81,71,97,43,72,66]
private def lb_163_4 : List Nat := [72,65,99,33,37,100,36,44,63,45,83,51,54,123,41,62,41,79,73,112,110,40,48,55,58,40,48,37,60,37,60,56,36,40,36,40,36,66,71,71,73,65,69,99,33,37,96,36,44,63,45,83,51,54,123,41,62,42,69,74]
private def lb_163_5 : List Nat := [87,67,99,82,99,90,79,58,37,58,116,58,116,64,49,58,37,58,38,58,116,99,33,37,98,36,44,63,45,83,51,54,123,41,62,41,81,72,63,91,98,76,58,116,60,38,60,38,72,82,72,82,99,79,72,82,72,82,72,66]
private def lb_163_6 : List Nat := [72,65,99,33,37,99,36,44,63,45,83,51,54,123,41,62,41,81,71,97,43,72,66,72,65,99,33,37,100,36,44,63,45,83,51,54,123,41,62,41,79,73,112,110,58,116,58,116,58,36,58,116,40,69,40,69,58,116,40,36]
private def lb_163_7 : List Nat := [40,36,72,74,66,71,72,65,66,73,71,73,65,69]
private def lf_163 : LTree := LTree.leaf (List.append lh_163_0 (List.append lh_163_1 lh_163_2)) (List.append (List.append (List.append lb_163_0 lb_163_1) (List.append lb_163_2 lb_163_3)) (List.append (List.append lb_163_4 lb_163_5) (List.append lb_163_6 lb_163_7)))
private def lf_164 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,43,74,56,46,40,101,48,49,68,50,58,90,57,65,103,124] : List Nat) ([122,108,49,47,61,103,61,103,62,47,62,49,61,49,49,58,73,74,73,70,73,71,73,71,73,66] : List Nat)
private def lb_165_0 : List Nat := [77,71,70,61,103,61,103,62,47,61,49,61,49,71,48,61,47,73,74,99,122,108,68,104,61,103,61,103,61,49,61,47,73,74,73,71,73,71,66,65,66,73,73,71,73,71,99,122,109,71,70,61,103,61,103,62,47,61,49,61]
private def lb_165_1 : List Nat := [49,73,74,69,65,73,71,73,71,69,74,99,122,108,74,104,61,103,61,103,61,49,40,48,73,74,73,71,73,71,66,65,66,73]
private def lf_165 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,43,74,56,46,40,101,48,57,63,55,41,72,57,77,100,124] : List Nat) (List.append lb_165_0 lb_165_1)
private def lf_166 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,61,41,50,53,45,106,94,48,57,41,50,58,90,59,102,75,124] : List Nat) ([106,61,103,61,103,56,36,73,70,73,71,73,71,76,75,65,75] : List Nat)
private def lf_167 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,61,41,50,53,45,106,121,50,58,90,57,73,47,124] : List Nat) ([74,68,37,68,37,99,33,37,65,38,60,67,45,83,51,57,50,68,66,71,66,71,66,65,71,73] : List Nat)
private def lb_168_0 : List Nat := [69,71,49,71,49,67,60,67,60,37,61,80,62,94,61,103,61,103,62,69,62,94,79,104,80,71,79,104,62,69,62,71,73,76,79,78,73,71,73,71,99,122,112,62,94,61,103,61,103,62,69,62,94,79,104,79,104,62,69,73]
private def lb_168_1 : List Nat := [76,79,78,73,71,73,71,73,78,73,78]
private def lf_168 : LTree := LTree.leaf ([80,36,43,103,36,98,89,38,107,55,41,50,53,45,106,99,48,57,41,48,72,96,55,41,100,62,48,60,66,108,96,124] : List Nat) (List.append lb_168_0 lb_168_1)
private def lh_169_0 : List Nat := [76,36,43,103,36,98,109,39,41,83,43,74,56,48,57,63,55,46,63,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,67,73,68,71,68,73,69,71,70,71,70,73,71,73,72,73]
private def lh_169_1 : List Nat := [73,74]
private def lb_169_0 : List Nat := [75,99,74,99,67,99,35,37,54,56,37,55,104,99,106,56,38,75,65,71,73,65,67,71,75,71,73,68,42,59,42,59,42,59,68,90,69,68,36,36,58,37,48,36,114,36,114,36,114,36,114,90,69,68,36,36,58,37,48,36]
private def lb_169_1 : List Nat := [114,36,114,36,114,36,114,35,37,111,98,67,99,35,37,61,99,33,37,61,36,44,63,47,100,55,59,81,41,99,106,66,71,66,71,71,75,71,73,99,74,67,71,99,35,37,62,71,75,71,73,98,67,71,75,71,73,99,70,61]
private def lb_169_2 : List Nat := [103,61,103,42,58,70,67,61,103,99,74,56,38,57,116,56,36,56,36,75,65,71,73,99,110,58,114,57,116,58,116,58,36,40,69,40,69,72,74,66,71,72,75,66,73,72,65,71,73,74,36,60,56,38,99,33,37,74,36,44]
private def lb_169_3 : List Nat := [63,45,83,51,54,123,41,62,44,112,56,36,56,36,56,36,99,33,37,75,36,44,63,45,83,51,54,123,41,62,41,89,71,73,99,33,37,76,36,44,63,45,83,51,54,123,41,62,41,89,99,74,69,65,71,73,99,33,37,76]
private def lb_169_4 : List Nat := [36,44,63,45,83,51,54,123,41,62,41,116,71,73,71,73,98,67,99,70,49,58,49,58,48,91,49,58,70,69,61,103,61,103,99,90,74,36,82,36,82,99,106,37,60,37,60,75,65,65,69,65,69,71,73,65,69,36,81,36]
private def lb_169_5 : List Nat := [81,37,60,37,60,99,122,106,36,82,36,82,40,48,36,81,36,81,37,60,37,60,65,69,65,69,71,73,65,69,65,69,65,69,71,73,65,69,99,106,61,103,61,103,37,60,37,60,75,65,73,71,73,71,71,73,65,69,74,99]
private def lb_169_6 : List Nat := [67,99,33,37,95,36,44,63,45,83,51,54,123,41,62,44,112,56,36,56,36,56,36,68,56,36,56,36,56,36,68,35,37,112,98,67,99,33,37,102,36,44,63,45,83,51,54,123,41,62,44,112,37,60,37,60,56,36,99,106]
private def lb_169_7 : List Nat := [66,71,66,71,71,73,65,69,99,74,67,71,99,33,37,103,36,44,63,45,83,51,54,123,41,62,41,79,71,73,65,69,98,67,71,73,65,69,99,74,56,36,56,36,37,59,99,90,74,56,36,56,36,37,59,99,90,69,67,69]
private def lb_169_8 : List Nat := [37,58,37,58,37,48,76,61,105,61,103,61,103,62,47,62,49,62,47,99,122,108,61,103,61,103,73,70,73,71,73,71,73,66,61,114,73,72,73,70,73,71,73,71,99,122,108,61,105,61,103,61,103,62,47,62,49,62,47,61]
private def lb_169_9 : List Nat := [114,73,72,73,70,73,71,73,71,73,66,73,66,75,71,65,75,65,75,71,75,65,72,99,74,99,108,56,36,56,36,37,59,65,75,65,75,71,75,65,72,65,75,65,75,71,75,99,106,65,75,65,75,71,75,65,72,65,75,65]
private def lb_169_10 : List Nat := [75,71,75,65,72,99,69,68,38,68,38,67,60,69,74,61,103,61,103,99,76,99,108,61,103,61,103,56,36,65,48,73,70,73,71,73,71,74,75,65,75,61,103,61,103,62,47,62,49,61,49,99,122,108,61,103,61,103,61,49]
private def lb_169_11 : List Nat := [73,70,73,71,73,71,73,66,99,122,108,51,93,61,103,61,103,61,49,40,48,73,74,73,71,73,71,66,65,99,35,37,113,73,74,73,70,73,71,73,71,99,33,37,113,36,44,63,45,83,51,54,123,39,67,105,51,73,66,99]
private def lb_169_12 : List Nat := [35,37,114,98,76,99,78,68,37,68,37,99,33,37,64,38,60,67,45,83,51,66,56,97,63,56,100,40,48,40,48,66,71,66,71,66,65,71,73,73,71,73,71,99,33,37,114,36,44,63,45,83,51,54,123,41,63,56,100,99]
private def lb_169_13 : List Nat := [76,61,103,61,103,99,90,69,67,69,68,38,68,38,67,69,99,35,37,115,37,70,77,99,33,37,115,36,44,63,45,83,51,55,57,43,61,103,61,103,62,69,62,71,61,49,99,122,109,61,103,61,103,61,49,62,71,73,70,73]
private def lb_169_14 : List Nat := [71,73,71,73,66,62,71,99,122,109,51,91,61,103,61,103,61,49,73,76,73,71,73,71,66,65,73,76,73,70,73,71,73,71,99,33,37,113,36,44,63,45,83,51,55,49,72,67,105,51,73,66,99,35,37,116,99,33,37,116]
private def lb_169_15 : List Nat := [36,44,63,45,83,51,55,57,43,73,71,73,71,99,77,99,33,37,65,38,60,67,45,83,51,63,122,84,61,103,61,103,61,49,73,76,73,71,73,71,66,65,66,73,65,71,65,71,99,70,61,103,61,103,67,70,68,37,76,99]
private def lb_169_16 : List Nat := [33,37,105,38,60,67,47,100,55,61,98,84,68,37,68,37,99,77,99,109,61,105,61,105,75,71,75,71,75,71,71,75,66,76,70,71,68,37,68,37,67,60,67,70,68,37,75,71,75,65,75,71,75,71,76,65,99,122,109,52]
private def lb_169_17 : List Nat := [69,70,71,68,37,68,37,67,60,67,70,68,37,75,71,75,65,75,71,75,71,76,65,67,70,68,37,99,78,68,37,68,37,99,79,99,90,74,99,122,106,37,61,37,73,37,73,56,36,37,71,79,65,71,78,65,67,72,65,65]
private def lb_169_18 : List Nat := [75,36,61,37,61,37,73,37,73,56,36,37,71,99,122,106,40,104,36,61,37,61,37,73,37,73,56,36,37,71,71,78,65,67,66,65,65,75,71,78,65,67,99,122,106,49,58,36,61,37,61,37,73,37,73,56,36,37,71,69]
private def lb_169_19 : List Nat := [65,71,78,65,67,65,75,65,75,98,67,37,71,65,71,65,71,78,75,65,75,99,90,74,99,90,74,37,61,56,36,56,47,56,36,37,71,37,71,79,65,71,78,99,122,111,59,37,57,116,37,114,36,114,58,116,37,71,72,80]
private def lb_169_20 : List Nat := [65,71,74,71,72,65,65,75,72,65,65,75,36,61,37,61,56,36,56,47,56,36,37,71,37,71,99,122,106,40,104,36,61,37,61,56,36,56,47,56,36,37,71,37,71,71,78,66,71,66,65,65,75,71,78,99,122,111,59,37]
private def lb_169_21 : List Nat := [57,116,37,114,36,70,58,116,37,71,58,38,72,80,65,71,65,71,72,65,65,75,99,112,62,94,61,103,61,103,62,69,62,103,40,80,40,69,62,69,40,69,61,114,73,76,73,71,73,71,66,65,73,78,65,75,98,67,99,79]
private def lb_169_22 : List Nat := [61,103,61,103,70,70,70,70,99,35,37,117,62,69,76,73,73,71,73,71,76,75,73,78,75,65,73,71,73,71,99,78,51,91,61,103,61,103,51,91,51,91,51,91,99,79,49,58,49,58,99,33,37,117,36,44,63,45,83,51]
private def lb_169_23 : List Nat := [54,123,39,64,80,71,62,70,76,75,99,112,77,115,58,116,76,91,76,91,57,116,37,71,58,116,78,73,65,71,65,71,72,65,65,75,98,67,73,78,70,73,73,71,73,71,99,111,77,93,61,103,61,103,77,93,48,91,49,58]
private def lb_169_24 : List Nat := [49,114,78,75,69,65,73,71,73,71,69,75]
private def lf_169 : LTree := LTree.leaf (List.append lh_169_0 lh_169_1) (List.append (List.append (List.append (List.append lb_169_0 (List.append lb_169_1 lb_169_2)) (List.append lb_169_3 (List.append lb_169_4 lb_169_5))) (List.append (List.append lb_169_6 (List.append lb_169_7 lb_169_8)) (List.append lb_169_9 (List.append lb_169_10 lb_169_11)))) (List.append (List.append (List.append lb_169_12 (List.append lb_169_13 lb_169_14)) (List.append lb_169_15 (List.append lb_169_16 lb_169_17))) (List.append (List.append lb_169_18 (List.append lb_169_19 lb_169_20)) (List.append (List.append lb_169_21 lb_169_22) (List.append lb_169_23 lb_169_24)))))
private def lb_170_0 : List Nat := [73,99,35,37,51,99,35,37,71,99,67,61,103,99,70,57,116,67,70,68,37,57,116,70,90,74,99,90,74,56,38,56,36,57,116,75,65,71,73,99,122,107,59,37,57,116,36,114,37,91,36,114,72,78,65,71,74,71,72,65]
private def lb_170_1 : List Nat := [36,60,56,38,56,36,99,90,74,61,103,36,60,36,59,36,59,67,71,73,71,99,110,61,116,61,103,61,114,61,49,39,70,39,70,73,74,73,71,73,71,66,65,66,72,65,72,36,59,36,59,99,122,106,40,48,36,60,56,38]
private def lb_170_2 : List Nat := [56,36,40,36,36,59,36,59,71,73,66,71,66,65,65,72,71,73,99,35,37,72,99,74,69,65,71,73,99,33,37,72,36,44,63,45,83,51,54,123,39,64,83,120,65,72,65,72,99,74,56,38,99,75,99,90,68,55,104,42]
private def lb_170_3 : List Nat := [59,42,71,42,60,42,59,33,36,55,38,60,67,47,100,55,57,64,112,57,116,37,48,36,114,99,108,36,60,67,71,73,71,74,75,71,67,65,71,74,71,72,66,57,116,75,65,71,73,99,35,37,73,72,65,99,76,42,60,40]
private def lb_170_4 : List Nat := [48,99,35,37,73,42,58,39,70,67,71,66,71,66,65,99,109,71,59,71,48,70,70,65,48,70,70,71,48,70,70,76,66,74,72,74,71,76,67,74,65,35,37,90,98,67,99,69,61,103,61,103,99,75,61,103,61,103,99,74]
private def lb_170_5 : List Nat := [37,60,37,60,37,59,37,59,99,106,69,65,65,75,65,75,65,75,99,122,106,37,60,37,60,37,59,37,59,40,48,65,75,65,75,65,72,65,75,65,75,65,75,65,72,65,75,99,35,37,91,99,33,37,91,36,44,63,45,83]
private def lb_170_6 : List Nat := [51,55,49,85,73,71,73,71,99,75,99,74,36,82,36,82,99,106,75,65,65,69,65,69,71,73,65,69,36,81,36,81,99,122,106,36,82,36,82,40,48,36,81,36,81,65,69,65,69,71,73,65,69,65,69,65,69,71,73,65]
private def lb_170_7 : List Nat := [69,48,80,69,71,73,71,73,71,99,90,74,36,82,36,82,99,106,37,60,75,65,65,69,65,69,71,73,65,75,37,60,36,81,36,81,99,122,106,36,82,36,82,40,48,37,60,36,81,36,81,65,69,65,69,71,73,65,75,65]
private def lb_170_8 : List Nat := [69,65,69,71,73,65,75,99,75,61,103,61,103,99,106,61,103,61,103,75,65,73,71,73,71,71,73,65,69,48,81,99,35,37,93,73,71,73,71,99,35,37,94,35,37,110,99,35,37,118]
private def lf_170 : LTree := LTree.leaf ([75,36,43,103,36,98,109,39,41,83,43,74,56,50,63,108,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,67,73,68,71,68,73,69,71,70,71] : List Nat) (List.append (List.append (List.append lb_170_0 lb_170_1) (List.append lb_170_2 lb_170_3)) (List.append (List.append lb_170_4 lb_170_5) (List.append lb_170_6 (List.append lb_170_7 lb_170_8))))
private def lb_171_0 : List Nat := [78,40,48,36,60,55,103,56,38,56,36,71,73,65,67,65,73,99,79,82,115,83,93,40,47,82,115,82,115,82,115,82,115,40,36,80,66,66,71,66,71,66,73,99,112,79,104,80,81,40,47,79,104,79,104,79,104,79,104,40]
private def lb_171_1 : List Nat := [36,79,66,66,71,66,71,66,73,66,79]
private def lf_171 : LTree := LTree.leaf ([80,36,43,103,36,98,86,38,107,55,39,72,59,41,73,36,43,74,59,48,88,39,55,41,47,57,88,56,124] : List Nat) (List.append lb_171_0 lb_171_1)
private def lb_172_0 : List Nat := [67,61,103,55,103,99,33,36,45,36,44,63,47,100,55,59,80,116,99,33,36,75,38,60,67,45,83,51,57,50,43,74,36,60,55,103,99,33,36,70,36,44,63,47,100,55,59,82,40,63,56,100,56,38,56,36,99,74,71,73]
private def lb_172_1 : List Nat := [65,67,65,73,99,35,37,120,71,73,65,67,65,73,99,74,99,33,37,120,36,44,63,45,83,51,54,123,39,64,80,71,71,73,65,67,65,73]
private def lf_172 : LTree := LTree.leaf ([77,36,43,103,36,98,86,38,107,55,41,49,119,43,74,59,50,58,90,55,53,125,124] : List Nat) (List.append lb_172_0 lb_172_1)
private def lf_173 : LTree := LTree.leaf ([78,36,43,103,36,98,86,38,107,55,41,50,53,45,82,91,46,48,120,55,41,47,59,110,47,124] : List Nat) ([76,74,59,74,59,99,109,71,49,71,49,51,93,51,93,70,73,65,71,65,71,65,76,73,93,74,59,77,65,65,71,65,71,99,109,71,48,71,48,37,94,70,81,71,48,76,65,65,71,65,71,65,76] : List Nat)
private def lf_174 : LTree := LTree.leaf ([79,36,43,103,36,98,86,38,107,55,41,50,53,46,40,101,46,56,69,50,58,90,55,49,72,64,76,59,124] : List Nat) ([110,70,71,71,49,71,49,70,71,70,82,71,49,69,73,76,65,75,71,75,71,77,73] : List Nat)
private def lb_175_0 : List Nat := [90,80,71,91,71,91,71,49,71,49,71,91,72,69,71,49,79,105,71,116,71,94,80,59,76,77,76,65,76,78,99,122,110,71,93,71,93,71,49,71,49,71,93,71,49,73,82,71,94,72,49,74,48,76,79,76,65,76,80,97]
private def lb_175_1 : List Nat := [67,68,80,76,65,79,76,75,76,75,99,122,112,71,91,71,91,71,49,71,49,71,91,72,69,71,49,71,116,80,59,76,77,76,65,76,78,97,70,73,75,77,78,67,76,75]
private def lf_175 : LTree := LTree.leaf ([82,36,43,103,36,98,86,38,107,55,41,50,36,43,74,59,46,48,73,48,64,105,48,96,100,55,41,47,59,105,86,64,80,62,124] : List Nat) (List.append lb_175_0 lb_175_1)
private def lf_176 : LTree := LTree.leaf ([80,36,43,103,36,98,86,38,107,55,41,50,53,46,40,101,46,56,72,50,58,90,55,49,72,62,48,86,124] : List Nat) ([110,70,70,71,48,71,48,71,115,70,70,70,81,71,48,69,75,76,65,73,71,73,71,73,77] : List Nat)
private def lf_177 : LTree := LTree.leaf ([79,36,43,103,36,98,86,38,107,55,41,50,53,46,40,101,46,56,91,55,41,47,59,105,112,124] : List Nat) ([77,71,48,71,48,99,33,37,123,36,44,63,45,83,51,59,80,117,62,52,83,70,81,71,48,76,65,65,71,65,71,65,76,99,35,38,36] : List Nat)
private def lh_178_0 : List Nat := [79,36,43,103,36,98,86,38,107,55,41,50,53,46,40,101,46,56,91,55,41,47,59,110,47,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,69,67,71,67,73,67,75,68,69]
private def lh_178_1 : List Nat := [68,71,68,73,68,75,69,70,69,71,69,72,69,73,69,74,69,75,70,71,70,73,70,75,71,73,71,75,72,73,72,75,73,74,74,75,75,76]
private def lb_178_0 : List Nat := [76,74,59,74,59,99,77,71,49,71,49,70,82,71,49,99,35,37,123,76,65,65,71,65,71,99,33,37,123,36,44,63,45,83,51,54,123,39,64,83,120,99,79,71,91,71,49,71,49,71,91,70,82,71,49,99,90,70,48,81]
private def lb_178_1 : List Nat := [61,103,61,103,48,81,48,81,48,81,90,78,71,93,71,93,71,49,71,49,71,93,70,82,71,49,73,82,71,94,72,49,76,79,76,65,99,35,37,125,98,67,99,90,78,71,93,71,93,71,49,71,49,71,93,70,82,71,49,72]
private def lb_178_2 : List Nat := [49,76,79,76,65,99,33,37,125,36,44,63,45,83,51,54,123,39,64,72,116,76,112,43,98,67,76,75,76,75,76,77,76,65,75,71,75,71,75,73,73,93,74,59,99,35,38,37,77,65,65,71,65,71,99,33,38,37,36,44]
private def lb_178_3 : List Nat := [63,45,83,51,54,123,39,64,83,120,99,77,71,48,71,48,99,79,74,80,74,60,74,60,74,80,73,94,99,90,70,48,80,68,36,68,36,48,80,48,80,48,80,90,78,71,116,70,70,71,48,71,48,70,70,70,81,71,48,74]
private def lb_178_4 : List Nat := [82,70,71,71,115,76,73,76,65,99,33,37,125,36,44,63,45,83,51,59,80,117,62,49,51,74,87,67,98,67,99,90,78,71,116,70,70,71,48,71,48,70,70,70,81,71,48,71,115,76,73,76,65,99,33,37,125,36,44,63]
private def lb_178_5 : List Nat := [45,83,51,59,80,117,62,49,51,76,112,43,98,67,76,75,76,75,74,60,77,76,77,65,73,71,73,71,73,75,70,81,71,48,99,33,38,36,36,44,63,45,83,51,59,80,117,62,49,61,76,65,65,71,65,71,99,33,38,36]
private def lb_178_6 : List Nat := [36,44,63,45,83,51,59,80,117,62,64,94,65,76]
private def lf_178 : LTree := LTree.leaf (List.append lh_178_0 lh_178_1) (List.append (List.append lb_178_0 (List.append lb_178_1 lb_178_2)) (List.append (List.append lb_178_3 lb_178_4) (List.append lb_178_5 lb_178_6)))
private def lf_179 : LTree := LTree.leaf ([78,36,43,103,36,98,86,38,107,55,40,108,51,41,65,85,46,41,38,50,58,90,55,49,72,124] : List Nat) ([106,55,103,56,36,45,70,45,70,68,71,65,72,65,73,65,75] : List Nat)
private def lf_180 : LTree := LTree.leaf ([82,36,43,103,36,98,86,38,107,55,41,50,53,46,40,102,46,64,42,48,96,82,50,58,90,55,49,45,57,80,109,62,52,83,124] : List Nat) ([122,110,71,48,71,48,71,93,70,70,70,81,71,115,71,115,76,66,76,65,73,71,73,71,76,75] : List Nat)
private def lf_181 : LTree := LTree.leaf ([83,36,43,103,36,98,86,38,107,55,41,50,37,43,74,59,46,56,46,48,72,77,48,104,71,55,41,47,57,72,111,59,106,76,67,39,95,124] : List Nat) ([122,112,74,81,74,81,74,59,74,59,74,82,74,81,73,81,73,81,73,81,74,37,74,37,74,37,77,66,77,65,97,77,66,65,73,69,78,97,77,66,73,69,78,67,77,73] : List Nat)
private def lb_182_0 : List Nat := [90,80,74,81,74,81,74,59,74,59,74,82,74,81,73,81,73,81,73,81,99,122,112,74,59,74,59,74,82,74,81,73,81,74,37,74,37,74,37,77,66,77,65,74,71,74,71,77,73,74,37,74,37,99,35,38,41,74,37,77]
private def lb_182_1 : List Nat := [66,77,65,97,77,66,65,73,69,78,97,77,66,73,69,78,67,77,73,99,33,38,41,36,44,63,45,83,51,54,123,39,64,72,116,78,73,67]
private def lf_182 : LTree := LTree.leaf ([83,36,43,103,36,98,86,38,107,55,41,50,37,43,74,59,46,56,46,48,72,77,48,104,71,55,41,47,57,72,111,59,106,76,67,42,100,124] : List Nat) (List.append lb_182_0 lb_182_1)
private def lf_183 : LTree := LTree.leaf ([83,36,43,103,36,98,86,38,107,55,41,50,37,43,74,59,46,56,46,48,72,77,48,104,71,55,41,47,57,72,111,59,106,79,71,82,79,124] : List Nat) ([122,112,74,81,74,81,74,59,74,59,74,82,74,81,73,81,73,81,73,81,74,116,74,116,74,37,77,66,77,65,97,70,74,71,75,76,78,97,77,66,75,76,78,67,77,73] : List Nat)
private def lb_184_0 : List Nat := [90,80,74,81,74,81,74,59,74,59,74,82,74,81,73,81,73,81,73,81,99,33,38,40,36,44,63,47,100,55,59,80,117,62,65,45,70,39,116,74,116,74,116,99,35,38,43,74,37,77,66,77,65,99,122,110,71,94,70,70]
private def lb_184_1 : List Nat := [71,48,71,48,71,93,70,70,70,71,42,58,70,81,97,67,80,77,66,65,73,76,71,115,71,115,76,66,76,65,97,76,65,66,77,80,67,97,67,80,77,66,65,73,76,75,97,77,66,75,76,78,67,77,73,99,33,38,43,36]
private def lb_184_2 : List Nat := [44,63,45,83,51,54,123,39,64,72,116,78,73,67]
private def lf_184 : LTree := LTree.leaf ([83,36,43,103,36,98,86,38,107,55,41,50,37,43,74,59,46,56,46,48,72,77,48,104,71,55,41,47,57,72,111,59,106,79,124] : List Nat) (List.append lb_184_0 (List.append lb_184_1 lb_184_2))
private def lh_185_0 : List Nat := [78,36,43,103,36,98,86,38,107,55,41,50,53,46,41,38,50,58,90,55,49,45,57,80,109,124,65,67,65,68,65,69,65,70,65,72,65,74,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,71,67,73,67,74,67,75]
private def lh_185_1 : List Nat := [68,71,68,73,68,74,68,75,69,71,69,73,69,74,69,75,70,71,70,73,70,74,70,75,71,73,71,74,71,75,72,73,72,74,72,75,73,74,74,75,75,76]
private def lb_185_0 : List Nat := [90,69,61,103,61,103,62,47,62,48,61,48,64,47,61,104,90,69,61,103,61,103,62,47,62,48,61,48,64,47,61,104,90,70,64,114,64,114,65,47,64,48,64,48,68,37,64,47,68,91,68,91,90,70,64,114,64,114,65,47]
private def lb_185_1 : List Nat := [64,48,64,48,68,37,64,47,68,91,68,91,90,78,71,94,70,70,71,48,71,48,71,93,70,70,70,81,70,71,99,35,38,40,70,81,99,90,78,71,94,70,70,71,48,71,48,71,93,70,70,70,81,70,71,70,81,71,115,71]
private def lb_185_2 : List Nat := [115,76,66,76,65,99,35,38,42,98,67,76,75,71,115,71,115,76,66,76,65,99,35,38,44,98,67,99,90,78,71,94,70,70,71,48,71,48,71,93,70,70,70,81,70,71,70,81,71,115,71,115,76,66,76,65,99,33,38,42]
private def lb_185_3 : List Nat := [36,44,63,45,83,51,54,123,39,64,73,106,73,122,87,98,67,76,75,76,75]
private def lf_185 : LTree := LTree.leaf (List.append lh_185_0 lh_185_1) (List.append (List.append lb_185_0 lb_185_1) (List.append lb_185_2 lb_185_3))
private def lf_186 : LTree := LTree.leaf ([80,36,43,103,36,98,86,38,107,55,41,49,122,43,74,36,46,41,38,50,58,90,55,49,47,57,97,52,124] : List Nat) ([78,80,80,58,116,59,49,99,111,77,69,58,116,59,49,57,116,57,116,59,49,58,116,72,74,66,71,66,71,66,73,66,75,57,116,57,116,59,49,58,116,58,38,79,72,66,71,66,71,66,73,66,75] : List Nat)
private def lh_187_0 : List Nat := [77,36,43,103,36,98,86,38,107,55,41,50,53,46,41,59,55,41,47,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,67,73,68,71,68,73,69,71,69,73,70,71,70,73,71,73]
private def lh_187_1 : List Nat := [72,73,73,74]
private def lb_187_0 : List Nat := [75,99,35,37,121,98,67,99,76,68,36,68,36,99,33,37,63,36,44,63,47,100,55,59,80,116,99,33,37,66,36,44,63,47,100,55,59,80,116,99,33,37,66,36,44,63,47,100,55,59,104,120,65,71,65,71,99,90,69,70]
private def lb_187_1 : List Nat := [70,61,103,61,103,99,33,37,68,36,44,63,47,100,55,59,80,116,65,80,75,70,70,61,48,61,104,77,70,70,71,48,71,48,99,33,37,69,36,44,63,47,100,55,59,80,116,64,76,59,70,70,70,81,71,48,99,79,71,48]
private def lb_187_2 : List Nat := [71,48,69,73,99,33,37,70,36,44,63,47,100,55,59,80,116,64,72,116,98,67,69,73,76,65,73,71,73,71,76,65,99,33,37,67,36,44,63,47,100,55,59,80,116,65,80,75,65,71,65,71,99,69,61,103,61,103,99,35]
private def lb_187_3 : List Nat := [37,122,61,48,61,104,35,38,38,99,74,99,67,99,35,38,39,55,103,56,36,56,37,55,104,68,55,103,56,36,42,59,42,59,68,33,36,102,38,60,67,45,83,51,57,50,121,62,41,79,98,67,55,103,56,36,99,90,74,61]
private def lb_187_4 : List Nat := [103,61,103,55,103,56,36,99,35,38,45,73,65,73,71,73,71,65,75,99,106,75,65,75,71,75,71,65,73,99,106,66,71,66,71,65,73,65,75,99,74,67,71,99,35,38,46,65,73,65,75,98,67,65,73,65,75]
private def lf_187 : LTree := LTree.leaf (List.append lh_187_0 lh_187_1) (List.append (List.append lb_187_0 lb_187_1) (List.append lb_187_2 (List.append lb_187_3 lb_187_4)))
private def lf_188 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,80,41,49,119,43,73,122,43,113,121,50,58,90,55,53,125,124] : List Nat) ([90,74,36,71,36,60,56,36,36,59,56,49,56,38,56,47,99,122,106,36,71,36,60,56,36,36,59,56,49,56,38,56,47,71,73,71,73,65,72,71,73,71,73,71,73,65,72,71,73] : List Nat)
private def lf_189 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,73,36,43,73,122,43,121,66,48,49,72,50,58,90,55,49,48,64,76,59,124] : List Nat) ([122,108,77,81,58,38,68,114,68,36,57,116,36,114,58,38,75,72,65,71,65,71,78,67,72,66] : List Nat)
private def lb_190_0 : List Nat := [90,74,36,71,36,60,36,59,56,49,56,38,56,36,56,47,99,111,36,71,36,60,36,59,56,49,56,38,56,36,56,47,71,73,71,73,71,73,71,73,71,73,71,73,99,90,78,99,122,108,58,38,77,114,68,36,57,116,77,80]
private def lb_190_1 : List Nat := [58,38,75,72,78,71,65,71,78,73,72,66,58,114,58,116,58,38,70,81,71,48,57,116,57,116,99,35,38,49,58,38,72,75,76,65,99,33,38,49,36,44,63,45,83,51,54,123,39,71,56,53,99,122,110,46,91,58,114,58]
private def lb_190_2 : List Nat := [116,58,38,71,48,57,116,46,93,58,38,72,75,76,65,68,73,68,67,72,66,99,122,111,64,114,64,114,65,47,40,69,39,70,64,47,64,47,65,36,65,36,40,69,97,74,71,67,69,78,76,74,71,74,71,66,73,72,66]
private def lf_190 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,73,36,43,73,122,43,121,66,48,49,91,55,41,47,124] : List Nat) (List.append lb_190_0 (List.append lb_190_1 lb_190_2))
private def lb_191_0 : List Nat := [90,77,68,49,58,115,59,38,67,71,58,38,57,116,68,49,58,38,58,38,72,76,72,73,99,122,109,68,49,58,115,59,38,58,38,68,49,58,38,58,38,72,76,72,73,75,76,72,73,97,67,73,68,71,66,74,75,76,72,73]
private def lb_191_1 : List Nat := [99,122,109,68,49,58,115,59,38,67,71,58,38,57,116,68,49,58,38,72,76,72,73,97,70,74,66,71,68,73,75,76,72,73]
private def lf_191 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,64,41,49,119,41,88,89,43,105,100,45,122,69,50,58,65,55,41,47,57,96,118,124] : List Nat) (List.append lb_191_0 lb_191_1)
private def lb_192_0 : List Nat := [90,76,68,36,59,38,99,35,38,51,58,38,57,116,36,114,36,114,58,38,58,38,75,72,65,71,65,71,99,113,68,36,68,38,62,47,67,94,68,36,61,114,68,36,67,71,75,72,75,72,73,71,68,67,97,75,72,76,65,66]
private def lb_192_1 : List Nat := [74,65,74]
private def lf_192 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,64,41,49,119,41,88,89,43,105,100,45,122,69,50,58,90,55,49,48,57,109,75,124] : List Nat) (List.append lb_192_0 lb_192_1)
private def lf_193 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,66,41,49,119,41,88,89,43,105,100,46,64,45,48,112,43,52,106,70,55,49,50,57,120,84,69,51,43,124] : List Nat) ([112,89,59,71,47,89,115,97,82,81,71,73,67,68,76,89,59,89,48,89,48,89,48,71,91,71,59,71,47,70,81,82,66,76,72,76,72,76,75,97,76,72,75,65,66,74] : List Nat)
private def lb_194_0 : List Nat := [79,46,69,61,103,61,103,99,90,74,36,71,36,60,56,47,56,47,36,71,37,59,37,59,36,116,36,70,99,122,106,36,71,36,60,56,47,56,47,36,71,37,59,37,59,36,116,36,70,65,72,65,75,65,76,65,76,65,72,65]
private def lb_194_1 : List Nat := [75,65,76,65,76,46,69,45,80,45,69,61,114,68,71,68,71,73,71,99,90,69,71,47,71,47,71,48,99,112,80,93,80,93,80,93,79,104,79,104,79,104,80,93,80,93,71,59,76,72,79,73,79,68,76,75,70,93,70,81]
private def lb_194_2 : List Nat := [71,47,71,48,71,91,71,59,80,80,93,80,93,80,93,99,90,74,36,71,36,60,37,105,37,105,36,71,37,59,37,59,36,116,36,70,37,105,37,105,99,122,106,36,71,36,60,37,105,37,105,36,71,37,59,37,59,36,116,36]
private def lb_194_3 : List Nat := [70,37,105,37,105,65,72,65,75,65,76,97,66,65,75,72,76,69,65,72,65,75,65,76,99,122,106,36,71,36,60,37,105,37,105,36,71,37,59,37,59,36,116,36,70,37,105,97,70,69,76,72,75,65,65,72,65,75,65,76]
private def lb_194_4 : List Nat := [79,104,79,104,79,104,80,93,80,93,71,59,76,72,79,73,79,68,76,75,99,90,74,36,71,36,60,37,105,99,122,106,36,71,36,60,37,105,36,71,37,59,37,59,36,116,36,70,37,105,37,105,97,82,69,76,72,75,65,65]
private def lb_194_5 : List Nat := [72,65,75,65,76,97,71,73,67,68,79,80,36,71,37,59,37,59,36,116,36,70,37,105,37,105,37,105,99,122,106,36,71,36,60,37,105,97,66,65,75,72,76,69,80,36,71,37,59,37,59,36,116,36,70,37,105,37,105,37]
private def lb_194_6 : List Nat := [105,65,72,65,75,65,76,97,71,73,67,68,79,80,65,72,65,75,65,76,97,71,73,67,68,79,80,99,90,74,36,71,36,60,56,47,37,105,36,71,37,59,37,59,36,116,36,70,56,47,99,90,74,36,71,36,60,56,47,37]
private def lb_194_7 : List Nat := [105,36,71,37,59,37,59,36,116,36,70,56,47,65,72,65,75,65,76,99,35,38,53,65,72,65,75,65,76,99,90,74,36,71,36,60,56,47,37,105,36,71,37,59,37,59,36,116,36,70,99,33,38,53,36,44,63,45,83,51]
private def lb_194_8 : List Nat := [54,123,39,64,72,116,76,41,120,65,72,65,75,65,76]
private def lf_194 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,73,36,43,73,122,43,121,70,50,58,64,55,41,47,62,60,55,124] : List Nat) (List.append (List.append (List.append lb_194_0 lb_194_1) (List.append lb_194_2 lb_194_3)) (List.append (List.append lb_194_4 lb_194_5) (List.append lb_194_6 (List.append lb_194_7 lb_194_8))))
private def lf_195 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,73,36,43,73,122,43,121,70,48,49,91,55,41,47,59,121,81,124] : List Nat) ([122,108,77,81,77,115,58,38,68,114,68,36,57,116,36,114,75,72,65,71,65,71,72,75,72,66] : List Nat)
private def lf_196 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,65,41,49,119,41,88,89,43,105,100,46,64,46,50,58,90,55,49,49,57,112,86,64,76,59,124] : List Nat) ([122,108,77,81,77,115,59,38,68,114,58,38,57,116,36,114,58,38,58,38,75,72,65,71,65,71,72,75,65,74] : List Nat)
private def lb_197_0 : List Nat := [90,78,99,122,108,77,114,59,38,77,114,58,38,57,116,77,80,58,38,58,38,75,72,78,71,65,71,72,75,65,74,58,114,99,122,108,77,115,59,38,77,115,58,38,57,116,77,115,59,91,58,38,58,38,75,72,78,79,65,71]
private def lb_197_1 : List Nat := [72,75,65,74,59,38,70,81,58,38,57,116,57,116,99,35,38,56,58,116,58,38,58,38,72,75,76,65,99,33,38,56,36,44,63,45,83,51,54,123,39,75,104,83,74,87,67,99,122,110,46,91,58,114,46,91,59,38,58,38]
private def lb_197_2 : List Nat := [57,116,46,93,58,116,58,38,58,38,72,75,76,65,68,73,72,75,97,68,73,67,71,66,74,72,75,99,122,110,51,103,58,114,97,70,74,71,73,68,67,75,59,38,70,81,58,38,57,116,57,116,97,70,74,66,71,68,73,75]
private def lb_197_3 : List Nat := [58,116,58,38,72,75,76,65,97,70,74,66,71,68,73,97,70,74,66,71,67,73,72,75]
private def lf_197 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,65,41,49,119,41,88,89,43,105,100,46,64,46,50,58,90,55,49,49,57,112,86,124] : List Nat) (List.append (List.append lb_197_0 lb_197_1) (List.append lb_197_2 lb_197_3))
private def lh_198_0 : List Nat := [79,36,43,103,36,98,109,39,41,83,41,73,36,43,73,122,43,121,116,55,41,47,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,67,73,67,74,67,76,68]
private def lh_198_1 : List Nat := [69,68,70,68,71,68,73,68,74,68,75,68,77,69,71,69,73,70,71,70,73,71,73,72,73,73,74]
private def lb_198_0 : List Nat := [75,71,47,99,90,74,36,71,36,60,36,59,99,35,38,50,56,49,56,38,56,36,56,47,99,74,71,73,71,73,71,73,99,35,38,52,71,73,71,73,71,73,99,74,99,33,38,52,36,44,63,45,83,51,54,123,39,64,73,52]
private def lb_198_1 : List Nat := [71,73,71,73,71,73,98,69,99,76,68,36,99,90,74,36,71,36,60,36,70,99,33,38,50,36,44,88,45,83,51,54,123,64,66,93,63,36,71,37,59,37,59,36,116,99,74,65,72,65,75,71,73,99,33,38,51,36,44,88]
private def lb_198_2 : List Nat := [45,83,51,54,123,64,66,88,120,65,72,65,75,71,73,99,74,99,33,38,51,36,44,88,45,83,51,54,123,64,66,89,56,65,72,65,75,71,73,98,69,57,117,36,114,36,114,72,73,65,71,65,71,99,35,38,54,98,69,71]
private def lb_198_3 : List Nat := [47,57,116,36,114,36,114,76,72,65,71,65,71,99,90,74,36,71,36,60,56,36,99,90,78,99,122,108,77,114,58,38,77,114,68,36,57,116,77,80,75,72,78,71,65,71,72,75,72,66,58,114,99,122,108,77,115,58,38,77]
private def lb_198_4 : List Nat := [115,68,36,57,116,77,115,59,91,75,72,78,79,65,71,72,75,72,66,58,38,70,81,71,48,57,116,57,116,99,35,38,55,58,116,72,75,76,65,99,33,38,55,36,44,63,45,83,51,54,123,39,71,56,53,99,122,110,46,91]
private def lb_198_5 : List Nat := [58,114,46,91,58,38,71,48,57,116,46,93,58,116,72,75,76,65,68,73,72,75,72,66,72,75,72,66,56,49,56,38,56,36,56,47,36,59,99,74,71,73,71,73,65,75,99,35,38,57,71,73,71,73,65,75,99,74,99,33]
private def lb_198_6 : List Nat := [38,57,36,44,63,45,83,51,54,123,39,64,72,117,72,63,91,71,73,71,73,65,75,98,69]
private def lf_198 : LTree := LTree.leaf (List.append lh_198_0 lh_198_1) (List.append (List.append lb_198_0 (List.append lb_198_1 lb_198_2)) (List.append (List.append lb_198_3 lb_198_4) (List.append lb_198_5 lb_198_6)))
private def lh_199_0 : List Nat := [77,36,43,103,36,98,109,39,41,83,41,73,57,43,106,83,55,41,47,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,67,73,68,71,68,73,69,71,69,73,70,71,70,73,71,73]
private def lh_199_1 : List Nat := [72,73,73,74]
private def lb_199_0 : List Nat := [67,55,104,99,68,99,74,36,71,36,60,56,36,56,47,56,49,56,38,99,122,106,36,71,36,60,56,36,56,47,56,49,56,38,71,73,71,73,65,72,65,72,71,73,71,73,65,72,65,72,42,60,75,71,47,36,114,99,35,38]
private def lb_199_1 : List Nat := [48,99,90,74,36,71,36,60,37,59,99,108,68,36,36,114,58,38,57,117,36,114,72,73,65,71,65,71,65,72,72,66,36,71,37,59,36,116,99,74,65,72,65,75,65,72,99,122,108,68,36,36,114,59,38,58,38,36,114,58]
private def lb_199_2 : List Nat := [38,58,38,72,73,65,71,65,71,65,72,65,74,65,72,65,75,65,72,99,122,108,68,36,36,114,59,38,57,117,36,114,58,38,72,73,65,71,65,71,65,72,65,74,71,47,57,116,36,114,76,72,65,71,65,71,99,90,74,36]
private def lb_199_3 : List Nat := [71,36,60,56,36,56,36,56,49,56,38,56,47,36,59,99,122,106,36,71,36,60,56,36,56,36,56,49,56,38,56,47,36,59,71,73,71,73,65,72,65,75,71,73,71,73,65,72,65,75,98,69,45,70,68,99,75,71,47,36]
private def lb_199_4 : List Nat := [114,99,90,74,36,71,36,60,56,47,36,59,56,49,56,38,56,36,99,122,106,36,71,36,60,56,47,36,59,56,49,56,38,56,36,71,73,71,73,65,72,71,73,71,73,71,73,65,72,71,73,99,90,74,36,71,36,60,36,116]
private def lb_199_5 : List Nat := [99,108,68,36,36,114,58,38,57,117,36,114,72,73,65,71,65,71,72,66,36,71,37,59,37,59,99,74,65,72,65,75,65,72,99,122,108,68,36,36,114,59,38,58,38,36,114,58,38,58,38,72,73,65,71,65,71,65,74,65]
private def lb_199_6 : List Nat := [72,65,75,65,72,99,122,108,68,36,36,114,59,38,57,117,36,114,58,38,72,73,65,71,65,71,65,74,71,47,57,116,36,114,76,72,65,71,65,71,65,72,99,90,74,36,71,36,60,56,47,56,36,56,49,56,38,56,36,36]
private def lb_199_7 : List Nat := [59,99,122,106,36,71,36,60,56,47,56,36,56,49,56,38,56,36,36,59,71,73,71,73,65,72,65,75,71,73,71,73,65,72,65,75,98,69,42,59,35,38,58]
private def lf_199 : LTree := LTree.leaf (List.append lh_199_0 lh_199_1) (List.append (List.append (List.append lb_199_0 lb_199_1) (List.append lb_199_2 lb_199_3)) (List.append (List.append lb_199_4 lb_199_5) (List.append lb_199_6 lb_199_7)))
private def lf_200 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,81,41,49,119,43,73,122,46,41,38,48,80,67,55,41,47,124] : List Nat) ([90,74,36,71,36,60,36,70,56,36,56,49,56,38,36,59,36,59,99,122,106,36,71,36,60,36,70,56,36,56,49,56,38,36,59,36,59,71,73,71,73,71,73,65,72,71,73,71,73,71,73,65,72] : List Nat)
private def lb_201_0 : List Nat := [90,74,56,47,36,60,99,122,106,56,47,36,60,36,116,37,70,36,60,36,59,36,59,76,71,65,76,65,76,65,72,65,72,36,116,37,70,36,60,36,59,36,59,99,122,106,56,47,36,60,40,36,36,116,37,70,36,60,36,59]
private def lb_201_1 : List Nat := [36,59,65,76,65,76,65,72,65,72,65,76,65,76,65,72,65,72]
private def lf_201 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,81,41,49,119,43,74,59,48,72,75,50,58,65,55,41,47,124] : List Nat) (List.append lb_201_0 lb_201_1)
private def lf_202 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,81,41,49,118,41,73,57,46,40,103,48,72,75,50,58,90,55,49,101,124] : List Nat) ([90,74,56,47,56,36,57,116,56,38,56,47,75,65,71,73,99,112,58,114,58,114,58,36,57,116,39,70,39,70,58,114,72,74,66,71,66,73,66,72,65,76] : List Nat)
private def lf_203 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,81,41,49,119,43,74,59,46,64,42,48,80,67,55,41,47,57,65,105,124] : List Nat) ([122,106,61,103,36,60,56,47,36,59,36,59,56,47,67,71,73,71,65,76,65,72] : List Nat)
private def lf_204 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,65,40,123,83,41,73,57,46,40,103,48,72,75,50,58,90,55,49,49,62,60,55,124] : List Nat) ([122,106,40,48,36,60,56,47,56,36,40,36,56,38,36,59,36,59,56,47,71,73,66,71,65,76,65,72] : List Nat)
private def lf_205 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,73,36,43,73,125,44,40,37,46,41,37,50,58,90,55,49,47,124] : List Nat) ([110,58,114,58,114,58,114,40,69,39,70,57,116,40,36,40,36,72,75,66,71,66,71,66,73] : List Nat)
private def lf_206 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,73,36,43,73,125,44,40,37,46,41,37,50,58,90,55,53,125,124] : List Nat) ([90,74,71,49,36,60,99,33,37,87,38,60,67,45,83,51,57,50,44,62,49,61,56,38,56,36,99,35,38,65,98,78,76,65,71,73,99,33,38,65,36,44,63,45,83,51,54,123,39,64,88,43,71,73,71,73] : List Nat)
private def lf_207 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,65,41,49,119,41,88,89,43,121,44,46,41,37,50,58,90,55,49,49,124] : List Nat) ([122,106,40,48,36,60,40,48,40,48,40,36,56,38,56,36,40,36,40,36,71,73,66,71,71,73,71,73] : List Nat)
private def lb_208_0 : List Nat := [90,74,56,47,36,60,99,122,106,56,47,36,60,36,59,37,70,36,60,36,116,76,71,65,76,65,76,65,72,71,73,36,59,37,70,36,60,36,116,99,122,106,56,47,36,60,40,36,36,59,37,70,36,60,36,116,65,76,65,76]
private def lb_208_1 : List Nat := [65,72,71,73,65,76,65,76,65,72,71,73]
private def lf_208 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,73,36,43,74,59,48,57,63,52,114,42,55,53,125,124] : List Nat) (List.append lb_208_0 lb_208_1)
private def lb_209_0 : List Nat := [90,74,56,47,36,60,99,122,106,56,47,36,60,56,36,37,70,36,60,36,116,36,59,76,71,65,76,65,76,65,72,65,75,56,36,37,70,36,60,36,116,36,59,99,122,106,56,47,36,60,40,36,56,36,37,70,36,60,36,116]
private def lb_209_1 : List Nat := [36,59,65,76,65,76,65,72,65,75,65,76,65,76,65,72,65,75]
private def lf_209 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,73,36,43,74,59,48,80,67,52,114,42,55,49,73,124] : List Nat) (List.append lb_209_0 lb_209_1)
private def lf_210 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,73,36,43,74,53,46,40,102,50,58,90,55,49,44,62,52,83,124] : List Nat) ([122,106,61,103,36,60,56,47,37,94,56,47,67,71,73,71,65,76,65,76] : List Nat)
private def lf_211 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,64,41,49,119,41,88,89,45,82,91,46,56,91,55,41,47,57,97,79,124] : List Nat) ([122,106,40,48,36,60,56,47,37,94,40,36,56,38,56,36,56,47,71,73,66,71,65,76,65,76] : List Nat)
private def lf_212 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,73,36,43,74,59,46,56,46,48,80,67,55,41,47,57,65,104,124] : List Nat) ([122,106,61,103,36,60,56,47,36,82,56,47,37,94,67,71,73,71,65,76,65,76] : List Nat)
private def lf_213 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,65,41,49,119,41,88,89,46,40,102,46,64,43,50,58,90,55,49,49,62,52,83,124] : List Nat) ([122,106,40,48,36,60,56,47,36,82,40,36,56,38,56,36,56,47,37,94,71,73,66,71,65,76,65,76] : List Nat)
private def lf_214 : LTree := LTree.leaf ([81,36,43,103,36,98,86,37,63,88,39,41,83,41,73,36,43,58,85,46,40,102,46,64,63,55,41,47,62,48,114,124] : List Nat) ([112,71,48,61,115,49,103,69,73,69,73,73,67,66,72] : List Nat)
private def lf_215 : LTree := LTree.leaf ([84,36,43,103,36,98,86,37,63,88,39,41,68,41,49,119,41,88,89,44,55,51,46,40,102,46,64,45,50,58,90,55,49,52,62,48,114,124] : List Nat) ([122,106,40,48,36,60,37,72,37,94,56,69,56,36,37,72,37,94,36,117,36,117,71,73,65,67,65,76,66,65] : List Nat)
private def lf_216 : LTree := LTree.leaf ([84,36,43,103,36,98,86,37,63,88,39,41,83,41,73,36,43,74,38,44,63,43,46,56,46,48,96,84,50,58,90,55,49,52,62,48,114,124] : List Nat) ([122,106,52,69,36,60,37,72,37,94,56,69,56,36,37,72,37,94,36,117,36,117,70,65,71,73,65,67,65,76] : List Nat)
private def lf_217 : LTree := LTree.leaf ([84,36,43,103,36,98,86,37,63,88,39,41,83,41,73,36,43,74,38,44,63,43,46,56,46,48,49,76,50,58,90,55,49,100,66,113,64,124] : List Nat) ([122,106,94,37,36,60,37,72,56,69,56,36,37,72,37,94,36,117,36,117,37,94,83,65,71,73,65,67,65,76,71,80] : List Nat)
private def lf_218 : LTree := LTree.leaf ([85,36,43,103,36,98,86,37,63,88,39,41,69,41,49,119,41,88,89,44,55,51,46,40,102,46,64,48,50,58,90,55,49,53,62,48,114,71,98,112,124] : List Nat) ([122,106,40,48,36,60,37,72,41,37,56,69,56,36,37,72,37,94,36,117,36,117,37,94,71,73,65,67,65,76,71,80] : List Nat)
private def lf_219 : LTree := LTree.leaf ([82,36,43,103,36,98,91,38,107,55,39,96,63,41,73,36,43,74,59,46,56,46,48,57,63,55,41,47,57,112,112,66,116,67,124] : List Nat) ([122,106,40,48,36,60,56,47,36,59,37,72,56,69,56,36,56,47,37,94,71,73,66,71,65,76,71,73] : List Nat)
private def lf_220 : LTree := LTree.leaf ([83,36,43,103,36,98,91,38,107,55,39,103,125,41,73,36,43,74,59,46,56,46,48,104,71,55,41,47,57,120,60,62,48,114,124] : List Nat) ([122,106,40,48,36,60,56,47,56,36,37,72,56,69,56,36,56,47,37,94,36,59,71,73,66,71,65,76,65,75] : List Nat)
private def lh_221_0 : List Nat := [81,36,43,103,36,98,91,38,107,55,41,49,119,41,88,89,46,40,102,46,64,63,55,41,47,62,48,114,124,65,67,65,68,65,69,65,70,65,72,65,76,65,78,66,67,66,68,66,69,66,70,66,72,66,73,66,76,66,78,67]
private def lh_221_1 : List Nat := [68,67,69,67,70,67,71,67,73,67,74,67,76,67,78,68,69,68,71,68,73,68,76,68,78,69,70,69,71,69,72,69,73,69,74,69,75,69,77,70,71,70,73,70,76,70,78,71,73,71,76,71,78,72,73,72,76,72,78,73]
private def lh_221_2 : List Nat := [74,73,78,74,76,74,78,75,76,75,78,76,77,77,78,78,79]
private def lb_221_0 : List Nat := [90,75,99,90,68,55,104,43,59,99,35,38,74,42,59,56,69,43,37,44,48,43,59,43,93,43,93,68,90,80,71,48,99,74,37,94,56,36,37,94,36,117,36,117,99,35,38,75,71,73,65,67,65,76,99,35,38,76,49,103]
private def lb_221_1 : List Nat := [61,115,61,115,69,73,69,73,73,67,99,74,99,35,38,77,56,36,37,94,36,117,36,117,37,94,99,35,38,78,71,73,65,67,65,76,71,80,99,74,36,60,36,59,37,72,56,36,37,94,99,35,38,79,71,73,99,106,68,71]
private def lb_221_2 : List Nat := [71,73,65,76,71,73,65,76,71,73,70,71,70,71,59,105,36,114,37,72,76,80,65,71,65,71,65,78,99,74,36,60,56,36,56,36,37,94,36,59,99,35,38,80,71,73,99,106,68,71,71,73,65,76,65,75,65,76,65,75]
private def lf_221 : LTree := LTree.leaf (List.append lh_221_0 (List.append lh_221_1 lh_221_2)) (List.append lb_221_0 (List.append lb_221_1 lb_221_2))
private def lf_222 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,73,36,43,74,59,46,56,46,48,96,100,55,41,47,57,65,104,66,116,67,124] : List Nat) ([122,106,61,103,36,60,56,47,37,94,56,47,37,94,36,82,67,71,73,71,65,76,73,78] : List Nat)
private def lf_223 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,66,41,49,119,41,88,89,46,40,102,46,64,45,48,112,43,55,41,47,57,112,63,62,48,114,124] : List Nat) ([114,83,115,86,103,40,80,40,69,39,70,84,59,86,36,40,36,40,80,40,80,80,76,66,71,66,71,66,73,97,81,65,72,75,76,78] : List Nat)
private def lf_224 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,66,41,49,119,41,88,89,46,40,102,46,64,45,50,58,90,55,49,50,62,48,114,124] : List Nat) ([90,74,40,48,36,60,56,47,37,94,40,36,56,38,56,36,56,47,37,94,36,82,71,73,66,71,65,76,99,35,38,83] : List Nat)
private def lf_225 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,83,41,73,36,43,74,38,46,40,102,46,64,45,48,112,43,55,41,47,57,112,63,62,48,114,124] : List Nat) ([122,107,59,37,59,37,38,36,36,70,57,116,36,114,97,65,71,68,74,70,78,76,38,47,58,38,58,38,72,81,65,71,65,71,97,65,71,68,74,70,78,65,74] : List Nat)
private def lh_226_0 : List Nat := [80,36,43,103,36,98,109,39,41,83,41,73,36,43,74,59,46,56,46,50,58,90,55,49,100,124,65,67,65,68,65,69,65,70,65,72,65,76,66,67,66,68,66,69,66,70,66,72,66,73,66,76,67,68,67,69,67,70,67,71]
private def lh_226_1 : List Nat := [67,73,67,74,67,76,68,69,68,71,68,73,68,76,69,70,69,71,69,72,69,73,69,74,69,75,69,77,70,71,70,73,70,76,71,73,71,76,72,73,72,76,73,74,74,76,75,76,76,77]
private def lb_226_0 : List Nat := [78,61,115,71,48,71,48,99,74,36,60,36,82,99,35,38,72,56,36,56,47,37,94,99,35,38,73,71,73,99,106,68,71,71,73,65,76,65,76,65,76,65,76,70,93,70,81,71,48,61,114,99,35,38,81,76,65,73,71,73]
private def lb_226_1 : List Nat := [71,99,74,36,60,37,94,99,35,38,82,56,36,37,94,36,82,99,35,38,84,71,73,99,74,68,71,71,73,65,76,99,35,38,85,65,76,99,74,99,33,38,83,36,44,63,45,83,51,54,123,39,64,72,116,76,41,120,71,73]
private def lb_226_2 : List Nat := [99,33,38,85,36,44,63,45,83,51,54,123,39,64,72,116,76,41,120,65,76]
private def lf_226 : LTree := LTree.leaf (List.append lh_226_0 lh_226_1) (List.append lb_226_0 (List.append lb_226_1 lb_226_2))
private def lf_227 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,67,41,49,119,41,88,89,44,39,106,45,114,67,46,79,75,50,58,90,55,49,48,62,48,116,124] : List Nat) ([122,107,59,37,60,38,37,103,36,70,59,37,36,114,58,38,36,114,59,37,59,37,72,79,65,71,65,71,72,79,65,82] : List Nat)
private def lf_228 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,83,41,73,36,43,74,36,44,47,98,46,40,105,48,80,51,50,58,90,55,49,48,62,48,116,124] : List Nat) ([122,111,58,114,58,114,40,80,40,69,39,70,57,116,40,36,58,114,40,36,40,80,72,75,66,71,66,71,69,78] : List Nat)
private def lb_229_0 : List Nat := [90,69,61,115,40,48,61,103,40,69,39,70,40,36,40,48,40,36,40,36,90,78,61,115,49,58,49,58,61,47,99,122,106,55,106,36,60,56,47,37,70,56,38,56,36,71,60,71,60,37,70,76,65,71,73,76,71,65,78,65]
private def lb_229_1 : List Nat := [76,48,80,49,58,61,114,61,114,61,114,69,66,99,90,74,90,48,36,60,56,47,99,33,37,85,38,60,67,45,83,51,57,50,44,62,57,50,67,42,100,56,38,56,36,99,35,38,87,98,79,56,47,56,47,76,65,71,73,99]
private def lb_229_2 : List Nat := [33,38,87,36,44,63,45,83,51,54,123,39,64,74,42,73,114,116,71,73,65,76,73,71,73,71,99,90,74,71,48,36,60,37,94,99,33,37,86,38,60,67,45,83,51,57,50,44,62,57,50,67,42,100,56,38,56,36,99,35]
private def lb_229_3 : List Nat := [38,88,98,79,56,47,37,94,76,65,71,73,99,33,38,88,36,44,63,45,83,51,54,123,39,64,74,42,73,114,116,71,73,65,76]
private def lf_229 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,73,36,43,74,36,44,47,98,46,41,39,50,58,90,55,49,100,124] : List Nat) (List.append (List.append lb_229_0 lb_229_1) (List.append lb_229_2 lb_229_3))
private def lb_230_0 : List Nat := [122,113,71,81,48,80,71,48,71,48,71,81,70,93,70,81,71,48,70,81,71,94,70,93,97,76,74,73,66,72,77,79,97,76,65,72,79,67,74,78,97,76,65,72,79,67,74,78,76,74,76,65,76,74,97,76,74,73,66,72]
private def lb_230_1 : List Nat := [77,97,76,65,72,79,67,74]
private def lf_230 : LTree := LTree.leaf ([85,36,43,103,36,98,109,39,41,83,41,73,36,43,74,36,44,47,100,46,79,53,48,80,52,49,38,75,55,41,47,57,65,51,62,48,86,73,114,116,124] : List Nat) (List.append lb_230_0 lb_230_1)
private def lb_231_0 : List Nat := [90,81,71,81,99,122,113,56,82,36,60,37,49,36,59,37,49,36,70,36,59,65,37,56,47,37,94,37,94,76,65,71,73,74,67,71,73,65,76,71,48,71,48,71,81,70,93,70,81,71,48,70,81,99,122,113,61,115,71,48]
private def lb_231_1 : List Nat := [71,48,70,93,70,81,71,94,70,93,61,114,62,93,62,93,76,74,76,65,76,74,73,71,73,74,71,94,70,93,97,76,74,73,66,72,77,79,99,35,38,90,97,76,65,72,79,67,74,78,97,76,65,72,79,67,74,78,76,74]
private def lb_231_2 : List Nat := [76,65,76,74,97,76,74,73,66,72,77,99,33,38,90,36,44,63,45,83,51,54,123,39,64,72,116,74,46,108,97,76,65,72,79,67,74]
private def lf_231 : LTree := LTree.leaf ([85,36,43,103,36,98,109,39,41,83,41,73,36,43,74,36,44,47,100,46,79,53,48,80,52,49,38,75,55,41,47,57,65,51,62,48,86,124] : List Nat) (List.append lb_231_0 (List.append lb_231_1 lb_231_2))
private def lb_232_0 : List Nat := [122,113,71,81,48,80,71,48,71,48,71,81,70,93,70,81,71,48,70,81,70,93,97,76,75,66,71,67,77,86,97,76,75,66,71,67,77,86,97,76,65,72,86,67,74,78,97,76,65,72,86,67,74,78,70,93,70,93,76,74]
private def lb_232_1 : List Nat := [76,65,76,74,97,76,75,66,71,67,77,97,76,65,72,86,67,74]
private def lf_232 : LTree := LTree.leaf ([87,36,43,103,36,98,109,39,41,83,41,73,36,42,62,41,44,39,106,44,94,108,46,79,53,48,80,52,49,38,75,55,41,47,57,65,51,62,48,93,65,46,122,124] : List Nat) (List.append lb_232_0 lb_232_1)
private def lb_233_0 : List Nat := [90,81,71,81,99,122,113,57,71,36,60,37,49,36,59,37,49,36,59,65,37,65,37,56,47,37,94,37,94,36,59,36,59,76,65,71,73,74,67,71,73,65,76,71,48,71,48,71,81,70,93,70,81,71,48,70,81,99,122,113]
private def lb_233_1 : List Nat := [61,115,71,48,71,48,70,93,70,81,70,93,61,114,61,114,62,93,62,93,70,93,70,93,76,74,76,65,76,74,73,71,73,74,70,93,97,76,75,66,71,67,77,86,97,76,75,66,71,67,77,86,99,35,38,93,97,76,65,72]
private def lb_233_2 : List Nat := [86,67,74,78,97,76,65,72,86,67,74,78,70,93,70,93,76,74,76,65,76,74,97,76,75,66,71,67,77,99,33,38,93,36,44,63,45,83,51,54,123,39,64,72,116,74,62,51,83,63,83,97,76,65,72,86,67,74]
private def lf_233 : LTree := LTree.leaf ([87,36,43,103,36,98,109,39,41,83,41,73,36,42,62,41,44,39,106,44,94,108,46,79,53,48,80,52,49,38,75,55,41,47,57,65,51,62,48,93,65,49,100,124] : List Nat) (List.append lb_233_0 (List.append lb_233_1 lb_233_2))
private def lf_234 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,66,41,49,119,41,88,89,44,39,106,46,41,39,50,58,90,55,49,47,60,47,87,124] : List Nat) ([122,106,71,48,36,60,56,47,56,38,56,36,86,115,86,115,36,59,76,65,71,73,81,67,71,73] : List Nat)
private def lf_235 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,83,41,73,36,43,74,36,44,47,100,46,79,75,50,58,90,55,49,47,57,97,56,62,52,83,124] : List Nat) ([122,111,58,114,58,114,40,69,39,70,57,116,40,36,58,114,40,36,58,116,72,75,66,71,66,71,72,75,97,72,75,69,73,71,74] : List Nat)
private def lf_236 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,66,41,49,119,41,88,89,44,39,106,46,41,39,50,58,90,55,49,50,62,52,83,124] : List Nat) ([122,106,40,48,36,60,40,48,56,47,40,36,56,38,56,36,40,48,40,36,40,36,71,73,66,71,71,73,65,76] : List Nat)
private def lh_237_0 : List Nat := [81,36,43,103,36,98,109,39,41,83,41,73,36,43,74,36,44,47,100,48,80,67,55,41,47,62,52,83,124,65,67,65,68,65,69,65,70,65,72,65,76,66,67,66,68,66,69,66,70,66,72,66,73,66,76,67,68,67,69,67]
private def lh_237_1 : List Nat := [70,67,71,67,73,67,74,67,76,68,69,68,70,68,71,68,73,68,74,68,75,68,76,68,77,68,78,69,71,69,73,70,71,70,73,70,76,71,73,71,76,72,73,72,76,73,74,74,76,75,76,76,77]
private def lb_237_0 : List Nat := [74,99,35,38,89,56,47,99,74,99,90,69,61,115,61,103,61,103,61,48,61,48,77,70,61,114,61,47,61,114,61,114,90,69,61,115,61,103,61,103,61,48,61,48,77,70,61,114,61,47,61,114,61,114,90,70,65,37,64,114]
private def lb_237_1 : List Nat := [64,114,64,48,64,48,71,48,64,47,65,36,65,36,65,36,65,81,65,81,90,70,65,37,64,114,64,114,64,48,64,48,71,48,64,47,65,36,65,36,65,36,65,81,65,81,90,77,68,94,68,115,58,116,59,38,67,70,58,38]
private def lb_237_2 : List Nat := [57,116,58,38,99,35,38,91,98,79,68,94,68,94,68,115,68,115,75,66,75,65,99,77,75,66,75,65,99,35,38,94,75,78,75,76,99,33,38,91,36,44,63,45,83,51,54,123,39,64,74,95,73,112,104,75,78,75,76,61]
private def lb_237_3 : List Nat := [114,61,114,67,71,73,71,71,73,65,76,56,36,99,75,70,82,59,38,70,82,36,114,36,114,36,114,99,35,38,95,65,71,65,71,99,90,74,71,48,36,60,56,47,36,82,38,38,56,36,99,35,38,96,98,79,36,59,76,65]
private def lb_237_4 : List Nat := [71,73,99,33,38,96,36,44,63,45,83,51,54,123,39,64,73,105,74,87,67,65,75,65,74,99,106,68,71,71,73,71,73,65,76,98,79,99,35,38,97,71,73,99,106,68,71,71,73,71,73,65,76,71,73,65,76]
private def lf_237 : LTree := LTree.leaf (List.append lh_237_0 lh_237_1) (List.append (List.append lb_237_0 lb_237_1) (List.append lb_237_2 (List.append lb_237_3 lb_237_4)))
private def lh_238_0 : List Nat := [78,36,43,103,36,98,109,39,41,83,41,73,36,43,74,59,50,58,90,55,53,125,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,67,73,67,74,67,76,68]
private def lh_238_1 : List Nat := [71,68,73,69,71,69,73,70,71,70,73,71,73,72,73,73,74]
private def lb_238_0 : List Nat := [76,68,36,99,68,55,104,99,33,38,48,36,44,88,47,100,55,54,123,64,65,80,75,42,59,90,74,36,71,36,60,36,70,99,33,38,50,36,44,88,45,83,51,54,123,64,66,93,63,56,49,56,38,56,36,56,47,99,74,71]
private def lb_238_1 : List Nat := [73,71,73,71,73,99,33,38,52,36,44,88,45,83,51,54,123,64,66,88,120,71,73,71,73,71,73,99,74,99,33,38,52,36,44,88,45,83,51,54,123,64,66,89,56,71,73,71,73,71,73,99,68,55,104,55,104,42,59,68]
private def lb_238_2 : List Nat := [74,99,35,38,66,98,69,99,106,61,114,61,114,67,71,73,71,71,73,71,73,56,38,56,36,99,106,68,71,71,73,71,73,71,73,98,78,99,35,38,67,71,73,99,106,68,71,71,73,71,73,71,73,71,73,71,73,99,75,99]
private def lb_238_3 : List Nat := [90,74,37,72,36,60,36,117,99,33,36,70,36,44,63,47,100,55,59,82,40,63,56,100,36,60,36,116,99,74,65,76,65,76,65,72,99,35,37,120,65,76,65,76,65,72,99,74,99,33,37,120,36,44,63,45,83,51,54,123]
private def lb_238_4 : List Nat := [39,64,80,71,65,76,65,76,65,72,99,35,38,68,57,117,36,114,72,73,65,71,65,71,65,72,99,35,38,69,68,36,36,114,36,114,75,72,65,71,65,71,99,90,69,61,115,61,103,61,103,99,74,36,60,56,47,37,94,99]
private def lb_238_5 : List Nat := [35,38,70,56,36,56,47,99,35,38,71,71,73,99,106,68,71,71,73,65,76,65,76,65,76,65,76,70,93,70,81,71,48,61,114,35,38,86,99,68,55,104,43,93,42,59,55,104,68,35,38,98]
private def lf_238 : LTree := LTree.leaf (List.append lh_238_0 lh_238_1) (List.append (List.append lb_238_0 (List.append lb_238_1 lb_238_2)) (List.append lb_238_3 (List.append lb_238_4 lb_238_5)))
private def lh_239_0 : List Nat := [79,36,43,103,36,98,87,38,107,55,41,50,53,45,122,40,46,56,91,55,41,47,62,44,112,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,66,76,67,69,67,71,67,73,67,76,68,69]
private def lh_239_1 : List Nat := [68,71,68,73,68,76,69,70,69,71,69,72,69,73,69,74,69,76,70,71,70,73,70,76,71,73,71,76,72,73,72,76,73,74,74,76,75,76]
private def lb_239_0 : List Nat := [75,74,59,74,59,99,77,68,38,68,38,67,71,68,38,99,33,37,123,36,44,63,45,83,51,54,123,64,64,76,59,75,65,65,71,65,71,99,33,37,123,36,44,63,45,83,51,54,123,64,64,83,120,99,79,68,91,68,38,68]
private def lb_239_1 : List Nat := [38,68,91,67,71,68,38,99,90,70,48,81,61,103,61,103,48,81,48,81,48,81,90,78,68,93,68,93,68,38,68,38,68,93,67,71,68,38,73,82,68,94,69,38,75,79,75,65,99,33,37,125,36,44,63,45,83,51,54,123]
private def lb_239_2 : List Nat := [64,64,72,116,74,87,67,98,67,99,90,78,68,93,68,93,68,38,68,38,68,93,67,71,68,38,69,38,75,79,75,65,99,33,37,125,36,44,63,45,83,51,54,123,64,64,72,116,76,112,43,98,67,75,76,75,76,75,77,75]
private def lb_239_3 : List Nat := [65,76,71,76,71,76,73,73,93,74,59,99,33,38,37,36,44,63,45,83,51,54,123,64,64,76,59,77,65,65,71,65,71,99,33,38,37,36,44,63,45,83,51,54,123,64,64,83,120,99,77,68,37,68,37,99,79,74,80,74]
private def lb_239_4 : List Nat := [60,74,60,74,80,73,94,99,90,70,48,80,71,47,71,47,48,80,48,80,48,80,90,78,68,105,67,59,68,37,68,37,67,59,67,70,68,37,74,82,67,60,68,104,75,73,75,65,99,33,37,125,36,44,63,45,83,51,61,105]
private def lb_239_5 : List Nat := [93,59,114,75,74,87,67,98,67,99,90,78,68,105,67,59,68,37,68,37,67,59,67,70,68,37,68,104,75,73,75,65,99,33,37,125,36,44,63,45,83,51,61,105,93,59,114,75,76,112,43,98,67,75,76,75,76,74,60,77]
private def lb_239_6 : List Nat := [75,77,65,73,71,73,71,73,76,67,70,68,37,99,33,38,36,36,44,63,45,83,51,61,105,93,59,114,85,75,65,65,71,65,71,99,33,38,36,36,44,63,45,83,51,61,105,93,60,40,118,65,75]
private def lf_239 : LTree := LTree.leaf (List.append lh_239_0 lh_239_1) (List.append (List.append lb_239_0 (List.append lb_239_1 lb_239_2)) (List.append (List.append lb_239_3 lb_239_4) (List.append lb_239_5 lb_239_6)))
private def lh_240_0 : List Nat := [78,36,43,103,36,98,87,38,107,55,41,50,53,45,122,66,50,58,90,55,49,44,57,81,46,124,65,67,65,68,65,69,65,70,65,72,65,74,66,67,66,68,66,69,66,70,66,72,66,73,66,76,67,71,67,73,67,74,67,76]
private def lh_240_1 : List Nat := [68,71,68,73,68,74,68,76,69,71,69,73,69,74,69,76,70,71,70,73,70,74,70,76,71,73,71,74,71,76,72,73,72,74,72,76,73,74,74,76,75,76]
private def lb_240_0 : List Nat := [90,69,61,103,61,103,62,47,62,49,61,49,64,47,61,105,90,69,61,103,61,103,62,47,62,49,61,49,64,47,61,105,90,70,64,114,64,114,65,47,64,48,64,48,71,48,64,47,71,91,71,91,90,70,64,114,64,114,65,47]
private def lb_240_1 : List Nat := [64,48,64,48,71,48,64,47,71,91,71,91,90,78,68,94,67,59,68,37,68,37,68,93,67,59,67,70,99,33,38,40,36,44,63,45,83,51,54,123,64,64,72,116,74,87,67,67,60,67,70,99,90,78,68,94,67,59,68,37]
private def lb_240_2 : List Nat := [68,37,68,93,67,59,67,70,67,60,67,70,68,104,68,104,75,66,75,65,99,33,38,42,36,44,63,45,83,51,54,123,64,64,72,116,73,114,116,98,67,75,76,68,104,68,104,75,66,75,65,99,33,38,44,36,44,63,45,83]
private def lb_240_3 : List Nat := [51,54,123,64,64,72,116,73,114,116,98,67,99,90,78,68,94,67,59,68,37,68,37,68,93,67,59,67,70,67,60,67,70,68,104,68,104,75,66,75,65,99,33,38,42,36,44,63,45,83,51,54,123,64,64,73,106,73,122,87]
private def lb_240_4 : List Nat := [98,67,75,76,75,76]
private def lf_240 : LTree := LTree.leaf (List.append lh_240_0 lh_240_1) (List.append (List.append lb_240_0 lb_240_1) (List.append lb_240_2 (List.append lb_240_3 lb_240_4)))
private def lh_241_0 : List Nat := [77,36,43,103,36,98,87,38,107,55,41,50,53,45,122,87,55,41,47,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,67,73,68,71,68,73,69,71,69,73,70,71,70,73,71,73]
private def lh_241_1 : List Nat := [72,73,73,74]
private def lb_241_0 : List Nat := [76,99,33,37,121,36,44,63,45,83,51,54,123,64,98,67,99,75,71,47,71,47,99,33,37,63,36,44,63,47,100,55,61,105,90,99,33,37,66,36,44,63,47,100,55,61,105,90,99,33,37,66,36,44,63,47,100,55,62,39]
private def lb_241_1 : List Nat := [95,65,71,65,71,99,90,69,67,59,61,103,61,103,99,33,37,68,36,44,63,47,100,55,61,105,90,65,80,75,67,59,61,49,61,105,77,67,59,68,37,68,37,99,33,37,69,36,44,63,47,100,55,61,105,90,64,76,59,67]
private def lb_241_2 : List Nat := [59,67,70,68,37,99,79,68,37,68,37,69,73,99,33,37,70,36,44,63,47,100,55,61,105,90,64,72,116,98,67,69,73,75,65,73,71,73,71,75,65,99,33,37,67,36,44,63,47,100,55,61,105,90,65,80,75,65,71,65]
private def lb_241_3 : List Nat := [71,99,69,61,103,61,103,99,33,37,122,36,44,63,45,83,51,54,123,64,65,80,75,61,49,61,105,35,38,100,99,74,99,67,99,33,38,39,36,44,63,45,83,51,54,123,64,65,80,75,55,103,56,47,56,48,55,104,68,55]
private def lb_241_4 : List Nat := [103,56,47,42,59,42,59,68,33,36,102,38,60,67,45,83,51,57,50,122,59,106,104,98,67,55,103,56,47,99,90,74,61,103,61,103,55,103,56,47,99,35,38,101,73,65,73,71,73,71,65,76,99,106,76,65,76,71,76,71]
private def lb_241_5 : List Nat := [65,73,99,106,66,71,66,71,65,73,65,76,99,74,67,71,99,33,38,46,36,44,63,45,83,51,54,123,64,64,73,37,65,73,65,76,98,67,65,73,65,76]
private def lf_241 : LTree := LTree.leaf (List.append lh_241_0 lh_241_1) (List.append (List.append lb_241_0 (List.append lb_241_1 lb_241_2)) (List.append lb_241_3 (List.append lb_241_4 lb_241_5)))
private def lh_242_0 : List Nat := [81,36,43,103,36,98,91,38,107,55,41,49,120,41,88,89,45,122,41,46,64,63,55,41,47,59,114,49,124,65,67,65,68,65,69,65,70,65,72,65,75,65,78,66,67,66,68,66,69,66,70,66,72,66,73,66,75,66,78,67]
private def lh_242_1 : List Nat := [68,67,69,67,70,67,71,67,73,67,74,67,75,67,78,68,69,68,71,68,73,68,75,68,78,69,70,69,71,69,72,69,73,69,74,69,76,69,77,70,71,70,73,70,75,70,78,71,73,71,75,71,78,72,73,72,75,72,78,73]
private def lh_242_2 : List Nat := [74,73,78,74,75,74,78,75,76,75,77,76,78,77,78,78,79]
private def lb_242_0 : List Nat := [90,76,99,90,68,55,104,43,59,99,33,38,74,36,44,63,45,83,51,54,123,64,64,72,116,42,59,56,69,43,37,44,48,43,59,43,81,43,81,68,90,80,68,37,99,74,37,94,56,47,37,94,36,117,36,117,99,33,38,75]
private def lb_242_1 : List Nat := [36,44,63,45,83,51,54,123,64,64,72,116,73,112,110,71,73,65,67,65,75,99,33,38,76,36,44,63,45,83,51,54,123,64,64,72,116,73,112,110,49,114,61,116,61,116,69,73,69,73,73,67,99,74,99,33,38,77,36,44]
private def lb_242_2 : List Nat := [63,45,83,51,54,123,64,64,72,116,73,112,110,56,47,37,94,36,117,36,117,37,94,99,33,38,78,36,44,63,45,83,51,54,123,64,64,72,116,73,112,104,71,73,65,67,65,75,71,80,99,74,36,60,36,59,37,61,56,47]
private def lb_242_3 : List Nat := [37,94,99,33,38,79,36,44,63,45,83,51,54,123,64,64,72,116,74,87,67,71,73,99,106,68,71,71,73,65,75,71,73,65,75,71,73,67,60,67,60,59,105,36,114,37,61,75,80,65,71,65,71,65,78,99,74,36,60,56]
private def lb_242_4 : List Nat := [47,56,47,37,94,36,59,99,33,38,80,36,44,63,45,83,51,54,123,64,64,72,116,73,114,116,71,73,99,106,68,71,71,73,65,75,65,76,65,75,65,76]
private def lf_242 : LTree := LTree.leaf (List.append lh_242_0 (List.append lh_242_1 lh_242_2)) (List.append (List.append lb_242_0 lb_242_1) (List.append lb_242_2 (List.append lb_242_3 lb_242_4)))
private def lh_243_0 : List Nat := [80,36,43,103,36,98,109,39,41,83,41,80,97,43,74,58,46,56,46,50,58,90,55,49,73,124,65,67,65,68,65,69,65,70,65,72,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67,69,67,70,67,71]
private def lh_243_1 : List Nat := [67,73,67,74,67,75,68,69,68,71,68,73,68,75,69,70,69,71,69,72,69,73,69,74,69,76,69,77,70,71,70,73,70,75,71,73,71,75,72,73,72,75,73,74,74,75,75,76,75,77]
private def lb_243_0 : List Nat := [78,61,116,68,37,68,37,99,74,36,60,36,82,99,33,38,72,36,44,63,45,83,51,54,123,64,64,73,37,56,47,56,36,37,94,99,33,38,73,36,44,63,45,83,51,54,123,64,64,72,116,71,73,99,106,68,71,71,73,65]
private def lb_243_1 : List Nat := [75,65,75,65,75,65,75,67,81,67,70,68,37,61,114,99,35,38,103,75,65,73,71,73,71,99,74,36,60,37,94,99,33,38,82,36,44,63,45,83,51,54,123,64,64,72,116,56,47,37,94,36,82,99,33,38,84,36,44,63]
private def lb_243_2 : List Nat := [45,83,51,54,123,64,64,72,116,74,87,67,71,73,99,74,68,71,71,73,65,75,99,33,38,85,36,44,63,45,83,51,54,123,64,64,72,116,73,114,116,65,75,99,74,99,33,38,83,36,44,63,45,83,51,54,123,64,64,72]
private def lb_243_3 : List Nat := [116,76,41,120,71,73,99,33,38,85,36,44,63,45,83,51,54,123,64,64,72,116,76,41,120,65,75]
private def lf_243 : LTree := LTree.leaf (List.append lh_243_0 lh_243_1) (List.append (List.append lb_243_0 lb_243_1) (List.append lb_243_2 lb_243_3))
private def lh_244_0 : List Nat := [81,36,43,103,36,98,109,39,41,83,41,80,97,43,74,36,44,47,99,48,80,67,55,41,47,59,117,108,124,65,67,65,68,65,69,65,70,65,72,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67,69,67]
private def lh_244_1 : List Nat := [70,67,71,67,73,67,74,67,75,68,69,68,70,68,71,68,73,68,74,68,75,68,76,68,77,68,78,69,71,69,73,70,71,70,73,70,75,71,73,71,75,72,73,72,75,73,74,74,75,75,76,75,77]
private def lb_244_0 : List Nat := [74,99,33,38,89,36,44,63,45,83,51,54,123,64,64,72,116,56,36,99,74,99,90,69,61,116,61,103,61,103,61,49,61,49,77,70,61,114,61,47,61,114,61,114,90,69,61,116,61,103,61,103,61,49,61,49,77,70,61,114]
private def lb_244_1 : List Nat := [61,47,61,114,61,114,90,70,65,37,64,114,64,114,64,48,64,48,68,37,64,47,65,36,65,36,65,36,65,70,65,70,90,70,65,37,64,114,64,114,64,48,64,48,68,37,64,47,65,36,65,36,65,36,65,70,65,70,90,77]
private def lb_244_2 : List Nat := [71,94,72,37,58,116,59,38,70,81,57,116,58,38,58,38,99,33,38,91,36,44,63,45,83,51,54,123,64,64,72,116,73,112,104,98,79,71,94,71,94,72,37,72,37,76,66,76,65,99,77,76,66,76,65,99,33,38,94,36]
private def lb_244_3 : List Nat := [44,63,45,83,51,54,123,64,64,72,116,73,112,104,83,63,83,76,78,76,75,99,33,38,91,36,44,63,45,83,51,54,123,64,64,74,95,73,112,104,76,78,76,75,61,114,61,114,67,71,73,71,71,73,65,75,56,47,99,76]
private def lb_244_4 : List Nat := [67,71,59,38,67,71,36,114,36,114,36,114,99,33,38,95,36,44,63,45,83,51,54,123,64,64,72,116,74,87,67,65,71,65,71,99,90,74,68,37,36,60,56,36,38,38,36,82,56,47,99,33,38,96,36,44,63,45,83,51]
private def lb_244_5 : List Nat := [54,123,64,64,72,116,74,87,67,98,79,36,59,75,65,71,73,99,33,38,96,36,44,63,45,83,51,54,123,64,64,73,105,74,87,67,65,76,65,74,99,106,68,71,71,73,71,73,65,75,98,79,99,33,38,97,36,44,63,45]
private def lb_244_6 : List Nat := [83,51,54,123,64,64,72,116,74,87,67,71,73,99,106,68,71,71,73,71,73,65,75,71,73,65,75]
private def lf_244 : LTree := LTree.leaf (List.append lh_244_0 lh_244_1) (List.append (List.append lb_244_0 (List.append lb_244_1 lb_244_2)) (List.append (List.append lb_244_3 lb_244_4) (List.append lb_244_5 lb_244_6)))
private def lh_245_0 : List Nat := [78,36,43,103,36,98,109,39,41,83,41,80,97,43,74,58,50,58,90,55,53,125,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,67,73,67,74,67,75,68]
private def lh_245_1 : List Nat := [71,68,73,69,71,69,73,70,71,70,73,71,73,72,73,73,74]
private def lb_245_0 : List Nat := [75,71,47,99,68,55,104,99,33,38,48,36,44,88,47,100,55,54,123,39,65,80,75,42,59,90,74,36,71,36,60,36,70,99,33,38,50,36,44,88,45,83,51,54,123,39,66,93,63,56,49,56,38,56,47,56,36,99,74,71]
private def lb_245_1 : List Nat := [73,71,73,71,73,99,33,38,52,36,44,88,45,83,51,54,123,39,66,88,120,71,73,71,73,71,73,99,74,99,33,38,52,36,44,88,45,83,51,54,123,39,66,89,56,71,73,71,73,71,73,99,68,55,104,55,104,42,59,68]
private def lb_245_2 : List Nat := [74,99,33,38,66,36,44,63,45,83,51,54,123,64,64,73,37,98,69,56,49,99,106,61,114,61,114,67,71,73,71,71,73,71,73,56,47,99,106,68,71,71,73,71,73,71,73,98,78,99,33,38,67,36,44,63,45,83,51,54]
private def lb_245_3 : List Nat := [123,64,64,72,116,71,73,99,106,68,71,71,73,71,73,71,73,71,73,71,73,99,76,99,90,74,37,61,36,60,36,117,99,33,36,70,36,44,63,47,100,55,61,106,105,60,121,125,36,60,36,116,99,74,65,75,65,75,65,72]
private def lb_245_4 : List Nat := [99,33,37,120,36,44,63,45,83,51,54,123,64,64,73,37,65,75,65,75,65,72,99,74,99,33,37,120,36,44,63,45,83,51,54,123,64,64,80,71,65,75,65,75,65,72,99,33,38,68,36,44,63,45,83,51,54,123,64,65]
private def lb_245_5 : List Nat := [80,75,57,117,36,114,72,73,65,71,65,71,65,72,99,33,38,69,36,44,63,45,83,51,54,123,64,64,76,59,71,47,36,114,36,114,76,72,65,71,65,71,99,90,69,61,116,61,103,61,103,99,74,36,60,56,36,37,94,99]
private def lb_245_6 : List Nat := [33,38,70,36,44,63,45,83,51,54,123,64,64,76,59,56,47,56,36,99,33,38,71,36,44,63,45,83,51,54,123,64,64,73,37,71,73,99,106,68,71,71,73,65,75,65,75,65,75,65,75,67,81,67,70,68,37,61,114,35]
private def lb_245_7 : List Nat := [38,104,99,68,55,104,43,81,42,59,55,104,68,35,38,105]
private def lf_245 : LTree := LTree.leaf (List.append lh_245_0 lh_245_1) (List.append (List.append (List.append lb_245_0 lb_245_1) (List.append lb_245_2 lb_245_3)) (List.append (List.append lb_245_4 lb_245_5) (List.append lb_245_6 lb_245_7)))
private def lf_246 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,62,41,49,118,43,73,123,43,121,66,48,64,125,55,41,47,57,85,71,124] : List Nat) ([90,67,55,104,55,104,46,48,45,70,45,70,33,36,125,38,60,67,45,83,51,57,51,58,62,41,63] : List Nat)
private def lf_247 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,65,85,43,113,71,45,122,65,50,58,90,55,49,46,124] : List Nat) ([77,99,35,38,107,58,116,58,116,58,36,57,116,57,116,40,36,72,74,66,71,66,73,66,73] : List Nat)
private def lf_248 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,80,118,43,121,65,45,122,40,48,64,125,55,41,47,57,94,43,124] : List Nat) ([110,58,114,58,114,58,116,40,80,39,70,57,116,72,76,66,71,66,71,66,73] : List Nat)
private def lf_249 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,63,41,50,53,45,114,66,46,48,98,50,58,90,55,49,100,124] : List Nat) ([110,61,103,61,103,65,48,56,36,56,36,73,69,73,71,73,71,71,73] : List Nat)
private def lf_250 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,64,41,50,53,45,114,66,46,48,98,48,80,67,55,41,47,59,121,55,124] : List Nat) ([110,70,115,71,48,71,48,70,81,72,48,70,81,71,48,62,47,71,48,73,79,76,65,73,71,73,71,73,66] : List Nat)
private def lf_251 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,43,74,57,45,122,40,48,64,104,48,88,39,55,41,47,59,121,55,124] : List Nat) ([110,70,115,71,48,71,48,70,81,80,115,70,81,71,48,62,47,70,75,76,65,73,71,73,71,73,66] : List Nat)
private def lh_252_0 : List Nat := [78,36,43,103,36,98,109,39,41,62,41,50,53,45,122,65,50,58,90,55,49,44,57,81,46,124,65,67,65,68,65,69,65,70,65,72,65,74,65,77,66,67,66,68,66,69,66,70,66,72,66,73,67,71,67,73,67,74,67,77]
private def lh_252_1 : List Nat := [68,71,68,73,68,74,68,77,69,71,69,73,69,74,69,77,70,71,70,73,70,74,70,77,71,73,71,74,71,77,72,73,72,74,72,77,73,74,73,77,74,76,75,77]
private def lb_252_0 : List Nat := [90,69,61,103,61,103,62,80,61,49,61,49,64,116,61,47,90,69,61,103,61,103,62,80,61,49,61,49,64,116,61,47,90,70,61,103,61,103,62,47,61,48,61,48,74,59,61,47,74,103,74,103,90,70,61,103,61,103,62,47]
private def lb_252_1 : List Nat := [61,48,61,48,74,59,61,47,74,103,74,103,90,78,68,104,68,104,68,37,68,37,68,105,68,104,67,70,99,33,38,40,38,60,67,45,83,51,57,50,95,62,49,51,74,87,67,67,70,67,70,99,90,78,68,104,68,104,68,37]
private def lb_252_2 : List Nat := [68,37,68,105,68,104,67,70,67,70,67,70,68,94,68,94,75,66,75,65,99,33,38,42,38,60,67,45,83,51,57,50,95,62,49,51,73,114,116,98,67,75,77,68,94,68,94,75,66,75,65,99,33,38,44,38,60,67,45,83]
private def lb_252_3 : List Nat := [51,57,50,95,62,49,51,73,114,116,98,67,99,90,78,68,104,68,104,68,37,68,37,68,105,68,104,67,70,67,70,67,70,68,94,68,94,75,66,75,65,99,33,38,42,38,60,67,45,83,51,57,50,95,62,50,41,73,122,87]
private def lb_252_4 : List Nat := [98,67,75,77,75,77]
private def lf_252 : LTree := LTree.leaf (List.append lh_252_0 lh_252_1) (List.append (List.append lb_252_0 lb_252_1) (List.append lb_252_2 (List.append lb_252_3 lb_252_4)))
private def lh_253_0 : List Nat := [78,36,43,103,36,98,109,39,41,62,41,50,53,45,122,65,50,58,90,55,49,45,57,80,109,124,65,67,65,68,65,69,65,70,65,72,65,74,65,77,66,67,66,68,66,69,66,70,66,72,66,73,67,71,67,73,67,74,67,77]
private def lh_253_1 : List Nat := [68,71,68,73,68,74,68,77,69,71,69,73,69,74,69,77,70,71,70,73,70,74,70,77,71,73,71,74,71,77,72,73,72,74,72,77,73,74,73,77,74,75]
private def lb_253_0 : List Nat := [90,69,61,103,61,103,62,47,61,49,61,49,74,59,61,47,90,69,61,103,61,103,62,47,61,49,61,49,74,59,61,47,90,70,61,103,61,103,62,80,61,48,61,48,64,116,61,47,65,69,65,69,90,70,61,103,61,103,62,80]
private def lb_253_1 : List Nat := [61,48,61,48,64,116,61,47,65,69,65,69,90,78,68,70,68,70,68,37,68,37,68,71,68,70,67,70,67,70,99,33,38,40,38,60,67,45,83,51,63,121,121,62,49,51,74,87,67,67,70,99,90,78,68,70,68,70,68,37]
private def lb_253_2 : List Nat := [68,37,68,71,68,70,67,70,67,70,67,70,68,94,68,94,75,66,75,65,99,33,38,42,38,60,67,45,83,51,63,121,121,62,49,51,73,114,116,98,67,75,74,68,94,68,94,75,66,75,65,99,33,38,44,38,60,67,45,83]
private def lb_253_3 : List Nat := [51,63,121,121,62,49,51,73,114,116,98,67,99,90,78,68,70,68,70,68,37,68,37,68,71,68,70,67,70,67,70,67,70,68,94,68,94,75,66,75,65,99,33,38,42,38,60,67,45,83,51,63,121,121,62,50,41,73,122,87]
private def lb_253_4 : List Nat := [98,67,75,74,75,74]
private def lf_253 : LTree := LTree.leaf (List.append lh_253_0 lh_253_1) (List.append (List.append lb_253_0 lb_253_1) (List.append lb_253_2 (List.append lb_253_3 lb_253_4)))
private def lh_254_0 : List Nat := [77,36,43,103,36,98,109,39,41,83,43,74,58,48,64,125,55,41,47,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,67,73,68,71,68,73,69,71,69,73,70,71,70,73,71,73]
private def lh_254_1 : List Nat := [72,73,73,74]
private def lb_254_0 : List Nat := [74,99,68,99,106,58,116,58,116,45,70,45,70,68,71,65,72,71,73,71,73,55,104,55,104,42,59,42,59,68,74,58,116,58,116,57,116,57,116,99,35,38,108,98,77,99,79,99,33,38,107,36,44,63,45,83,51,54,123,39]
private def lb_254_1 : List Nat := [68,117,39,40,48,40,48,42,58,42,58,40,36,40,36,66,71,71,73,71,73,99,33,36,120,38,60,67,45,83,51,57,51,58,62,41,63,99,33,38,108,36,44,63,45,83,51,54,123,39,68,117,39,71,73,71,73,98,67,99]
private def lb_254_2 : List Nat := [69,61,103,61,103,40,48,99,33,36,75,38,60,119,47,91,83,57,50,43,76,67,69,99,90,74,68,37,36,60,36,59,56,49,99,33,37,114,38,60,67,45,83,51,57,50,68,65,80,75,56,36,75,65,71,73,99,35,38,109]
private def lb_254_3 : List Nat := [71,73,71,73,98,67,67,69,99,33,37,114,38,60,67,45,83,51,57,50,68,65,80,75,37,48,37,48,99,35,38,110,65,71,65,71,65,66,99,90,75,99,106,37,72,56,36,37,72,75,65,75,71,75,71,71,73,65,76,64]
private def lb_254_4 : List Nat := [114,64,114,99,110,70,115,71,48,71,48,70,81,62,48,70,81,71,48,62,47,73,72,76,65,76,75,76,75,73,66,99,33,37,106,38,60,67,45,83,51,57,50,44,63,56,100,64,47,37,48,99,35,38,111,74,71,74,71,65]
private def lb_254_5 : List Nat := [66,99,35,38,112,99,70,61,103,61,103,40,48,99,33,36,75,38,61,56,45,67,108,57,50,68,74,99,33,37,114,38,60,67,47,100,55,57,50,43,65,80,75,99,33,37,106,38,60,67,47,100,55,57,50,70,60,121,125,56]
private def lb_254_6 : List Nat := [47,76,65,99,90,75,70,80,37,48,99,33,38,109,36,44,88,47,100,55,54,123,64,64,76,59,37,91,36,59,37,48,37,48,36,114,99,33,38,110,36,44,63,47,100,55,54,123,64,64,83,120,65,71,65,71,99,90,76,65]
private def lb_254_7 : List Nat := [38,64,114,64,114,37,91,36,59,64,47,37,48,99,33,38,111,36,44,63,47,100,55,54,123,64,64,80,125,74,71,74,71,99,33,38,112,36,44,63,47,100,55,54,123,64,64,80,125,65,66,65,66,98,67,71,73,71,73,99]
private def lb_254_8 : List Nat := [74,99,77,68,37,68,37,40,48,99,35,38,113,66,71,66,71,71,73,71,73,73,71,73,71,71,73,99,74,99,77,71,48,71,48,40,48,99,35,38,114,66,71,66,71,71,73,71,73,73,71,73,71,71,73,99,106,66,71,66]
private def lb_254_9 : List Nat := [71,71,73,71,73,99,74,67,71,99,77,77,69,58,116,58,116,99,110,74,58,58,116,58,116,58,39,57,116,57,116,72,74,66,71,66,71,66,73,66,73,77,69,57,116,57,116,58,38,78,72,66,71,66,71,66,73,66,73,71]
private def lb_254_10 : List Nat := [73,71,73,98,67,71,73,71,73]
private def lf_254 : LTree := LTree.leaf (List.append lh_254_0 lh_254_1) (List.append (List.append (List.append lb_254_0 lb_254_1) (List.append lb_254_2 (List.append lb_254_3 lb_254_4))) (List.append (List.append lb_254_5 (List.append lb_254_6 lb_254_7)) (List.append lb_254_8 (List.append lb_254_9 lb_254_10))))
private def lb_255_0 : List Nat := [73,99,67,99,73,99,68,99,74,99,106,68,71,65,72,71,67,65,72,55,36,36,59,36,59,99,122,106,40,36,55,36,36,59,36,59,65,72,65,72,71,67,65,72,65,72,65,72,71,67,65,72,43,38,90,74,99,75,58,36]
private def lb_255_1 : List Nat := [57,114,42,59,99,35,36,36,67,71,67,71,99,74,99,122,107,58,36,57,114,42,59,42,70,67,71,67,71,72,65,72,66,68,71,65,72,71,67,99,122,107,58,36,57,114,42,59,59,38,42,70,67,71,67,71,72,65,72,74]
private def lb_255_2 : List Nat := [72,65,99,106,56,38,36,70,68,71,65,72,71,67,72,75,55,36,36,59,99,75,99,33,36,36,40,107,81,45,83,76,55,41,87,57,114,42,59,42,70,42,59,67,71,67,71,99,122,107,46,47,57,114,42,59,42,70,42,59]
private def lb_255_3 : List Nat := [67,71,67,71,72,65,72,66,72,65,72,66,36,59,99,74,65,72,65,72,71,67,99,35,36,37,65,72,65,72,71,67,99,74,99,33,36,37,36,44,63,45,83,51,54,123,40,63,56,100,65,72,65,72,71,67,98,69,68,71]
private def lb_255_4 : List Nat := [66,72,99,68,58,116,99,74,99,106,55,105,68,71,65,72,71,73,65,72,55,36,55,105,36,59,36,59,99,122,106,40,36,55,36,55,105,36,59,36,59,65,72,65,72,71,73,65,72,65,72,65,72,71,73,65,72,43,38,35]
private def lb_255_5 : List Nat := [36,39,98,69,99,73,99,69,99,74,99,106,69,65,71,73,65,67,65,67,36,60,36,59,36,59,99,122,106,40,48,36,60,36,59,36,59,71,73,65,67,65,72,65,67,71,73,65,67,65,72,65,67,42,59,90,74,99,75,61]
private def lb_255_6 : List Nat := [104,43,38,99,106,36,82,69,65,71,73,65,67,65,69,61,48,67,71,67,71,73,71,99,74,99,122,107,61,104,43,38,42,70,61,48,67,71,67,71,73,71,73,66,69,65,71,73,65,67,99,122,107,61,104,43,38,62,47,61]
private def lb_255_7 : List Nat := [48,42,70,67,71,67,71,73,71,73,74,99,106,37,60,36,82,69,65,71,73,65,67,73,75,36,60,36,59,99,75,61,104,43,38,42,70,99,122,107,42,70,73,71,66,73,73,66,42,59,67,71,67,71,73,71,99,122,107,61]
private def lb_255_8 : List Nat := [104,43,38,42,70,48,80,42,59,67,71,67,71,73,71,73,66,73,66,36,59,99,74,71,73,65,67,65,72,99,35,36,40,71,73,65,67,65,72,99,74,99,33,36,40,36,44,63,45,83,51,54,123,40,63,56,100,71,73,65]
private def lb_255_9 : List Nat := [67,65,72,99,74,99,74,99,90,68,55,114,42,61,42,69,75,59,36,57,114,58,38,57,116,99,122,107,57,116,72,74,72,69,72,66,72,65,58,36,57,114,72,74,72,69,72,65,99,122,107,59,36,57,114,58,38,57,116,58]
private def lb_255_10 : List Nat := [36,57,114,72,74,72,69,72,65,72,66,72,65,72,66,72,65,99,107,55,36,36,59,65,67,65,72,71,67,99,107,67,71,73,71,72,65,65,67,71,67,55,36,99,106,36,59,67,71,65,67,65,72,71,67,36,59,99,106,66]
private def lb_255_11 : List Nat := [71,65,67,65,72,71,67,99,106,67,71,65,67,65,72,71,67,65,67,65,72,71,67,99,75,99,35,36,43,99,35,36,44,65,71,66,72,99,35,36,45,99,90,68,55,104,99,107,61,114,42,59,67,71,73,71,65,72,42,61]
private def lb_255_12 : List Nat := [43,38,68,75,99,90,74,99,106,56,36,36,116,36,116,75,65,71,73,65,67,65,67,36,60,56,36,36,59,36,59,36,116,36,116,99,122,106,40,48,36,60,56,36,36,59,36,59,36,116,36,116,71,73,65,67,65,72,65,67]
private def lb_255_13 : List Nat := [71,73,65,67,65,72,65,67,42,59,61,114,61,114,67,71,73,71,99,90,74,99,106,56,36,37,60,36,116,36,116,75,65,71,73,65,67,65,75,36,60,56,36,37,60,36,59,36,116,36,116,36,59,99,122,106,40,48,36,60]
private def lb_255_14 : List Nat := [56,36,37,60,36,59,36,116,36,116,36,59,71,73,65,67,65,72,65,75,71,73,65,67,65,72,65,75,99,68,99,74,36,71,55,36,99,122,106,36,71,55,36,36,116,36,59,67,71,65,67,65,72,65,72,36,116,36,59,99]
private def lb_255_15 : List Nat := [122,106,36,71,55,36,40,36,36,116,36,59,66,71,65,67,65,72,65,72,99,122,106,36,71,55,36,36,116,36,59,67,71,65,67,65,72,65,72,65,67,65,72,65,72,43,38,75,99,35,36,43,99,90,74,36,71,55,36,99]
private def lb_255_16 : List Nat := [122,106,36,71,55,36,36,70,36,59,36,116,67,71,65,67,65,72,71,73,36,70,36,59,36,116,99,122,106,36,71,55,36,40,36,36,70,36,59,36,116,66,71,65,67,65,72,71,73,99,122,106,36,71,55,36,36,70,36,59]
private def lb_255_17 : List Nat := [36,116,67,71,65,67,65,72,71,73,65,67,65,72,71,73,57,114,36,114,72,73,65,71,65,72,99,90,74,36,71,55,36,99,122,106,36,71,55,36,56,36,36,59,36,116,36,70,67,71,65,67,65,72,65,75,56,36,36,59]
private def lb_255_18 : List Nat := [36,116,36,70,99,122,106,36,71,55,36,40,36,56,36,36,59,36,116,36,70,66,71,65,67,65,72,65,75,99,122,106,36,71,55,36,56,36,36,59,36,116,36,70,67,71,65,67,65,72,65,75,65,67,65,72,65,75,99,75]
private def lb_255_19 : List Nat := [99,35,36,44,99,74,99,106,56,36,75,65,71,73,65,67,65,67,36,60,56,36,36,59,36,59,99,122,106,40,48,36,60,56,36,36,59,36,59,71,73,65,67,65,72,65,67,71,73,65,67,65,72,65,67,99,74,36,71,55]
private def lb_255_20 : List Nat := [36,99,122,106,36,71,55,36,36,70,36,59,67,71,65,67,65,72,71,73,36,70,36,59,99,122,106,36,71,55,36,40,36,36,70,36,59,66,71,65,67,65,72,71,73,99,122,106,36,71,55,36,36,70,36,59,67,71,65,67]
private def lb_255_21 : List Nat := [65,72,71,73,65,67,65,72,71,73,42,59,67,71,65,71,65,72,99,76,68,48,68,37,61,114,99,90,74,37,59,55,36,55,106,56,36,36,59,99,122,106,37,59,55,36,55,106,56,36,36,59,71,75,65,67,65,72,65,76]
private def lb_255_22 : List Nat := [71,75,65,67,65,72,65,76,67,70,68,37,73,72,75,65,73,71,75,67,99,109,68,48,51,91,68,37,43,38,51,91,42,59,67,71,67,71,75,67,70,73,98,69,99,35,36,58,35,37,37,98,67,99,35,37,119,98,69,99]
private def lb_255_23 : List Nat := [73,65,71,65,71,99,35,38,47,98,69,99,73,67,71,99,35,38,59,99,67,61,103,55,104,99,70,58,116,67,70,68,37,57,116,57,116,70,90,76,68,36,99,35,38,60,36,114,99,35,38,61,68,36,36,114,36,59,36,59]
private def lb_255_24 : List Nat := [75,72,65,71,65,71,99,90,74,99,35,38,62,36,60,56,47,56,36,99,35,38,63,56,38,36,59,36,59,56,47,99,35,38,64,71,73,99,106,68,71,71,73,65,76,65,72,65,76,65,72,65,72,99,33,36,75,38,60,67]
private def lb_255_25 : List Nat := [45,83,51,57,50,43,35,38,99,98,69,98,67,99,73,99,35,38,102,99,67,61,103,55,104,99,70,58,116,70,81,71,48,57,116,57,116,70,90,75,71,47,99,33,38,60,36,44,63,45,83,51,54,123,64,64,76,59,36,114]
private def lb_255_26 : List Nat := [99,33,38,61,36,44,63,45,83,51,54,123,64,64,76,59,71,47,36,114,36,59,36,59,76,72,65,71,65,71,99,90,74,99,33,38,62,36,44,63,45,83,51,54,123,64,64,73,37,36,60,56,36,56,47,56,49,99,33,38]
private def lb_255_27 : List Nat := [63,36,44,63,45,83,51,54,123,64,64,73,37,36,59,36,59,56,36,99,33,38,64,36,44,63,45,83,51,54,123,64,64,72,116,71,73,99,106,68,71,71,73,65,75,65,72,65,75,65,72,65,72,99,33,36,75,38,60,67]
private def lb_255_28 : List Nat := [45,83,51,57,50,68,35,38,106,98,67,99,35,38,115,98,69]
private def lf_255 : LTree := LTree.leaf ([75,36,43,103,36,98,109,39,41,83,43,74,108,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,68,71,69,71,70,71] : List Nat) (List.append (List.append (List.append (List.append lb_255_0 (List.append lb_255_1 lb_255_2)) (List.append (List.append lb_255_3 lb_255_4) (List.append lb_255_5 lb_255_6))) (List.append (List.append lb_255_7 (List.append lb_255_8 lb_255_9)) (List.append (List.append lb_255_10 lb_255_11) (List.append lb_255_12 lb_255_13)))) (List.append (List.append (List.append lb_255_14 (List.append lb_255_15 lb_255_16)) (List.append (List.append lb_255_17 lb_255_18) (List.append lb_255_19 lb_255_20))) (List.append (List.append (List.append lb_255_21 lb_255_22) (List.append lb_255_23 lb_255_24)) (List.append (List.append lb_255_25 lb_255_26) (List.append lb_255_27 lb_255_28)))))
private def lf_256 : LTree := LTree.leaf ([73,36,43,103,38,107,79,43,74,108,124,65,67,65,68,65,69,65,70,66,67,66,68,66,69,66,70,67,71,68,71,69,71,70,71] : List Nat) ([65,66,35,38,116] : List Nat)
private def dagTree : LTree := (LTree.node 128 (LTree.node 64 (LTree.node 32 (LTree.node 16 (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_0 lf_1) (LTree.node 1 lf_2 lf_3)) (LTree.node 2 (LTree.node 1 lf_4 lf_5) (LTree.node 1 lf_6 lf_7))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_8 lf_9) (LTree.node 1 lf_10 lf_11)) (LTree.node 2 (LTree.node 1 lf_12 lf_13) (LTree.node 1 lf_14 lf_15)))) (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_16 lf_17) (LTree.node 1 lf_18 lf_19)) (LTree.node 2 (LTree.node 1 lf_20 lf_21) (LTree.node 1 lf_22 lf_23))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_24 lf_25) (LTree.node 1 lf_26 lf_27)) (LTree.node 2 (LTree.node 1 lf_28 lf_29) (LTree.node 1 lf_30 lf_31))))) (LTree.node 16 (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_32 lf_33) (LTree.node 1 lf_34 lf_35)) (LTree.node 2 (LTree.node 1 lf_36 lf_37) (LTree.node 1 lf_38 lf_39))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_40 lf_41) (LTree.node 1 lf_42 lf_43)) (LTree.node 2 (LTree.node 1 lf_44 lf_45) (LTree.node 1 lf_46 lf_47)))) (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_48 lf_49) (LTree.node 1 lf_50 lf_51)) (LTree.node 2 (LTree.node 1 lf_52 lf_53) (LTree.node 1 lf_54 lf_55))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_56 lf_57) (LTree.node 1 lf_58 lf_59)) (LTree.node 2 (LTree.node 1 lf_60 lf_61) (LTree.node 1 lf_62 lf_63)))))) (LTree.node 32 (LTree.node 16 (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_64 lf_65) (LTree.node 1 lf_66 lf_67)) (LTree.node 2 (LTree.node 1 lf_68 lf_69) (LTree.node 1 lf_70 lf_71))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_72 lf_73) (LTree.node 1 lf_74 lf_75)) (LTree.node 2 (LTree.node 1 lf_76 lf_77) (LTree.node 1 lf_78 lf_79)))) (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_80 lf_81) (LTree.node 1 lf_82 lf_83)) (LTree.node 2 (LTree.node 1 lf_84 lf_85) (LTree.node 1 lf_86 lf_87))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_88 lf_89) (LTree.node 1 lf_90 lf_91)) (LTree.node 2 (LTree.node 1 lf_92 lf_93) (LTree.node 1 lf_94 lf_95))))) (LTree.node 16 (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_96 lf_97) (LTree.node 1 lf_98 lf_99)) (LTree.node 2 (LTree.node 1 lf_100 lf_101) (LTree.node 1 lf_102 lf_103))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_104 lf_105) (LTree.node 1 lf_106 lf_107)) (LTree.node 2 (LTree.node 1 lf_108 lf_109) (LTree.node 1 lf_110 lf_111)))) (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_112 lf_113) (LTree.node 1 lf_114 lf_115)) (LTree.node 2 (LTree.node 1 lf_116 lf_117) (LTree.node 1 lf_118 lf_119))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_120 lf_121) (LTree.node 1 lf_122 lf_123)) (LTree.node 2 (LTree.node 1 lf_124 lf_125) (LTree.node 1 lf_126 lf_127))))))) (LTree.node 64 (LTree.node 32 (LTree.node 16 (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_128 lf_129) (LTree.node 1 lf_130 lf_131)) (LTree.node 2 (LTree.node 1 lf_132 lf_133) (LTree.node 1 lf_134 lf_135))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_136 lf_137) (LTree.node 1 lf_138 lf_139)) (LTree.node 2 (LTree.node 1 lf_140 lf_141) (LTree.node 1 lf_142 lf_143)))) (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_144 lf_145) (LTree.node 1 lf_146 lf_147)) (LTree.node 2 (LTree.node 1 lf_148 lf_149) (LTree.node 1 lf_150 lf_151))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_152 lf_153) (LTree.node 1 lf_154 lf_155)) (LTree.node 2 (LTree.node 1 lf_156 lf_157) (LTree.node 1 lf_158 lf_159))))) (LTree.node 16 (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_160 lf_161) (LTree.node 1 lf_162 lf_163)) (LTree.node 2 (LTree.node 1 lf_164 lf_165) (LTree.node 1 lf_166 lf_167))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_168 lf_169) (LTree.node 1 lf_170 lf_171)) (LTree.node 2 (LTree.node 1 lf_172 lf_173) (LTree.node 1 lf_174 lf_175)))) (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_176 lf_177) (LTree.node 1 lf_178 lf_179)) (LTree.node 2 (LTree.node 1 lf_180 lf_181) (LTree.node 1 lf_182 lf_183))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_184 lf_185) (LTree.node 1 lf_186 lf_187)) (LTree.node 2 (LTree.node 1 lf_188 lf_189) (LTree.node 1 lf_190 lf_191)))))) (LTree.node 32 (LTree.node 16 (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_192 lf_193) (LTree.node 1 lf_194 lf_195)) (LTree.node 2 (LTree.node 1 lf_196 lf_197) (LTree.node 1 lf_198 lf_199))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_200 lf_201) (LTree.node 1 lf_202 lf_203)) (LTree.node 2 (LTree.node 1 lf_204 lf_205) (LTree.node 1 lf_206 lf_207)))) (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_208 lf_209) (LTree.node 1 lf_210 lf_211)) (LTree.node 2 (LTree.node 1 lf_212 lf_213) (LTree.node 1 lf_214 lf_215))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_216 lf_217) (LTree.node 1 lf_218 lf_219)) (LTree.node 2 (LTree.node 1 lf_220 lf_221) (LTree.node 1 lf_222 lf_223))))) (LTree.node 16 (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_224 lf_225) (LTree.node 1 lf_226 lf_227)) (LTree.node 2 (LTree.node 1 lf_228 lf_229) (LTree.node 1 lf_230 lf_231))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_232 lf_233) (LTree.node 1 lf_234 lf_235)) (LTree.node 2 (LTree.node 1 lf_236 lf_237) (LTree.node 1 lf_238 lf_239)))) (LTree.node 8 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_240 lf_241) (LTree.node 1 lf_242 lf_243)) (LTree.node 2 (LTree.node 1 lf_244 lf_245) (LTree.node 1 lf_246 lf_247))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_248 lf_249) (LTree.node 1 lf_250 lf_251)) (LTree.node 2 (LTree.node 1 lf_252 lf_253) (LTree.node 1 lf_254 (LTree.node 1 lf_255 lf_256)))))))))


set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_0 : verifyRange dagTree 0 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_1 : verifyRange dagTree 15 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_2 : verifyRange dagTree 30 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_3 : verifyRange dagTree 45 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_4 : verifyRange dagTree 60 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_5 : verifyRange dagTree 75 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_6 : verifyRange dagTree 90 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_7 : verifyRange dagTree 105 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_8 : verifyRange dagTree 120 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_9 : verifyRange dagTree 135 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_10 : verifyRange dagTree 150 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_11 : verifyRange dagTree 165 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_12 : verifyRange dagTree 180 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_13 : verifyRange dagTree 195 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_14 : verifyRange dagTree 210 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_15 : verifyRange dagTree 225 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_16 : verifyRange dagTree 240 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_17 : verifyRange dagTree 255 2 = true := rfl
private theorem chk_all : verifyRange dagTree 0 257 = true := by
  have h0 : verifyRange dagTree 0 15 = true := chk_0
  have h1 : verifyRange dagTree 0 30 = true := verifyRange_append dagTree 15 15 0 h0 chk_1
  have h2 : verifyRange dagTree 0 45 = true := verifyRange_append dagTree 30 15 0 h1 chk_2
  have h3 : verifyRange dagTree 0 60 = true := verifyRange_append dagTree 45 15 0 h2 chk_3
  have h4 : verifyRange dagTree 0 75 = true := verifyRange_append dagTree 60 15 0 h3 chk_4
  have h5 : verifyRange dagTree 0 90 = true := verifyRange_append dagTree 75 15 0 h4 chk_5
  have h6 : verifyRange dagTree 0 105 = true := verifyRange_append dagTree 90 15 0 h5 chk_6
  have h7 : verifyRange dagTree 0 120 = true := verifyRange_append dagTree 105 15 0 h6 chk_7
  have h8 : verifyRange dagTree 0 135 = true := verifyRange_append dagTree 120 15 0 h7 chk_8
  have h9 : verifyRange dagTree 0 150 = true := verifyRange_append dagTree 135 15 0 h8 chk_9
  have h10 : verifyRange dagTree 0 165 = true := verifyRange_append dagTree 150 15 0 h9 chk_10
  have h11 : verifyRange dagTree 0 180 = true := verifyRange_append dagTree 165 15 0 h10 chk_11
  have h12 : verifyRange dagTree 0 195 = true := verifyRange_append dagTree 180 15 0 h11 chk_12
  have h13 : verifyRange dagTree 0 210 = true := verifyRange_append dagTree 195 15 0 h12 chk_13
  have h14 : verifyRange dagTree 0 225 = true := verifyRange_append dagTree 210 15 0 h13 chk_14
  have h15 : verifyRange dagTree 0 240 = true := verifyRange_append dagTree 225 15 0 h14 chk_15
  have h16 : verifyRange dagTree 0 255 = true := verifyRange_append dagTree 240 15 0 h15 chk_16
  have h17 : verifyRange dagTree 0 257 = true := verifyRange_append dagTree 255 2 0 h16 chk_17
  exact h17


private theorem root_hdr_eq : parseHdr (dagTree.getHdr 256) =
    (8,
     [[1, 6], [0, 6], [7], [7], [], [], [0, 1, 7], [2, 3, 6]],
     [[2, 3, 4, 5], [2, 3, 4, 5], [0, 1, 6], [0, 1, 6], [0, 1, 6], [0, 1, 6], [2, 3, 4, 5], []]) := by
  rfl

end LeafProof

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1_H4_R1.H1 := by
  intro n G _ hdeg D hD hdom a b c w d2 d3 ha hb hc hw hd2 hd3 hwc hd2a hd2b hd3a hd3b hd32 hab hbc hca hcw hwd2 hwd3 hcD haD hbD
  by_contra hNoC
  have hNoC' : ¬ DagSoundness.HasPow2Cycle G := by
    rintro ⟨k, v, γ, hk, hcyc, hlen⟩
    exact hNoC ⟨k, v, γ, hk, hcyc, hlen⟩
  have hroot := DagSoundness.verifyRange_sound hdeg hD hdom hNoC' dagTree 257 chk_all 256 (by omega)
  rw [root_hdr_eq] at hroot
  dsimp only at hroot
  have hab_ne : a ≠ b := G.ne_of_adj hab
  obtain ⟨d4, d5, h4D, h5D, h4a, h4b, h42, h43, h5a, h5b, h52, h53, h54⟩ :=
    DagSoundness.exists_two_rem hD ha hb hd2 hd3 hab_ne hd2a hd2b hd3a hd3b hd32
  let φ : Nat → Fin n := fun
    | 0 => a | 1 => b | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5 | 6 => c | 7 => w | _ => a
  have hφD : ∀ i, i < 6 → φ i ∈ D := by
    intro i hi
    match i, hi with
    | 0, _ => exact ha | 1, _ => exact hb | 2, _ => exact hd2
    | 3, _ => exact hd3 | 4, _ => exact h4D | 5, _ => exact h5D
  have hinj : ∀ i j, i < 8 → j < 8 → i ≠ j → φ i ≠ φ j := by
    intro i j hi hj hij
    have hD_ne : ∀ x y, x ∈ D → y ∉ D → x ≠ y := fun x y hx hy h => hy (h ▸ hx)
    match i, hi, j, hj with
    | 0, _, 0, _ => exact absurd rfl hij
    | 0, _, 1, _ => exact hab_ne
    | 0, _, 2, _ => exact hd2a.symm
    | 0, _, 3, _ => exact hd3a.symm
    | 0, _, 4, _ => exact h4a.symm
    | 0, _, 5, _ => exact h5a.symm
    | 0, _, 6, _ => exact hD_ne _ _ ha hc
    | 0, _, 7, _ => exact hD_ne _ _ ha hw
    | 1, _, 0, _ => exact hab_ne.symm
    | 1, _, 1, _ => exact absurd rfl hij
    | 1, _, 2, _ => exact hd2b.symm
    | 1, _, 3, _ => exact hd3b.symm
    | 1, _, 4, _ => exact h4b.symm
    | 1, _, 5, _ => exact h5b.symm
    | 1, _, 6, _ => exact hD_ne _ _ hb hc
    | 1, _, 7, _ => exact hD_ne _ _ hb hw
    | 2, _, 0, _ => exact hd2a
    | 2, _, 1, _ => exact hd2b
    | 2, _, 2, _ => exact absurd rfl hij
    | 2, _, 3, _ => exact hd32.symm
    | 2, _, 4, _ => exact h42.symm
    | 2, _, 5, _ => exact h52.symm
    | 2, _, 6, _ => exact hD_ne _ _ hd2 hc
    | 2, _, 7, _ => exact hD_ne _ _ hd2 hw
    | 3, _, 0, _ => exact hd3a
    | 3, _, 1, _ => exact hd3b
    | 3, _, 2, _ => exact hd32
    | 3, _, 3, _ => exact absurd rfl hij
    | 3, _, 4, _ => exact h43.symm
    | 3, _, 5, _ => exact h53.symm
    | 3, _, 6, _ => exact hD_ne _ _ hd3 hc
    | 3, _, 7, _ => exact hD_ne _ _ hd3 hw
    | 4, _, 0, _ => exact h4a
    | 4, _, 1, _ => exact h4b
    | 4, _, 2, _ => exact h42
    | 4, _, 3, _ => exact h43
    | 4, _, 4, _ => exact absurd rfl hij
    | 4, _, 5, _ => exact h54.symm
    | 4, _, 6, _ => exact hD_ne _ _ h4D hc
    | 4, _, 7, _ => exact hD_ne _ _ h4D hw
    | 5, _, 0, _ => exact h5a
    | 5, _, 1, _ => exact h5b
    | 5, _, 2, _ => exact h52
    | 5, _, 3, _ => exact h53
    | 5, _, 4, _ => exact h54
    | 5, _, 5, _ => exact absurd rfl hij
    | 5, _, 6, _ => exact hD_ne _ _ h5D hc
    | 5, _, 7, _ => exact hD_ne _ _ h5D hw
    | 6, _, 0, _ => exact (hD_ne _ _ ha hc).symm
    | 6, _, 1, _ => exact (hD_ne _ _ hb hc).symm
    | 6, _, 2, _ => exact (hD_ne _ _ hd2 hc).symm
    | 6, _, 3, _ => exact (hD_ne _ _ hd3 hc).symm
    | 6, _, 4, _ => exact (hD_ne _ _ h4D hc).symm
    | 6, _, 5, _ => exact (hD_ne _ _ h5D hc).symm
    | 6, _, 6, _ => exact absurd rfl hij
    | 6, _, 7, _ => exact hwc.symm
    | 7, _, 0, _ => exact (hD_ne _ _ ha hw).symm
    | 7, _, 1, _ => exact (hD_ne _ _ hb hw).symm
    | 7, _, 2, _ => exact (hD_ne _ _ hd2 hw).symm
    | 7, _, 3, _ => exact (hD_ne _ _ hd3 hw).symm
    | 7, _, 4, _ => exact (hD_ne _ _ h4D hw).symm
    | 7, _, 5, _ => exact (hD_ne _ _ h5D hw).symm
    | 7, _, 6, _ => exact hwc
    | 7, _, 7, _ => exact absurd rfl hij
  apply hroot.2
  refine {
    φ := φ
    hm6 := by omega
    hadj_len := rfl
    hna_len := rfl
    hadj_sym := DagSoundness.isAdj_sym_of_list rfl rfl
    hadj_lt := DagSoundness.isAdj_lt_of_list rfl rfl
    hna_sym := DagSoundness.isAdj_sym_of_list rfl rfl
    hinj := fun u v hu hv heq => by_contra fun hne => hinj u v hu hv hne heq
    hdom := hφD
    hadj := ?_
    hna := ?_
  }
  · intro i j hij
    have hi : i < 8 := by
      by_contra hge
      have : DagSoundness.getRow [[1, 6], [0, 6], [7], [7], [], [], [0, 1, 7], [2, 3, 6]] i = [] :=
        DagSoundness.getRow_ge _ i (by simp; omega)
      simp [DagSoundness.isAdj, this, DagSoundness.memNat] at hij
    have hj_mem := (DagSoundness.memNat_iff j _).mp hij
    match i, hi with
    | 0, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl
              · exact hab
              · exact hca.symm
    | 1, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl
              · exact hab.symm
              · exact hbc
    | 2, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl
              exact hwd2.symm
    | 3, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl
              exact hwd3.symm
    | 4, _ => simp [DagSoundness.getRow] at hj_mem
    | 5, _ => simp [DagSoundness.getRow] at hj_mem
    | 6, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl
              · exact hca
              · exact hbc.symm
              · exact hcw
    | 7, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl
              · exact hwd2
              · exact hwd3
              · exact hcw.symm
  · intro i j hij hGij
    have hi : i < 8 := by
      by_contra hge
      have : DagSoundness.getRow [[2, 3, 4, 5], [2, 3, 4, 5], [0, 1, 6], [0, 1, 6], [0, 1, 6], [0, 1, 6], [2, 3, 4, 5], []] i = [] :=
        DagSoundness.getRow_ge _ i (by simp; omega)
      simp [DagSoundness.isAdj, this, DagSoundness.memNat] at hij
    have hj_mem := (DagSoundness.memNat_iff j _).mp hij
    match i, hi with
    | 0, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl | rfl
              · exact hd2b (haD d2 hd2 hGij)
              · exact hd3b (haD d3 hd3 hGij)
              · exact h4b (haD d4 h4D hGij)
              · exact h5b (haD d5 h5D hGij)
    | 1, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl | rfl
              · exact hd2a (hbD d2 hd2 hGij)
              · exact hd3a (hbD d3 hd3 hGij)
              · exact h4a (hbD d4 h4D hGij)
              · exact h5a (hbD d5 h5D hGij)
    | 2, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl
              · exact hd2b (haD d2 hd2 hGij.symm)
              · exact hd2a (hbD d2 hd2 hGij.symm)
              · rcases hcD d2 hd2 hGij.symm with h | h <;> [exact hd2a h; exact hd2b h]
    | 3, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl
              · exact hd3b (haD d3 hd3 hGij.symm)
              · exact hd3a (hbD d3 hd3 hGij.symm)
              · rcases hcD d3 hd3 hGij.symm with h | h <;> [exact hd3a h; exact hd3b h]
    | 4, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl
              · exact h4b (haD d4 h4D hGij.symm)
              · exact h4a (hbD d4 h4D hGij.symm)
              · rcases hcD d4 h4D hGij.symm with h | h <;> [exact h4a h; exact h4b h]
    | 5, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl
              · exact h5b (haD d5 h5D hGij.symm)
              · exact h5a (hbD d5 h5D hGij.symm)
              · rcases hcD d5 h5D hGij.symm with h | h <;> [exact h5a h; exact h5b h]
    | 6, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl | rfl
              · rcases hcD d2 hd2 hGij with h | h <;> [exact hd2a h; exact hd2b h]
              · rcases hcD d3 hd3 hGij with h | h <;> [exact hd3a h; exact hd3b h]
              · rcases hcD d4 h4D hGij with h | h <;> [exact h4a h; exact h4b h]
              · rcases hcD d5 h5D hGij with h | h <;> [exact h5a h; exact h5b h]
    | 7, _ => simp [DagSoundness.getRow] at hj_mem
