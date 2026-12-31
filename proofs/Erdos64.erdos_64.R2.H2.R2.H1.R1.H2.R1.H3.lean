import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Proof of step Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.H3 (subcase B2). -/

-- PROVENANCE by Odysseus, source erdos64/proofs/Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.H3.lean, 2026-12-30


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

private def lb_0_0 : List Nat := [68,73,99,73,99,67,61,105,74,46,60,57,116,46,49,45,82,72,73,68,65,99,122,106,46,60,46,49,72,73,68,65,68,71,68,71,68,71,68,71,67,71,65,71,99,105,42,59,67,71,68,71,68,71,42,59,99,105,67,71]
private def lb_0_1 : List Nat := [72,66,67,71,65,71,67,71,99,122,105,42,59,46,47,67,71,67,71,65,71,67,71,65,71]
private def lf_0 : LTree := LTree.leaf ([73,36,43,100,36,82,74,38,107,75,41,50,106,50,63,108,124] : List Nat) (List.append lb_0_0 lb_0_1)
private def lf_1 : LTree := LTree.leaf ([75,36,43,100,36,82,52,38,90,109,41,49,117,43,81,91,47,123,59,52,103,116,124] : List Nat) ([122,106,61,104,61,103,73,72,71,65,73,71] : List Nat)
private def lf_2 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,79,41,57,115,43,89,88,47,123,59,124] : List Nat) ([74,61,103,61,105,37,36,36,114,73,72,65,69,99,122,106,61,105,37,36,73,72,65,69,68,71,65,71,99,122,106,61,103,61,105,37,36,73,72,65,69,69,71,65,71,65,71] : List Nat)
private def lf_3 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,79,41,57,115,43,89,114,50,58,62,124] : List Nat) ([74,61,103,61,103,99,122,106,61,103,61,103,73,72,65,71,72,66,73,71,65,71,36,114,73,72,65,71,99,122,106,61,103,46,47,73,72,65,71,73,71,65,71,73,71,65,71] : List Nat)
private def lf_4 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,56,41,49,117,43,81,91,47,123,59,55,46,63,124] : List Nat) ([107,46,47,42,58,36,59,67,71,68,71] : List Nat)
private def lf_5 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,79,43,81,91,45,106,95,47,123,59,55,38,91,124] : List Nat) ([74,61,104,61,104,61,37,99,108,46,47,46,47,73,65,68,71,68,71,65,71,65,71] : List Nat)
private def lf_6 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,79,43,81,91,45,122,39,47,123,59,52,90,37,124] : List Nat) ([122,106,61,37,61,48,61,48,73,71,65,71,73,71,65,71] : List Nat)
private def lf_7 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,79,41,65,86,43,89,90,46,40,122,50,58,62,55,46,63,124] : List Nat) ([122,106,58,72,57,117,58,38,72,68,65,71,72,66,72,65,65,71] : List Nat)
private def lf_8 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,79,43,81,91,45,122,39,47,123,59,52,90,38,124] : List Nat) ([90,74,61,49,99,35,36,43,37,38,99,33,36,43,36,45,53,45,60,47,54,123,39,36,82,61,48,73,71,65,71,99,122,106,46,47,37,38,46,47,61,48,73,71,65,71,73,71,65,71,73,71,65,71] : List Nat)
private def lf_9 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,56,41,50,54,43,89,114,50,58,89,55,46,63,124] : List Nat) ([107,46,47,64,114,46,47,74,65,68,71,68,71] : List Nat)
private def lb_10_0 : List Nat := [90,74,61,49,61,104,37,36,61,104,61,37,36,82,99,122,106,61,104,61,104,61,37,36,82,65,71,66,76,66,73,65,71,65,71,99,122,106,61,104,37,36,61,104,61,37,68,76,65,71,68,71,65,71,99,122,106,61,49,61]
private def lb_10_1 : List Nat := [104,37,36,61,104,61,37,36,82,69,73,65,71,69,71,65,71,65,71]
private def lf_10 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,56,41,50,54,43,89,91,47,123,59,55,41,47,124] : List Nat) (List.append lb_10_0 lb_10_1)
private def lb_11_0 : List Nat := [73,99,74,61,103,99,73,64,115,64,115,65,71,99,122,106,61,103,61,103,61,49,65,71,66,65,73,71,65,71,65,71,61,103,99,73,99,35,36,37,99,33,36,37,36,45,53,45,60,47,55,38,91,65,71,74,71,65,71,99]
private def lb_11_1 : List Nat := [105,64,115,64,115,65,71,68,75,65,71,65,71,99,122,106,61,103,46,48,61,103,45,81,68,65,65,71,73,71,65,71,73,71,65,71,99,73,99,35,36,38,99,35,36,39,57,116,99,35,36,40,65,71,72,66,72,65,65,71]
private def lb_11_2 : List Nat := [99,69,46,47,46,47,73,99,33,36,38,36,45,53,45,60,47,55,38,91,99,74,99,106,55,104,55,104,40,49,66,73,66,72,66,73,37,36,37,36,99,106,73,71,65,71,65,71,37,38,73,71,65,71,99,122,106,37,36,37]
private def lb_11_3 : List Nat := [36,37,38,73,71,65,71,65,72,65,71,65,72,65,71,99,35,36,41,99,33,36,41,38,60,68,43,59,75,55,41,87,65,71,99,33,36,41,36,44,63,45,83,51,55,49,85,99,33,36,41,38,60,68,43,59,75,55,49,59]
private def lb_11_4 : List Nat := [65,71,99,73,99,33,36,39,36,45,53,45,60,47,55,38,91,57,116,99,33,36,40,36,45,53,45,60,47,54,123,53,65,71,72,66,72,65,65,71,99,69,55,103,55,103,37,38,69,73,99,35,36,42,99,35,36,44,98,75]
private def lb_11_5 : List Nat := [99,74,99,106,55,104,55,104,45,81,45,81,66,73,68,77,66,73,37,36,37,36,61,48,61,48,73,71,65,71,99,122,106,37,36,61,37,37,36,61,48,61,48,73,71,65,71,73,71,65,71,73,71,65,71,99,33,36,42,36]
private def lb_11_6 : List Nat := [44,63,45,83,51,55,57,43,99,33,36,44,36,44,63,45,83,51,54,123,90,99,73,99,35,36,45,65,71,68,71,65,71,99,73,65,71,99,33,36,45,36,44,63,45,83,51,55,49,85,99,35,36,46,65,71,65,71,99,73]
private def lb_11_7 : List Nat := [99,33,36,45,36,44,63,45,83,51,55,42,51,65,71,68,71,65,71,99,73,99,33,36,46,36,44,63,45,83,51,54,123,64,65,71,69,71,65,71,65,71]
private def lf_11 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,79,43,81,91,47,123,59,124] : List Nat) (List.append (List.append (List.append lb_11_0 lb_11_1) (List.append lb_11_2 lb_11_3)) (List.append (List.append lb_11_4 lb_11_5) (List.append lb_11_6 lb_11_7)))
private def lb_12_0 : List Nat := [68,99,73,43,36,99,106,67,71,67,65,71,67,67,65,68,71,72,65,73,43,36,99,74,43,38,36,114,42,59,36,114,67,71,99,122,106,42,59,36,114,67,71,67,71,65,72,67,71,65,72,99,74,43,38,36,114,42,59,99]
private def lb_12_1 : List Nat := [107,55,49,67,71,67,65,72,68,67,71,99,74,67,71,67,71,99,107,43,69,55,49,67,71,67,65,68,74,67,71,99,107,59,36,55,49,67,71,67,65,67,74,67,65,68,71,99,74,43,38,36,114,42,59,37,38,36,114,67]
private def lb_12_2 : List Nat := [71,99,122,106,42,59,37,38,36,114,67,71,67,71,67,73,67,71,67,73]
private def lf_12 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,75,41,49,117,50,58,62,124] : List Nat) (List.append lb_12_0 (List.append lb_12_1 lb_12_2))
private def lf_13 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,77,41,49,117,43,82,79,52,96,55,124] : List Nat) ([68,74,61,103,61,103,36,114,36,114,73,72,65,71,99,122,106,61,103,36,114,73,72,65,71,73,71,65,72,73,71,65,72] : List Nat)
private def lf_14 : LTree := LTree.leaf ([75,36,43,100,36,82,53,38,90,109,40,123,83,41,58,104,52,90,37,124] : List Nat) ([106,42,70,67,71,67,71,66,72] : List Nat)
private def lf_15 : LTree := LTree.leaf ([75,36,43,100,36,82,53,38,90,109,41,49,117,41,65,110,50,58,62,124] : List Nat) ([106,61,48,58,37,73,71,66,72,72,65,72,66] : List Nat)
private def lb_16_0 : List Nat := [90,73,99,68,99,106,58,37,58,37,73,71,66,72,72,65,71,73,42,69,42,69,77,61,103,61,103,99,106,55,49,58,37,58,37,73,71,66,72,72,65,72,68,36,114,61,49,61,49,73,72,65,71,99,74,99,122,109,61,103]
private def lb_16_1 : List Nat := [36,60,61,49,61,49,73,72,65,71,73,71,73,67,58,37,58,37,73,71,66,72,72,65,99,122,109,61,103,62,49,61,49,61,49,36,60,73,72,65,71,73,71,73,74,73,71,99,106,59,71,58,37,58,37,55,49,73,71,66]
private def lb_16_2 : List Nat := [72,72,65,73,77,43,38,99,106,61,49,58,37,58,37,73,71,66,72,72,65,66,72,58,37,58,37,99,74,61,48,99,109,42,69,42,69,42,69,67,71,67,71,71,67,58,37,58,37,73,71,66,72,72,65,99,109,42,69,55]
private def lb_16_3 : List Nat := [116,42,69,42,69,67,71,67,71,72,74,67,65,72,66,72,65,99,106,61,48,40,49,58,37,58,37,73,71,66,72,72,65,71,73]
private def lf_16 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,90,109,41,49,117,41,65,115,46,41,59,52,96,55,124] : List Nat) (List.append (List.append lb_16_0 lb_16_1) (List.append lb_16_2 lb_16_3))
private def lf_17 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,79,41,57,89,43,82,55,48,57,63,52,90,64,124] : List Nat) ([107,64,114,64,114,64,114,64,114,64,80,74,72,74,72,74,72,67,71] : List Nat)
private def lf_18 : LTree := LTree.leaf ([77,36,43,100,36,82,55,38,90,109,41,49,117,41,66,51,48,57,63,52,90,39,57,70,39,124] : List Nat) ([107,64,114,64,114,64,114,64,114,65,80,64,114,74,72,74,72,67,71,67,71] : List Nat)
private def lf_19 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,79,41,57,89,41,73,114,50,58,62,57,65,49,124] : List Nat) ([75,43,37,43,37,61,48,61,37,73,71,73,71,72,66,72,65,99,76,74,70,74,70,42,69,42,58,74,81,67,71,67,71,67,71,67,71,99,109,71,59,71,59,42,69,42,58,71,70,67,71,67,71,67,71,67,71,67,76] : List Nat)
private def lb_20_0 : List Nat := [67,99,35,36,48,99,33,36,48,38,60,68,43,59,75,56,73,83,99,73,99,35,36,49,99,33,36,49,38,60,68,43,59,75,56,73,83,99,35,36,50,99,33,36,50,38,60,68,43,59,75,55,38,91,72,66,72,65,74,99]
private def lb_20_1 : List Nat := [69,99,35,36,51,55,36,69,35,36,52,99,68,99,33,36,51,38,60,68,43,59,75,55,38,91,55,37,68,33,36,52,38,60,68,43,59,75,54,123,39,61,48,61,37,99,74,73,71,73,71,99,107,43,37,43,37,61,48,61]
private def lb_20_2 : List Nat := [37,73,71,73,71,72,66,72,65,72,66,72,65,99,73,99,35,36,53,99,33,36,53,38,60,68,43,59,75,54,123,53,99,35,36,54,99,33,36,54,38,60,68,43,59,75,54,123,39,72,66,72,65,99,107,64,114,64,114,64]
private def lb_20_3 : List Nat := [114,64,114,51,116,74,72,74,72,67,71,67,71,73,71,73,71,99,74,73,71,73,71,72,66,72,65,99,35,36,55,72,66,72,65,99,74,73,71,73,71,99,33,36,55,36,44,63,45,83,51,54,123,64,72,66,72,65]
private def lf_20 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,79,41,58,104,52,96,55,124] : List Nat) (List.append (List.append lb_20_0 lb_20_1) (List.append lb_20_2 lb_20_3))
private def lf_21 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,79,41,57,112,43,82,79,52,96,55,124] : List Nat) ([67,61,104,74,99,106,73,71,66,72,72,65,71,73,57,116,57,116,57,115,73,71,72,68,99,122,106,43,37,57,116,57,116,57,115,73,71,72,68,72,66,72,65,72,65,72,66,72,65,72,65] : List Nat)
private def lf_22 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,79,41,65,83,43,81,117,50,58,62,124] : List Nat) ([74,58,38,57,116,58,70,58,59,57,115,99,122,106,57,115,72,69,72,68,72,66,72,65,72,65,72,69,72,68,99,122,106,58,38,57,116,58,70,58,59,57,115,72,69,72,68,72,66,72,65,72,65,72,66,72,65,72,65] : List Nat)
private def lb_23_0 : List Nat := [74,99,106,40,49,72,70,68,73,72,65,66,72,57,116,99,122,106,52,70,57,116,72,68,65,71,72,66,72,65,57,116,58,59,99,122,106,57,116,72,70,72,68,72,66,72,65,72,65,72,70,72,68,99,122,106,42,114,57,116]
private def lb_23_1 : List Nat := [42,69,57,116,58,59,72,70,72,68,72,66,72,65,72,65,72,66,72,65,72,65]
private def lf_23 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,79,41,65,83,43,82,54,50,58,62,124] : List Nat) (List.append lb_23_0 lb_23_1)
private def lf_24 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,79,43,58,86,48,41,120,52,96,55,124] : List Nat) ([90,67,61,103,61,37,55,48,35,36,59] : List Nat)
private def lb_25_0 : List Nat := [90,67,55,103,55,104,61,49,55,58,75,58,38,57,116,59,37,58,37,57,115,99,122,107,58,37,57,115,72,74,72,68,72,66,72,65,72,65,58,37,72,74,72,68,99,122,107,58,38,57,116,59,37,58,37,57,115,58,37,72]
private def lb_25_1 : List Nat := [74,72,68,72,66,72,65,72,65,72,66,72,65,72,65]
private def lf_25 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,55,41,50,51,43,81,118,50,58,62,55,38,91,124] : List Nat) (List.append lb_25_0 lb_25_1)
private def lf_26 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,55,41,50,51,43,82,79,52,90,37,124] : List Nat) ([74,99,35,36,61,99,107,55,103,37,38,65,73,65,72,71,73,65,73,71,73] : List Nat)
private def lf_27 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,79,43,58,86,43,90,51,52,90,37,124] : List Nat) ([106,61,37,73,71,65,71,73,71] : List Nat)
private def lf_28 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,79,43,58,86,45,114,116,52,90,37,124] : List Nat) ([74,99,35,36,61,40,36,39,82,99,107,40,48,73,71,69,71,71,73,66,71,68,71,66,65] : List Nat)
private def lf_29 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,90,109,41,49,118,41,72,125,43,81,91,48,41,120,52,90,91,124] : List Nat) ([122,107,57,116,57,116,58,59,72,68,72,68,72,65,72,65,74,68] : List Nat)
private def lb_30_0 : List Nat := [73,64,114,99,75,37,36,36,114,36,82,65,73,65,71,65,72,99,76,67,59,68,37,67,93,67,59,67,70,67,70,99,109,55,104,70,74,66,73,66,72,75,65,74,71,99,109,37,36,64,114,73,71,65,71,70,74,65,72,75]
private def lb_30_1 : List Nat := [65,55,114,99,108,46,49,55,114,55,49,68,65,65,73,65,74,71,65,74,71,71,74]
private def lf_30 : LTree := LTree.leaf ([76,36,43,100,36,82,53,38,90,109,41,50,54,43,89,117,50,58,62,57,70,39,124] : List Nat) (List.append lb_30_0 lb_30_1)
private def lb_31_0 : List Nat := [74,99,67,61,103,99,105,64,115,74,72,71,65,74,71,65,72,75,57,116,57,116,99,105,64,115,36,60,74,72,71,65,74,71,65,67,64,60,57,115,72,68,72,68,99,73,64,115,99,35,36,65,74,72,71,65,74,71,99,122]
private def lb_31_1 : List Nat := [107,57,116,57,116,65,47,58,59,72,68,72,68,72,65,72,65,74,73,72,65,72,65,99,105,64,115,37,61,36,60,74,72,71,65,74,71,74,75,99,73,64,114,99,90,67,55,48,61,36,55,115,55,104,75,58,38,57,116,57]
private def lb_31_2 : List Nat := [115,58,59,58,59,99,122,107,58,59,57,115,72,68,72,68,72,65,72,65,72,65,57,115,72,68,72,68,99,122,107,58,38,57,116,57,115,58,59,58,59,57,115,72,68,72,68,72,65,72,65,72,65,72,65,72,65,72,65,99]
private def lb_31_3 : List Nat := [107,46,49,55,49,68,65,65,73,71,68,71,65,74,71,71,68,65,71,73,71,99,35,36,66]
private def lf_31 : LTree := LTree.leaf ([75,36,43,100,36,82,53,38,90,109,41,50,54,43,90,51,52,96,55,124] : List Nat) (List.append (List.append lb_31_0 lb_31_1) (List.append lb_31_2 lb_31_3))
private def lf_32 : LTree := LTree.leaf ([78,36,43,100,36,82,74,38,107,79,41,65,62,43,81,91,46,40,101,48,49,91,52,90,39,124] : List Nat) ([108,46,60,40,36,39,82,40,58,40,58,45,80,72,74,66,68,68,71,66,68] : List Nat)
private def lf_33 : LTree := LTree.leaf ([78,36,43,100,36,82,74,38,107,79,41,65,62,43,81,91,46,40,101,48,49,91,52,96,55,124] : List Nat) ([90,73,64,114,99,35,36,68,98,76,74,72,99,110,61,37,36,114,61,48,61,48,73,71,65,71,73,71,73,67,99,33,36,68,36,44,63,45,83,51,54,123,41,63,56,100,71,68] : List Nat)
private def lf_34 : LTree := LTree.leaf ([79,36,43,100,36,82,74,38,107,79,41,65,62,43,81,91,46,40,101,48,80,67,52,90,39,57,94,43,124] : List Nat) ([108,46,60,40,36,40,58,40,58,40,58,45,80,39,82,72,74,66,68,68,71,72,74] : List Nat)
private def lf_35 : LTree := LTree.leaf ([80,36,43,100,36,82,74,38,107,79,41,65,62,43,81,91,44,40,39,46,48,100,50,58,62,55,72,51,124] : List Nat) ([111,61,37,62,48,36,114,61,48,61,48,73,71,65,71,73,71,72,74] : List Nat)
private def lf_36 : LTree := LTree.leaf ([80,36,43,100,36,82,74,38,107,79,41,65,62,43,81,91,46,40,101,48,80,48,50,58,62,55,72,51,124] : List Nat) ([110,79,104,46,47,80,37,79,104,79,104,42,69,42,69,46,58,79,72,79,68,67,71,67,73] : List Nat)
private def lb_37_0 : List Nat := [90,67,61,103,55,103,61,38,55,48,55,114,55,114,77,99,109,40,49,40,49,55,116,55,116,72,74,68,73,72,65,71,73,57,116,99,122,109,64,116,57,116,59,38,59,38,72,68,65,71,72,66,72,65,72,68,57,116,58,59]
private def lb_37_1 : List Nat := [99,122,109,57,116,58,59,59,38,59,38,72,74,72,68,72,66,72,65,72,68,58,59,59,38,59,38,72,74,72,68,99,122,109,43,69,57,116,42,69,57,116,58,59,58,59,59,38,59,38,72,74,72,68,72,66,72,65,72,68]
private def lb_37_2 : List Nat := [72,66,72,65,72,68]
private def lf_37 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,79,43,81,91,48,49,68,48,64,125,52,90,37,124] : List Nat) (List.append lb_37_0 (List.append lb_37_1 lb_37_2))
private def lf_38 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,79,41,57,115,43,89,116,48,57,41,50,58,62,57,70,39,124] : List Nat) ([107,65,36,64,114,64,114,64,69,64,58,68,72,74,65,74,73,74,65] : List Nat)
private def lf_39 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,79,43,81,91,45,106,120,48,57,41,50,58,62,57,70,39,124] : List Nat) ([107,65,36,64,114,64,114,64,91,64,58,68,69,74,65,74,73,74,65] : List Nat)
private def lf_40 : LTree := LTree.leaf ([78,36,43,100,36,82,74,38,107,58,41,50,54,43,89,116,48,57,41,50,58,62,55,56,105,124] : List Nat) ([107,65,36,64,114,64,114,65,91,64,58,64,114,68,72,74,65,74,73,74,65] : List Nat)
private def lf_41 : LTree := LTree.leaf ([78,36,43,100,36,82,74,38,107,79,43,81,91,43,113,120,48,57,41,50,58,62,55,56,105,124] : List Nat) ([107,65,36,64,114,64,114,65,47,64,58,68,72,74,65,74,73,74,65] : List Nat)
private def lf_42 : LTree := LTree.leaf ([78,36,43,100,36,82,74,38,107,79,43,81,91,46,48,96,48,57,41,50,58,62,55,56,105,124] : List Nat) ([107,65,36,64,114,64,114,45,115,64,58,64,58,68,72,74,65,74,73,74,65] : List Nat)
private def lf_43 : LTree := LTree.leaf ([78,36,43,100,36,82,74,38,107,79,43,81,91,43,113,120,48,57,41,50,58,62,57,85,71,124] : List Nat) ([109,46,47,61,37,73,71,65,71,73,71] : List Nat)
private def lb_44_0 : List Nat := [90,67,61,103,55,114,61,38,55,48,55,103,76,99,108,40,49,55,116,40,49,72,74,68,73,72,65,68,74,57,116,99,122,108,64,115,57,116,59,38,72,68,65,71,72,66,72,65,72,74,57,116,59,38,99,122,108,57,116,59]
private def lb_44_1 : List Nat := [38,58,59,72,74,72,68,72,66,72,65,72,74,58,59,58,59,72,74,72,68,99,122,108,43,69,57,116,42,69,57,116,59,38,58,59,58,59,72,74,72,68,72,66,72,65,72,74,72,66,72,65,72,74]
private def lf_44 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,79,43,81,91,48,57,63,52,90,37,57,70,39,124] : List Nat) (List.append lb_44_0 lb_44_1)
private def lf_45 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,79,43,81,91,43,98,89,50,58,62,57,65,49,124] : List Nat) ([75,46,47,61,37,73,71,65,71,73,71,99,76,73,81,74,81,73,81,73,81,73,81,77,74,77,68,68,71,68,71,99,109,70,70,71,70,70,70,70,70,70,70,76,75,76,68,68,71,68,71,68,76] : List Nat)
private def lb_46_0 : List Nat := [74,99,35,36,67,99,67,61,103,99,106,57,116,36,114,72,68,65,71,72,66,72,65,90,69,55,103,99,106,57,116,58,37,36,114,72,68,65,71,72,66,72,65,72,66,36,59,36,115,36,115,69,74,99,35,36,69,36,114,58]
private def lb_46_1 : List Nat := [37,58,37,72,68,65,71,72,66,72,65,99,90,73,64,114,55,114,99,35,36,70,98,76,74,72,99,35,36,71,99,33,36,70,36,44,63,45,83,51,54,123,42,62,52,83,99,35,36,72,61,37,99,70,46,48,46,47,46,48]
private def lb_46_2 : List Nat := [70,74,99,35,36,73,99,73,99,35,36,74,99,35,36,75,55,114,99,35,36,76,99,35,36,77,99,35,36,78,71,68,98,75,73,71,65,71,99,35,36,79,73,71,99,73,99,33,36,74,36,44,63,45,83,51,54,123,90,99]
private def lb_46_3 : List Nat := [33,36,75,36,44,63,45,83,51,54,123,90,55,114,55,114,99,33,36,76,36,44,63,45,83,51,54,123,90,67,105,51,99,33,36,77,36,44,63,45,83,51,54,123,90,67,105,51,99,33,36,78,36,44,63,45,83,51,54,123]
private def lb_46_4 : List Nat := [90,67,105,51,71,68,99,74,73,71,65,71,73,71,99,35,36,80,73,71,65,71,99,74,73,71,65,71,73,71,99,35,36,81,73,71,99,74,73,71,65,71,99,33,36,81,36,44,63,45,83,51,54,123,64,73,71]
private def lf_46 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,79,43,81,91,50,58,62,124,65,72,66,67,66,68,66,72,67,68,67,71,68,69,68,70,68,71,68,72,69,71,69,72,70,71,70,72] : List Nat) (List.append (List.append lb_46_0 lb_46_1) (List.append lb_46_2 (List.append lb_46_3 lb_46_4)))
private def lb_47_0 : List Nat := [74,99,33,36,67,38,60,68,43,59,75,55,38,91,99,67,61,103,99,106,58,38,40,36,72,69,66,71,72,66,72,65,90,68,55,104,99,106,58,38,57,115,40,36,72,69,66,71,72,66,72,65,72,65,39,70,40,37,40,37]
private def lb_47_1 : List Nat := [68,74,99,33,36,69,38,60,68,43,59,75,54,123,39,65,80,75,40,36,57,115,57,115,72,69,66,71,72,66,72,65,99,90,73,64,114,55,115,99,33,36,70,38,60,68,43,59,75,54,123,39,64,76,59,98,76,74,72,99]
private def lb_47_2 : List Nat := [33,36,70,38,60,68,43,59,75,54,123,42,62,52,83,99,33,36,71,38,60,68,43,59,75,54,123,39,64,73,37,99,33,36,72,38,60,68,43,59,75,54,123,39,64,73,37,61,48,99,70,49,59,49,58,49,59,70,74,99]
private def lb_47_3 : List Nat := [33,36,73,38,60,68,43,59,75,54,123,39,99,73,99,33,36,74,38,60,68,43,59,75,54,123,39,99,33,36,75,38,60,68,43,59,75,54,123,39,55,115,99,33,36,76,38,60,68,43,59,75,54,123,39,65,80,75,99,33]
private def lb_47_4 : List Nat := [36,78,38,60,68,43,59,75,54,123,39,65,80,75,99,33,36,77,38,60,68,43,59,75,54,123,39,65,80,75,71,69,98,75,73,71,66,71,73,71,99,33,36,79,38,60,68,43,59,75,54,123,39,65,80,75,99,73,99,33]
private def lb_47_5 : List Nat := [36,74,38,60,68,43,59,75,54,123,90,99,33,36,75,38,60,68,43,59,75,54,123,90,55,115,55,115,99,33,36,76,38,60,68,43,59,75,54,123,90,67,105,51,99,33,36,78,38,60,68,43,59,75,54,123,90,67,105,51]
private def lb_47_6 : List Nat := [99,33,36,77,38,60,68,43,59,75,54,123,90,67,105,51,71,69,99,74,73,71,66,71,73,71,99,33,36,80,38,60,68,43,59,75,54,123,53,73,71,66,71,73,71,99,74,73,71,66,71,73,71,99,33,36,81,38,60,68]
private def lb_47_7 : List Nat := [43,59,75,54,123,39,99,74,73,71,66,71,73,71,99,33,36,81,38,60,68,43,59,75,54,123,64]
private def lf_47 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,79,45,106,94,50,58,62,124,65,69,65,72,66,67,66,68,66,72,67,69,67,71,68,69,68,71,68,72,69,70,69,71,69,72,70,71,70,72] : List Nat) (List.append (List.append (List.append lb_47_0 lb_47_1) (List.append lb_47_2 lb_47_3)) (List.append (List.append lb_47_4 lb_47_5) (List.append lb_47_6 lb_47_7)))
private def lb_48_0 : List Nat := [75,65,37,57,116,57,116,58,59,64,59,57,115,99,122,106,62,60,57,116,57,115,72,68,65,71,72,66,72,65,65,72,72,68,99,122,107,65,37,57,116,57,116,58,59,67,71,72,68,72,66,72,65,67,68,72,66,72,65,99]
private def lb_48_1 : List Nat := [122,106,68,59,57,116,36,114,72,68,65,71,72,66,72,65,65,72]
private def lf_48 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,79,41,65,62,43,81,91,48,41,120,52,96,55,124] : List Nat) (List.append lb_48_0 lb_48_1)
private def lb_49_0 : List Nat := [68,99,35,36,59,99,35,36,84,98,74,76,99,76,99,74,57,116,57,116,58,59,70,82,99,33,36,65,36,44,63,45,83,51,55,49,44,57,115,72,68,72,68,99,33,36,65,36,44,63,45,83,51,55,49,46,72,65,72,65]
private def lb_49_1 : List Nat := [76,68,36,114,36,114,65,71,73,71,66,72,99,33,36,84,36,44,63,45,83,51,55,49,59,61,38,99,122,108,61,38,36,114,36,114,73,71,65,71,73,71,36,114,36,114,73,71,65,71,99,122,108,46,47,61,38,36,114,36]
private def lb_49_2 : List Nat := [114,73,71,65,71,73,71,65,72,73,71,65,72]
private def lf_49 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,79,41,65,62,43,82,54,50,58,62,124] : List Nat) (List.append lb_49_0 (List.append lb_49_1 lb_49_2))
private def lb_50_0 : List Nat := [67,99,68,40,37,74,43,38,37,36,36,114,36,58,67,71,99,122,106,36,114,36,58,67,71,65,72,65,71,65,72,65,71,74,99,106,57,116,36,115,72,71,65,73,65,72,58,38,57,116,46,47,46,47,72,71,72,71,99,122]
private def lb_50_1 : List Nat := [106,43,37,57,116,46,47,72,71,72,71,68,71,68,71,68,71,68,71]
private def lf_50 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,75,41,50,107,50,58,36,52,96,55,124] : List Nat) (List.append lb_50_0 lb_50_1)
private def lf_51 : LTree := LTree.leaf ([76,36,43,100,36,82,53,38,90,109,41,49,118,41,73,111,50,58,36,52,96,55,124] : List Nat) ([75,99,106,58,38,40,39,72,71,66,73,72,65,66,72,58,38,57,116,64,114,64,114,58,38,72,71,72,71,99,122,107,43,36,58,38,57,116,64,114,72,71,72,71,72,66,72,65,74,71,72,66,72,65,74,71] : List Nat)
private def lf_52 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,79,41,65,62,48,41,96,50,58,36,52,90,64,124] : List Nat) ([107,64,115,64,115,58,38,57,116,72,71,72,71,72,66,72,65] : List Nat)
private def lb_53_0 : List Nat := [68,99,90,67,64,116,64,58,64,58,77,46,60,57,115,46,49,46,58,45,82,45,80,45,80,72,74,68,65,99,122,109,46,60,46,49,46,58,45,80,45,80,72,74,68,65,68,71,68,74,68,71,68,74,61,48,61,48,77,64]
private def lb_53_1 : List Nat := [114,64,116,36,114,99,122,109,64,114,64,116,64,58,64,58,74,72,71,65,74,71,65,72,64,58,64,58,74,72,65,71,99,122,109,64,114,64,116,36,114,45,81,64,58,64,58,74,72,65,71,74,71,65,72,74,71,65,72]
private def lf_53 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,90,109,41,50,55,45,122,39,48,41,120,52,90,37,124] : List Nat) (List.append lb_53_0 lb_53_1)
private def lb_54_0 : List Nat := [90,70,61,37,58,37,58,37,77,64,116,61,105,61,48,61,37,99,109,61,48,61,48,74,71,73,71,73,71,66,74,61,48,61,48,73,71,73,71,74,71,73,71,73,71,99,122,109,64,116,61,105,61,48,61,37,51,91,61,48]
private def lb_54_1 : List Nat := [61,48,73,71,73,71,74,71,73,71,73,71]
private def lf_54 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,90,109,41,50,82,46,40,123,48,49,91,52,90,37,124] : List Nat) (List.append lb_54_0 lb_54_1)
private def lf_55 : LTree := LTree.leaf ([76,36,43,100,36,82,53,36,114,50,38,107,79,41,73,111,50,58,62,54,122,101,124] : List Nat) ([67,61,105,76,57,116,59,49,57,116,59,37,67,71,57,115,72,74,72,74,99,122,108,57,116,59,49,57,116,59,37,72,74,72,74,72,66,72,65,75,74,72,66,72,65,75,74] : List Nat)
private def lf_56 : LTree := LTree.leaf ([76,36,43,100,36,82,53,36,114,50,38,107,79,48,41,120,52,90,37,57,70,39,124] : List Nat) ([75,99,35,36,91,65,71,73,71,66,72] : List Nat)
private def lf_57 : LTree := LTree.leaf ([76,36,43,100,36,82,53,38,90,109,41,49,119,48,41,120,52,90,37,57,70,39,124] : List Nat) ([75,99,35,36,91,57,116,72,74,65,71,72,66,72,65,65,72] : List Nat)
private def lf_58 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,75,41,50,55,48,41,120,52,90,37,124] : List Nat) ([74,99,67,64,116,75,46,60,57,115,46,49,46,58,45,82,72,74,68,65,99,122,107,46,60,46,49,46,58,72,74,68,65,68,71,68,74,68,71,68,74,42,59,36,114,67,71,72,66,67,71] : List Nat)
private def lb_59_0 : List Nat := [74,99,75,64,114,64,116,36,114,99,33,36,66,36,44,63,45,83,51,59,81,41,74,72,65,71,99,122,107,64,114,64,116,36,114,45,81,74,72,65,71,74,71,65,72,74,71,65,72,99,75,64,116,64,115,37,47,37,47,36]
private def lb_59_1 : List Nat := [114,74,72,65,71,99,122,107,64,115,37,47,37,47,74,72,65,71,68,71,65,72,99,122,107,64,116,64,115,37,47,37,47,74,72,65,71,69,71,65,72,65,72,36,114,99,75,64,116,99,122,107,64,116,57,117,36,114,72,68]
private def lb_59_2 : List Nat := [65,71,72,66,72,65,65,72,64,48,36,114,36,114,74,71,65,71,99,122,107,46,47,64,48,36,114,74,71,65,71,74,71,65,72,74,71,65,72,57,115,99,108,37,37,61,37,46,47,73,71,68,71,65,74,65,71,72,66,72]
private def lb_59_3 : List Nat := [65]
private def lf_59 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,79,43,89,64,48,41,120,52,90,37,124] : List Nat) (List.append (List.append lb_59_0 lb_59_1) (List.append lb_59_2 lb_59_3))
private def lf_60 : LTree := LTree.leaf ([75,36,43,100,36,74,78,38,90,109,41,50,107,48,49,91,52,90,37,124] : List Nat) ([106,61,37,73,71,65,71,73,71,73,71] : List Nat)
private def lf_61 : LTree := LTree.leaf ([76,36,43,100,36,82,53,38,90,109,41,50,107,48,49,68,50,58,62,55,38,91,124] : List Nat) ([75,64,116,61,105,61,48,61,37,99,107,74,71,73,71,73,71,66,74,73,71,73,71,74,71,73,71,73,71,99,122,107,64,116,61,105,61,48,61,37,51,91,73,71,73,71,74,71,73,71,73,71] : List Nat)
private def lb_62_0 : List Nat := [73,99,35,36,56,99,67,61,103,67,35,36,85,99,67,61,103,67,33,36,85,38,60,68,43,59,75,54,123,53,99,67,99,35,36,86,99,33,36,86,38,60,68,43,59,75,56,73,83,67,74,99,35,36,87,99,33,36,87,38]
private def lb_62_1 : List Nat := [60,68,43,59,75,54,123,53,58,38,57,116,99,74,99,35,36,88,72,71,72,71,99,33,36,88,36,44,63,45,83,51,54,123,79,72,66,72,65,99,33,36,88,36,45,53,45,60,48,52,99,104,99,90,74,58,38,57,116,72]
private def lb_62_2 : List Nat := [71,72,71,72,66,72,65,99,108,43,36,43,36,61,49,61,38,73,71,73,71,73,66,73,65,67,71,99,106,72,71,72,71,72,66,72,65,67,71,72,71,72,71,99,106,72,71,72,71,72,66,72,65,67,71,72,66,72,65,99]
private def lb_62_3 : List Nat := [106,72,71,72,71,70,71,72,66,72,65,99,74,99,69,37,37,55,114,69,35,36,89,99,69,37,39,37,38,69,35,36,90,99,35,36,93,99,35,36,94,72,65,99,74,99,68,40,48,55,115,68,33,36,89,38,60,68,43,59]
private def lb_62_4 : List Nat := [75,54,123,39,99,68,40,50,40,49,68,33,36,90,38,60,68,43,59,75,54,123,39,99,33,36,93,38,60,68,43,59,75,54,123,53,99,33,36,94,38,60,68,43,59,75,54,123,53,72,66,99,68,99,35,36,95,35,36,96]
private def lb_62_5 : List Nat := [99,69,99,33,36,95,38,60,68,43,59,75,55,38,91,33,36,96,38,60,68,43,59,75,54,123,53,99,70,99,35,36,97,99,33,36,97,38,60,68,43,59,75,55,38,91,61,48,61,37,74,99,35,36,98,99,33,36,98,38]
private def lb_62_6 : List Nat := [60,68,43,59,75,54,123,53,61,48,61,37,73,71,73,71,99,76,52,69,52,69,52,69,52,69,70,72,70,72,99,109,71,59,71,59,42,69,42,58,43,69,67,71,67,71,72,66,72,65,67,73,72,66,72,65,73,71,73,71]
private def lf_62 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,79,48,41,120,52,96,55,124,65,72,66,67,66,68,66,72,67,71,68,71,68,72,69,71,69,72,70,71,70,72] : List Nat) (List.append (List.append lb_62_0 (List.append lb_62_1 lb_62_2)) (List.append (List.append lb_62_3 lb_62_4) (List.append lb_62_5 lb_62_6)))
private def lb_63_0 : List Nat := [72,99,68,99,35,36,36,99,33,36,36,36,45,53,45,60,47,68,35,36,47,99,35,36,56,99,68,99,73,99,35,36,57,99,67,55,104,35,36,58,99,35,36,60,99,35,36,62,99,35,36,63,99,35,36,64,35,36,82,99]
private def lb_63_1 : List Nat := [69,99,73,99,33,36,57,38,60,68,43,59,75,56,73,83,99,67,55,103,33,36,58,38,60,68,43,59,75,55,38,91,99,33,36,60,38,60,68,43,59,75,56,73,83,99,33,36,62,38,60,68,43,59,75,55,38,91,99,33]
private def lb_63_2 : List Nat := [36,64,38,60,68,43,59,75,55,38,91,99,33,36,63,38,60,68,43,59,75,55,38,91,35,36,83,99,35,36,99]
private def lf_63 : LTree := LTree.leaf ([73,36,43,100,36,82,74,38,107,79,50,63,108,124,66,67,66,68,67,71,68,71,69,71,70,71] : List Nat) (List.append lb_63_0 (List.append lb_63_1 lb_63_2))
private def lb_64_0 : List Nat := [68,99,73,99,106,55,36,36,60,65,72,65,67,71,67,99,106,67,71,68,71,72,65,65,67,71,67,73,99,74,99,106,55,37,39,70,66,67,71,67,99,106,67,71,68,71,68,66,36,58,36,60,67,71,99,122,106,36,58,36]
private def lb_64_1 : List Nat := [60,67,71,65,71,65,66,65,71,65,66,99,74,42,71,37,60,36,58,99,107,55,36,55,49,36,60,65,72,65,67,71,68,36,60,67,71,99,74,67,71,65,71,99,122,107,55,36,37,48,36,60,36,60,56,47,65,72,65,67]
private def lb_64_2 : List Nat := [65,74,65,71,99,122,107,55,36,55,114,36,60,55,49,65,72,65,67,65,74,99,74,42,72,37,38,36,58,99,107,58,60,67,71,68,71,66,68,67,71,99,74,67,71,65,71,99,107,40,58,58,60,67,71,68,71,68,74,65]
private def lb_64_3 : List Nat := [71,99,107,40,58,58,60,67,71,68,71,67,74,65,67,99,74,99,106,55,37,55,105,39,70,66,67,68,73,99,106,46,69,67,71,68,71,65,73,36,58,37,38,36,60,67,71,99,122,106,36,58,37,38,36,60,67,71,65,71]
private def lb_64_4 : List Nat := [65,73,65,71,65,73]
private def lf_64 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,122,108,41,49,117,45,99,83,124] : List Nat) (List.append (List.append lb_64_0 lb_64_1) (List.append lb_64_2 (List.append lb_64_3 lb_64_4)))
private def lf_65 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,110,41,49,117,45,98,122,45,122,62,50,58,117,124] : List Nat) ([122,106,58,114,49,47,58,36,58,38,48,80,72,73,72,70,72,66,72,66,72,66] : List Nat)
private def lf_66 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,110,41,49,117,45,98,122,45,122,39,50,58,89,59,102,75,124] : List Nat) ([122,107,58,36,65,37,58,36,58,116,72,73,69,67,72,66,72,66,69,73] : List Nat)
private def lf_67 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,110,41,49,117,45,98,122,45,122,87,55,38,91,124] : List Nat) ([75,58,36,65,37,58,36,58,116,64,48,58,38,72,73,99,122,106,43,81,58,36,58,36,72,73,72,66,66,71,66,72,72,66,72,66,99,35,36,103,99,122,106,67,81,58,36,40,36,72,73,72,66,66,71,66,72] : List Nat)
private def lf_68 : LTree := LTree.leaf ([77,36,43,100,36,82,54,38,107,54,39,56,116,41,57,89,45,99,58,50,58,117,57,77,100,124] : List Nat) ([107,71,47,42,69,39,72,39,70,67,71,66,67,71,67] : List Nat)
private def lf_69 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,122,112,41,57,89,43,58,112,50,58,89,124] : List Nat) ([106,42,69,57,116,67,71,72,66,73,71,72,65] : List Nat)
private def lf_70 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,57,89,43,98,37,45,82,87,50,58,89,124] : List Nat) ([122,106,42,69,61,114,57,116,57,116,67,71,72,66,73,71,66,72] : List Nat)
private def lf_71 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,57,89,43,98,37,45,99,36,46,56,67,50,58,89,64,76,59,124] : List Nat) ([122,109,58,36,49,91,58,36,58,116,48,80,58,38,57,116,57,116,72,73,72,74,72,66,72,66,72,73] : List Nat)
private def lf_72 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,112,41,57,89,43,98,37,45,99,36,46,56,72,50,58,89,57,97,106,124] : List Nat) ([122,109,58,36,49,91,58,36,59,36,48,80,58,38,57,116,57,116,58,116,72,73,72,74,72,66,72,66,72,74] : List Nat)
private def lb_73_0 : List Nat := [90,74,42,69,99,77,58,36,99,109,36,60,36,60,57,116,57,116,61,116,72,74,72,66,72,66,73,67,71,67,58,36,58,116,99,122,109,58,36,58,116,57,116,57,116,72,73,72,74,72,66,72,73,99,122,109,64,114,58,36]
private def lb_73_1 : List Nat := [57,116,57,116,40,36,72,73,72,66,66,71,72,73,58,38,57,116,57,116,99,35,36,108,72,73,72,74,72,66,72,66,99,33,36,108,36,44,63,45,83,51,54,123,39,64,83,120,72,73,57,116,57,116,61,114,61,114,67,71]
private def lb_73_2 : List Nat := [72,66,73,71,99,90,77,58,36,99,109,55,116,36,60,57,116,57,116,61,116,36,60,72,74,72,66,72,66,73,67,73,74,58,36,59,36,99,122,109,58,36,59,36,57,116,57,116,58,116,72,73,72,74,72,66,72,74,99,122]
private def lb_73_3 : List Nat := [109,64,114,58,36,59,36,57,116,57,116,40,36,72,73,72,66,66,71,72,74,58,38,57,116,57,116,99,35,36,109,58,116,72,73,72,74,72,66,72,66,99,33,36,109,36,44,63,45,83,51,54,123,39,64,88,69,72,74]
private def lf_73 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,57,89,43,98,37,45,99,36,46,56,91,55,38,91,124] : List Nat) (List.append (List.append lb_73_0 lb_73_1) (List.append lb_73_2 lb_73_3))
private def lb_74_0 : List Nat := [90,74,58,37,58,37,99,90,74,58,37,58,37,61,38,58,38,59,49,72,75,72,75,99,109,58,37,58,37,59,49,72,75,72,75,72,66,72,66,72,66,72,66,99,109,64,114,64,91,64,114,64,58,64,58,64,114,65,69,74]
private def lb_74_1 : List Nat := [72,74,72,67,71,74,73,61,38,58,38,59,49,72,75,72,75,99,74,72,75,72,75,72,66,72,66,99,90,76,58,36,58,36,59,36,67,60,58,116,58,38,58,116,67,80,72,73,72,73,72,66,72,66,99,122,108,58,36,58]
private def lb_74_2 : List Nat := [36,59,36,58,116,58,116,67,80,72,73,72,73,72,66,72,66,72,74,72,74,72,66,72,66,99,90,76,58,36,58,36,68,71,67,60,58,116,58,38,67,80,72,73,72,73,72,66,72,66,99,122,108,58,36,58,36,68,71,58]
private def lb_74_3 : List Nat := [116,67,80,72,73,72,73,72,66,72,66,72,74,72,74]
private def lf_74 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,88,41,49,117,41,65,112,45,122,39,50,58,90,124] : List Nat) (List.append (List.append lb_74_0 lb_74_1) (List.append lb_74_2 lb_74_3))
private def lb_75_0 : List Nat := [90,74,99,106,61,105,55,105,73,66,71,75,66,67,71,73,61,105,58,38,61,38,58,38,73,66,99,122,106,61,105,58,38,61,38,73,66,66,71,72,66,73,71,72,66,99,122,106,42,70,61,105,58,38,73,66,67,71,72,66]
private def lb_75_1 : List Nat := [73,71,72,66,72,66,73,71,72,66]
private def lf_75 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,88,41,49,117,41,65,112,48,57,63,55,46,63,124] : List Nat) (List.append lb_75_0 lb_75_1)
private def lb_76_0 : List Nat := [90,74,99,106,61,105,56,37,55,105,73,66,71,75,66,67,66,75,61,105,59,49,61,38,58,38,58,38,73,66,99,122,106,61,105,59,49,61,38,58,38,73,66,66,71,72,66,73,71,73,75,99,122,106,42,70,61,105,59,49]
private def lb_76_1 : List Nat := [58,38,73,66,67,71,72,66,73,71,73,75,72,66,73,71,73,75]
private def lf_76 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,88,41,49,117,41,65,112,48,64,125,55,41,100,124] : List Nat) (List.append lb_76_0 lb_76_1)
private def lh_77_0 : List Nat := [76,36,43,100,36,82,76,38,122,112,41,57,89,45,98,123,50,58,90,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,69,67,70,67,71,68,71,68,72,68,73,69,71,69,73,70,71,70,73,71,73]
private def lh_77_1 : List Nat := [72,73,73,74]
private def lb_77_0 : List Nat := [69,43,37,99,74,58,115,99,122,106,58,115,61,114,37,58,36,114,72,75,65,71,72,66,73,71,65,72,61,114,99,122,106,43,37,67,66,72,75,72,66,67,75,99,122,106,58,115,61,114,37,58,36,114,72,75,65,71,72,66]
private def lb_77_1 : List Nat := [73,71,65,72,72,75,99,122,106,58,115,42,69,61,114,67,71,72,75,72,66,73,71,67,75,72,66,73,71,99,122,106,58,115,52,69,61,114,52,91,52,69,70,72,72,75,70,75,72,66,73,71,75,99,35,36,111,58,36,99]
private def lb_77_2 : List Nat := [74,58,115,99,122,106,58,115,58,116,37,58,36,114,61,114,72,75,65,71,72,66,73,71,65,73,58,116,99,122,106,43,37,58,116,67,66,72,75,72,66,71,73,61,114,99,122,106,58,115,58,116,37,58,36,114,61,114,72,75]
private def lb_77_3 : List Nat := [65,71,72,66,73,71,65,73,72,75,99,122,106,58,115,42,69,58,116,61,114,67,71,72,75,72,66,73,71,67,69,72,66,73,71,99,122,106,58,115,51,103,58,116,51,103,52,80,61,114,70,73,72,75,70,69,72,66,73,71]
private def lb_77_4 : List Nat := [40,36,72,73,72,66,66,71,99,74,58,115,99,122,106,58,115,37,58,37,58,36,114,61,114,58,116,72,75,65,71,72,66,73,71,72,75,99,122,106,58,115,73,93,73,93,74,70,61,114,58,116,77,73,72,75,77,69,72,66]
private def lb_77_5 : List Nat := [73,71,72,75,99,122,106,43,37,56,37,58,116,67,66,72,75,72,66,72,75,61,114,58,116,99,122,106,58,115,37,58,37,58,36,114,61,114,58,116,72,75,65,71,72,66,73,71,72,75,72,75,99,122,106,58,115,42,69,43]
private def lb_77_6 : List Nat := [80,61,114,58,116,67,71,72,75,72,66,73,71,72,75,72,66,73,71,72,75]
private def lf_77 : LTree := LTree.leaf (List.append lh_77_0 lh_77_1) (List.append (List.append lb_77_0 (List.append lb_77_1 lb_77_2)) (List.append (List.append lb_77_3 lb_77_4) (List.append lb_77_5 lb_77_6)))
private def lh_78_0 : List Nat := [76,36,43,100,36,82,76,38,122,112,41,57,89,45,99,60,50,58,90,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,69,67,70,67,71,68,71,68,72,68,73,69,71,69,73,70,71,70,73,71,73]
private def lh_78_1 : List Nat := [72,73,73,74]
private def lb_78_0 : List Nat := [75,99,35,36,112,99,68,39,71,39,70,56,37,39,70,68,90,69,55,103,43,37,55,103,42,72,42,59,42,59,78,58,36,99,110,36,60,36,60,58,116,57,116,57,116,72,75,72,66,72,66,73,67,71,67,58,36,58,116,99]
private def lb_78_1 : List Nat := [122,110,58,36,58,116,57,116,57,116,72,73,72,75,72,66,72,73,99,122,110,68,36,58,36,57,116,57,116,72,73,72,66,66,71,72,73,58,116,58,38,57,116,57,116,72,73,72,75,72,66,72,66,99,33,36,108,36,44,63]
private def lb_78_2 : List Nat := [45,83,51,55,42,38,66,108,96,72,73,42,69,99,74,58,115,99,122,106,58,115,58,116,37,58,36,114,72,75,65,71,72,66,73,71,65,73,58,116,99,122,106,43,37,58,116,67,66,72,75,72,66,71,73,99,122,106,58,115]
private def lb_78_3 : List Nat := [58,116,37,58,36,114,72,75,65,71,72,66,73,71,65,73,72,75,99,122,106,58,115,42,69,58,116,67,71,72,75,72,66,73,71,67,69,72,66,73,71,99,122,106,58,115,51,103,58,116,51,103,52,80,70,73,72,75,70,69]
private def lb_78_4 : List Nat := [72,66,73,71,67,71,67,71,66,71,99,74,99,108,68,48,68,37,68,37,68,70,67,59,68,37,75,66,73,72,73,65,75,66,75,67,99,108,68,48,68,37,68,37,61,70,67,59,67,59,75,66,73,72,73,71,75,66,75,67]
private def lb_78_5 : List Nat := [58,116,99,108,68,48,68,37,68,37,68,70,67,59,68,37,75,66,73,72,73,71,75,66,75,67,58,116,99,122,108,68,48,68,37,68,37,62,81,67,59,67,59,68,37,75,66,73,72,73,71,75,66,75,67,99,122,108,68,48]
private def lb_78_6 : List Nat := [68,37,68,37,62,81,67,59,61,114,61,104,75,66,73,72,73,71,75,66,75,67,99,106,67,71,67,71,72,66,73,71,67,75,72,66,73,71,99,106,70,73,70,75,70,75,72,66,73,71]
private def lf_78 : LTree := LTree.leaf (List.append lh_78_0 lh_78_1) (List.append (List.append lb_78_0 (List.append lb_78_1 lb_78_2)) (List.append (List.append lb_78_3 lb_78_4) (List.append lb_78_5 lb_78_6)))
private def lb_79_0 : List Nat := [67,99,35,36,101,99,68,55,37,99,105,48,81,69,71,65,72,69,71,72,65,68,90,69,43,38,99,105,48,82,48,82,69,71,65,72,69,71,65,72,57,116,57,116,73,99,76,58,36,99,108,42,59,42,59,67,71,67,71,65]
private def lb_79_1 : List Nat := [72,71,67,42,70,42,70,42,59,42,59,67,71,67,71,67,71,99,122,108,58,36,49,58,42,70,42,70,42,59,42,59,67,71,67,71,67,71,72,66,72,66,48,81,48,81,69,71,65,72,69,71,99,76,58,36,99,108,55,105]
private def lb_79_2 : List Nat := [42,59,42,59,67,71,67,71,65,72,72,73,42,70,58,116,42,59,42,59,42,70,67,71,67,71,67,71,99,122,108,58,36,49,58,42,70,58,116,42,59,42,59,42,70,67,71,67,71,67,71,72,73,72,73,99,69,43,38,69]
private def lb_79_3 : List Nat := [73,99,74,58,114,99,106,36,60,61,116,72,70,72,66,72,66,73,67,65,72,58,36,58,38,99,122,106,58,36,72,73,72,70,72,66,72,66,99,122,106,52,69,58,36,40,36,72,73,72,66,66,71,99,35,36,102,72,73,72]
private def lb_79_4 : List Nat := [70,72,66,72,66,99,33,36,102,36,44,63,45,83,51,54,123,79,72,66,99,35,36,104,98,74,99,76,99,74,58,36,58,36,58,116,70,71,99,33,36,103,36,44,63,45,83,51,55,49,44,58,38,72,73,72,73,72,66,72]
private def lb_79_5 : List Nat := [66,99,122,106,58,36,58,36,58,116,72,73,72,73,72,66,72,66,76,73,76,73,40,36,40,36,67,71,66,71,65,72,99,108,42,70,61,114,61,114,67,71,72,66,73,71,72,66,99,33,36,104,36,44,63,45,83,51,55,49]
private def lb_79_6 : List Nat := [59,73,99,74,99,74,99,68,55,37,39,70,75,36,58,36,60,37,38,36,114,65,67,65,71,99,122,107,36,58,36,60,37,38,36,114,65,67,65,71,65,71,65,66,65,71,65,66,99,107,55,37,39,70,66,67,71,67,99,107]
private def lb_79_7 : List Nat := [67,71,72,66,73,71,72,66,66,67,71,67,99,74,37,38,36,114,99,107,36,59,67,71,68,71,71,67,65,71,72,66,73,71,72,66,99,90,74,43,37,67,66,99,107,67,71,67,71,73,74,71,67,72,66,72,66,99,122,106]
private def lb_79_8 : List Nat := [42,69,67,71,72,66,73,71,99,74,99,35,36,105,65,71,72,66,73,71,72,66,99,74,99,33,36,105,36,44,63,45,83,51,54,123,64,66,71,72,66,73,71,72,66,99,106,67,71,67,71,72,66,73,71,72,66,72,66,73]
private def lb_79_9 : List Nat := [71,72,66,99,68,39,71,99,35,36,106,39,70,68,90,69,55,103,43,37,99,35,36,107,42,71,42,59,42,59,69,35,36,110,99,75,99,69,43,37,99,33,36,104,36,44,116,40,125,100,59,73,96,35,36,111,99,35,36,112]
private def lb_79_10 : List Nat := [67,71,66,71,99,35,36,113,99,68,39,71,99,33,36,106,36,44,63,45,83,51,55,46,63,56,37,39,70,68,90,69,55,103,43,37,99,33,36,107,36,44,63,45,83,51,55,42,38,42,72,42,59,42,59,69,33,36,110,36]
private def lb_79_11 : List Nat := [44,63,45,83,51,55,42,38,66,108,96,72,66,99,35,36,114,99,35,36,115]
private def lf_79 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,122,112,41,58,51,50,63,108,124,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,71,68,71,68,72,69,71,70,71] : List Nat) (List.append (List.append (List.append lb_79_0 (List.append lb_79_1 lb_79_2)) (List.append lb_79_3 (List.append lb_79_4 lb_79_5))) (List.append (List.append lb_79_6 (List.append lb_79_7 lb_79_8)) (List.append lb_79_9 (List.append lb_79_10 lb_79_11))))
private def lf_80 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,87,41,50,56,43,105,99,45,99,58,50,58,64,54,122,101,62,44,112,124] : List Nat) ([122,108,37,58,37,58,37,49,37,60,75,71,65,71,65,71,65,74] : List Nat)
private def lf_81 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,87,41,50,56,45,99,58,50,58,89,57,70,39,124] : List Nat) ([75,61,103,61,103,99,68,55,116,76,67,71,37,58,37,58,37,49,37,60,37,38,75,71,65,71,99,35,36,117,65,71,65,74,65,71,73,71,65,71,65,74] : List Nat)
private def lf_82 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,112,41,65,62,41,97,65,43,113,91,46,64,38,50,58,63,54,123,41,60,36,79,124] : List Nat) ([111,58,114,43,37,58,39,58,38,42,58,57,116,57,116,72,73,72,74,72,66,78,74,72,74] : List Nat)
private def lf_83 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,112,43,89,64,45,99,58,48,49,91,55,38,91,124] : List Nat) ([75,64,59,64,116,64,116,64,59,37,38,99,122,107,64,116,64,116,64,59,37,38,65,71,66,70,65,71,65,73,65,71,99,122,107,64,116,64,116,64,59,68,70,65,71,65,71,65,73,65,71,65,73] : List Nat)
private def lf_84 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,112,43,89,64,45,99,58,50,58,89,57,70,39,124] : List Nat) ([75,64,115,64,115,64,48,99,108,46,47,46,47,74,65,68,71,68,71,65,74,65,71,65,71,65,66] : List Nat)
private def lb_85_0 : List Nat := [73,99,74,99,69,55,103,43,37,55,114,75,58,36,99,107,72,74,72,66,72,66,73,67,72,74,58,36,58,36,99,122,107,58,36,58,36,58,38,72,74,72,74,72,66,72,74,58,38,58,38,72,74,72,74,72,66,72,66,99]
private def lb_85_1 : List Nat := [122,107,58,36,49,91,58,36,58,36,58,38,58,38,72,74,72,74,72,66,72,66,72,74,72,74,98,67,66,71,99,35,36,118,66,71,99,67,99,74,99,33,36,101,36,44,63,45,83,51,58,98,59,40,36,45,80,39,81,99]
private def lb_85_2 : List Nat := [107,39,71,67,71,73,71,68,74,66,71,68,71,61,103,74,99,33,36,112,36,44,63,45,83,51,57,65,37,99,90,68,61,103,39,71,76,64,114,64,116,99,122,108,64,114,64,116,37,47,36,114,74,72,65,71,73,71,65,71]
private def lb_85_3 : List Nat := [65,66,37,47,36,114,36,114,74,72,65,71,99,122,108,64,116,45,80,37,47,36,114,74,72,65,71,65,71,65,66,65,71,65,66,58,38,99,68,39,71,40,59,40,59,68,90,75,58,39,99,107,57,116,57,116,74,71,65,72]
private def lb_85_4 : List Nat := [72,66,73,67,71,74,58,39,58,38,57,116,57,116,72,73,74,71,99,90,75,58,39,43,37,58,39,58,38,57,116,57,116,72,73,74,71,72,66,99,35,36,119,72,66,72,66,99,90,75,58,39,49,91,58,39,58,38,57,116]
private def lb_85_5 : List Nat := [57,116,72,73,74,71,99,33,36,119,36,44,63,45,83,51,54,123,39,64,80,71,72,66,72,66,72,66,40,36,99,76,61,103,42,69,39,71,67,71,73,71,99,109,61,116,61,103,61,38,61,114,73,76,73,71,73,71,73,71]
private def lb_85_6 : List Nat := [65,66,66,71,72,66,66,71,99,68,61,103,61,103,74,99,75,64,114,64,116,99,122,107,64,114,64,116,37,47,74,72,65,71,73,71,65,71,65,66,37,47,36,114,74,72,65,71,99,122,107,64,116,45,80,37,47,74,72,65]
private def lb_85_7 : List Nat := [71,65,71,65,66,65,71,65,66,98,67,99,35,36,120,99,75,99,107,55,115,55,115,40,59,66,74,66,74,71,74,37,47,37,47,37,49,99,107,74,71,65,71,65,71,65,66,74,71,65,71,99,122,107,37,47,37,47,37,49]
private def lb_85_8 : List Nat := [74,71,65,71,65,71,65,66,65,71,65,66,99,35,36,121,65,71,99,33,36,121,36,44,63,45,83,51,54,123,79,65,71,98,67,99,74,61,103,99,68,52,69,52,69,35,36,120,61,103,99,68,40,60,40,60,40,59,68,90]
private def lb_85_9 : List Nat := [70,64,59,64,48,64,48,77,61,105,61,103,61,105,61,103,99,109,61,36,61,36,73,71,73,71,73,71,65,73,61,36,61,36,73,72,73,72,73,71,73,71,73,71,99,122,109,61,105,61,103,61,105,61,103,51,104,61,36,61]
private def lb_85_10 : List Nat := [36,73,72,73,72,73,71,73,71,73,71,99,107,52,69,52,69,52,69,70,66,73,71,73,71,73,71,73,71,73,71]
private def lf_85 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,122,112,45,99,58,50,63,108,124,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,71,67,73,68,71,68,72,68,73,69,71,69,73,70,71] : List Nat) (List.append (List.append (List.append lb_85_0 lb_85_1) (List.append lb_85_2 (List.append lb_85_3 lb_85_4))) (List.append (List.append lb_85_5 (List.append lb_85_6 lb_85_7)) (List.append lb_85_8 (List.append lb_85_9 lb_85_10))))
private def lf_86 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,87,41,50,56,43,105,120,48,57,63,54,122,74,57,77,100,124] : List Nat) ([108,68,38,68,38,67,60,65,71,73,71,65,71,65,73] : List Nat)
private def lf_87 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,87,41,50,56,43,105,120,48,72,96,54,122,74,57,73,48,124] : List Nat) ([108,68,37,68,37,37,58,67,59,65,71,73,71,65,71,66,75] : List Nat)
private def lb_88_0 : List Nat := [68,61,103,61,103,99,74,68,36,68,36,99,33,36,118,36,44,63,45,83,51,57,50,57,66,71,99,107,71,48,71,48,64,47,70,70,65,71,74,71,65,71,66,71,66,65,75,64,114,64,114,99,74,68,36,68,36,99,35,36]
private def lb_88_1 : List Nat := [123,66,71,99,33,36,123,36,44,63,45,83,51,54,123,40,66,71,71,68,99,76,67,71,37,58,37,58,99,106,56,36,56,36,55,49,37,60,65,75,65,72,65,75,71,68,37,60,37,49,75,71,65,71,99,90,74,56,36,56]
private def lb_88_2 : List Nat := [36,99,33,36,117,36,44,63,45,83,51,57,50,43,65,80,75,37,60,37,60,65,75,65,72,65,75,99,122,108,37,58,37,58,37,47,37,60,37,38,75,71,65,71,65,71,65,74,65,71,99,122,106,56,36,56,36,56,47,37]
private def lb_88_3 : List Nat := [60,55,49,65,75,65,72,65,75,65,76,64,47,65,71,74,71,65,71,99,74,68,36,68,36,56,36,99,35,36,125,66,71,99,33,36,125,36,44,63,45,83,51,54,123,41,65,80,75,66,71,65,75]
private def lf_88 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,87,41,50,56,45,99,83,54,122,74,124] : List Nat) (List.append (List.append lb_88_0 lb_88_1) (List.append lb_88_2 lb_88_3))
private def lf_89 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,110,41,49,118,45,98,123,50,58,89,55,46,63,124] : List Nat) ([74,68,36,68,36,40,36,99,107,64,114,58,39,40,36,72,73,66,71,72,66,66,71,66,72,58,38,75,72,66,71,72,66,66,71] : List Nat)
private def lf_90 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,41,65,63,45,98,123,46,48,96,50,58,89,55,42,38,124] : List Nat) ([122,107,74,70,64,114,65,91,58,38,40,36,74,72,66,71,72,66,66,71,77,67] : List Nat)
private def lf_91 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,65,63,45,98,123,46,48,73,48,49,91,54,122,74,64,76,59,124] : List Nat) ([122,109,58,114,49,91,68,37,58,116,58,38,49,93,75,66,72,74,69,73,72,66,69,67] : List Nat)
private def lf_92 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,65,63,45,98,123,46,48,100,50,58,89,55,41,75,62,44,112,124] : List Nat) ([122,107,74,70,64,114,74,93,65,91,58,38,40,36,74,72,66,71,72,66,66,71,72,74] : List Nat)
private def lb_93_0 : List Nat := [75,64,47,40,36,39,69,39,81,40,36,74,72,66,71,66,72,66,71,99,90,74,99,76,67,70,67,59,68,37,68,37,67,70,67,59,75,66,99,109,55,36,70,73,70,73,65,72,65,67,75,66,75,66,73,71,40,36,39,81]
private def lb_93_1 : List Nat := [45,80,99,108,67,81,67,59,68,37,68,37,67,81,67,59,68,37,75,66,73,77,73,65,75,66,73,71,66,71,68,71,99,108,67,81,67,59,68,37,68,37,67,81,67,59,75,66,70,74,73,65,75,66,77,67]
private def lf_93 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,108,41,49,118,45,99,60,50,58,89,55,46,63,124] : List Nat) (List.append lb_93_0 lb_93_1)
private def lb_94_0 : List Nat := [76,58,39,65,37,58,39,58,116,64,48,58,38,72,73,99,122,106,68,93,58,39,58,38,72,73,66,71,72,66,66,71,66,72,99,122,108,58,39,65,37,58,39,58,116,72,73,67,71,72,66,74,75,67,73,72,66,74,75,99]
private def lb_94_1 : List Nat := [122,106,71,93,58,39,40,36,72,73,66,71,72,66,66,71,66,72]
private def lf_94 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,65,63,45,99,60,50,58,64,54,122,74,124] : List Nat) (List.append lb_94_0 lb_94_1)
private def lb_95_0 : List Nat := [75,64,114,64,114,99,76,58,115,99,106,68,36,71,91,58,38,75,72,66,71,72,66,76,71,76,73,64,115,58,116,64,48,58,38,58,38,74,66,72,75,99,122,108,58,115,43,80,64,115,58,116,58,38,74,66,72,75,72,66]
private def lb_95_1 : List Nat := [67,73,67,69,72,66,99,33,37,38,36,44,116,40,125,100,55,41,74,63,56,100,99,109,68,36,68,36,68,38,68,36,67,82,42,69,75,72,75,72,75,66,67,73,67,69,99,35,37,42,40,36,40,36,74,72,66,71,99,90]
private def lb_95_2 : List Nat := [74,67,60,99,109,64,114,64,116,37,38,37,47,36,114,74,72,65,71,73,71,65,71,67,60,58,38,40,36,99,109,61,115,37,38,36,61,37,38,37,47,36,60,36,114,65,74,65,71,73,71,65,71,66,71,72,66,66,71,99]
private def lb_95_3 : List Nat := [109,52,93,37,38,51,115,37,47,37,47,36,60,36,114,70,74,65,71,73,71,65,71,66,71,99,90,74,99,33,36,113,36,44,63,45,83,51,57,72,82,99,109,61,115,68,37,68,37,68,37,67,81,67,59,61,114,75,66,73]
private def lb_95_4 : List Nat := [68,73,71,75,66,73,71,99,109,68,48,68,37,68,37,68,37,67,81,67,59,68,48,75,66,73,72,75,74,75,66,75,74,58,38,40,36,99,109,61,115,68,37,68,37,68,37,67,81,67,59,61,114,68,37,75,66,73,78,73]
private def lb_95_5 : List Nat := [71,75,66,73,71,66,71,72,66,66,71,99,109,77,81,68,37,68,37,68,37,67,81,67,59,61,114,75,66,70,74,73,71,75,66,78,67]
private def lf_95 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,65,63,45,99,60,50,58,89,55,46,63,124] : List Nat) (List.append (List.append lb_95_0 (List.append lb_95_1 lb_95_2)) (List.append lb_95_3 (List.append lb_95_4 lb_95_5)))
private def lf_96 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,65,87,43,105,120,48,57,63,54,122,74,59,102,75,124] : List Nat) ([108,64,114,64,116,37,38,37,47,74,72,65,71,73,71,65,71] : List Nat)
private def lf_97 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,65,87,43,105,120,48,57,63,54,122,74,124] : List Nat) ([75,64,114,64,115,40,58,40,36,99,35,37,44,74,72,66,68,99,33,37,44,36,44,63,45,83,51,54,123,40,66,71,99,109,61,115,68,37,68,37,68,37,67,81,67,59,67,59,75,66,73,68,73,71,75,66,73,71] : List Nat)
private def lb_98_0 : List Nat := [76,99,108,55,115,55,115,55,105,40,59,66,74,66,74,68,73,37,47,37,47,37,38,99,122,108,37,38,74,71,65,71,65,71,65,73,37,49,74,71,65,71,99,122,108,37,47,37,47,37,38,37,49,74,71,65,71,65,71,65]
private def lb_98_1 : List Nat := [73,65,71,65,73]
private def lf_98 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,43,89,65,45,99,60,50,58,63,54,122,74,124] : List Nat) (List.append lb_98_0 lb_98_1)
private def lf_99 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,43,89,65,45,99,60,50,58,89,55,41,72,124] : List Nat) ([76,64,60,64,115,64,115,37,47,64,48,37,38,99,122,108,64,115,64,115,37,47,64,48,37,38,65,71,66,75,65,71,65,73,65,71,99,122,108,64,115,64,115,37,47,64,48,68,75,65,71,65,71,65,73,65,71,65,73] : List Nat)
private def lb_100_0 : List Nat := [90,75,64,49,64,114,64,114,64,58,39,81,99,108,64,115,64,115,37,38,64,48,65,75,65,71,65,71,65,73,66,71,99,108,64,115,64,115,37,38,64,48,68,75,65,71,65,71,65,73,66,71,99,109,68,93,68,37,68,37]
private def lb_100_1 : List Nat := [68,37,67,93,67,59,67,59,75,66,73,68,73,71,75,66,73,71]
private def lf_100 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,43,89,65,45,99,60,50,58,89,55,41,73,124] : List Nat) (List.append lb_100_0 lb_100_1)
private def lb_101_0 : List Nat := [73,99,74,68,36,99,33,37,36,36,44,63,45,83,51,55,41,87,68,36,99,75,99,67,64,116,61,103,33,37,42,36,44,63,45,83,51,55,41,73,98,67,66,71,74,71,66,71,65,72,99,107,64,116,64,116,66,71,73,76]
private def lb_101_1 : List Nat := [66,71,71,76,66,71,75,71,66,71,99,76,64,59,64,115,64,115,64,115,64,59,64,48,74,66,99,77,64,115,64,115,70,73,99,110,71,69,70,81,70,81,58,38,76,73,66,71,72,66,66,71,66,74,74,66,98,67,73,71]
private def lb_101_2 : List Nat := [74,66,73,71,99,67,99,33,37,41,36,44,63,45,83,51,55,41,87,61,103,55,103,33,37,43,36,44,63,45,83,51,55,41,73,99,68,61,103,61,103,99,74,99,33,36,118,36,44,63,45,83,51,57,50,57,46,47,46,47]
private def lb_101_3 : List Nat := [45,82,68,73,68,71,68,71,66,65,75,99,33,37,45,36,44,63,45,83,51,55,41,73,98,67,99,33,37,46,36,44,63,45,83,51,55,41,73,99,33,37,47,36,44,63,45,83,51,55,41,73,99,33,37,48,36,44,63,45]
private def lb_101_4 : List Nat := [83,51,55,41,73,65,71,99,33,37,48,36,44,63,45,83,51,55,41,74,65,71,65,73,98,67]
private def lf_101 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,122,112,45,99,59,50,58,89,124,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,71,67,73,68,71,68,72,68,73,69,71,69,73,70,71,70,73,71,73,72,73] : List Nat) (List.append (List.append lb_101_0 lb_101_1) (List.append lb_101_2 (List.append lb_101_3 lb_101_4)))
private def lb_102_0 : List Nat := [73,99,35,36,116,98,67,99,35,36,122,99,73,66,71,99,35,37,36,66,71,99,74,99,69,55,103,43,37,43,59,55,114,69,70,61,115,61,103,61,104,61,37,61,114,61,114,70,90,67,99,90,68,55,104,55,116,40,39,40]
private def lb_102_1 : List Nat := [39,40,72,40,72,80,42,71,37,38,36,58,37,36,36,60,37,49,36,114,36,114,37,58,37,58,67,71,99,122,112,36,58,37,36,36,60,37,49,36,114,36,114,37,58,37,58,67,71,65,71,65,73,65,71,65,73,61,103,55]
private def lb_102_2 : List Nat := [103,56,37,56,37,80,99,112,64,116,55,104,55,116,40,39,40,39,40,72,40,72,74,66,71,73,66,67,66,73,64,116,58,116,64,49,58,38,58,38,65,36,65,36,65,69,65,69,74,66,99,122,112,64,116,58,116,64,49,58]
private def lb_102_3 : List Nat := [38,65,36,65,36,65,69,65,69,74,66,66,71,72,66,74,71,74,73,99,122,112,42,70,64,116,58,116,58,38,65,36,65,36,65,69,65,69,74,66,67,71,72,66,74,71,74,73,72,66,74,71,74,73,98,67,66,71,99,33]
private def lb_102_4 : List Nat := [37,36,36,44,63,45,83,51,57,50,83,66,71,99,75,71,48,71,48,71,48,70,70,76,66,66,71,76,66,66,71,99,108,68,37,68,37,68,37,67,59,75,66,66,71,75,66,66,71,66,75,99,73,67,71,67,71,99,67,48]
private def lb_102_5 : List Nat := [93,55,103,99,35,37,37,69,42,70,99,33,37,37,36,44,116,40,125,100,55,41,87,74,68,36,68,36,99,77,58,114,99,107,64,114,74,91,58,38,74,69,74,72,77,71,72,66,66,71,77,73,68,37,58,116,67,59,58,38]
private def lb_102_6 : List Nat := [58,38,99,35,37,38,75,66,72,74,99,33,37,38,36,44,63,45,83,51,54,123,41,65,80,75,72,66,99,35,37,39,99,110,64,114,64,114,64,114,64,116,64,94,48,91,49,93,74,72,74,72,69,73,74,66,69,67,99,76]
private def lb_102_7 : List Nat := [58,115,65,70,58,39,99,107,64,114,58,39,39,70,40,36,40,36,72,73,66,71,72,66,66,71,72,67,58,38,59,50,72,73,72,75,99,90,75,64,114,58,39,99,33,37,39,36,44,116,40,125,100,55,41,74,62,52,83,40]
private def lb_102_8 : List Nat := [36,40,36,40,36,72,73,66,71,72,66,66,71,99,122,108,58,115,65,70,58,39,59,50,58,38,59,50,58,116,72,73,72,75,72,66,72,73,72,75,72,66,72,73,99,122,107,64,114,58,39,59,61,40,36,40,36,39,70,72]
private def lb_102_9 : List Nat := [73,66,71,72,66,66,71,72,76,58,38,40,36,40,36,75,72,66,71,72,66,66,71,99,90,77,58,114,99,122,107,64,114,74,91,74,91,58,38,74,69,74,72,77,71,72,66,66,71,72,74,68,37,99,122,107,74,93,64,114]
private def lb_102_10 : List Nat := [74,93,58,38,74,93,59,80,74,72,77,78,72,66,66,71,72,74,67,59,58,38,58,38,99,35,37,40,58,116,75,66,72,74,99,33,37,40,36,44,63,45,83,51,54,123,42,64,76,59,72,66,99,122,109,58,114,49,91,68]
private def lb_102_11 : List Nat := [37,49,91,58,38,49,93,58,116,75,66,72,74,69,73,72,66,72,74,72,74,99,67,99,35,37,41,61,103,55,103,35,37,43,99,73,99,33,37,36,36,44,63,45,83,51,55,41,87,68,71,68,71,99,68,61,103,61,103,99]
private def lb_102_12 : List Nat := [74,99,107,46,60,46,47,45,82,68,73,68,71,68,71,66,65,98,67,51,104,65,71,99,107,64,49,46,47,46,47,45,82,68,73,68,71,68,71,66,65,65,71,74,99,35,37,45,98,67,99,35,37,46,99,35,37,47,99,35]
private def lb_102_13 : List Nat := [37,48,65,71,99,33,37,48,36,44,63,45,83,51,54,123,40,65,71,65,73,98,67,99,35,37,49]
private def lf_102 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,122,112,45,99,83,124,65,72,66,67,66,68,66,69,66,70,66,72,67,71,68,71,68,72,69,71,70,71] : List Nat) (List.append (List.append (List.append lb_102_0 (List.append lb_102_1 lb_102_2)) (List.append (List.append lb_102_3 lb_102_4) (List.append lb_102_5 lb_102_6))) (List.append (List.append lb_102_7 (List.append lb_102_8 lb_102_9)) (List.append (List.append lb_102_10 lb_102_11) (List.append lb_102_12 lb_102_13))))
private def lf_103 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,90,40,115,112,41,65,88,43,106,59,50,58,63,55,41,48,124] : List Nat) ([75,36,114,36,114,36,114,99,109,36,115,36,115,36,115,36,115,37,60,65,75,65,72,65,72,65,72,36,114,73,80,65,71,77,71,65,72,65,72] : List Nat)
private def lf_104 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,109,41,49,118,43,98,37,48,49,91,52,98,99,124] : List Nat) ([90,73,46,47,37,49,36,60,46,47,99,35,37,51,65,72,65,72,65,72] : List Nat)
private def lf_105 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,122,109,41,49,118,43,59,75,52,98,98,124] : List Nat) ([105,42,59,67,71,67,71,65,72,72,65] : List Nat)
private def lf_106 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,109,41,49,118,43,98,37,45,83,51,52,98,98,124] : List Nat) ([105,36,60,42,59,42,59,67,71,67,71,65,72,71,67] : List Nat)
private def lf_107 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,109,41,49,118,43,98,37,46,48,73,48,41,120,52,98,98,64,76,59,124] : List Nat) ([122,109,43,59,43,38,42,70,42,70,43,59,42,59,42,59,42,59,67,71,67,71,67,71,67,74] : List Nat)
private def lf_108 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,109,41,49,118,43,98,37,46,48,73,48,88,39,52,98,98,55,73,41,124] : List Nat) ([122,109,43,59,43,38,42,70,43,59,43,59,42,59,42,59,42,59,42,70,67,71,67,71,67,71,67,73] : List Nat)
private def lb_109_0 : List Nat := [73,99,77,43,59,43,38,99,122,109,58,38,43,38,58,38,58,37,57,115,57,115,72,73,74,71,72,66,72,66,42,70,42,70,43,59,42,59,42,59,42,59,99,35,37,55,67,71,67,71,67,71,99,33,37,55,36,44,63,45]
private def lb_109_1 : List Nat := [83,51,54,123,39,64,83,120,67,74,42,59,42,59,36,60,36,60,67,71,67,71,65,72,99,90,77,43,59,43,38,99,122,109,58,38,43,38,58,38,58,115,57,115,57,115,58,37,72,73,74,71,72,66,72,73,42,70,43,59]
private def lb_109_2 : List Nat := [43,59,42,59,42,59,42,59,99,35,37,56,42,70,67,71,67,71,67,71,99,33,37,56,36,44,63,45,83,51,54,123,39,64,88,69,67,73]
private def lf_109 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,109,41,49,118,43,98,37,46,48,73,50,58,63,55,38,91,124] : List Nat) (List.append lb_109_0 (List.append lb_109_1 lb_109_2))
private def lf_110 : LTree := LTree.leaf ([81,36,43,100,36,82,54,38,107,54,39,87,88,41,49,118,43,105,99,48,57,43,48,88,39,52,98,100,55,79,109,124] : List Nat) ([122,108,36,114,36,114,37,49,40,58,36,114,82,114,40,70,40,70,65,71,80,71,65,72,66,65] : List Nat)
private def lf_111 : LTree := LTree.leaf ([80,36,43,100,36,82,54,38,107,54,40,115,112,41,65,89,43,113,121,48,80,48,50,58,63,55,49,44,124] : List Nat) ([90,73,55,114,37,49,37,49,46,47,56,38,56,38,99,35,37,58,65,72,65,72,71,74] : List Nat)
private def lf_112 : LTree := LTree.leaf ([80,36,43,100,36,82,54,38,107,54,40,115,112,41,65,89,43,113,125,48,88,39,52,99,36,59,113,84,66,108,96,124] : List Nat) ([108,77,81,36,114,36,114,51,91,51,91,36,114,51,91,70,75,65,71,70,75,65,72] : List Nat)
private def lf_113 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,91,40,115,112,41,65,89,43,113,121,48,88,39,52,98,100,55,64,76,62,56,57,124] : List Nat) ([109,36,114,36,114,37,69,70,70,36,114,36,114,65,71,73,71,65,72,66,76] : List Nat)
private def lb_114_0 : List Nat := [76,36,114,36,114,37,49,99,110,36,115,36,115,37,49,36,115,36,115,37,71,65,76,65,72,65,72,71,74,36,114,36,114,76,91,65,71,78,71,65,72,99,78,40,36,37,49,37,49,61,93,37,104,99,35,37,61,65,72,99]
private def lb_114_1 : List Nat := [33,37,61,36,44,63,45,83,51,54,123,39,71,56,53,65,72,65,76]
private def lf_114 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,91,40,115,112,41,65,89,43,113,121,50,58,63,55,48,110,57,70,39,124] : List Nat) (List.append lb_114_0 lb_114_1)
private def lf_115 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,109,41,49,118,43,105,99,48,57,63,52,98,100,57,70,39,124] : List Nat) ([90,73,46,47,37,49,37,49,46,47,36,60,99,35,37,62,65,72,65,72,71,74] : List Nat)
private def lb_116_0 : List Nat := [74,99,68,99,73,55,114,36,115,37,49,99,105,67,71,65,74,71,74,99,122,105,55,114,36,115,37,49,40,36,65,74,65,72,65,74,71,74,65,74,65,72,65,74,71,74,75,64,114,36,114,99,73,55,114,36,115,55,49,99]
private def lb_116_1 : List Nat := [122,105,55,49,67,71,65,74,71,68,37,49,99,122,105,55,114,36,115,55,49,40,36,37,49,65,74,65,72,65,74,71,68,65,74,65,72,65,74,71,68,64,114,36,114,74,72,65,71,99,75,74,72,65,71,65,72,99,90,73]
private def lb_116_2 : List Nat := [55,114,36,115,37,59,99,122,105,37,59,56,47,67,71,65,74,65,75,37,49,37,49,56,47,99,122,105,55,114,36,115,37,59,40,36,37,49,37,49,56,47,65,74,65,72,65,74,65,75,65,74,65,72,65,74,65,75,65,72]
private def lb_116_3 : List Nat := [99,90,73,55,114,36,115,56,36,99,122,105,56,36,55,49,67,71,65,74,65,75,37,49,55,49,99,122,105,55,114,36,115,56,36,40,36,37,49,55,49,65,74,65,72,65,74,65,75,65,74,65,72,65,74,65,75,99,68,40]
private def lb_116_4 : List Nat := [59,39,70,68,73,99,105,37,49,57,115,57,115,74,71,65,72,72,66,65,72,37,49,36,60,99,122,105,36,60,42,59,42,59,67,71,67,71,65,72,99,35,37,52,98,75,99,73,65,72,99,33,37,51,36,44,63,45,83,51]
private def lb_116_5 : List Nat := [54,123,117,65,80,75,65,72,65,72,65,72,99,33,37,52,36,44,63,45,83,51,54,123,90,65,72,65,72,99,68,40,59,99,35,37,53,68,69,58,38,99,35,37,54,57,115,57,115,69,35,37,57,99,68,40,59,99,107,42]
private def lb_116_6 : List Nat := [70,67,71,66,72,72,65,39,70,68,90,75,42,70,99,90,70,64,114,36,114,64,114,36,114,64,48,64,48,90,70,64,114,36,114,64,114,36,114,64,48,64,48,73,55,114,37,49,99,35,37,59,98,76,56,38,56,38,99,73]
private def lb_116_7 : List Nat := [65,72,99,33,37,58,36,44,63,45,83,51,54,123,44,62,49,51,65,72,71,74,65,72,99,33,37,59,36,44,63,45,83,51,54,123,43,62,49,61,65,72,71,74,67,71,66,72,99,78,64,114,36,114,64,114,36,114,64,48]
private def lb_116_8 : List Nat := [64,48,74,72,65,71,74,71,65,72,99,79,77,81,77,70,68,37,77,81,76,115,76,104,77,70,99,35,37,60,98,76,75,72,78,65,78,74,99,33,37,60,36,44,63,45,83,51,54,123,43,62,49,61,78,74,99,68,40,59]
private def lb_116_9 : List Nat := [99,33,37,53,36,44,63,45,83,51,59,86,43,68,69,58,38,99,33,37,54,36,44,63,45,83,51,59,81,107,64,48,57,115,57,115,69,33,37,57,36,44,63,45,83,51,59,81,107,66,108,96,72,66,99,68,40,59,40,59]
private def lb_116_10 : List Nat := [39,70,68,73,99,105,37,49,37,49,57,115,57,115,74,71,65,72,72,66,71,74,37,49,37,49,36,60,99,35,37,63,98,76,99,73,65,72,99,33,37,62,36,44,63,45,83,51,54,123,42,62,52,83,65,72,71,74,65,72]
private def lb_116_11 : List Nat := [99,33,37,63,36,44,63,45,83,51,54,123,41,63,56,100,65,72,71,74]
private def lf_116 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,122,109,41,49,118,50,58,63,124,65,67,65,72,66,67,66,68,66,69,66,70,66,72,67,68,67,71,68,71,68,72,69,71,69,72,70,71,70,72,72,73] : List Nat) (List.append (List.append (List.append lb_116_0 (List.append lb_116_1 lb_116_2)) (List.append lb_116_3 (List.append lb_116_4 lb_116_5))) (List.append (List.append lb_116_6 (List.append lb_116_7 lb_116_8)) (List.append lb_116_9 (List.append lb_116_10 lb_116_11))))
private def lf_117 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,88,41,49,117,41,65,89,43,113,93,46,56,46,48,57,63,52,99,36,66,108,96,124] : List Nat) ([122,110,61,104,61,104,62,48,62,47,62,47,61,103,61,114,61,36,61,36,73,72,73,72,73,71,73,71,73,74] : List Nat)
private def lf_118 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,88,41,49,117,41,65,89,43,113,93,46,56,46,48,96,100,52,99,36,60,40,80,124] : List Nat) ([122,110,61,104,61,104,62,59,62,47,62,47,61,103,61,114,61,36,61,36,62,48,73,72,73,72,73,71,73,71,73,75] : List Nat)
private def lb_119_0 : List Nat := [75,43,38,40,36,42,69,99,108,55,105,55,105,67,71,67,71,72,73,72,73,67,71,67,71,99,76,55,105,99,109,68,48,68,37,68,70,68,70,67,59,68,37,68,48,75,66,73,72,73,71,75,66,75,66,55,105,67,71,67]
private def lb_119_1 : List Nat := [71,67,75,99,122,109,68,48,68,37,68,93,68,70,67,59,68,37,68,48,68,70,75,66,73,72,73,71,75,66,73,76,99,108,55,105,59,47,55,105,67,71,67,71,72,73,67,75]
private def lf_119 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,89,41,49,117,41,65,115,50,58,63,55,41,73,124] : List Nat) (List.append lb_119_0 lb_119_1)
private def lb_120_0 : List Nat := [74,43,37,58,115,99,75,43,38,40,36,42,69,40,36,67,71,67,71,99,108,68,48,68,37,68,48,68,70,67,59,68,37,75,66,73,72,73,71,75,66,75,67,66,72,67,66,99,35,37,67,72,66,71,73,99,75,43,38,40]
private def lb_120_1 : List Nat := [36,42,69,40,59,40,36,67,71,67,71,99,109,68,48,68,37,68,70,68,70,67,59,68,37,68,48,75,66,73,72,73,71,75,66,73,74,67,74]
private def lf_120 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,112,41,57,89,45,122,87,52,98,99,124] : List Nat) (List.append lb_120_0 lb_120_1)
private def lf_121 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,88,41,49,118,41,73,61,43,113,93,46,56,46,48,57,63,52,98,98,66,108,96,124] : List Nat) ([122,110,61,116,61,103,61,105,61,60,61,58,61,58,61,114,61,36,61,36,73,72,73,67,73,71,73,71,73,67] : List Nat)
private def lf_122 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,88,41,49,118,41,73,61,43,113,93,46,56,46,48,96,100,52,98,98,60,40,80,124] : List Nat) ([122,110,61,116,61,103,61,105,62,60,61,58,61,58,61,114,61,36,61,36,61,60,73,72,73,67,73,71,73,71,73,75] : List Nat)
private def lb_123_0 : List Nat := [76,43,37,43,37,64,59,58,37,64,48,74,71,74,71,72,66,72,66,99,77,77,81,77,81,42,69,42,69,77,104,42,58,67,71,67,71,67,71,99,74,99,110,74,70,74,70,74,70,42,69,74,93,42,58,67,71,77,69,77]
private def lb_123_1 : List Nat := [67,67,77,97,75,72,68,71,73,79,58,37,99,110,64,114,64,114,64,114,65,91,74,93,64,114,74,72,74,72,74,71,67,77,75,72,72,48,58,115,99,110,74,70,74,70,42,69,42,69,74,93,42,58,74,70,67,71,77,69]
private def lb_123_2 : List Nat := [67,71,67,77,97,75,72,80,71,73,79,99,112,56,38,42,58,36,60,36,60,56,38,67,71,67,71,67,77,73,79,72,66,72,66,67,76,99,74,99,110,74,70,74,70,74,70,42,69,74,93,42,58,67,71,67,71,77,67,97]
private def lb_123_3 : List Nat := [79,75,67,74,65,66,67,77,58,37,43,106,99,110,74,70,74,70,42,69,74,93,74,93,74,70,67,71,67,71,67,71,67,74,67,77,67,115,99,110,74,70,74,70,42,69,42,69,74,93,42,58,74,70,67,71,67,71,67,71]
private def lb_123_4 : List Nat := [97,79,75,67,74,65,66,67,77,99,112,56,38,42,58,36,60,36,60,56,38,67,71,67,71,72,66,67,76,72,66,72,66,76,77]
private def lf_123 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,41,65,62,41,81,56,48,72,96,52,99,63,59,110,47,124] : List Nat) (List.append (List.append lb_123_0 lb_123_1) (List.append lb_123_2 (List.append lb_123_3 lb_123_4)))
private def lh_124_0 : List Nat := [76,36,43,100,36,82,76,38,122,112,41,65,62,45,107,55,52,103,116,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,69,67,70,67,71,67,73,68,71,68,72,68,73,69,71,69,72,70,71,70,72]
private def lh_124_1 : List Nat := [72,73]
private def lb_124_0 : List Nat := [75,99,74,99,68,42,69,99,107,58,37,74,71,66,72,72,66,71,74,76,64,114,64,60,99,107,58,37,55,49,74,71,66,72,72,66,72,68,64,114,36,114,74,72,65,71,99,75,58,37,99,122,108,64,60,36,60,64,114,74]
private def lb_124_1 : List Nat := [72,65,71,65,66,74,67,74,71,66,72,72,66,99,122,108,64,60,65,71,64,114,36,60,74,72,65,71,65,66,74,75,65,66,99,107,58,37,59,60,55,49,74,71,66,72,72,66,74,76,58,37,99,107,64,60,58,37,74,71]
private def lb_124_2 : List Nat := [66,72,72,66,66,72,43,38,99,75,64,59,58,37,99,108,42,69,42,69,67,71,72,66,71,67,74,71,66,72,72,66,99,108,42,69,42,69,56,38,67,71,72,66,72,75,67,65,72,66,72,66,99,107,64,59,58,37,40,59]
private def lb_124_3 : List Nat := [74,71,66,72,72,66,71,74,99,74,43,38,58,37,99,107,64,49,74,71,65,72,72,66,72,66,65,72,99,90,68,55,115,40,59,99,107,57,115,74,71,65,72,72,66,71,74,72,65,55,37,68,90,69,64,114,64,114,99,107]
private def lb_124_4 : List Nat := [55,105,57,115,57,115,74,71,65,72,72,66,71,74,72,73,40,36,64,48,64,48,69,75,99,78,61,116,61,103,61,105,61,60,61,58,61,58,99,122,110,61,105,61,60,61,36,61,36,73,72,73,71,73,71,73,67,61,114,61]
private def lb_124_5 : List Nat := [36,61,36,99,35,37,69,73,72,73,67,73,71,73,71,99,33,37,69,36,44,63,45,83,51,54,123,39,64,73,63,73,67,57,115,57,115,55,105,55,105,74,71,65,72,72,66,71,74,99,90,78,61,116,61,103,61,105,62,60]
private def lb_124_6 : List Nat := [61,58,61,58,99,122,110,61,105,62,60,61,36,61,36,61,60,73,72,73,71,73,71,73,75,61,114,61,36,61,36,99,35,37,70,61,60,73,72,73,67,73,71,73,71,99,33,37,70,36,44,63,45,83,51,54,123,39,64,73]
private def lb_124_7 : List Nat := [79,73,75,67,66,99,75,99,108,42,58,67,71,67,71,67,66,71,67,64,48,74,71,65,72,72,66,72,66,99,33,37,67,36,44,63,47,100,55,59,82,43,72,66,72,66,99,107,37,49,64,48,74,71,65,72,72,66,72,66]
private def lb_124_8 : List Nat := [71,74,64,59,58,37,99,75,64,48,74,71,74,71,99,108,43,37,43,37,64,59,58,37,64,48,74,71,74,71,72,66,72,66,72,66,72,66,99,74,99,90,73,55,114,36,59,99,108,68,36,68,36,68,36,68,69,67,91,68]
private def lb_124_9 : List Nat := [36,75,72,75,72,75,72,75,74,36,115,36,59,99,109,55,114,36,59,40,36,36,115,36,59,65,74,65,72,71,67,65,74,65,72,99,77,61,69,61,114,39,70,61,69,61,103,61,114,39,70,99,110,49,58,39,70,39,70,40]
private def lb_124_10 : List Nat := [59,39,70,69,66,66,72,68,67,73,71,73,71,99,122,108,68,36,68,36,68,36,42,69,67,91,68,36,75,72,75,72,75,72,70,77,71,67,58,37,99,108,68,36,68,36,68,36,68,69,68,58,68,36,75,72,75,72,67,71]
private def lb_124_11 : List Nat := [75,74,99,109,42,69,42,69,39,70,39,70,67,71,72,66,71,67,99,109,36,60,42,58,36,60,67,71,67,71,72,66,71,67,72,66,72,66,99,109,68,36,68,36,68,36,42,69,68,36,75,72,75,72,67,71,72,66,72,75]
private def lb_124_12 : List Nat := [64,48,74,71,74,71,99,75,74,71,74,71,72,66,72,66,99,35,37,71,72,66,72,66,99,75,74,71,74,71,99,33,37,71,36,44,63,45,83,51,54,123,40,63,56,100,72,66,72,66]
private def lf_124 : LTree := LTree.leaf (List.append lh_124_0 lh_124_1) (List.append (List.append (List.append lb_124_0 (List.append lb_124_1 lb_124_2)) (List.append lb_124_3 (List.append lb_124_4 lb_124_5))) (List.append (List.append lb_124_6 (List.append lb_124_7 lb_124_8)) (List.append (List.append lb_124_9 lb_124_10) (List.append lb_124_11 lb_124_12))))
private def lb_125_0 : List Nat := [77,71,59,71,48,71,48,99,90,75,58,38,99,122,107,55,105,59,60,55,105,59,60,74,71,65,72,72,66,72,73,73,69,58,38,58,115,59,60,58,37,58,115,59,60,72,73,74,71,99,122,107,58,38,43,37,58,38,58,115]
private def lb_125_1 : List Nat := [59,60,58,37,58,115,59,60,72,73,74,71,72,66,72,73,74,76,72,66,72,73,74,76,70,93,70,70,71,59,76,66,73,72,76,74,76,66,99,79,48,91,71,59,49,91,48,91,48,91,48,91,71,48,49,91,69,73,99,90]
private def lb_125_2 : List Nat := [75,58,38,99,122,107,55,105,62,82,55,105,84,59,62,82,74,71,65,72,72,66,80,77,73,77,58,38,58,115,59,104,58,37,58,115,59,60,58,37,64,48,72,73,74,71,99,90,75,58,38,43,37,58,38,58,115,59,104,58]
private def lb_125_3 : List Nat := [37,58,115,59,60,58,37,64,48,72,73,74,71,72,66,72,73,99,122,112,74,80,56,38,36,60,36,60,55,105,97,65,72,67,75,70,77,76,36,60,77,76,65,72,97,73,69,79,82,67,71,97,65,72,67,75,70,77,72,66]
private def lb_125_4 : List Nat := [72,73,99,122,112,74,80,56,38,36,60,37,49,55,105,97,70,75,74,71,66,76,77,77,76,65,72,97,73,69,79,81,67,71,97,70,75,74,71,66,76,69,73,76,66,99,90,75,58,38,99,122,107,55,105,62,82,55,105,59]
private def lb_125_5 : List Nat := [60,59,60,62,82,74,71,65,72,72,66,72,73,73,77,58,38,58,115,65,94,58,37,58,115,59,60,59,60,65,94,72,73,74,71,99,122,107,58,38,43,37,58,38,58,115,65,94,58,37,58,115,59,60,59,60,65,94,72,73]
private def lb_125_6 : List Nat := [74,71,72,66,72,73,97,67,72,65,73,69,79,72,66,72,73,99,122,107,58,38,53,36,58,38,58,115,65,94,58,37,58,115,59,60,72,73,74,71,97,70,79,69,73,65,72,72,66,72,73]
private def lf_125 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,65,62,46,40,101,46,56,91,52,98,98,55,49,99,124] : List Nat) (List.append (List.append lb_125_0 (List.append lb_125_1 lb_125_2)) (List.append (List.append lb_125_3 lb_125_4) (List.append lb_125_5 lb_125_6)))
private def lf_126 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,89,41,49,118,41,73,54,43,114,55,52,98,74,55,48,109,124] : List Nat) ([74,57,115,99,108,36,115,37,82,36,115,36,115,36,115,65,77,65,72,71,77,65,72,58,37,72,73,72,68,72,66,72,65,99,122,108,36,115,37,82,37,49,36,115,36,115,36,115,65,77,65,72,71,77,71,74] : List Nat)
private def lb_127_0 : List Nat := [77,36,114,70,69,99,90,74,58,115,57,115,58,59,58,37,58,37,58,37,99,110,55,104,55,104,67,71,66,77,66,73,99,110,42,58,58,59,67,71,67,71,76,77,71,68,72,66,72,65,71,68,99,35,37,74,36,114,36,114]
private def lb_127_1 : List Nat := [65,71,76,71,99,90,74,58,115,57,115,56,58,58,37,58,37,58,37,58,59,99,111,55,104,40,95,55,104,67,71,66,77,66,77,99,111,42,58,56,58,58,59,67,71,67,71,76,77,65,77,72,66,72,65,99,78,46,47,80]
private def lb_127_2 : List Nat := [81,99,122,108,56,83,37,82,37,49,36,94,37,49,37,93,65,72,65,78,71,77,65,77,61,37,80,81,46,58,46,58,79,72,79,72,68,71,73,65,99,112,76,104,76,93,74,58,73,81,76,93,76,93,52,81,76,93,78,73]
private def lb_127_3 : List Nat := [78,68,70,74,77,66,97,70,74,72,65,76,77]
private def lf_127 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,89,41,49,118,41,73,54,43,114,55,52,98,100,55,61,96,124] : List Nat) (List.append (List.append lb_127_0 lb_127_1) (List.append lb_127_2 lb_127_3))
private def lf_128 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,68,48,49,91,52,98,100,55,57,71,124] : List Nat) ([110,36,114,36,114,73,82,36,114,36,114,65,71,73,71,65,73,65,72] : List Nat)
private def lf_129 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,68,48,49,91,52,98,100,55,61,96,124] : List Nat) ([76,40,36,36,60,40,36,37,49,99,35,37,76,65,72,99,33,37,76,36,44,63,45,83,51,54,123,39,64,83,120,71,68,65,72] : List Nat)
private def lf_130 : LTree := LTree.leaf ([80,36,43,100,36,82,58,38,107,54,39,56,116,41,65,62,43,113,71,45,82,93,50,58,63,55,48,109,57,101,104,124] : List Nat) ([111,55,104,55,104,40,95,67,71,66,73,66,77] : List Nat)
private def lf_131 : LTree := LTree.leaf ([82,36,43,100,36,82,58,38,107,54,39,56,116,41,65,62,43,113,71,46,48,75,46,79,96,52,98,100,55,56,109,62,52,83,124] : List Nat) ([90,78,36,114,99,122,111,56,48,39,83,39,82,40,95,40,95,67,71,66,73,66,76,73,82,36,114,36,114,37,80,37,80,65,71,73,71,65,73,99,122,111,56,48,39,83,40,105,40,95,40,95,39,82,67,71,66,73,66,78] : List Nat)
private def lb_132_0 : List Nat := [90,76,55,114,99,122,111,55,104,55,104,45,81,40,95,40,95,67,71,66,73,68,73,61,38,37,49,99,35,37,79,56,58,56,58,65,72,99,33,37,79,36,44,63,45,83,51,54,123,39,64,104,91,74,87,67,71,68,99,122]
private def lb_132_1 : List Nat := [111,55,104,55,104,46,104,40,95,40,95,45,81,67,71,66,73,66,76]
private def lf_132 : LTree := LTree.leaf ([82,36,43,100,36,82,58,38,107,54,39,56,116,41,65,62,43,113,71,46,48,75,46,79,96,52,98,100,55,56,109,124] : List Nat) (List.append lb_132_0 lb_132_1)
private def lf_133 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,39,79,120,41,65,62,43,113,71,45,82,93,50,58,63,55,48,109,57,101,104,124] : List Nat) ([111,58,59,56,58,42,58,67,71,67,71,71,68,65,77] : List Nat)
private def lf_134 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,89,39,79,120,41,65,62,43,113,71,46,48,75,46,79,76,50,58,63,55,48,109,57,97,79,124] : List Nat) ([122,110,36,114,37,49,37,47,36,114,36,114,37,80,37,80,65,71,73,71,65,73,65,66] : List Nat)
private def lf_135 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,122,89,39,79,120,41,65,62,43,113,71,46,48,75,46,79,79,50,58,63,55,48,109,57,97,79,69,66,75,124] : List Nat) ([122,110,36,114,37,105,37,47,36,114,36,114,37,80,37,80,37,49,65,71,73,71,65,73,65,79] : List Nat)
private def lb_136_0 : List Nat := [90,79,58,59,99,76,40,36,37,49,99,35,37,82,56,58,56,58,65,72,99,33,37,82,36,44,63,45,83,51,54,123,39,64,104,91,74,87,67,71,68,71,74,42,58,56,58,56,58,67,71,67,71,71,68,99,76,40,36,56]
private def lb_136_1 : List Nat := [82,37,49,99,35,37,83,56,58,56,58,65,72,99,33,37,83,36,44,63,45,83,51,54,123,39,64,112,63,73,114,116,71,68,99,114,64,114,94,37,94,59,94,37,40,36,93,59,93,59,94,104,94,104,64,59,83,66,66,71]
private def lb_136_2 : List Nat := [83,66,83,73,66,76]
private def lf_136 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,89,39,79,120,41,65,62,43,113,71,46,48,75,46,79,96,52,98,100,55,56,109,124] : List Nat) (List.append lb_136_0 (List.append lb_136_1 lb_136_2))
private def lf_137 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,68,48,87,110,50,58,63,55,48,109,57,97,79,66,116,67,124] : List Nat) ([79,83,37,82,115,83,37,83,115,82,115,82,115,83,37,58,59,80,76,80,68,67,71,80,68,99,112,46,47,80,81,46,69,86,59,45,81,86,115,80,81,79,72,79,72,81,74,76,73,97,68,73,66,71,67,79] : List Nat)
private def lf_138 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,68,48,88,39,52,98,100,55,56,109,62,52,83,124] : List Nat) ([90,78,36,114,37,49,73,82,36,114,36,114,36,114,65,71,73,71,65,73,99,35,37,85] : List Nat)
private def lf_139 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,68,48,88,39,52,98,100,55,56,109,124] : List Nat) ([90,76,40,36,37,49,40,36,37,49,99,35,37,86,36,60,65,72,99,33,37,86,36,44,63,45,83,51,54,123,39,64,88,69,71,68,71,74] : List Nat)
private def lf_140 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,44,45,114,98,50,58,63,52,121,104,55,57,73,66,108,96,124] : List Nat) ([122,110,36,114,36,114,37,69,36,114,36,114,37,82,37,38,77,71,65,71,65,72,65,76] : List Nat)
private def lb_141_0 : List Nat := [78,73,94,36,114,36,114,99,108,36,115,36,115,55,49,36,115,36,115,37,82,65,77,65,72,65,72,71,68,36,114,36,114,37,82,37,71,77,71,65,71,99,90,76,36,115,36,115,99,122,110,36,114,36,114,37,38,36,114,36]
private def lb_141_1 : List Nat := [114,37,82,77,71,65,71,65,72,65,73,36,115,36,115,37,82,37,82,65,77,65,72,65,72,99,35,37,88,65,72,99,122,108,36,115,36,115,56,69,36,115,36,115,37,82,55,49,65,77,65,72,65,72,65,78]
private def lf_141 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,65,50,58,63,52,121,104,55,61,96,124] : List Nat) (List.append lb_141_0 lb_141_1)
private def lf_142 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,45,46,64,46,50,58,63,52,121,104,55,56,109,62,71,118,124] : List Nat) ([122,110,36,114,37,49,37,69,36,114,36,114,37,82,36,114,37,38,77,71,65,71,77,74,65,76] : List Nat)
private def lb_143_0 : List Nat := [90,78,73,94,36,114,37,49,99,122,108,36,115,37,49,55,49,36,115,36,115,37,82,36,115,65,77,65,72,71,74,71,68,36,114,36,114,37,82,37,71,36,114,77,71,65,71,99,90,76,36,115,37,49,99,122,110,36,114,37]
private def lb_143_1 : List Nat := [49,37,38,36,114,36,114,37,82,36,114,77,71,65,71,77,74,65,73,36,115,36,115,37,82,36,115,37,82,65,77,65,72,71,74,99,35,37,90,77,74,99,122,108,36,115,37,49,56,69,36,115,36,115,37,82,36,115,55,49]
private def lb_143_2 : List Nat := [65,77,65,72,71,74,65,78]
private def lf_143 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,70,50,58,63,52,121,104,55,56,109,124] : List Nat) (List.append lb_143_0 (List.append lb_143_1 lb_143_2))
private def lb_144_0 : List Nat := [90,74,58,115,56,58,58,37,58,37,58,37,58,37,57,115,58,59,99,112,55,104,40,95,45,81,55,104,67,71,66,77,68,73,99,112,56,58,42,58,58,59,67,71,67,71,65,77,72,66,72,66,99,79,46,47,83,93,46,69]
private def lb_144_1 : List Nat := [99,112,79,116,79,105,80,104,79,115,79,115,79,115,79,104,58,59,79,73,79,68,79,66,67,71,79,66,61,37,83,93,46,58,46,58,80,72,80,72,68,71,99,113,79,115,79,104,74,58,79,115,79,104,79,104,49,70,79,104]
private def lb_144_2 : List Nat := [73,81,79,73,79,68,69,74,77,66,79,73,68,66,72,66]
private def lf_144 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,70,48,64,125,52,98,100,55,57,99,124] : List Nat) (List.append lb_144_0 (List.append lb_144_1 lb_144_2))
private def lb_145_0 : List Nat := [79,46,47,61,104,99,110,36,114,37,80,37,80,73,81,36,114,36,114,65,71,73,71,66,77,66,77,45,82,45,82,45,80,46,47,46,58,68,76,68,76,68,71,99,78,36,114,37,80,99,90,74,58,115,56,58,58,59,58,37]
private def lb_145_1 : List Nat := [58,37,58,37,58,37,58,59,56,58,99,122,112,79,115,79,104,74,58,81,48,79,104,79,104,79,104,97,79,68,76,66,65,74,72,79,104,79,115,79,115,79,73,79,68,97,79,68,76,66,65,74,77,66,79,68,99,122,112,79]
private def lb_145_2 : List Nat := [115,79,104,74,58,81,48,79,104,79,104,79,115,97,79,73,78,65,66,74,72,79,104,79,115,79,104,79,73,79,68,97,79,73,78,65,66,74,77,66,79,68,72,66,99,33,37,85,36,44,63,47,100,55,61,106,52,66,89,82]
private def lb_145_3 : List Nat := [71,68,73,81,36,114,36,114,37,80,65,71,73,71,66,77,99,90,74,58,115,56,58,56,69,58,37,58,37,58,37,58,37,58,59,56,58,58,59,99,122,112,79,115,79,104,74,58,81,70,79,104,79,104,79,104,97,79,68,76]
private def lb_145_4 : List Nat := [66,65,74,72,79,104,79,115,81,48,79,115,79,73,79,68,97,79,68,76,66,65,74,77,66,77,78,99,122,112,79,115,79,104,74,58,81,70,79,104,79,104,79,115,97,79,73,78,65,66,74,72,79,104,79,115,81,48,79,104]
private def lb_145_5 : List Nat := [79,73,79,68,97,79,73,78,65,66,74,77,66,77,78,72,66,99,122,112,79,115,79,104,74,58,81,70,79,104,79,104,49,71,79,104,79,115,81,48,79,73,79,68,69,74,77,66,77,78,99,122,112,79,115,79,104,74,58,81]
private def lb_145_6 : List Nat := [70,79,104,79,104,74,58,97,79,68,66,76,81,82,74,79,104,79,115,81,48,75,80,79,73,79,68,97,79,68,66,76,81,82,77,66,77,78,99,110,36,114,37,80,40,116,73,81,36,114,36,114,37,80,65,71,73,71,66,77]
private def lb_145_7 : List Nat := [73,79]
private def lf_145 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,70,50,58,63,55,48,109,62,48,86,124] : List Nat) (List.append (List.append (List.append lb_145_0 lb_145_1) (List.append lb_145_2 lb_145_3)) (List.append (List.append lb_145_4 lb_145_5) (List.append lb_145_6 lb_145_7)))
private def lh_146_0 : List Nat := [80,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,70,50,58,63,55,48,109,64,83,120,124,65,67,65,72,65,73,65,77,66,67,66,68,66,69,66,70,66,72,66,77,67,68,67,69,67,70,67,71,67,73,67]
private def lh_146_1 : List Nat := [77,68,69,68,70,68,71,68,72,68,73,68,74,68,75,68,76,69,71,69,72,69,73,69,77,70,71,70,72,70,73,70,77,71,73,71,77,72,73,72,77,73,74,73,75,74,77,75,77,76,77,77,78]
private def lb_146_0 : List Nat := [76,40,36,56,58,99,35,37,93,40,36,37,49,99,35,37,94,65,72,99,33,37,94,36,44,63,45,83,51,54,123,39,64,88,69,65,77,99,70,71,114,71,114,71,47,71,58,70,69,70,103,70,90,74,58,115,56,58,59,59]
private def lb_146_1 : List Nat := [58,37,58,37,58,37,57,115,58,59,58,37,56,93,56,93,99,115,55,104,40,95,46,104,55,104,45,81,41,38,41,38,67,71,66,77,66,76,99,78,73,93,36,114,37,80,37,47,36,114,37,38,37,114,37,114,36,114,99,122]
private def lb_146_2 : List Nat := [110,36,114,37,80,37,69,37,47,36,114,36,114,37,71,37,38,37,114,37,114,65,71,66,73,66,77,65,76,65,71,99,122,110,36,114,37,80,37,69,37,47,36,114,36,114,45,80,37,38,37,114,37,114,36,114,68,73,65,71]
private def lb_146_3 : List Nat := [97,68,71,67,83,76,77,65,76,99,122,110,73,93,36,114,37,80,37,69,37,47,36,114,36,114,49,80,37,71,37,38,37,114,37,114,36,114,69,77,65,71,97,69,77,76,83,67,71,65,76,65,76,72,66,99,90,79,46,47]
private def lb_146_4 : List Nat := [94,37,46,103,99,90,75,59,70,59,70,58,115,99,122,107,59,70,59,70,58,115,59,59,58,37,58,37,57,115,58,59,58,37,97,72,83,79,65,77,76,80,97,72,83,79,65,77,76,80,74,71,74,71,79,72,72,66,74,71]
private def lb_146_5 : List Nat := [97,72,83,79,65,77,76,59,59,58,37,58,37,58,37,57,115,58,59,58,37,97,72,83,79,65,77,76,80,97,72,83,79,65,77,76,80,74,71,74,71,99,122,107,59,70,59,70,58,115,43,37,59,59,58,37,58,37,58,37]
private def lb_146_6 : List Nat := [57,115,58,59,58,37,97,72,83,79,65,77,76,80,97,72,83,79,65,77,76,80,74,71,74,71,72,66,74,71,97,72,83,79,65,77,76,72,66,74,71,97,72,83,79,65,77,76,61,37,94,37,46,58,46,69,62,114,62,114]
private def lb_146_7 : List Nat := [46,58,83,72,83,72,68,71,99,116,79,115,79,104,74,58,81,48,79,104,79,104,49,70,79,104,73,81,79,115,75,70,75,70,79,73,79,68,69,74,77,66,77,76,73,76,71,76]
private def lf_146 : LTree := LTree.leaf (List.append lh_146_0 lh_146_1) (List.append (List.append (List.append lb_146_0 lb_146_1) (List.append lb_146_2 lb_146_3)) (List.append (List.append lb_146_4 lb_146_5) (List.append lb_146_6 lb_146_7)))
private def lh_147_0 : List Nat := [79,36,43,100,36,82,76,38,122,89,41,49,118,41,73,62,43,121,116,52,98,100,55,61,96,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,69,67,70,67,71,67,73,68,69,68,70,68,71,68,72]
private def lh_147_1 : List Nat := [68,73,68,74,68,75,68,76,69,71,69,72,69,73,70,71,70,72,70,73,71,73,72,73,73,74,73,75]
private def lb_147_0 : List Nat := [77,36,114,99,90,74,58,115,58,59,99,35,37,77,58,37,58,37,58,37,57,115,99,90,69,46,47,61,104,99,35,37,78,46,80,46,80,45,80,46,47,46,58,46,58,69,35,37,80,99,90,69,46,47,61,104,99,35,37,81]
private def lb_147_1 : List Nat := [62,47,47,47,45,80,46,47,46,58,46,58,69,35,37,84,72,66,71,68,99,35,37,87,98,69,99,74,99,35,37,89,98,69,58,37,57,115,72,73,72,68,72,66,99,35,37,91,98,69,36,114,36,114,70,69,65,71,76,71]
private def lb_147_2 : List Nat := [99,35,37,95,98,69]
private def lf_147 : LTree := LTree.leaf (List.append lh_147_0 lh_147_1) (List.append lb_147_0 (List.append lb_147_1 lb_147_2))
private def lb_148_0 : List Nat := [90,74,99,68,55,104,42,69,42,69,78,64,114,37,36,37,38,64,114,36,114,36,114,64,114,37,71,74,72,65,71,99,122,110,37,36,37,38,64,114,36,114,64,114,37,71,74,72,65,71,65,73,65,73,65,73,65,73,58,115]
private def lb_148_1 : List Nat := [58,37,58,37,58,37,58,37,99,110,42,69,55,104,42,69,42,69,67,71,66,73,71,73,99,90,77,40,36,99,110,58,59,67,71,67,71,71,68,72,66,71,80,40,36,40,36,99,110,59,93,67,71,73,79,71,79,72,66,66]
private def lb_148_2 : List Nat := [71,76,71,99,110,58,115,58,115,67,71,67,71,76,77,72,66,99,110,62,104,58,115,67,71,67,71,76,79,76,77,72,66,71,73,72,66]
private def lf_148 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,89,41,49,118,41,73,88,48,64,125,52,98,100,55,61,96,124] : List Nat) (List.append lb_148_0 (List.append lb_148_1 lb_148_2))
private def lb_149_0 : List Nat := [90,74,59,59,58,115,58,59,58,37,58,37,58,37,58,37,99,111,56,48,46,70,56,48,45,81,67,71,66,73,66,76,99,90,77,40,36,99,111,61,70,70,104,67,71,67,71,71,68,71,68,39,81,71,80,40,36,40,36,66]
private def lb_149_1 : List Nat := [78,66,71,76,71,99,111,58,115,58,59,58,115,67,71,67,71,76,77,71,68,66,68,72,66,71,73,71,68]
private def lf_149 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,49,118,41,73,63,46,48,100,50,58,63,55,48,109,62,52,83,124] : List Nat) (List.append lb_149_0 lb_149_1)
private def lb_150_0 : List Nat := [68,55,104,99,33,37,74,36,44,63,47,100,55,61,106,52,67,105,51,40,59,56,49,79,76,105,36,114,37,36,99,122,106,58,115,58,59,58,37,58,37,57,115,72,76,72,68,72,66,71,73,72,68,37,94,36,114,36,114,37]
private def lb_150_1 : List Nat := [71,37,38,78,71,65,71,99,90,74,58,115,99,33,37,88,36,44,63,47,100,55,61,106,52,66,105,86,58,37,58,37,58,59,58,59,72,76,72,68,72,66,71,73,99,33,37,90,36,44,63,47,100,55,61,106,52,66,105,116]
private def lb_150_2 : List Nat := [65,80,75,65,73,99,122,106,58,115,59,95,58,37,58,37,57,115,58,59,72,76,72,68,72,66,71,73,78,79]
private def lf_150 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,49,118,41,73,63,46,48,120,52,98,75,55,48,109,62,52,83,124] : List Nat) (List.append lb_150_0 (List.append lb_150_1 lb_150_2))
private def lf_151 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,122,89,39,103,125,41,65,62,43,121,68,46,71,80,48,88,39,52,98,100,55,56,112,62,48,87,66,108,96,124] : List Nat) ([114,58,115,56,69,58,59,58,115,72,59,67,71,67,71,76,77,65,78] : List Nat)
private def lf_152 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,122,89,41,49,118,41,73,63,46,48,75,46,79,76,48,112,43,52,98,100,55,56,112,62,48,87,66,108,96,124] : List Nat) ([122,112,73,93,74,59,74,59,75,48,73,93,73,81,74,59,61,114,73,81,74,115,61,114,77,66,97,77,76,79,82,67,71,73,71,77,66,73,78] : List Nat)
private def lb_153_0 : List Nat := [90,74,59,59,58,115,56,69,58,37,58,37,58,37,58,37,58,59,56,59,56,59,99,114,56,48,46,70,40,105,45,81,56,48,40,95,40,95,67,71,66,73,66,78,99,90,77,40,36,99,114,61,70,56,69,70,104,56,58,56]
private def lb_153_1 : List Nat := [58,67,71,67,71,71,68,65,78,40,103,71,80,40,36,40,36,39,81,99,35,37,100,98,80,66,78,66,71,76,71,99,33,37,100,36,44,63,45,83,51,54,123,39,64,72,119,71,90,51,66,78,72,66,71,73,99,90,77,40]
private def lb_153_2 : List Nat := [36,99,90,79,46,47,89,115,46,69,45,81,45,81,46,58,89,115,71,114,71,114,46,58,82,72,82,72,68,71,76,73,99,114,79,115,79,104,79,115,80,104,79,104,79,104,79,115,81,59,81,59,79,76,79,68,67,71,79,68]
private def lb_153_3 : List Nat := [97,67,71,66,73,68,79,40,103,70,71,40,36,40,36,39,81,99,35,37,101,98,80,40,36,66,78,66,71,76,71,99,33,37,101,36,44,63,45,83,51,54,123,39,64,72,119,71,90,51,66,78]
private def lf_153 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,89,41,49,118,41,73,63,46,48,75,46,79,76,50,58,63,55,48,109,62,48,113,124] : List Nat) (List.append (List.append lb_153_0 lb_153_1) (List.append lb_153_2 lb_153_3))
private def lf_154 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,49,118,41,73,88,46,56,46,48,72,96,52,98,100,55,57,71,66,108,96,124] : List Nat) ([111,73,94,74,60,74,60,73,94,73,82,74,60,71,58,77,66,69,73,76,71,77,66,78,73] : List Nat)
private def lb_155_0 : List Nat := [90,75,99,122,107,64,59,56,48,40,105,40,105,39,105,39,94,74,71,66,72,66,76,66,73,99,75,62,105,61,81,70,115,74,71,65,72,72,66,99,122,111,74,114,74,60,74,60,74,114,74,103,74,103,74,114,74,103,77,66]
private def lb_155_1 : List Nat := [77,78,77,80,77,66,76,73,73,78,64,59,58,115,58,115,58,37,58,37,58,37,58,37,59,59,74,71,74,71,99,122,107,43,37,43,37,64,59,58,115,58,115,58,37,58,37,58,37,58,37,59,59,74,71,74,71,72,66,97]
private def lb_155_2 : List Nat := [67,72,65,73,78,70,97,67,72,65,76,77,78,72,66,99,112,73,94,75,48,74,60,74,60,73,94,42,69,42,69,77,66,67,71,77,66,97,67,72,65,73,78,70,78,73,99,112,74,114,74,114,74,60,74,60,74,114,81,59]
private def lb_155_3 : List Nat := [79,115,74,116,77,66,77,78,77,66,77,76,97,67,72,65,76,77,78]
private def lf_155 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,49,118,41,73,88,46,56,70,48,88,39,52,98,100,55,57,71,66,108,96,124] : List Nat) (List.append (List.append lb_155_0 lb_155_1) (List.append lb_155_2 lb_155_3))
private def lf_156 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,89,41,49,118,41,73,88,46,56,46,48,96,100,52,98,100,55,57,71,64,80,61,124] : List Nat) ([111,73,93,74,59,74,59,75,48,73,93,73,81,74,59,61,114,77,66,69,76,73,71,77,66,73,78] : List Nat)
private def lb_157_0 : List Nat := [77,77,70,77,70,99,78,74,60,74,60,73,82,74,60,40,36,77,66,66,71,77,66,99,35,37,103,99,35,37,104,76,93,77,70,40,36,78,66,66,71,78,66,99,78,74,59,74,59,99,33,37,103,36,44,63,45,83,51,61]
private def lb_157_1 : List Nat := [106,52,66,89,41,73,81,74,59,40,36,77,66,66,71,77,66,66,77,99,35,37,105,99,78,74,59,74,59,99,33,37,104,36,44,63,45,83,51,61,106,52,66,89,41,73,81,74,59,40,36,77,66,66,71,77,66,99,33,37]
private def lb_157_2 : List Nat := [105,36,44,63,45,83,51,61,106,52,66,89,56,66,77]
private def lf_157 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,49,118,41,73,88,46,56,91,52,98,100,55,57,71,124] : List Nat) (List.append lb_157_0 (List.append lb_157_1 lb_157_2))
private def lf_158 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,89,39,79,120,41,65,62,46,48,75,48,80,67,52,98,100,55,56,109,62,49,51,124] : List Nat) ([112,64,114,74,59,74,115,74,59,40,36,64,59,64,59,77,66,66,71,77,66,66,73,77,76] : List Nat)
private def lb_159_0 : List Nat := [90,74,99,68,55,104,56,48,42,69,42,69,79,64,114,37,36,37,69,64,114,36,114,36,114,64,114,37,71,37,38,74,72,65,71,99,122,111,37,36,37,69,64,114,36,114,64,114,37,71,37,38,74,72,65,71,65,73,65,76]
private def lb_159_1 : List Nat := [65,73,65,76,58,115,59,59,58,37,58,37,58,37,58,37,99,111,42,69,55,104,56,48,42,69,42,69,67,71,66,73,66,76,99,79,58,115,59,59,67,71,67,71,99,35,37,107,99,33,37,107,36,44,63,47,100,55,61,106]
private def lb_159_2 : List Nat := [52,66,88,120,72,66,71,73,71,76]
private def lf_159 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,49,118,41,73,88,48,80,67,52,98,100,55,57,71,124] : List Nat) (List.append lb_159_0 (List.append lb_159_1 lb_159_2))
private def lh_160_0 : List Nat := [79,36,43,100,36,82,76,38,122,90,41,49,118,41,73,61,43,121,116,52,98,100,55,61,96,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,69,67,70,67,71,67,73,68,69,68,70,68,71,68,72]
private def lh_160_1 : List Nat := [68,73,68,74,68,75,68,77,69,71,69,72,69,73,70,71,70,72,70,73,71,73,72,73,73,74,73,75]
private def lb_160_0 : List Nat := [76,36,114,99,90,74,58,115,58,59,99,33,37,77,36,44,63,45,83,51,54,123,40,62,52,83,58,37,58,37,58,37,57,115,99,90,69,46,47,61,105,99,33,37,78,36,44,63,45,83,51,54,123,40,62,49,61,46,80,46]
private def lb_160_1 : List Nat := [80,45,80,46,47,46,58,46,58,69,33,37,80,36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,99,90,69,46,47,61,105,99,33,37,81,36,44,63,45,83,51,54,123,40,62,49,61,62,47,47,47,45,80,46,47,46]
private def lb_160_2 : List Nat := [58,46,58,69,33,37,84,36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,72,66,71,68,99,33,37,87,36,44,63,45,83,51,54,123,40,62,49,61,98,69,99,74,99,33,37,89,36,44,63,45,83,51,54,123,40,62]
private def lb_160_3 : List Nat := [52,83,98,69,58,37,57,115,72,73,72,68,72,66,99,33,37,91,36,44,63,45,83,51,54,123,40,62,49,61,98,69,36,114,36,114,73,80,65,71,77,71,99,77,40,36,56,47,99,33,37,93,36,44,63,45,83,51,54,123]
private def lb_160_4 : List Nat := [40,62,49,61,40,36,37,49,99,33,37,94,36,44,63,45,83,51,54,123,40,62,49,61,65,72,99,33,37,94,36,44,63,45,83,51,54,123,40,62,64,94,65,76,99,70,74,114,74,114,74,58,74,69,73,80,73,114,70,33]
private def lb_160_5 : List Nat := [37,102,36,44,63,47,100,55,64,40,117,71,40,101,76,112,43,98,69]
private def lf_160 : LTree := LTree.leaf (List.append lh_160_0 lh_160_1) (List.append (List.append lb_160_0 (List.append lb_160_1 lb_160_2)) (List.append lb_160_3 (List.append lb_160_4 lb_160_5)))
private def lb_161_0 : List Nat := [76,36,114,99,90,74,58,115,57,115,58,59,58,59,58,37,58,37,99,110,56,59,46,70,39,82,67,71,66,76,71,73,99,110,37,37,61,71,55,58,67,71,67,71,72,65,71,68,72,66,72,65,71,68,48,93,36,114,36,114]
private def lb_161_1 : List Nat := [65,71,99,77,70,71,46,47,99,110,36,114,37,38,48,93,36,114,36,114,68,77,65,71,65,73,45,82,46,47,46,58,68,73,68,71,66,65,99,110,36,114,37,80,48,93,36,114,36,114,37,38,68,77,65,71,76,77,99,90]
private def lb_161_2 : List Nat := [74,58,115,57,115,56,47,58,59,58,37,58,37,58,59,99,111,56,59,56,48,39,82,46,70,67,71,66,76,66,76,99,111,37,37,56,47,55,58,61,71,67,71,67,71,72,65,65,76,72,66,72,65,99,78,46,47,80,81,46]
private def lb_161_3 : List Nat := [70,99,122,109,46,60,46,47,46,58,45,82,46,47,46,58,46,58,68,73,68,71,66,65,66,72,80,81,46,58,46,58,79,72,79,72,68,71,73,65,99,111,76,104,76,93,76,104,83,115,76,93,83,59,78,73,78,68,67,71]
private def lb_161_4 : List Nat := [78,73,97,67,71,66,77,68,78]
private def lf_161 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,41,65,62,43,50,118,46,48,120,52,98,100,55,61,96,124] : List Nat) (List.append (List.append lb_161_0 lb_161_1) (List.append lb_161_2 (List.append lb_161_3 lb_161_4)))
private def lb_162_0 : List Nat := [90,74,58,115,58,115,57,115,58,59,58,37,58,37,99,110,42,69,58,115,42,69,67,71,68,73,66,76,99,90,77,99,122,108,36,114,73,80,37,47,36,114,36,114,65,71,77,71,65,73,40,36,99,110,37,37,37,37,55,69]
private def lb_162_1 : List Nat := [67,71,67,71,65,70,72,65,70,80,40,36,40,36,99,110,37,37,42,58,56,47,67,71,67,71,65,76,73,76,99,110,37,37,61,38,42,58,67,71,73,79,71,79,72,65,66,71,99,110,37,37,42,58,56,80,37,37,67,71]
private def lb_162_2 : List Nat := [67,71,65,79,73,79,99,76,36,114,99,111,74,48,74,59,74,59,73,81,73,115,73,81,74,59,61,114,61,114,77,66,73,68,73,71,77,66,77,76,37,47,36,114,65,71,99,111,75,70,74,59,74,59,73,81,73,115,73,81]
private def lb_162_3 : List Nat := [74,59,61,114,61,114,73,81,77,66,73,68,73,71,77,66,77,76,65,73,66,65,72,66,71,73,72,65]
private def lf_162 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,41,65,62,43,58,89,46,48,120,52,98,100,55,61,96,124] : List Nat) (List.append (List.append lb_162_0 lb_162_1) (List.append lb_162_2 lb_162_3))
private def lf_163 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,65,62,43,105,100,46,48,96,50,58,63,55,48,109,62,52,83,124] : List Nat) ([78,36,114,37,38,36,114,70,70,36,114,36,114,99,111,46,47,37,37,36,60,46,47,37,49,76,65,65,72,68,73,65,72,65,71,65,73,65,72] : List Nat)
private def lb_164_0 : List Nat := [76,36,114,36,114,99,78,99,110,40,38,55,105,39,70,40,38,40,59,40,81,66,72,68,73,66,72,36,114,37,38,36,114,36,114,36,114,99,122,110,37,38,36,114,36,114,76,71,65,71,65,73,65,72,37,71,76,71,65,71]
private def lb_164_1 : List Nat := [99,122,110,36,114,37,38,36,114,36,114,36,114,37,71,76,71,65,71,65,73,65,72,65,73,65,72,36,114,36,114,99,78,70,82,36,114,37,69,36,114,70,70,36,114,36,114,37,38,99,122,110,36,114,37,69,36,114,70,70]
private def lb_164_2 : List Nat := [36,114,36,114,37,38,65,71,66,77,65,73,65,72,65,71,99,122,110,36,114,37,69,36,114,70,70,36,114,36,114,68,77,65,71,65,73,65,72,65,73,65,72,99,35,37,112,65,71,99,33,37,112,36,44,63,45,83,51,54]
private def lb_164_3 : List Nat := [123,39,64,83,120,65,73,65,72]
private def lf_164 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,65,62,43,105,100,46,48,96,50,58,63,55,48,109,124] : List Nat) (List.append (List.append lb_164_0 lb_164_1) (List.append lb_164_2 lb_164_3))
private def lb_165_0 : List Nat := [90,75,99,122,107,58,115,58,115,58,37,56,82,56,82,74,71,66,72,68,73,71,74,57,116,58,115,58,115,57,115,58,59,58,37,58,37,57,115,59,93,59,93,74,71,72,79,99,90,75,43,37,57,116,58,115,58,115,57,115]
private def lb_165_1 : List Nat := [58,59,58,37,58,37,57,115,59,93,59,93,74,71,72,79,72,66,99,90,78,99,122,108,36,114,37,49,77,103,36,114,36,114,76,103,40,115,40,115,36,114,37,80,65,71,66,65,65,73,66,65,36,114,37,38,37,49,70,70]
private def lb_165_2 : List Nat := [36,114,36,114,99,122,109,94,48,40,36,94,70,93,81,93,81,39,81,94,48,40,115,40,115,40,36,39,70,97,83,82,74,71,73,78,66,71,97,83,67,74,65,66,76,97,76,68,66,72,67,75,66,65,97,76,66,65,74,67]
private def lb_165_3 : List Nat := [75,83,97,65,73,69,75,67,74,79,97,65,73,69,75,67,74,79,36,114,37,80,97,76,77,83,67,74,65,65,71,99,122,110,36,114,37,38,37,49,70,70,36,114,36,114,45,80,97,65,73,69,75,67,74,79,97,65,73,69]
private def lb_165_4 : List Nat := [75,67,74,79,36,114,37,80,97,76,77,83,67,74,65,65,71,65,73,97,65,73,69,75,67,74,65,73,97,65,73,69,75,67,74,72,65,72,66,99,90,78,99,122,108,36,114,37,49,77,103,36,114,36,114,76,103,40,115,40]
private def lb_165_5 : List Nat := [115,37,80,65,71,66,65,65,73,66,65,36,114,37,38,37,49,70,70,36,114,36,114,99,122,110,36,114,37,38,37,49,70,70,36,114,36,114,62,103,62,103,37,80,97,76,77,82,67,74,65,65,71,65,73,73,65,99,122,107]
private def lb_165_6 : List Nat := [48,91,57,116,58,115,58,115,57,115,58,59,58,37,57,115,59,93,59,93,74,71,72,79,97,69,78,76,66,65,74,72,66,72,65,97,65,66,77,82,67,74,79,97,65,66,77,82,67,74,79,37,80,97,76,77,82,67,74,65]
private def lb_165_7 : List Nat := [65,71,99,122,110,36,114,37,38,37,49,70,70,36,114,36,114,45,80,97,65,66,77,82,67,74,79,97,65,66,77,82,67,74,79,37,80,97,76,77,82,67,74,65,65,71,65,73,97,65,66,77,82,67,74,65,73,97,65,66]
private def lb_165_8 : List Nat := [77,82,67,74,72,65]
private def lf_165 : LTree := LTree.leaf ([82,36,43,100,36,82,58,38,107,54,41,49,118,41,73,61,43,121,68,48,87,110,48,104,71,52,98,100,55,56,109,124] : List Nat) (List.append (List.append (List.append lb_165_0 lb_165_1) (List.append lb_165_2 lb_165_3)) (List.append (List.append lb_165_4 lb_165_5) (List.append lb_165_6 (List.append lb_165_7 lb_165_8))))
private def lf_166 : LTree := LTree.leaf ([80,36,43,100,36,82,58,38,107,54,41,49,118,41,73,61,43,121,68,48,88,39,52,98,100,55,56,109,124] : List Nat) ([90,70,64,114,37,37,64,114,36,114,36,114,64,48,64,59,37,69,90,70,64,114,37,37,64,114,36,114,36,114,64,48,64,59,37,69,35,37,114] : List Nat)
private def lf_167 : LTree := LTree.leaf ([82,36,43,100,36,82,58,38,107,54,41,49,118,41,73,61,43,121,68,48,96,82,50,58,63,55,48,109,57,98,46,69,48,38,124] : List Nat) ([122,110,83,104,36,114,37,38,70,70,36,114,36,114,51,91,83,37,70,79,65,71,70,79,65,73] : List Nat)
private def lb_168_0 : List Nat := [79,42,69,58,115,99,35,37,115,42,69,67,71,68,73,99,80,64,114,37,37,64,114,36,114,36,114,64,48,64,59,37,69,65,76,65,71,65,73,65,73,99,81,83,104,83,93,80,103,80,103,83,48,83,37,83,59,83,104,83]
private def lb_168_1 : List Nat := [37,83,37,99,35,37,116,79,72,80,65,80,74,99,33,37,116,36,44,63,45,83,51,54,123,39,64,104,91,74,87,67,97,80,74,72,66,68,73]
private def lf_168 : LTree := LTree.leaf ([80,36,43,100,36,82,58,38,107,54,41,49,118,41,73,61,43,121,68,50,58,63,55,48,109,57,101,104,124] : List Nat) (List.append lb_168_0 lb_168_1)
private def lf_169 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,93,41,49,118,41,73,61,43,121,68,48,88,39,52,98,100,55,56,109,62,52,83,124] : List Nat) ([90,78,36,114,37,38,37,49,37,47,36,114,36,114,36,114,99,112,46,47,37,37,37,49,36,60,76,65,65,72,68,73,71,74,65,71,65,73,65,66] : List Nat)
private def lb_170_0 : List Nat := [90,76,36,114,37,49,37,47,36,114,36,114,99,90,78,70,82,36,114,37,69,37,49,37,47,36,114,36,114,37,38,36,114,99,122,110,36,114,37,69,37,49,37,47,36,114,36,114,37,38,65,71,66,77,65,73,65,66,65,71]
private def lb_170_1 : List Nat := [99,122,110,36,114,37,69,37,49,37,47,36,114,36,114,36,114,68,77,65,71,65,73,65,66,65,73,65,66,99,35,37,118,65,71,99,33,37,118,36,44,63,45,83,51,54,123,39,64,88,69,65,73,65,66]
private def lf_170 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,93,41,49,118,41,73,61,43,121,68,48,88,39,52,98,100,55,56,109,124] : List Nat) (List.append lb_170_0 lb_170_1)
private def lb_171_0 : List Nat := [90,78,36,114,37,38,99,90,75,58,38,99,122,107,37,37,56,47,56,69,58,59,59,105,74,71,65,72,72,66,72,79,65,76,58,115,58,115,58,59,58,59,58,37,58,37,58,59,58,37,59,105,72,79,74,71,99,122,107,58]
private def lb_171_1 : List Nat := [38,43,37,58,115,58,115,58,59,58,59,58,37,58,37,58,59,58,37,59,105,72,79,74,71,72,66,72,79,97,72,65,79,69,73,68,72,66,72,79,97,72,65,79,69,73,68,37,47,36,114,36,114,36,114,37,80,37,80,99]
private def lb_171_2 : List Nat := [90,77,83,104,83,93,99,122,112,73,116,74,60,74,60,40,36,73,82,40,80,73,82,97,74,72,65,82,68,73,77,77,66,66,71,77,66,97,74,72,65,82,68,73,97,74,72,65,82,68,73,82,115,83,93,83,104,82,115,40]
private def lb_171_3 : List Nat := [59,97,66,78,68,71,67,79,80,80,66,80,74,80,66,97,66,78,68,71,67,79,99,122,112,73,115,74,59,97,74,72,65,82,68,73,77,74,59,40,36,73,81,40,80,73,81,97,74,72,65,82,68,73,77,77,66,66,71,77]
private def lb_171_4 : List Nat := [66,97,74,72,65,82,68,73,66,77,65,71,65,73,99,90,75,58,38,99,122,107,37,37,37,93,56,69,58,59,59,105,56,47,74,71,65,72,72,66,72,79,65,78,58,115,58,115,97,72,65,79,69,73,68,78,58,59,58,37]
private def lb_171_5 : List Nat := [58,37,58,59,58,37,59,105,58,59,72,79,74,71,99,122,107,58,38,43,37,58,115,58,115,97,72,65,79,69,73,68,78,58,59,58,37,58,37,58,59,58,37,59,105,58,59,72,79,74,71,72,66,72,79,97,72,65,79,69]
private def lb_171_6 : List Nat := [73,78,72,66,72,79,97,72,65,79,69,73,78]
private def lf_171 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,93,41,49,118,41,73,61,43,121,68,46,71,80,50,58,63,55,48,109,57,97,79,69,51,43,124] : List Nat) (List.append (List.append lb_171_0 (List.append lb_171_1 lb_171_2)) (List.append (List.append lb_171_3 lb_171_4) (List.append lb_171_5 lb_171_6)))
private def lb_172_0 : List Nat := [90,69,81,47,61,103,80,81,99,90,75,58,38,99,122,107,37,37,59,105,58,59,57,115,74,71,65,72,72,66,72,79,74,80,58,115,58,115,59,105,58,59,58,37,58,37,57,115,58,37,72,79,74,71,99,122,107,58,38,43]
private def lb_172_1 : List Nat := [37,58,115,58,115,59,105,58,59,58,37,58,37,57,115,58,37,72,79,74,71,72,66,72,79,74,80,72,66,72,79,74,80,62,47,62,47,80,47,61,114,61,36,61,114,90,76,36,114,99,90,75,58,38,99,122,107,37,37,58]
private def lb_172_2 : List Nat := [59,58,59,57,115,59,105,74,71,65,72,72,66,72,79,71,68,58,115,58,115,58,59,58,59,58,37,58,37,57,115,58,37,59,105,72,79,74,71,99,122,107,58,38,43,37,58,115,58,115,58,59,58,59,58,37,58,37,57,115]
private def lb_172_3 : List Nat := [58,37,59,105,72,79,74,71,72,66,72,79,97,72,79,69,73,71,68,72,66,72,79,97,72,79,69,73,71,68,37,47,36,114,36,114,37,114,99,35,37,120,37,80,37,80,65,71,99,33,37,120,36,44,63,45,83,51,54,123]
private def lb_172_4 : List Nat := [39,64,104,91,74,87,67,65,73,99,90,75,58,38,99,122,107,37,37,56,47,58,59,57,115,59,105,58,59,74,71,65,72,72,66,72,79,65,76,58,115,58,115,97,72,79,69,73,71,68,76,58,59,58,37,58,37,57,115,58]
private def lb_172_5 : List Nat := [37,59,105,58,59,72,79,74,71,99,122,107,58,38,43,37,58,115,58,115,97,72,79,69,73,71,68,76,58,59,58,37,58,37,57,115,58,37,59,105,58,59,72,79,74,71,72,66,72,79,97,72,79,69,73,65,76,72,66,72]
private def lb_172_6 : List Nat := [79,97,72,79,69,73,65,76]
private def lf_172 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,93,41,49,118,41,73,61,43,121,68,46,71,125,52,98,100,55,56,109,69,51,43,124] : List Nat) (List.append (List.append lb_172_0 (List.append lb_172_1 lb_172_2)) (List.append (List.append lb_172_3 lb_172_4) (List.append lb_172_5 lb_172_6)))
private def lb_173_0 : List Nat := [90,78,70,82,36,114,37,69,37,105,37,47,36,114,36,114,37,38,36,114,37,49,99,122,110,36,114,37,69,37,105,37,47,36,114,36,114,37,38,37,49,65,71,66,77,65,73,65,79,65,71,99,122,110,36,114,37,69,37,105]
private def lb_173_1 : List Nat := [37,47,36,114,36,114,36,114,37,49,68,77,65,71,65,73,65,79,65,73,65,79]
private def lf_173 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,93,41,49,118,41,73,61,43,121,68,48,96,100,52,98,100,55,56,109,62,41,79,124] : List Nat) (List.append lb_173_0 lb_173_1)
private def lf_174 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,88,39,79,120,41,65,62,43,105,100,46,48,102,50,58,63,55,48,109,57,97,79,69,51,43,124] : List Nat) ([90,75,37,37,56,82,56,69,58,59,74,71,65,72,72,66,99,122,109,86,115,86,104,87,104,86,37,86,104,86,37,87,48,39,70,81,66,66,71,81,66,97,76,68,71,79,72,75,97,81,66,76,65,72,79,72,79] : List Nat)
private def lf_175 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,93,41,49,118,41,73,40,43,105,100,46,48,102,50,58,63,55,48,109,57,97,56,62,49,51,124] : List Nat) ([122,107,58,38,43,37,58,115,58,115,59,93,58,59,58,37,58,37,58,59,58,37,72,79,74,71,72,66,97,67,74,66,65,78,73,72,79] : List Nat)
private def lb_176_0 : List Nat := [90,78,86,48,36,114,37,38,37,105,37,47,36,114,36,114,99,122,110,86,48,36,114,37,38,37,105,37,47,36,114,36,114,36,114,37,49,73,68,65,71,73,71,65,79,36,114,37,49,99,122,110,36,114,37,38,37,105,37,47]
private def lb_176_1 : List Nat := [36,114,36,114,40,80,37,49,65,71,66,76,65,73,65,79,65,71,99,122,110,36,114,37,38,37,105,37,47,36,114,36,114,45,80,36,114,37,49,68,76,65,71,65,73,65,79,65,73,65,79]
private def lf_176 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,93,41,49,118,41,73,61,43,121,46,46,48,102,50,58,63,55,48,109,57,97,82,69,51,43,124] : List Nat) (List.append lb_176_0 lb_176_1)
private def lf_177 : LTree := LTree.leaf ([82,36,43,100,36,82,54,38,107,54,41,49,118,41,73,61,43,121,68,46,71,80,48,88,39,52,98,100,55,56,109,69,51,43,124] : List Nat) ([122,107,58,115,56,82,40,59,58,37,40,59,46,115,74,71,66,72,68,73,71,74] : List Nat)
private def lf_178 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,88,41,49,118,41,73,61,43,121,68,46,71,80,48,88,39,52,98,100,55,56,109,69,51,43,124] : List Nat) ([122,107,37,37,37,49,58,59,57,115,37,49,59,105,74,71,65,72,72,66,72,79,71,74] : List Nat)
private def lf_179 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,112,41,65,62,43,105,100,46,48,75,46,79,72,48,88,39,52,98,100,55,56,109,69,51,43,124] : List Nat) ([122,107,80,93,80,93,58,115,58,115,58,59,58,37,58,37,57,115,59,105,74,71,74,71,97,79,69,73,68,66,72,72,66,72,79,97,74,71,65,76,77,80] : List Nat)
private def lb_180_0 : List Nat := [90,75,48,91,80,93,58,115,58,115,58,59,58,37,57,115,74,71,74,71,99,114,43,37,68,104,58,115,97,75,69,73,68,66,72,74,58,59,58,37,58,37,57,115,59,105,74,71,74,71,72,66,72,79,67,74,72,66,97,74]
private def lb_180_1 : List Nat := [71,65,76,77,80]
private def lf_180 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,112,41,65,62,43,105,100,46,48,75,46,79,76,50,58,63,55,48,109,57,97,55,69,51,43,124] : List Nat) (List.append lb_180_0 lb_180_1)
private def lb_181_0 : List Nat := [90,75,99,122,107,58,115,56,82,40,59,58,37,40,59,74,71,66,72,68,73,66,77,99,122,107,37,37,37,49,58,59,57,115,37,49,74,71,65,72,72,66,72,79,71,74,58,115,58,115,99,122,107,48,93,80,93,58,115,58]
private def lb_181_1 : List Nat := [115,58,59,58,37,57,115,74,71,74,71,80,74,72,66,72,79,58,59,58,37,58,37,57,115,99,122,107,52,91,52,81,58,115,58,59,58,37,58,37,57,115,74,71,74,71,70,74,72,66,72,79,74,71,74,71,99,122,107,43]
private def lb_181_2 : List Nat := [37,43,37,58,115,58,115,44,36,58,59,58,37,58,37,57,115,44,36,74,71,74,71,72,66,72,79,72,79,72,66,72,79,72,79]
private def lf_181 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,112,41,65,62,43,105,100,45,82,93,48,87,110,50,58,63,55,48,109,57,98,71,124] : List Nat) (List.append lb_181_0 (List.append lb_181_1 lb_181_2))
private def lf_182 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,112,41,65,62,43,105,100,46,48,97,48,87,110,50,58,63,55,48,109,57,98,71,124] : List Nat) ([122,107,80,93,80,93,58,115,58,115,58,59,58,37,58,37,57,115,74,71,74,71,80,74,72,66,97,80,74,72,66,68,73,72,79] : List Nat)
private def lf_183 : LTree := LTree.leaf ([82,36,43,100,36,82,54,38,107,54,41,49,118,41,73,61,43,121,68,48,87,110,48,104,71,52,98,100,55,56,109,69,51,43,124] : List Nat) ([122,107,58,115,58,115,40,59,58,37,40,59,56,82,74,71,66,72,68,73,71,74] : List Nat)
private def lb_184_0 : List Nat := [90,75,37,37,37,49,58,59,57,115,37,49,56,82,74,71,65,72,72,66,99,122,112,80,93,80,93,80,81,81,37,81,37,81,37,80,81,64,58,64,58,64,48,80,37,79,72,79,67,97,79,72,65,76,77,82,74,71,74,75]
private def lb_184_1 : List Nat := [71,74]
private def lf_184 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,88,41,49,118,41,73,61,43,121,68,48,87,110,48,104,71,52,98,100,55,56,109,69,51,43,124] : List Nat) (List.append lb_184_0 lb_184_1)
private def lf_185 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,112,41,65,62,43,105,100,46,48,101,48,96,82,50,58,63,55,48,109,57,97,55,69,51,43,124] : List Nat) ([122,107,52,80,52,80,58,115,58,115,58,59,58,37,58,37,57,115,74,71,74,71,70,74,72,66,97,70,74,72,66,68,73] : List Nat)
private def lb_186_0 : List Nat := [90,75,43,37,43,37,58,115,58,115,44,36,58,59,58,37,58,37,57,115,44,36,59,105,74,71,74,71,72,66,99,122,112,80,93,80,93,80,81,81,37,97,79,67,75,69,73,68,65,80,81,80,37,64,48,66,69,64,48,80]
private def lb_186_1 : List Nat := [37,81,115,79,72,79,72,97,79,72,65,73,69,75,74,71,74,75,72,79]
private def lf_186 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,122,112,41,65,62,42,39,41,43,121,68,48,87,110,48,104,71,52,98,100,55,56,109,60,56,51,124] : List Nat) (List.append lb_186_0 lb_186_1)
private def lf_187 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,122,112,41,65,62,43,105,100,46,48,77,48,87,110,48,104,71,52,98,100,55,56,109,60,56,51,124] : List Nat) ([122,112,80,93,80,93,80,81,81,37,97,79,72,75,69,73,68,65,80,81,97,79,67,71,65,76,77,69,64,48,66,58,64,48,80,37,79,72,79,72,97,79,72,65,76,77,82,74,71,74,75] : List Nat)
private def lh_188_0 : List Nat := [80,36,43,100,36,82,76,38,122,112,41,65,62,43,105,100,46,48,101,50,58,63,55,48,109,57,101,104,124,65,67,65,72,65,73,65,74,66,67,66,68,66,69,66,70,66,72,66,74,67,68,67,69,67,70,67,71,67,73,68]
private def lh_188_1 : List Nat := [69,68,70,68,71,68,72,68,73,68,74,68,75,68,77,69,71,69,72,69,73,69,74,70,71,70,72,70,73,70,74,71,73,71,74,72,73,73,74,73,75,74,75,74,76,74,77,74,78]
private def lb_188_0 : List Nat := [79,99,35,37,115,99,35,37,119,42,69,58,115,42,58,42,58,42,69,42,58,67,71,67,71,67,71,99,90,69,80,93,61,103,80,81,61,37,61,37,80,81,61,114,61,36,61,114,90,75,99,35,38,37,99,35,38,38,58,115]
private def lb_188_1 : List Nat := [58,115,99,35,38,39,58,59,58,37,58,37,57,115,99,35,38,40,59,105,74,71,74,71,99,107,74,71,74,71,72,66,72,79,67,74,72,66,72,79,97,74,71,65,76,77,80,99,70,64,114,99,35,38,41,99,35,38,42,64]
private def lb_188_2 : List Nat := [48,64,59,64,48,75,99,35,38,43,99,35,38,44,58,115,58,37,58,37,57,115,99,35,38,45,59,105,74,71,74,71,99,35,38,46,72,66,99,35,38,47,72,79]
private def lf_188 : LTree := LTree.leaf (List.append lh_188_0 lh_188_1) (List.append lb_188_0 (List.append lb_188_1 lb_188_2))
private def lh_189_0 : List Nat := [79,36,43,100,36,82,76,38,122,112,41,65,62,43,105,100,46,48,120,52,98,100,55,61,96,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,69,67,70,67,71,67,73,68,69,68,70,68,71,68,72]
private def lh_189_1 : List Nat := [68,73,68,74,68,75,68,77,69,71,69,72,69,73,70,71,70,72,70,73,71,73,72,73,73,74,73,75]
private def lb_189_0 : List Nat := [90,74,58,115,58,115,99,35,37,113,58,59,58,37,58,37,57,115,99,35,37,117,99,79,37,37,99,35,37,119,42,58,42,58,67,71,67,71,99,35,37,121,99,90,76,36,114,37,105,37,47,36,114,36,114,99,35,37,122,99]
private def lb_189_1 : List Nat := [90,75,58,38,99,35,37,123,58,115,58,115,59,93,58,59,58,37,58,37,58,59,58,37,72,79,74,71,99,35,37,125,72,66,99,107,72,79,74,71,97,69,73,78,65,66,74,72,66,72,79,72,79,37,49,65,71,99,35,38]
private def lb_189_2 : List Nat := [36,65,73,65,79,72,66,71,73,99,35,38,48]
private def lf_189 : LTree := LTree.leaf (List.append lh_189_0 lh_189_1) (List.append lb_189_0 (List.append lb_189_1 lb_189_2))
private def lh_190_0 : List Nat := [80,36,43,100,36,82,76,38,122,112,41,65,62,43,113,71,46,41,40,50,58,63,55,48,109,57,101,104,124,65,67,65,72,65,73,65,74,66,67,66,68,66,69,66,70,66,72,66,74,67,68,67,69,67,70,67,71,67,73,68]
private def lh_190_1 : List Nat := [69,68,70,68,71,68,72,68,73,68,74,68,75,68,76,69,71,69,72,69,73,69,74,70,71,70,72,70,73,70,74,71,73,71,74,72,73,73,74,73,75,74,75,74,76,74,77,74,78]
private def lb_190_0 : List Nat := [79,99,33,37,115,36,44,63,45,83,51,54,123,40,62,49,61,99,33,37,119,36,44,63,45,83,51,54,123,40,62,49,61,42,69,58,115,42,58,42,69,42,58,42,58,67,71,67,71,67,71,99,90,69,80,93,61,103,80,81]
private def lb_190_1 : List Nat := [61,38,61,38,80,81,61,114,61,36,61,114,90,75,99,33,38,37,36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,99,33,38,38,36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,58,115,58,115,99,33,38,39]
private def lb_190_2 : List Nat := [36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,58,59,58,37,58,37,57,115,99,33,38,40,36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,59,105,74,71,74,71,99,107,74,71,74,71,72,66,72,79,67,74]
private def lb_190_3 : List Nat := [72,66,72,79,97,74,71,65,77,76,80,99,70,64,114,99,33,38,41,36,44,63,45,83,51,54,123,40,62,49,51,99,33,38,42,36,44,63,45,83,51,54,123,40,62,49,51,64,59,64,48,64,48,75,99,33,38,43,36,44]
private def lb_190_4 : List Nat := [63,45,83,51,54,123,40,62,49,51,74,87,67,99,33,38,44,36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,58,115,58,37,58,37,57,115,99,33,38,45,36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,59]
private def lb_190_5 : List Nat := [105,74,71,74,71,99,33,38,46,36,44,63,45,83,51,54,123,40,62,49,51,73,114,116,72,66,99,33,38,47,36,44,63,45,83,51,54,123,40,62,49,51,73,114,116,72,79]
private def lf_190 : LTree := LTree.leaf (List.append lh_190_0 lh_190_1) (List.append (List.append lb_190_0 (List.append lb_190_1 lb_190_2)) (List.append lb_190_3 (List.append lb_190_4 lb_190_5)))
private def lh_191_0 : List Nat := [79,36,43,100,36,82,76,38,122,112,41,65,62,43,113,71,46,41,59,52,98,100,55,61,96,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,69,67,70,67,71,67,73,68,69,68,70,68,71,68,72]
private def lh_191_1 : List Nat := [68,73,68,74,68,75,68,76,69,71,69,72,69,73,70,71,70,72,70,73,71,73,72,73,73,74,73,75]
private def lb_191_0 : List Nat := [90,74,58,115,58,115,99,33,37,113,36,44,63,45,83,51,54,123,40,62,52,83,58,59,58,37,58,37,57,115,99,33,37,117,36,44,63,45,83,51,54,123,40,62,49,61,99,79,37,37,99,33,37,119,36,44,63,45,83,51]
private def lb_191_1 : List Nat := [54,123,40,62,49,61,42,58,42,58,67,71,67,71,99,33,37,121,36,44,63,45,83,51,54,123,40,62,49,51,99,90,77,36,114,37,105,37,47,36,114,36,114,99,33,37,122,36,44,63,45,83,51,54,123,40,62,49,51,99]
private def lb_191_2 : List Nat := [90,75,58,38,99,33,37,123,36,44,63,45,83,51,54,123,40,62,49,51,58,115,58,115,59,93,58,59,58,37,58,37,58,59,58,37,72,79,74,71,99,33,37,125,36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,72]
private def lb_191_3 : List Nat := [66,99,107,72,79,74,71,97,69,73,78,65,66,74,72,66,72,79,72,79,37,49,65,71,99,33,38,36,36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,65,73,65,79,72,66,71,73,99,35,38,50]
private def lf_191 : LTree := LTree.leaf (List.append lh_191_0 lh_191_1) (List.append (List.append lb_191_0 lb_191_1) (List.append lb_191_2 lb_191_3))
private def lf_192 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,88,39,72,59,41,65,62,46,40,103,48,72,96,52,98,100,55,56,108,66,108,96,124] : List Nat) ([90,75,56,71,58,115,64,48,74,71,65,72,72,66,72,78,99,111,64,114,71,48,71,93,71,48,64,58,64,58,39,70,76,66,76,66,76,66,97,66,71,74,75,70,73,74,75] : List Nat)
private def lf_193 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,91,41,49,118,41,73,39,46,40,103,48,72,96,52,98,100,55,56,108,60,40,80,124] : List Nat) ([122,107,58,38,43,37,58,38,58,115,58,115,64,48,58,37,58,37,58,37,72,78,74,71,72,66,72,78,97,67,72,65,78,69,73] : List Nat)
private def lh_194_0 : List Nat := [77,36,43,100,36,82,76,38,122,112,41,65,62,46,41,59,52,98,100,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,69,67,70,67,71,67,73,68,71,68,72,68,73,69,71,69,72,69,73,70,71]
private def lh_194_1 : List Nat := [70,72,70,73,71,73,72,73,73,74,73,75]
private def lb_194_0 : List Nat := [73,99,77,40,36,99,33,37,97,36,44,63,45,83,51,54,123,40,63,56,100,40,36,37,49,65,72,99,78,36,114,37,36,99,33,37,98,36,44,63,45,83,51,54,123,40,62,52,83,99,33,37,99,36,44,63,45,83,51,54]
private def lb_194_1 : List Nat := [123,40,62,52,83,36,114,36,114,65,71,73,71,65,73,99,69,62,91,61,105,62,91,61,103,61,114,61,69,69,33,37,102,36,44,63,45,83,51,54,123,40,62,49,51,74,87,67,99,33,37,106,36,44,63,45,83,51,54,123]
private def lb_194_2 : List Nat := [40,62,52,83,99,33,37,108,36,44,63,45,83,51,54,123,40,62,52,83,65,72,99,90,68,61,103,99,33,37,110,36,44,63,45,83,51,54,123,40,63,56,100,99,33,37,111,36,44,63,45,83,51,54,123,40,63,56,100,61]
private def lb_194_3 : List Nat := [103,40,59,35,38,51,99,74,99,68,58,115,58,115,42,69,42,69,78,64,114,37,38,37,38,64,114,36,114,36,114,64,60,64,60,74,72,65,71,99,122,110,37,38,37,38,64,114,36,114,64,60,64,60,74,72,65,71,65,73]
private def lb_194_4 : List Nat := [65,73,65,73,65,73,58,115,58,115,58,37,58,37,99,110,42,69,58,115,58,115,42,69,42,69,67,71,71,73,71,73,99,78,58,115,58,115,42,58,67,71,67,71,99,90,75,58,38,99,35,38,52,58,38,58,115,58,115,64]
private def lb_194_5 : List Nat := [48,58,37,58,37,58,37,72,78,74,71,99,35,38,53,72,66,72,78,99,107,72,78,74,71,97,70,73,69,78,65,72,72,66,72,78,99,90,75,58,38,99,33,38,52,36,44,63,47,100,55,54,123,40,62,49,61,58,38,58]
private def lb_194_6 : List Nat := [115,58,115,64,48,58,37,58,37,58,37,72,78,74,71,99,33,38,53,36,44,63,47,100,55,54,123,40,62,49,51,72,66,99,107,72,78,74,71,97,69,73,70,78,65,72,72,66,72,78,72,78,72,66,71,73,71,73]
private def lf_194 : LTree := LTree.leaf (List.append lh_194_0 lh_194_1) (List.append (List.append lb_194_0 (List.append lb_194_1 lb_194_2)) (List.append (List.append lb_194_3 lb_194_4) (List.append lb_194_5 lb_194_6)))
private def lb_195_0 : List Nat := [73,99,35,37,72,98,69,99,73,67,71,67,71,99,76,64,114,64,114,99,75,58,38,99,107,55,105,55,105,74,71,65,72,72,66,72,73,72,73,58,38,58,115,58,115,58,37,72,73,74,71,99,122,107,58,38,43,37,58,38]
private def lb_195_1 : List Nat := [58,115,58,115,58,37,72,73,74,71,72,66,72,73,72,73,72,66,72,73,72,73,40,36,40,36,74,72,66,71,74,71,99,90,69,61,115,61,103,61,104,99,109,71,59,71,48,71,48,70,93,70,70,71,59,76,66,73,72,76]
private def lb_195_2 : List Nat := [74,76,66,70,93,70,70,61,114,35,37,73,99,90,75,58,38,99,107,55,105,59,60,55,105,74,71,65,72,72,66,72,73,74,76,58,38,58,115,59,60,58,37,58,115,72,73,74,71,99,122,107,58,38,43,37,58,38,58,115]
private def lb_195_3 : List Nat := [59,60,58,37,58,115,72,73,74,71,72,66,72,73,74,76,72,66,72,73,74,76,98,69,37,49,99,73,65,72,99,90,68,61,103,99,35,37,75,98,69,61,103,40,59,35,37,96,99,76,40,36,99,35,37,97,40,36,37,49]
private def lb_195_4 : List Nat := [65,72,99,78,36,114,37,36,99,35,37,98,99,35,37,99,36,114,36,114,65,71,73,71,65,73,99,69,62,91,61,104,62,91,61,103,61,114,61,69,69,35,37,102,99,35,37,106,99,35,37,108,98,69,65,72,99,73,99,90]
private def lb_195_5 : List Nat := [68,61,103,99,33,37,75,36,44,63,45,83,51,54,123,40,63,56,100,98,69,61,103,40,59,35,37,109,65,72,99,90,68,61,103,99,35,37,110,99,35,37,111,61,103,40,59,35,38,49,98,69,99,35,38,54,98,69]
private def lf_195 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,112,41,65,62,50,58,63,124,65,67,65,72,66,67,66,68,66,69,66,70,66,72,67,68,67,69,67,70,67,71,67,73,68,71,68,72,69,71,69,72,70,71,70,72,72,73] : List Nat) (List.append (List.append lb_195_0 (List.append lb_195_1 lb_195_2)) (List.append lb_195_3 (List.append lb_195_4 lb_195_5)))
private def lb_196_0 : List Nat := [67,99,68,99,74,99,73,99,105,74,71,65,72,71,67,65,67,36,60,36,115,55,36,99,122,105,40,36,36,60,36,115,55,36,65,72,65,72,71,67,65,67,65,72,65,72,71,67,65,67,43,36,99,90,73,55,114,36,60,99]
private def lb_196_1 : List Nat := [107,42,69,67,71,71,67,72,66,55,36,99,73,65,72,65,72,71,67,99,107,55,104,42,69,67,71,71,67,66,73,65,72,65,72,71,67,99,107,58,115,42,69,67,71,71,67,71,73,67,65,72,65,99,90,73,99,105,37,48]
private def lb_196_2 : List Nat := [74,71,65,72,71,67,71,74,36,60,37,48,55,36,36,115,99,122,105,40,36,36,60,37,48,55,36,36,115,65,72,65,72,71,67,71,74,65,72,65,72,71,67,71,74,98,69,74,99,75,43,38,36,114,36,114,99,73,99,105]
private def lb_196_3 : List Nat := [55,49,74,71,65,72,65,67,71,68,36,115,55,49,55,36,36,60,99,122,105,40,36,36,115,55,49,55,36,36,60,65,72,65,72,65,67,71,68,65,72,65,72,65,67,71,68,42,59,67,71,99,75,67,71,65,72,99,90,73]
private def lb_196_4 : List Nat := [99,105,37,59,56,47,74,71,65,72,65,67,65,75,36,115,37,59,55,36,36,60,36,60,56,47,99,122,105,40,36,36,115,37,59,55,36,36,60,36,60,56,47,65,72,65,72,65,67,65,75,65,72,65,72,65,67,65,75,65]
private def lb_196_5 : List Nat := [72,99,90,73,99,105,56,36,55,49,74,71,65,72,65,67,65,75,36,115,56,36,55,36,36,60,55,49,99,122,105,40,36,36,115,56,36,55,36,36,60,55,49,65,72,65,72,65,67,65,75,65,72,65,72,65,67,65,75,98]
private def lb_196_6 : List Nat := [69,43,36,99,76,99,90,73,55,114,37,48,99,75,43,38,36,114,37,49,42,70,42,59,67,71,99,122,107,37,49,42,70,42,59,67,71,67,74,65,66,67,74,65,66,55,36,36,60,99,73,65,72,65,72,71,74,99,90,75]
private def lb_196_7 : List Nat := [43,38,36,114,37,49,37,36,42,59,42,59,37,82,67,71,99,122,107,37,49,37,36,42,59,42,59,37,82,67,71,67,74,65,73,67,74,65,73,65,72,65,72,71,74,99,90,75,43,38,36,114,37,49,37,38,42,59,42,70]
private def lb_196_8 : List Nat := [67,71,99,122,107,37,49,37,38,42,59,42,70,67,71,67,74,65,73,67,74,65,73,98,69,67,71,99,77,64,114,99,90,73,55,114,56,49,56,49,55,36,36,60,37,48,99,122,105,55,114,56,49,56,49,55,36,36,60,37]
private def lb_196_9 : List Nat := [48,65,72,65,72,71,76,71,76,65,72,65,72,71,76,71,76,64,47,36,114,36,60,74,68,65,71,65,72,99,90,69,70,104,71,47,71,58,99,110,74,70,74,59,74,70,73,104,73,93,74,59,73,104,76,67,77,65,77,65]
private def lb_196_10 : List Nat := [77,74,70,91,70,91,71,48,70,93,78,74,70,74,59,74,70,99,90,73,55,114,56,58,36,83,55,36,36,60,37,48,56,58,37,95,99,122,105,55,114,56,58,36,83,55,36,36,60,37,48,56,58,37,95,65,72,65,72,65]
private def lb_196_11 : List Nat := [77,65,77,65,72,65,72,65,77,65,77,73,104,73,93,74,59,73,104,76,67,77,65,77,65,77,74,99,90,73,55,114,56,58,37,95,55,36,36,60,37,48,56,58,37,95,36,83,99,122,105,55,114,56,58,37,95,55,36,36]
private def lb_196_12 : List Nat := [60,37,48,56,58,37,95,36,83,65,72,65,72,65,77,97,66,65,67,74,77,78,65,72,65,72,65,77,99,122,105,55,114,56,58,37,95,55,36,36,60,37,48,56,58,37,95,97,70,78,77,65,67,72,65,72,65,72,65,77]
private def lb_196_13 : List Nat := [99,90,73,55,114,56,49,56,58,55,36,36,60,37,48,56,49,99,122,105,55,114,56,49,56,58,55,36,36,60,37,48,56,49,65,72,65,72,71,76,65,77,65,72,65,72,71,76,65,77,98,69,67,65,99,75,43,38,36,114]
private def lb_196_14 : List Nat := [37,49,99,90,73,99,105,37,48,55,49,74,71,65,72,71,74,71,68,37,48,55,49,55,36,36,60,36,115,99,122,105,40,36,37,48,55,49,55,36,36,60,36,115,65,72,65,72,71,74,71,68,65,72,65,72,71,74,71,68]
private def lb_196_15 : List Nat := [42,59,36,114,67,71,99,75,67,71,67,74,99,90,73,99,105,37,48,37,59,56,58,74,71,65,72,71,74,65,75,37,48,37,59,55,36,36,60,36,115,36,60,56,58,99,122,105,40,36,37,48,37,59,55,36,36,60,36,115]
private def lb_196_16 : List Nat := [36,60,56,58,65,72,65,72,71,74,65,75,65,72,65,72,71,74,65,75,67,74,99,90,73,99,105,37,48,56,36,55,49,74,71,65,72,71,74,65,75,37,48,56,36,55,36,36,60,36,115,55,49,99,122,105,40,36,37,48]
private def lb_196_17 : List Nat := [56,36,55,36,36,60,36,115,55,49,65,72,65,72,71,74,65,75,65,72,65,72,71,74,65,75,98,69,99,35,37,64,98,69,99,73,99,74,43,37,99,68,39,70,39,70,68,90,69,43,38,40,36,42,69,40,36,42,58,42]
private def lb_196_18 : List Nat := [58,77,61,104,61,104,61,114,99,122,109,61,114,36,58,61,36,61,36,73,71,73,71,72,67,73,72,99,122,109,61,104,64,58,61,36,61,36,73,72,73,72,73,71,71,66,73,72,99,122,109,61,104,61,114,61,36,61,36,73]
private def lb_196_19 : List Nat := [72,73,71,73,72,61,103,61,36,61,36,73,72,73,72,73,71,73,71,99,122,109,61,104,61,104,61,114,49,91,48,80,61,103,61,36,61,36,73,72,73,72,73,71,73,71,73,72,73,72,67,66,99,90,68,55,115,39,70,99]
private def lb_196_20 : List Nat := [107,42,58,67,71,67,71,71,67,72,65,55,37,68,90,69,43,38,40,36,42,69,99,107,55,105,42,58,42,58,67,71,67,71,71,67,72,73,42,58,42,58,69,75,99,78,61,104,61,104,62,48,62,47,62,47,99,122,110,61]
private def lb_196_21 : List Nat := [104,62,48,61,36,61,36,73,72,73,71,73,74,61,103,61,114,61,36,61,36,99,35,37,65,73,72,73,72,73,71,73,71,99,33,37,65,36,44,63,45,83,51,54,123,39,64,73,63,73,74,42,58,42,58,55,105,55,105,67]
private def lb_196_22 : List Nat := [71,67,71,71,67,99,90,78,61,104,61,104,62,59,62,47,62,47,99,122,110,61,104,62,59,61,36,61,36,62,48,73,72,73,71,73,75,61,103,61,114,61,36,61,36,99,35,37,66,62,48,73,72,73,72,73,71,73,71,99]
private def lb_196_23 : List Nat := [33,37,66,36,44,63,45,83,51,54,123,39,64,73,79,73,75,72,66,72,66,99,68,39,70,40,59,39,70,68,90,69,43,38,40,36,42,69,40,59,40,36,42,58,42,58,78,61,104,61,104,62,48,99,122,110,62,48,36,58]
private def lb_196_24 : List Nat := [61,114,61,36,61,36,73,71,73,71,72,67,73,74,99,122,110,61,104,62,48,64,58,61,36,61,36,73,72,73,72,73,71,71,66,73,74,99,122,110,61,104,62,48,61,114,61,36,61,36,73,72,73,71,73,74,61,103,61,114]
private def lb_196_25 : List Nat := [61,36,61,36,73,72,73,72,73,71,73,71,99,122,110,61,104,61,104,62,48,49,91,48,80,61,103,61,114,61,36,61,36,73,72,73,72,73,71,73,71,73,74,73,74,98,69,74,71,65,72,72,66,99,35,37,68,98,69,35]
private def lb_196_26 : List Nat := [38,55]
private def lf_196 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,122,112,41,66,75,52,103,116,124,65,72,66,67,66,68,66,69,66,70,66,72,67,71,68,71,68,72,69,71,69,72,70,71,70,72,72,73] : List Nat) (List.append (List.append (List.append (List.append lb_196_0 (List.append lb_196_1 lb_196_2)) (List.append lb_196_3 (List.append lb_196_4 lb_196_5))) (List.append (List.append lb_196_6 (List.append lb_196_7 lb_196_8)) (List.append (List.append lb_196_9 lb_196_10) (List.append lb_196_11 lb_196_12)))) (List.append (List.append (List.append lb_196_13 (List.append lb_196_14 lb_196_15)) (List.append (List.append lb_196_16 lb_196_17) (List.append lb_196_18 lb_196_19))) (List.append (List.append lb_196_20 (List.append lb_196_21 lb_196_22)) (List.append (List.append lb_196_23 lb_196_24) (List.append lb_196_25 lb_196_26)))))
private def lf_197 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,88,41,49,120,41,88,86,43,89,94,46,64,40,50,58,63,54,122,74,62,44,112,124] : List Nat) ([122,108,58,38,57,116,58,115,57,115,58,37,58,37,58,37,58,59,58,59,72,73,72,68,72,66,72,65,72,66] : List Nat)
private def lf_198 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,43,50,116,48,57,41,48,72,96,52,98,98,55,41,72,62,44,112,124] : List Nat) ([122,108,68,48,67,93,68,37,68,37,67,59,67,93,67,59,75,66,75,68,75,74,75,66,75,74] : List Nat)
private def lf_199 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,43,50,116,48,57,41,48,72,96,52,98,98,55,41,100,124] : List Nat) ([108,68,48,68,37,68,37,67,59,67,93,67,59,75,66,73,68,75,74,75,66,75,74] : List Nat)
private def lb_200_0 : List Nat := [76,40,58,40,36,40,59,39,81,68,36,99,107,55,114,37,49,61,38,65,74,65,72,71,74,71,77,66,71,66,72,66,65,99,77,70,81,71,48,71,48,70,70,70,81,70,70,70,70,76,66,99,110,55,114,37,49,70,70,70]
private def lb_200_1 : List Nat := [73,65,74,65,72,71,74,73,71,76,66,73,65]
private def lf_200 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,88,41,50,50,43,89,118,50,58,63,55,41,47,124] : List Nat) (List.append lb_200_0 lb_200_1)
private def lb_201_0 : List Nat := [73,55,114,37,49,99,90,73,55,114,37,49,99,67,55,115,55,114,99,67,75,58,38,57,116,57,115,58,37,72,73,72,68,99,122,107,58,38,57,116,57,115,58,37,72,73,72,68,72,66,72,65,72,66,72,66,72,65,72,66]
private def lb_201_1 : List Nat := [75,58,38,57,116,58,115,57,115,58,37,99,122,107,57,115,58,37,72,73,72,68,72,66,72,65,72,66,58,59,72,73,72,68,99,122,107,58,38,57,116,58,115,57,115,58,37,58,59,72,73,72,68,72,66,72,65,72,66,72]
private def lb_201_2 : List Nat := [66,72,65,72,66,99,74,99,107,55,114,37,49,40,36,65,74,65,72,71,74,99,107,37,48,37,49,39,81,65,74,65,72,65,72,37,60,99,90,67,55,115,56,36,64,60,55,114,55,103,76,58,38,57,116,59,48,57,115,58]
private def lb_201_3 : List Nat := [37,99,122,108,57,115,58,37,58,37,72,75,72,68,72,66,72,65,72,66,58,37,58,37,72,75,72,68,99,122,108,58,38,57,116,59,48,57,115,58,37,58,37,58,37,72,75,72,68,72,66,72,65,72,66,72,66,72,65,72]
private def lb_201_4 : List Nat := [66,99,107,55,114,37,49,65,74,65,72,71,74,99,122,107,37,48,37,49,39,81,37,49,65,74,65,72,71,74,65,75,65,74,65,72,71,74,99,75,61,103,61,114,61,36,61,69,61,103,99,108,52,69,52,69,70,66,73,71]
private def lb_201_5 : List Nat := [71,74,73,71,73,71,73,65,99,73,99,90,67,55,115,99,107,55,114,37,49,36,115,65,74,65,72,71,74,65,72,64,60,56,36,55,114,67,90,69,64,60,37,47,99,122,107,55,114,37,49,55,49,36,115,36,115,65,74,65]
private def lb_201_6 : List Nat := [72,71,74,71,68,37,60,37,49,36,114,36,114,69,90,75,55,114,37,49,99,90,76,58,38,57,116,58,115,57,115,58,37,99,122,108,57,115,58,37,58,37,58,59,58,59,72,73,72,68,72,66,72,65,72,66,58,37,58,37]
private def lb_201_7 : List Nat := [99,35,38,57,58,59,58,59,72,73,72,68,99,33,38,57,36,44,63,45,83,51,54,123,39,71,56,53,72,66,72,65,72,66,36,115,36,115,55,49,55,49,65,74,65,72,71,74,99,80,40,58,40,36,40,59,39,81,40,36]
private def lb_201_8 : List Nat := [40,36,39,81,39,81,66,74,66,71,66,72,66,65,99,81,83,37,83,93,83,93,82,115,83,37,82,115,82,115,68,47,68,47,67,91,67,91,80,66,99,114,55,114,37,49,36,115,36,115,55,49,55,49,70,75,65,74,65,72]
private def lb_201_9 : List Nat := [71,74,75,71,80,66,75,65,65,74,71,74,99,70,61,104,61,103,61,114,61,36,70,75,99,90,67,55,115,55,103,64,60,56,36,55,114,56,36,56,36,78,58,38,57,116,58,115,57,115,58,37,99,122,110,57,115,58,37,58]
private def lb_201_10 : List Nat := [37,59,48,59,48,72,73,72,68,72,66,72,65,72,66,58,37,58,37,59,48,59,48,72,73,72,68,99,122,110,58,38,57,116,58,115,57,115,58,37,58,37,58,37,59,48,59,48,72,73,72,68,72,66,72,65,72,66,72,66]
private def lb_201_11 : List Nat := [72,65,72,66,40,58,40,59,99,76,68,48,67,93,68,37,68,37,67,59,67,93,67,59,99,122,108,68,48,68,37,67,59,67,93,75,66,75,68,75,74,75,66,75,74,99,35,38,58,75,66,75,68,75,74,75,66,75,74,99]
private def lb_201_12 : List Nat := [33,38,58,36,44,63,45,83,51,54,123,39,67,105,51,99,35,38,59,98,76,74,71,66,71,66,72,66,65,99,33,38,59,36,44,63,45,83,51,54,123,41,63,56,100,99,73,65,74,65,72,71,74,99,35,38,60,65,74,65]
private def lb_201_13 : List Nat := [72,71,74,99,73,99,33,38,60,36,44,63,45,83,51,54,123,64,65,74,65,72,71,74]
private def lf_201 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,122,112,43,50,116,50,58,63,124,65,72,66,67,66,68,66,69,66,70,66,72,67,68,67,71,68,71,68,72,69,71,69,72,70,71,70,72,72,73] : List Nat) (List.append (List.append (List.append lb_201_0 (List.append lb_201_1 lb_201_2)) (List.append (List.append lb_201_3 lb_201_4) (List.append lb_201_5 lb_201_6))) (List.append (List.append lb_201_7 (List.append lb_201_8 lb_201_9)) (List.append (List.append lb_201_10 lb_201_11) (List.append lb_201_12 lb_201_13))))
private def lf_202 : LTree := LTree.leaf ([80,36,43,100,36,82,54,38,107,54,41,49,120,41,88,91,43,98,60,46,56,46,48,57,63,52,98,98,62,44,112,124] : List Nat) ([122,108,58,38,57,116,57,115,58,37,58,59,58,59,57,115,58,115,58,115,72,68,72,68,72,65,72,66,72,65] : List Nat)
private def lf_203 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,43,89,64,43,105,121,48,72,96,52,98,98,59,97,113,124] : List Nat) ([76,37,47,37,49,74,71,65,71,65,66,99,77,76,93,77,104,77,104,76,93,76,93,76,93,78,75,78,68,68,71,68,66,99,110,73,81,74,93,74,93,73,81,73,81,73,81,77,76,77,68,68,71,68,66,68,77] : List Nat)
private def lf_204 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,89,41,50,55,43,98,60,48,57,63,52,98,100,57,77,100,124] : List Nat) ([90,75,64,60,37,47,37,71,37,49,37,38,74,71,65,71,99,109,37,47,37,71,37,49,74,71,65,71,65,76,65,76,99,109,68,47,68,36,67,69,68,91,67,69,67,69,67,69,68,72,75,65,75,74,68,66] : List Nat)
private def lb_205_0 : List Nat := [77,37,47,37,71,37,49,74,71,65,71,65,76,99,78,79,104,80,115,46,103,79,104,79,104,79,104,79,104,79,75,79,68,68,71,68,66,99,111,76,93,77,104,46,103,76,93,76,93,76,93,76,93,78,77,78,68,68,71,68]
private def lb_205_1 : List Nat := [66,68,78]
private def lf_205 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,50,55,43,98,38,45,106,125,50,58,63,55,49,45,59,105,85,124] : List Nat) (List.append lb_205_0 lb_205_1)
private def lf_206 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,89,41,50,55,43,98,60,48,72,96,52,98,100,57,65,103,124] : List Nat) ([122,107,37,71,37,69,64,48,64,48,37,38,74,71,65,71,65,76,65,76] : List Nat)
private def lf_207 : LTree := LTree.leaf ([79,36,43,100,36,82,54,38,107,54,39,56,96,41,50,55,43,98,60,48,72,96,52,98,100,57,88,107,124] : List Nat) ([107,55,115,45,81,56,48,45,81,66,74,71,76,66,76] : List Nat)
private def lh_208_0 : List Nat := [77,36,43,100,36,82,76,38,122,89,41,50,55,43,98,60,50,58,63,55,53,125,124,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,71,67,73,68,69,68,70,68,71,68,72,68,73,69,71,69,72,70,71,70]
private def lh_208_1 : List Nat := [72,70,73,71,73,72,73,73,74,73,75]
private def lb_208_0 : List Nat := [76,55,114,99,90,69,40,58,40,36,39,81,71,47,40,59,90,69,40,58,40,36,39,81,71,47,40,59,90,75,99,90,74,68,36,37,71,37,38,67,69,67,69,37,36,37,36,99,122,107,55,115,45,81,45,81,55,104,55,104]
private def lb_208_1 : List Nat := [66,74,71,76,71,73,71,65,65,76,65,73,99,107,58,37,58,37,58,115,58,115,72,68,65,71,72,66,72,66,72,66,37,71,37,38,64,48,99,122,107,37,71,37,38,64,48,64,48,37,36,37,36,74,71,65,71,65,76,65]
private def lb_208_2 : List Nat := [73,64,48,37,36,37,36,74,71,65,71,99,122,107,46,47,37,71,37,38,64,48,64,48,37,36,37,36,74,71,65,71,65,76,65,73,65,76,65,73,99,90,75,64,60,37,47,37,71,99,35,38,64,37,49,37,38,74,71,65]
private def lb_208_3 : List Nat := [71,99,75,74,71,65,71,65,76,99,35,38,65,65,76,99,75,74,71,65,71,99,33,38,65,36,44,63,45,83,51,54,123,39,66,93,63,65,76,37,49,65,74,65,72,99,74,99,90,75,64,114,37,71,37,69,64,114,36,114]
private def lb_208_4 : List Nat := [64,114,37,38,74,72,65,71,99,122,107,37,71,37,69,64,114,64,114,37,38,74,72,65,71,65,76,65,76,65,76,65,76,37,71,37,69,99,35,38,66,37,38,99,75,99,35,38,67,37,47,37,71,37,69,37,38,74,71,65]
private def lb_208_5 : List Nat := [71,99,122,107,37,47,37,71,37,69,64,48,64,48,37,38,74,71,65,71,65,76,65,76,65,76,65,76,99,33,38,66,36,44,63,45,83,51,54,123,118,65,80,75,65,76,65,76]
private def lf_208 : LTree := LTree.leaf (List.append lh_208_0 lh_208_1) (List.append (List.append lb_208_0 (List.append lb_208_1 lb_208_2)) (List.append lb_208_3 (List.append lb_208_4 lb_208_5)))
private def lf_209 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,43,89,64,45,106,96,46,48,98,50,58,63,55,49,44,124] : List Nat) ([122,107,37,38,36,80,64,48,37,38,37,69,74,71,65,71,65,73,65,73] : List Nat)
private def lb_210_0 : List Nat := [77,99,109,61,103,61,114,76,66,73,71,71,73,66,76,61,103,61,114,61,36,61,38,61,69,61,103,61,36,76,66,73,78,73,71,73,71,99,122,109,48,93,61,103,61,114,61,36,61,38,61,69,61,103,61,36,76,66,73,78]
private def lb_210_1 : List Nat := [73,71,73,71,73,65,73,65]
private def lf_210 : LTree := LTree.leaf ([79,36,43,100,36,82,57,38,107,54,41,50,55,43,98,60,46,40,101,48,80,67,52,98,100,62,52,83,124] : List Nat) (List.append lb_210_0 lb_210_1)
private def lf_211 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,93,41,50,55,43,98,60,46,40,101,48,80,67,52,98,100,57,65,104,66,108,96,124] : List Nat) ([122,107,37,91,37,69,37,91,37,38,37,69,36,80,37,69,74,71,65,71,65,73,65,79] : List Nat)
private def lf_212 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,112,43,89,64,45,106,96,46,48,100,48,87,110,50,58,63,55,49,100,64,80,60,124] : List Nat) ([109,52,91,61,103,61,114,52,91,61,69,61,103,61,36,76,66,70,76,73,71,73,71,70,76] : List Nat)
private def lh_213_0 : List Nat := [79,36,43,100,36,82,76,38,122,112,43,89,64,45,106,96,46,48,100,50,58,63,55,49,100,124,65,69,65,72,65,73,65,76,66,67,66,68,66,69,66,70,66,72,66,76,67,68,67,69,67,71,67,73,67,76,68,69,68,70]
private def lh_213_1 : List Nat := [68,71,68,72,68,73,68,76,69,70,69,71,69,72,69,74,69,75,70,71,70,72,70,73,70,76,71,73,71,76,72,73,72,76,73,74,73,75,74,76,75,76,76,77]
private def lb_213_0 : List Nat := [78,99,35,38,70,49,58,49,58,99,77,61,105,61,103,61,114,61,103,99,109,61,69,61,36,73,71,73,71,65,73,73,71,61,69,61,103,61,36,73,78,73,78,73,71,73,71,99,122,109,61,105,61,103,61,114,61,103,48,93]
private def lb_213_1 : List Nat := [61,69,61,103,61,36,73,78,73,78,73,71,73,71,73,71,73,71,48,80,48,80,48,80,69,66,99,90,74,99,90,75,64,114,37,91,37,69,37,91,36,114,37,38,37,69,36,80,37,69,74,72,65,71,99,122,107,37,91,37]
private def lb_213_2 : List Nat := [69,37,91,37,38,37,69,36,80,37,69,74,72,65,71,65,73,65,79,65,73,65,79,37,91,37,69,37,91,99,35,38,71,37,38,37,69,36,80,37,69,99,75,99,122,107,55,115,40,83,40,82,45,81,40,83,45,81,66,74]
private def lb_213_3 : List Nat := [66,78,66,76,37,47,37,69,37,69,37,69,74,71,65,71,99,122,107,37,47,37,91,37,69,37,91,37,38,37,69,36,80,37,69,74,71,65,71,65,73,65,79,65,73,65,79,99,33,38,71,36,44,63,45,83,51,54,125,81]
private def lb_213_4 : List Nat := [64,73,37,65,73,65,79,73,71,69,66,99,70,70,80,71,48,70,70,70,70,99,109,77,93,61,103,61,114,77,93,61,69,61,103,61,36,76,66,78,69,73,71,73,71,79,76,73,78,79,77,93,99,90,77,62,105,61,103,61]
private def lb_213_5 : List Nat := [114,72,48,62,105,61,69,61,103,61,36,99,122,109,61,103,61,114,61,69,61,103,61,36,76,66,73,71,73,71,70,76,62,91,76,66,73,78,73,71,73,71,99,122,109,62,105,61,103,61,114,72,48,62,105,61,69,61,103,61]
private def lb_213_6 : List Nat := [36,50,47,62,91,76,66,73,78,73,71,73,71,73,79,73,79,71,48,76,104,77,93,76,104,70,70,70,70,99,35,38,72,78,73,78,69,99,77,99,122,109,61,103,61,114,40,82,39,70,40,105,40,105,76,66,73,71,71,73]
private def lb_213_7 : List Nat := [66,76,61,103,61,114,99,122,109,37,69,61,69,61,36,37,69,62,105,61,114,73,71,73,71,65,73,73,78,61,69,61,103,61,36,62,105,61,114,76,66,97,73,78,79,67,74,65,73,71,73,71,99,122,109,48,93,61,103,61]
private def lb_213_8 : List Nat := [114,50,47,48,93,61,69,61,103,61,36,50,47,62,105,61,114,76,66,97,73,78,79,67,74,65,73,71,73,71,73,78,73,78,76,66,99,33,38,72,36,44,63,45,83,51,54,123,39,73,79,108]
private def lf_213 : LTree := LTree.leaf (List.append lh_213_0 lh_213_1) (List.append (List.append (List.append lb_213_0 lb_213_1) (List.append lb_213_2 lb_213_3)) (List.append (List.append lb_213_4 lb_213_5) (List.append lb_213_6 (List.append lb_213_7 lb_213_8))))
private def lb_214_0 : List Nat := [90,73,55,114,99,75,99,74,68,36,67,69,67,69,99,107,55,115,40,59,40,59,66,74,71,74,71,74,99,107,55,115,45,81,45,81,66,74,65,66,65,66,71,65,65,66,65,66,99,107,58,37,58,37,57,116,72,68,65,71]
private def lb_214_1 : List Nat := [72,66,72,66,72,66,64,59,64,59,64,48,99,122,107,64,59,64,59,64,48,74,71,65,71,65,66,65,66,74,71,65,71,99,122,107,46,47,64,59,64,59,64,48,74,71,65,71,65,66,65,66,65,66,65,66,99,75,99,90]
private def lb_214_2 : List Nat := [67,55,114,99,107,55,115,40,59,40,38,66,74,71,74,66,72,64,47,56,37,55,115,67,90,69,64,47,40,58,99,122,107,55,115,40,59,55,105,40,38,40,38,66,74,71,74,68,73,40,70,40,59,40,36,40,36,69,90,75]
private def lb_214_3 : List Nat := [55,115,40,59,99,90,76,58,38,57,116,57,115,58,37,58,59,99,122,108,58,37,58,59,57,115,58,115,58,115,72,68,72,68,72,65,72,66,72,65,58,59,57,115,99,35,38,62,58,115,58,115,72,68,72,68,99,33,38,62]
private def lb_214_4 : List Nat := [36,44,63,45,83,51,54,123,39,71,56,53,72,65,72,66,72,65,40,38,40,38,55,105,55,105,66,74,71,74,99,80,37,47,37,49,37,38,36,114,36,114,36,114,37,37,37,37,65,74,65,71,65,74,99,81,82,115,83,93]
private def lb_214_5 : List Nat := [83,37,82,115,83,37,83,59,83,37,68,47,68,47,68,58,68,58,99,114,55,115,40,59,40,38,40,38,55,105,55,105,70,75,66,74,71,74,80,65,75,71,99,114,37,47,37,49,68,36,36,114,36,114,37,38,37,38,74,71]
private def lb_214_6 : List Nat := [65,71,70,75,65,66,75,66,37,47,37,49,99,75,99,90,67,55,114,55,114,64,50,55,48,76,58,38,57,116,58,115,58,37,58,59,99,122,108,58,37,58,59,72,73,72,68,72,66,72,66,72,68,58,59,58,59,72,73,72]
private def lb_214_7 : List Nat := [68,99,122,108,58,38,57,116,58,115,58,37,58,59,58,59,58,59,72,73,72,68,72,66,72,66,72,68,72,66,72,66,72,68,74,71,65,71,99,108,37,47,37,49,74,71,65,71,65,66,65,66,99,108,68,47,68,36,67,69]
private def lb_214_8 : List Nat := [68,58,67,69,68,36,68,72,75,65,75,74,75,74,99,75,74,71,65,71,65,66,99,76,46,48,46,47,45,80,45,81,68,72,68,72,68,71,68,66,99,77,71,59,70,70,71,81,71,81,70,70,70,70,70,70,76,74,76,68]
private def lb_214_9 : List Nat := [76,74,99,110,68,37,37,47,37,49,74,71,65,71,70,75,65,66,76,74,74,71,65,71,99,75,74,71,65,71,65,66,99,35,38,63,65,66,99,75,74,71,65,71,99,33,38,63,36,44,63,45,83,51,54,123,40,63,56,100]
private def lb_214_10 : List Nat := [65,66,37,49,99,35,38,68,65,74,65,72,99,90,69,40,58,40,36,99,76,61,103,61,114,61,69,61,103,61,36,99,109,49,59,49,59,69,66,73,71,66,76,73,71,73,71,39,81,61,103,40,59,76,61,103,61,114,99,74]
private def lb_214_11 : List Nat := [99,90,75,64,114,37,38,36,80,64,114,36,114,37,38,37,69,74,72,65,71,99,122,107,37,38,36,80,64,114,37,38,37,69,74,72,65,71,65,73,65,73,65,73,65,73,36,80,99,35,38,69,37,38,37,69,99,75,99,122]
private def lb_214_12 : List Nat := [107,55,115,45,81,55,59,45,81,56,48,66,74,71,73,66,69,37,47,36,80,37,38,37,69,74,71,65,71,99,122,107,37,47,37,38,36,80,64,48,37,38,37,69,74,71,65,71,65,73,65,73,65,73,65,73,99,33,38,69]
private def lb_214_13 : List Nat := [36,44,63,45,83,51,54,123,118,65,80,75,65,73,65,73,61,69,61,103,61,36,99,78,49,58,49,58,99,35,38,70,69,66,73,71,99,77,99,109,61,103,61,114,40,105,76,66,73,71,71,73,73,78,61,103,61,114,62,91]
private def lb_214_14 : List Nat := [61,38,61,69,61,103,61,36,61,36,76,66,73,78,73,71,73,71,99,122,109,48,93,61,103,61,114,62,91,61,38,61,69,61,103,61,36,61,36,76,66,73,78,73,71,73,71,73,78,73,78,73,71,73,71,99,35,38,73,99]
private def lb_214_15 : List Nat := [90,75,99,74,68,36,67,69,37,38,67,69,99,107,55,115,45,81,37,38,45,81,66,74,65,66,71,73,71,65,65,66,65,73,99,107,58,37,58,115,58,37,72,68,65,71,72,66,72,66,65,73,64,59,37,38,64,48,99,122]
private def lb_214_16 : List Nat := [107,64,59,37,38,64,48,64,59,74,71,65,71,65,66,65,73,64,59,74,71,65,71,99,122,107,46,47,64,59,37,38,64,48,64,59,74,71,65,71,65,66,65,73,65,66,65,73]
private def lf_214 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,112,43,89,64,45,107,55,52,103,116,124,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,71,67,73,68,69,68,70,68,71,68,72,68,73,69,71,69,72,70,71,70,72,72,73] : List Nat) (List.append (List.append (List.append (List.append lb_214_0 lb_214_1) (List.append lb_214_2 lb_214_3)) (List.append (List.append lb_214_4 lb_214_5) (List.append lb_214_6 lb_214_7))) (List.append (List.append (List.append lb_214_8 lb_214_9) (List.append lb_214_10 lb_214_11)) (List.append (List.append lb_214_12 lb_214_13) (List.append lb_214_14 (List.append lb_214_15 lb_214_16)))))
private def lb_215_0 : List Nat := [75,64,60,37,47,37,38,99,33,38,64,36,44,63,45,83,51,61,106,52,37,71,37,49,74,71,65,71,99,75,74,71,65,71,65,73,99,33,38,65,36,44,63,45,83,51,61,106,52,64,76,59,65,73,99,75,74,71,65,71]
private def lb_215_1 : List Nat := [99,33,38,65,36,44,63,45,83,51,61,106,52,66,93,63,65,73]
private def lf_215 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,89,41,50,55,43,98,63,50,58,63,54,122,75,124] : List Nat) (List.append lb_215_0 lb_215_1)
private def lf_216 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,48,72,96,52,98,98,55,49,99,124] : List Nat) ([90,75,64,60,37,47,37,69,37,69,37,71,37,49,37,38,74,71,65,71,99,122,107,37,47,37,69,37,69,37,49,37,38,74,71,65,71,65,76,65,76,65,76,65,76] : List Nat)
private def lf_217 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,50,55,43,98,57,46,48,73,50,58,63,54,122,75,62,40,114,124] : List Nat) ([78,73,93,74,59,74,59,73,93,73,81,73,81,73,81,77,66,99,111,55,114,37,49,69,76,65,74,65,72,73,77,76,71,77,66] : List Nat)
private def lf_218 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,122,89,41,49,125,41,120,67,43,98,64,46,56,46,48,80,51,50,58,63,54,122,75,60,55,58,64,73,54,124] : List Nat) ([122,112,58,38,57,116,58,115,59,59,59,49,58,37,57,115,58,37,58,37,59,59,97,72,65,73,68,82,78,77,58,59,72,73,72,68,72,66,97,72,65,73,68,82,78,97,67,71,68,73,76,69] : List Nat)
private def lb_219_0 : List Nat := [90,75,64,60,37,47,37,69,37,80,37,71,37,49,37,38,37,69,37,80,36,114,36,114,74,71,65,71,99,90,75,37,47,37,69,37,80,37,49,37,38,37,69,37,80,36,114,36,114,74,71,65,71,65,76,99,90,79,73,93]
private def lb_219_1 : List Nat := [97,77,70,75,68,71,74,73,74,59,74,59,73,93,73,81,97,77,70,75,68,72,65,66,73,81,73,81,97,77,70,75,65,76,74,72,97,77,70,75,65,76,74,72,73,81,99,122,111,73,93,53,47,74,59,73,93,73,81,53]
private def lb_219_2 : List Nat := [47,73,81,73,81,68,47,68,47,77,66,78,76,75,74,77,66,97,75,68,66,72,73,77,77,66,78,76,97,77,70,75,65,76,74,77,66,99,122,111,73,93,49,115,74,59,74,59,73,93,73,81,49,115,73,81,73,81,97,77]
private def lb_219_3 : List Nat := [70,75,65,76,74,72,97,77,70,75,65,76,74,72,73,81,97,69,77,66,74,71,68,82,77,66,78,76,97,77,70,75,65,76,74,77,66,97,77,66,74,71,68,75,97,77,66,74,71,68,75,65,76,99,90,80,58,38,57,116]
private def lb_219_4 : List Nat := [58,115,59,59,59,49,99,122,112,59,59,59,49,57,115,58,37,58,37,59,59,56,59,58,59,72,73,72,68,72,66,71,76,74,75,58,37,57,115,58,37,58,37,59,59,97,72,65,73,68,82,78,77,99,35,38,78,58,59,72]
private def lb_219_5 : List Nat := [73,72,68,99,33,38,78,36,44,63,45,83,51,54,123,39,64,72,116,78,73,67,72,66,97,72,65,73,68,82,78,99,122,112,58,38,57,116,58,115,59,59,59,49,52,37,58,37,57,115,58,37,58,37,97,72,65,73,68,82]
private def lb_219_6 : List Nat := [78,77,97,70,69,76,73,68,71,72,72,73,72,68,97,70,69,76,73,68,71,72,66,97,72,65,73,68,82,78]
private def lf_219 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,89,41,49,125,41,120,67,43,98,64,46,56,46,48,80,67,52,98,98,55,49,99,64,76,59,124] : List Nat) (List.append (List.append lb_219_0 (List.append lb_219_1 lb_219_2)) (List.append (List.append lb_219_3 lb_219_4) (List.append lb_219_5 lb_219_6)))
private def lf_220 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,46,56,46,48,80,67,52,98,98,55,49,99,64,76,59,124] : List Nat) ([90,67,56,47,56,59,64,60,56,47,55,115,55,114,55,103,56,47,56,59,90,67,56,47,56,59,64,60,56,47,55,115,55,114,55,103,56,47,56,59,35,38,79] : List Nat)
private def lf_221 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,89,39,87,91,43,89,64,46,48,73,46,64,40,50,58,63,54,122,75,62,40,114,66,116,67,124] : List Nat) ([112,55,114,55,49,37,49,69,76,65,74,65,72,71,68] : List Nat)
private def lf_222 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,122,89,39,87,91,43,89,64,44,55,72,46,56,46,48,112,43,52,98,98,55,49,76,60,55,58,64,72,89,124] : List Nat) ([122,112,55,114,37,59,37,49,37,49,56,103,69,76,65,74,65,72,65,75] : List Nat)
private def lf_223 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,89,39,87,91,43,89,64,46,48,73,46,64,46,50,58,63,54,122,75,60,47,86,64,72,89,124] : List Nat) ([122,112,55,114,56,36,37,49,55,49,69,76,65,74,65,72,65,75] : List Nat)
private def lb_224_0 : List Nat := [90,75,64,60,37,47,37,69,37,71,37,49,37,38,37,80,37,80,74,71,65,71,99,122,112,68,47,68,47,68,36,68,58,67,69,67,69,67,69,73,81,69,76,75,65,75,74,77,66,97,69,76,73,72,65,81,65,76,99,112]
private def lb_224_1 : List Nat := [68,47,68,47,68,36,68,58,67,69,67,69,67,69,69,76,75,65,75,74,77,66,97,69,76,73,72,65,75]
private def lf_224 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,46,56,46,48,57,45,50,58,63,54,122,75,62,40,114,66,116,67,124] : List Nat) (List.append lb_224_0 lb_224_1)
private def lh_225_0 : List Nat := [79,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,46,56,91,52,98,98,55,49,99,64,76,59,124,65,72,65,73,65,76,65,77,66,67,66,68,66,69,66,70,66,72,66,77,67,68,67,71,67,73,67,76,67,77,68]
private def lh_225_1 : List Nat := [69,68,70,68,71,68,72,68,73,68,76,68,77,69,71,69,72,69,73,69,76,70,71,70,72,70,73,70,76,70,77,71,73,71,76,71,77,72,73,72,76,72,77,73,75,73,77,74,76,74,77,75,76,75,77]
private def lb_225_0 : List Nat := [90,69,71,80,71,47,71,58,99,35,38,77,71,80,70,103,71,47,70,69,78,73,93,74,59,74,59,99,35,38,80,73,93,73,81,73,81,73,81,77,66,99,90,75,64,60,37,47,37,69,99,35,38,81,37,71,37,91,37,91]
private def lb_225_1 : List Nat := [37,69,37,80,37,80,74,71,65,71,99,75,74,71,65,71,65,76,99,35,38,82,65,76,99,35,38,83,76,71,77,66,99,90,75,64,60,37,47,37,69,99,35,38,84,37,71,37,49,37,38,37,69,37,80,37,80,74,71,65]
private def lb_225_2 : List Nat := [71,99,107,74,71,65,71,65,76,97,68,66,72,73,77,78,65,76,99,107,74,71,65,71,97,70,78,77,66,74,71,65,76]
private def lf_225 : LTree := LTree.leaf (List.append lh_225_0 lh_225_1) (List.append lb_225_0 (List.append lb_225_1 lb_225_2))
private def lf_226 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,122,89,41,49,123,41,112,96,43,98,42,46,48,100,48,112,43,52,98,98,55,49,76,60,55,58,64,72,116,124] : List Nat) ([122,111,58,38,57,116,58,115,59,59,59,49,58,37,58,59,58,37,58,37,59,59,58,59,58,59,72,73,72,68,72,66,97,72,65,73,68,82,78,97,67,71,66,73,68,75] : List Nat)
private def lb_227_0 : List Nat := [90,79,58,38,57,116,58,115,59,59,59,49,99,122,111,59,59,59,49,58,59,58,37,58,37,59,59,58,59,58,59,72,73,72,68,72,66,71,76,74,75,58,37,58,59,58,37,58,37,59,59,99,35,38,86,58,59,58,59,72]
private def lb_227_1 : List Nat := [73,72,68,99,33,38,86,36,44,63,45,83,51,54,123,39,64,72,119,73,114,116,72,66,97,72,65,73,68,82,78,99,122,111,58,38,57,116,58,115,59,59,59,49,52,37,58,37,58,59,58,37,58,37,97,70,75,68,71,76]
private def lb_227_2 : List Nat := [74,72,58,59,72,73,72,68,97,70,75,68,71,76,74,72,66,97,72,65,73,68,82,78]
private def lf_227 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,122,89,41,49,123,41,112,96,43,98,42,46,48,100,48,112,43,52,98,98,55,49,76,60,55,58,64,76,59,124] : List Nat) (List.append lb_227_0 (List.append lb_227_1 lb_227_2))
private def lb_228_0 : List Nat := [90,67,56,47,56,59,64,60,56,47,55,115,55,114,55,103,56,47,90,67,56,47,56,59,64,60,56,47,55,115,55,114,55,103,56,47,90,75,64,60,37,47,37,69,37,80,37,71,37,49,37,38,37,69,36,114,36,114,74,71]
private def lb_228_1 : List Nat := [65,71,99,90,75,37,47,37,69,37,80,37,49,37,38,37,69,36,114,36,114,74,71,65,71,65,76,99,35,38,87,65,76,99,90,75,64,60,37,47,37,69,37,80,37,71,37,49,37,38,36,114,36,114,74,71,65,71,99,33]
private def lb_228_2 : List Nat := [38,87,36,44,63,45,83,51,54,123,39,64,72,116,76,41,120,65,76]
private def lf_228 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,48,80,67,52,98,98,55,49,99,64,76,59,124] : List Nat) (List.append lb_228_0 (List.append lb_228_1 lb_228_2))
private def lb_229_0 : List Nat := [77,37,47,37,47,74,71,65,71,65,73,99,78,79,104,80,115,80,115,79,104,79,104,79,104,80,115,79,75,79,68,68,71,68,73,99,111,76,93,77,104,77,104,76,93,76,93,76,93,77,104,78,77,78,68,68,71,68,73,68]
private def lb_229_1 : List Nat := [78]
private def lf_229 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,43,89,64,43,113,96,48,80,67,52,98,98,55,49,45,59,105,85,124] : List Nat) (List.append lb_229_0 lb_229_1)
private def lb_230_0 : List Nat := [90,69,61,104,61,103,61,114,99,109,71,59,71,48,71,48,70,104,70,70,70,70,76,66,73,68,76,74,76,66,61,37,61,69,61,36,77,71,59,71,48,71,48,99,90,75,99,122,107,55,115,46,104,39,94,40,59,46,104,40]
private def lb_230_1 : List Nat := [94,66,74,66,76,66,76,37,47,37,69,37,69,99,122,107,37,69,37,69,37,69,37,69,74,71,65,71,65,73,74,76,37,49,37,69,37,69,74,71,65,71,99,122,107,37,47,37,69,37,69,37,49,37,69,37,69,74,71,65]
private def lb_230_2 : List Nat := [71,65,73,74,76,65,73,74,76,70,104,70,70,70,70,76,66,73,68,76,74,76,66,99,79,48,91,70,104,49,91,48,91,48,91,48,91,70,70,49,91,69,73,99,90,75,99,122,107,55,115,40,95,40,94,40,59,46,104,40]
private def lb_230_3 : List Nat := [94,39,94,66,74,66,76,71,80,37,47,37,69,37,116,99,122,107,37,69,37,116,37,69,37,69,37,69,64,48,74,71,65,71,65,73,65,80,37,103,37,69,37,69,37,69,64,48,74,71,65,71,99,122,107,37,47,37,69,37]
private def lb_230_4 : List Nat := [116,37,103,37,69,37,69,37,69,64,48,74,71,65,71,65,73,65,80,65,73,65,80,76,74,69,73,99,78,71,59,70,104,71,48,71,48,99,122,110,71,59,70,104,71,48,71,48,70,104,70,70,70,70,70,70,76,66,79,76]
private def lb_230_5 : List Nat := [76,74,76,66,80,77,76,79,70,104,70,70,70,70,70,70,99,122,110,71,59,70,104,71,48,71,48,70,104,70,70,70,70,70,70,76,66,79,76,76,74,76,66,70,77,76,66,99,122,110,70,104,71,48,71,48,40,94,70,70]
private def lb_230_6 : List Nat := [70,70,70,70,40,94,76,66,76,74,76,66,66,76,76,79,76,74,76,66,99,122,110,71,59,70,104,71,48,71,48,50,58,70,104,70,70,70,70,70,70,50,58,76,66,69,76,76,74,76,66,76,79,76,79]
private def lf_230 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,43,89,64,46,40,101,50,58,63,54,122,75,62,44,112,124] : List Nat) (List.append (List.append lb_230_0 (List.append lb_230_1 lb_230_2)) (List.append (List.append lb_230_3 lb_230_4) (List.append lb_230_5 lb_230_6)))
private def lh_231_0 : List Nat := [79,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,46,56,91,52,98,100,55,56,106,64,76,59,124,65,72,65,73,65,76,65,77,66,67,66,68,66,69,66,70,66,72,66,77,67,68,67,71,67,73,67,76,67,77,68]
private def lh_231_1 : List Nat := [69,68,70,68,71,68,72,68,73,68,76,68,77,69,71,69,72,69,73,69,76,70,71,70,72,70,73,70,76,70,77,71,73,71,76,71,77,72,73,72,76,72,77,73,74,73,75,74,77,75,77,76,77]
private def lb_231_0 : List Nat := [90,69,62,47,61,103,61,114,99,33,38,77,36,44,63,45,83,51,61,106,52,64,76,59,62,47,61,69,61,103,61,36,78,73,93,74,59,74,59,99,33,38,80,36,44,63,45,83,51,61,106,52,64,73,37,73,93,73,81,73]
private def lb_231_1 : List Nat := [81,73,81,77,66,99,90,75,64,60,37,47,37,80,99,33,38,81,36,44,63,45,83,51,61,106,52,64,72,116,37,91,37,38,37,91,37,80,37,80,37,80,74,71,65,71,99,75,74,71,65,71,65,73,99,33,38,82,36,44]
private def lb_231_2 : List Nat := [63,45,83,51,61,106,52,64,72,116,73,114,116,65,73,99,33,38,83,36,44,63,45,83,51,61,106,52,64,72,116,74,87,67,73,71,77,66,99,90,75,64,60,37,47,37,80,99,33,38,84,36,44,63,45,83,51,61,106,52]
private def lb_231_3 : List Nat := [64,72,116,37,49,37,38,37,71,37,80,37,80,37,80,74,71,65,71,99,107,74,71,65,71,65,73,97,68,66,72,76,77,78,65,73,99,107,74,71,65,71,97,70,78,77,66,74,71,65,73]
private def lf_231 : LTree := LTree.leaf (List.append lh_231_0 lh_231_1) (List.append (List.append lb_231_0 lb_231_1) (List.append lb_231_2 lb_231_3))
private def lf_232 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,46,56,46,48,72,96,52,98,100,55,57,71,66,108,96,124] : List Nat) ([111,73,94,74,60,74,60,73,94,73,82,73,82,73,82,77,66,69,73,76,71,77,66,78,73] : List Nat)
private def lb_233_0 : List Nat := [79,74,114,74,60,74,60,74,114,73,82,73,82,73,82,99,90,69,51,104,61,103,51,104,51,104,51,104,61,103,61,36,80,74,115,74,115,74,60,74,60,74,115,73,82,73,82,73,82,76,105,74,116,77,66,77,79,97,77,79]
private def lb_233_1 : List Nat := [76,66,65,74,77,66,99,122,112,74,115,74,115,74,60,74,60,74,115,73,82,73,82,73,82,77,66,77,79,97,77,79,76,66,65,74,77,66,77,76,77,76,77,66,77,78,76,71,77,66,76,73]
private def lf_233 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,46,56,70,48,88,39,52,98,100,55,57,71,66,108,96,124] : List Nat) (List.append lb_233_0 lb_233_1)
private def lf_234 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,46,56,70,50,58,63,55,48,109,62,52,83,124] : List Nat) ([78,74,60,74,60,73,82,73,82,73,82,77,66,66,71,77,66,99,35,38,93,99,35,38,94] : List Nat)
private def lf_235 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,46,56,46,48,96,100,52,98,100,55,57,71,64,80,61,124] : List Nat) ([111,73,93,74,59,74,59,75,48,73,93,73,81,73,81,73,81,77,66,69,76,73,71,77,66,73,78] : List Nat)
private def lf_236 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,46,56,46,50,58,63,55,48,109,62,48,86,124] : List Nat) ([78,74,59,74,59,99,33,38,93,36,44,63,45,83,51,61,106,52,66,89,41,73,81,73,81,73,81,77,66,66,71,77,66,66,77,99,35,38,96] : List Nat)
private def lf_237 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,46,56,72,50,58,63,55,48,109,62,48,86,124] : List Nat) ([78,74,59,74,59,99,33,38,94,36,44,63,45,83,51,61,106,52,66,89,41,73,81,73,81,73,81,77,66,66,71,77,66,99,33,38,96,36,44,63,45,83,51,61,106,52,66,89,56,66,77] : List Nat)
private def lf_238 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,48,80,67,52,98,100,55,56,105,62,52,83,124] : List Nat) ([122,107,37,36,37,69,64,48,64,48,37,71,37,38,74,71,65,71,65,73,65,76] : List Nat)
private def lh_239_0 : List Nat := [78,36,43,100,36,82,76,38,122,89,41,50,55,43,98,64,50,58,63,55,48,109,124,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,71,67,73,68,69,68,70,68,71,68,72,68,73,69,71,69,72,69,73,70]
private def lh_239_1 : List Nat := [71,70,72,70,73,71,73,72,73,73,74,73,75]
private def lb_239_0 : List Nat := [76,55,114,99,90,75,99,90,74,68,36,37,36,37,38,67,69,67,69,37,71,99,33,38,67,36,44,63,47,100,55,61,106,52,64,76,59,71,65,65,73,65,73,99,107,58,115,58,37,58,37,58,37,72,68,65,71,72,66,65]
private def lb_239_1 : List Nat := [73,72,66,37,36,37,38,64,48,99,33,38,66,36,44,63,47,100,55,61,106,52,65,80,75,64,48,37,71,74,71,65,71,99,122,107,46,47,37,36,37,38,64,48,64,48,37,71,74,71,65,71,65,73,65,73,65,73,65,73]
private def lb_239_2 : List Nat := [99,77,40,58,40,36,99,33,38,76,36,44,63,45,83,51,61,106,52,65,80,75,39,81,40,59,66,74,66,71,66,72,99,35,38,91,99,33,38,88,36,44,63,45,83,51,61,106,52,64,76,59,37,49,65,74,65,72,99,77]
private def lb_239_3 : List Nat := [77,70,77,70,99,35,38,95,76,93,76,93,76,93,78,66,66,71,78,66,99,35,38,97,99,35,38,98,99,74,99,90,75,64,114,37,36,37,69,64,114,36,114,64,114,37,71,37,38,74,72,65,71,99,122,107,37,36,37,69]
private def lb_239_4 : List Nat := [64,114,64,114,37,71,37,38,74,72,65,71,65,73,65,76,65,73,65,76,37,36,37,69,99,35,38,99,37,71,37,38,99,75,99,107,55,115,55,104,56,48,45,81,45,81,66,74,66,73,66,76,37,47,37,36,37,69,37,71]
private def lb_239_5 : List Nat := [37,38,74,71,65,71,99,122,107,37,47,37,36,37,69,64,48,64,48,37,71,37,38,74,71,65,71,65,73,65,76,65,73,65,76,99,33,38,99,36,44,63,45,83,51,54,125,55,64,76,59,65,73,65,76]
private def lf_239 : LTree := LTree.leaf (List.append lh_239_0 lh_239_1) (List.append (List.append lb_239_0 (List.append lb_239_1 lb_239_2)) (List.append lb_239_3 (List.append lb_239_4 lb_239_5)))
private def lf_240 : LTree := LTree.leaf ([81,36,43,100,36,82,57,38,107,54,39,64,87,43,89,64,46,40,103,46,71,103,50,58,63,55,48,109,57,65,104,124] : List Nat) ([122,107,37,36,37,38,64,48,37,82,37,39,37,69,37,69,65,76,65,71,65,73,65,73] : List Nat)
private def lf_241 : LTree := LTree.leaf ([82,36,43,100,36,82,57,38,107,54,39,64,87,43,89,64,46,40,103,46,71,107,50,58,63,55,48,109,57,65,104,64,100,63,124] : List Nat) ([122,107,37,36,37,80,64,48,37,82,37,39,37,69,37,69,37,38,65,76,65,71,65,73,65,77] : List Nat)
private def lh_242_0 : List Nat := [80,36,43,100,36,82,76,38,122,90,41,50,55,43,98,63,46,56,46,50,58,63,55,48,109,62,52,83,124,65,69,65,72,65,73,65,76,66,67,66,68,66,69,66,70,66,72,66,76,67,68,67,69,67,71,67,73,67,76,68]
private def lh_242_1 : List Nat := [69,68,70,68,71,68,72,68,73,68,76,69,70,69,71,69,72,69,73,69,74,69,75,69,77,70,71,70,72,70,73,70,76,71,73,71,76,72,73,72,76,73,74,73,75,74,76,75,76,76,77]
private def lb_242_0 : List Nat := [78,70,81,71,48,71,48,99,77,55,114,99,79,70,81,71,116,71,48,71,48,70,81,70,70,70,70,70,70,99,122,111,71,48,71,48,70,70,70,70,70,70,76,66,66,71,76,66,66,76,76,66,76,70,99,122,111,70,81,71]
private def lb_242_1 : List Nat := [116,71,48,71,48,70,81,70,70,70,70,42,58,76,66,76,70,76,66,97,67,74,65,66,77,78,76,66,76,66,99,122,111,70,81,71,116,71,48,71,48,70,81,70,70,70,70,70,70,49,81,76,66,76,70,97,69,78,77,66]
private def lb_242_2 : List Nat := [65,74,76,66,76,66,76,66,99,33,38,80,36,44,63,45,83,51,64,40,117,62,49,61,37,49,99,33,38,98,36,44,63,45,83,51,54,123,40,62,56,96,65,74,65,72,99,112,71,48,71,48,70,70,70,70,70,70,40,105]
private def lb_242_3 : List Nat := [76,66,66,71,76,66,66,76,66,76,73,69,70,81,70,70,70,70,70,70,76,66,99,77,55,114,99,112,55,114,70,70,37,49,69,73,65,74,65,72,69,73,99,90,75,64,60,37,47,37,69,99,33,38,81,36,44,63,45,83]
private def lb_242_4 : List Nat := [51,64,40,117,62,49,51,37,91,37,38,37,91,37,69,37,69,37,69,74,71,65,71,99,75,74,71,65,71,65,73,99,33,38,82,36,44,63,45,83,51,64,40,117,62,49,51,73,114,116,65,73,99,33,38,83,36,44,63,45]
private def lb_242_5 : List Nat := [83,51,64,40,117,62,49,51,74,87,67,37,49,40,84,65,74,65,72,66,78,99,112,55,114,50,36,70,70,37,49,69,73,65,74,65,72,76,77,73,71,76,66,99,77,55,114,62,93,99,90,75,64,60,37,47,37,69,99,33]
private def lb_242_6 : List Nat := [38,84,36,44,63,45,83,51,64,40,117,62,49,51,37,49,37,38,37,82,37,69,37,69,37,69,74,71,65,71,99,107,74,71,65,71,65,73,97,68,66,72,77,76,78,65,73,99,107,74,71,65,71,97,70,78,76,66,74,71]
private def lb_242_7 : List Nat := [65,73,37,49,99,33,38,97,36,44,63,45,83,51,54,123,40,62,56,96,99,79,70,81,71,116,71,48,71,48,71,115,70,81,70,70,70,70,70,70,76,66,76,80,99,122,111,70,81,71,116,71,48,71,48,71,115,70,81,70]
private def lb_242_8 : List Nat := [70,70,70,42,58,76,66,76,80,76,66,97,67,74,65,66,77,78,76,77,76,66,99,122,111,70,81,71,116,71,48,71,48,71,115,70,81,70,70,70,70,70,70,49,81,76,66,76,80,97,69,78,77,66,65,74,76,66,76,77]
private def lb_242_9 : List Nat := [76,77,65,74,65,72,99,113,71,48,71,48,40,105,70,70,70,70,70,70,40,105,76,66,66,71,76,66,66,76,73,78,73,78]
private def lf_242 : LTree := LTree.leaf (List.append lh_242_0 lh_242_1) (List.append (List.append (List.append lb_242_0 lb_242_1) (List.append lb_242_2 (List.append lb_242_3 lb_242_4))) (List.append (List.append lb_242_5 lb_242_6) (List.append lb_242_7 (List.append lb_242_8 lb_242_9))))
private def lf_243 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,90,41,50,55,43,98,63,48,80,48,48,96,100,52,98,100,55,56,105,62,48,86,124] : List Nat) ([122,107,37,36,37,69,64,48,37,82,64,48,37,36,37,38,37,103,74,71,65,71,65,73,65,77] : List Nat)
private def lh_244_0 : List Nat := [79,36,43,100,36,82,76,38,122,90,41,50,55,43,98,63,48,80,67,52,98,100,55,57,71,124,65,72,65,73,65,76,66,67,66,68,66,69,66,70,66,72,66,76,67,68,67,71,67,73,67,76,68,69,68,70,68,71,68,72]
private def lh_244_1 : List Nat := [68,73,68,76,69,71,69,72,69,73,70,71,70,72,70,73,70,76,71,73,71,76,72,73,72,76,73,74,73,75,74,76,75,76,76,77]
private def lb_244_0 : List Nat := [77,55,114,99,90,70,40,58,40,36,39,81,61,103,40,59,90,75,99,90,74,68,36,37,36,37,69,67,69,36,91,67,69,37,80,37,80,99,122,107,55,115,40,106,40,83,39,105,56,59,40,105,66,74,66,73,66,76,71,65]
private def lb_244_1 : List Nat := [65,73,65,73,99,107,58,115,58,37,58,115,59,70,72,68,65,71,72,66,65,73,72,66,37,36,37,69,64,48,99,122,107,37,36,37,69,64,48,36,91,64,48,37,80,37,80,74,71,65,71,65,73,65,73,36,91,64,48,37]
private def lb_244_2 : List Nat := [80,37,80,74,71,65,71,99,122,107,46,47,37,36,37,69,64,48,36,91,64,48,37,80,37,80,74,71,65,71,65,73,65,73,65,73,65,73,99,33,38,88,36,44,63,45,83,51,64,40,117,62,52,83,37,49,65,74,65,72]
private def lb_244_3 : List Nat := [99,33,38,98,36,44,63,45,83,51,54,123,40,62,56,96,99,70,70,81,71,48,70,70,70,70,74,99,90,75,64,114,37,36,37,69,64,114,36,114,37,82,64,114,37,36,37,38,37,103,74,72,65,71,99,122,107,37,36,37]
private def lb_244_4 : List Nat := [69,64,114,37,82,64,114,37,36,37,38,37,103,74,72,65,71,65,73,65,77,65,73,65,77,37,36,99,35,38,104,37,36,37,38,37,103,99,75,99,122,107,55,115,55,104,40,83,39,106,40,116,40,105,40,105,66,74,66,73]
private def lb_244_5 : List Nat := [66,76,37,47,37,36,37,36,37,38,37,103,74,71,65,71,99,122,107,37,47,37,36,37,69,64,48,37,82,64,48,37,36,37,38,37,103,74,71,65,71,65,73,65,77,65,73,65,77,99,33,38,104,36,44,63,45,83,51,54]
private def lb_244_6 : List Nat := [125,108,64,72,116,65,73,65,77]
private def lf_244 : LTree := LTree.leaf (List.append lh_244_0 lh_244_1) (List.append (List.append lb_244_0 (List.append lb_244_1 lb_244_2)) (List.append (List.append lb_244_3 lb_244_4) (List.append lb_244_5 lb_244_6)))
private def lh_245_0 : List Nat := [77,36,43,100,36,82,76,38,122,112,43,89,64,46,41,59,52,98,100,124,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,71,67,73,68,69,68,70,68,71,68,72,68,73,69,71,69,72,69,73,70,71,70,72]
private def lh_245_1 : List Nat := [70,73,71,73,72,73,73,74,73,75]
private def lb_245_0 : List Nat := [73,99,76,40,58,40,36,99,77,55,114,99,33,38,76,36,44,63,45,83,51,64,40,117,63,56,100,37,49,65,74,65,72,99,33,38,95,36,44,63,45,83,51,54,123,40,62,52,83,98,69,39,81,74,58,40,59,99,90,69]
private def lb_245_1 : List Nat := [61,103,61,114,99,109,55,114,56,47,61,37,37,49,65,74,65,72,71,78,65,76,77,103,61,69,76,103,61,103,61,36,61,105,69,77,55,114,99,90,74,99,90,75,64,114,37,36,37,38,64,114,36,114,37,82,37,39,37,69]
private def lb_245_2 : List Nat := [37,69,65,76,65,71,99,122,107,37,36,37,38,64,114,37,82,37,39,37,69,37,69,65,76,65,71,65,73,65,73,65,73,65,73,37,36,37,38,56,70,99,35,38,101,37,82,37,39,37,69,37,69,65,76,99,33,38,101,36]
private def lb_245_3 : List Nat := [44,63,45,83,51,54,125,108,64,72,116,65,73,65,73,61,37,37,49,56,47,56,47,65,74,65,72,71,78,99,90,74,99,90,75,64,114,37,36,37,80,64,114,36,114,37,82,37,39,37,69,37,69,37,38,65,76,65,71,99]
private def lb_245_4 : List Nat := [122,107,37,36,37,80,64,114,37,82,37,39,37,69,37,69,37,38,65,76,65,71,65,73,65,77,65,73,65,77,37,36,37,80,56,70,99,35,38,102,37,82,37,39,37,69,37,69,37,38,65,76,99,33,38,102,36,44,63,45]
private def lb_245_5 : List Nat := [83,51,55,36,45,64,72,116,74,87,67,65,73,65,77,66,71,66,72,99,90,69,70,81,61,103,61,114,99,78,70,81,71,48,71,48,70,81,70,70,70,70,70,70,76,66,99,111,55,114,70,70,37,49,69,73,65,74,65,72]
private def lb_245_6 : List Nat := [73,78,73,71,76,66,70,81,61,69,61,103,61,36,35,38,103,99,35,38,105,65,74,65,72,99,90,75,99,74,68,36,37,38,37,38,67,69,67,69,99,107,55,115,37,38,37,38,45,81,45,81,66,74,71,73,71,73,71,65]
private def lb_245_7 : List Nat := [65,73,65,73,99,107,58,115,58,115,58,37,58,37,72,68,65,71,72,66,65,73,65,73,37,38,37,38,64,48,99,122,107,37,38,37,38,64,48,64,59,64,59,74,71,65,71,65,73,65,73,64,59,64,59,74,71,65,71,99]
private def lb_245_8 : List Nat := [122,107,46,47,37,38,37,38,64,48,64,59,64,59,74,71,65,71,65,73,65,73,65,73,65,73]
private def lf_245 : LTree := LTree.leaf (List.append lh_245_0 lh_245_1) (List.append (List.append (List.append lb_245_0 lb_245_1) (List.append lb_245_2 lb_245_3)) (List.append (List.append lb_245_4 lb_245_5) (List.append lb_245_6 (List.append lb_245_7 lb_245_8))))
private def lb_246_0 : List Nat := [90,68,39,93,39,70,40,37,90,68,39,93,39,70,40,37,90,69,42,70,42,59,42,59,77,61,104,61,104,61,114,64,49,61,103,61,36,61,36,73,72,73,72,73,71,73,71,99,122,109,61,104,61,104,61,114,61,36,61,36]
private def lb_246_1 : List Nat := [73,72,73,72,73,71,73,71,74,72,74,72]
private def lf_246 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,122,110,41,49,117,45,106,94,50,58,37,52,103,116,124] : List Nat) (List.append lb_246_0 lb_246_1)
private def lb_247_0 : List Nat := [90,68,40,60,40,38,40,39,39,72,90,68,40,60,40,38,40,39,39,72,90,69,58,36,58,36,58,115,67,59,58,37,57,115,57,115,78,65,48,65,48,64,59,64,59,65,49,65,48,64,48,99,122,110,65,48,64,59,65,49]
private def lb_247_1 : List Nat := [64,48,64,48,74,71,74,67,74,66,74,71,74,73,64,48,64,48,74,71,74,67,74,66,74,71,99,122,110,65,48,65,48,64,59,64,59,65,49,65,48,64,48,64,48,64,48,74,71,74,67,74,66,74,71,74,73,74,73]
private def lf_247 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,88,40,123,83,41,58,53,50,58,63,55,41,72,124] : List Nat) (List.append lb_247_0 lb_247_1)
private def lf_248 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,112,41,57,90,45,114,91,50,58,63,55,46,63,124] : List Nat) ([107,42,69,61,114,61,114,67,71,72,66,66,72,66,72] : List Nat)
private def lf_249 : LTree := LTree.leaf ([76,36,43,100,36,82,54,38,107,54,41,49,117,41,73,85,48,41,120,50,73,96,124] : List Nat) ([107,58,38,40,38,72,71,66,74,66,72,71,67] : List Nat)
private def lb_250_0 : List Nat := [76,43,36,40,58,42,69,40,36,99,90,75,58,116,58,38,61,103,58,115,61,103,57,116,72,71,72,71,99,122,107,58,116,58,38,61,103,58,115,72,71,72,71,72,66,73,71,72,74,72,66,73,71,72,74,67,71,67,71,66]
private def lb_250_1 : List Nat := [71,99,109,71,59,71,48,71,48,71,59,70,70,70,70,61,114,76,66,73,72,73,71,76,66,73,71]
private def lf_250 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,57,90,45,114,94,50,58,37,52,98,100,124] : List Nat) (List.append lb_250_0 lb_250_1)
private def lb_251_0 : List Nat := [75,58,38,58,38,59,59,58,37,99,105,59,59,67,59,75,71,65,72,72,66,65,72,71,74,99,122,107,58,38,59,59,58,37,72,76,72,66,73,76,72,66,61,114,72,76,99,107,72,76,66,71,72,66,73,76,72,66,99,122]
private def lb_251_1 : List Nat := [107,58,38,58,38,59,59,58,37,61,114,72,76,67,71,72,66,73,76,72,66,72,66,73,76,72,66]
private def lf_251 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,89,41,49,117,41,73,85,48,64,125,52,99,37,124] : List Nat) (List.append lb_251_0 lb_251_1)
private def lb_252_0 : List Nat := [77,58,38,58,38,59,59,72,76,72,76,72,66,73,76,99,78,80,93,80,93,42,69,80,93,80,104,80,104,80,93,67,71,79,67,67,71,67,76,99,111,77,81,77,81,42,69,77,81,77,93,77,93,77,81,67,71,78,67,67]
private def lb_252_1 : List Nat := [71,67,76,67,78]
private def lf_252 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,89,41,49,117,41,73,36,45,114,96,50,58,63,55,49,45,59,105,85,124] : List Nat) (List.append lb_252_0 lb_252_1)
private def lb_253_0 : List Nat := [75,58,38,58,38,59,59,99,90,75,58,38,58,38,59,59,61,38,58,37,72,76,72,76,99,109,58,38,58,38,59,59,72,76,72,76,72,66,73,76,72,66,73,76,99,109,68,36,68,36,68,36,68,91,67,69,67,69,68,36]
private def lb_253_1 : List Nat := [75,72,75,72,67,71,75,72,61,38,58,37,72,76,72,76,99,75,72,76,72,76,72,66,73,76,99,35,38,113,72,66,73,76,99,75,72,76,72,76,99,33,38,113,36,44,63,45,83,51,54,123,39,66,93,63,72,66,73,76]
private def lf_253 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,89,41,49,117,41,73,85,50,58,63,55,49,45,124] : List Nat) (List.append lb_253_0 lb_253_1)
private def lf_254 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,89,41,49,117,41,73,85,48,72,96,52,98,99,57,73,74,124] : List Nat) ([107,58,38,59,59,59,59,58,37,72,76,72,66,73,76,72,76] : List Nat)
private def lf_255 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,57,90,45,82,89,46,41,59,52,98,99,57,77,100,124] : List Nat) ([107,42,69,61,114,40,59,61,114,67,71,72,66,66,72,72,76] : List Nat)
private def lf_256 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,41,57,90,45,114,67,46,48,98,50,58,63,55,41,73,124] : List Nat) ([122,107,42,69,61,114,40,59,61,114,40,59,67,71,72,66,66,72,72,69] : List Nat)
private def lf_257 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,57,90,45,114,67,46,48,100,50,58,63,55,41,73,62,52,83,124] : List Nat) ([122,107,42,69,61,114,59,60,61,114,40,59,40,59,67,71,72,66,66,72,72,76] : List Nat)
private def lf_258 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,93,41,49,117,41,73,85,46,40,101,48,80,67,52,98,103,57,73,49,62,52,83,124] : List Nat) ([111,37,49,56,38,62,93,37,49,37,49,36,60,67,71,65,72,73,75] : List Nat)
private def lh_259_0 : List Nat := [78,36,43,100,36,82,76,38,122,112,41,57,90,45,114,67,46,48,120,52,99,37,124,65,67,65,69,65,72,65,73,65,74,66,67,66,68,66,69,66,70,66,72,66,74,67,68,67,69,67,70,67,71,67,74,68,69,68,71,68]
private def lh_259_1 : List Nat := [72,68,74,69,70,69,71,69,72,69,73,69,75,70,71,70,72,70,74,71,74,72,73,73,74,74,75]
private def lb_259_0 : List Nat := [76,65,48,99,77,65,48,64,59,64,59,99,105,55,60,71,59,37,49,37,49,72,69,76,74,72,66,65,72,76,69,65,48,64,48,65,49,74,71,74,67,74,66,74,71,99,90,73,99,122,109,65,48,64,59,64,59,64,59,65]
private def lb_259_1 : List Nat := [48,64,48,65,49,74,71,74,67,74,66,74,71,74,67,71,59,37,49,37,49,37,49,72,69,76,74,72,66,65,72,99,122,109,65,48,64,59,64,59,65,48,65,48,64,48,65,49,64,59,74,71,74,67,74,66,74,71,76,73]
private def lb_259_2 : List Nat := [99,122,105,71,116,71,59,37,49,37,49,55,60,72,69,76,74,72,66,65,72,76,77,64,59,99,90,73,37,49,37,49,99,35,38,117,37,49,37,49,99,90,75,99,122,107,61,105,40,59,40,59,40,59,40,59,73,66,71,78]
private def lb_259_3 : List Nat := [66,72,71,74,61,105,61,114,99,110,37,49,36,60,61,93,37,49,37,49,67,71,65,72,71,67,61,38,58,37,61,114,99,107,73,66,69,72,69,74,72,66,72,69,73,66,99,122,107,61,105,61,114,40,59,61,38,61,114,40]
private def lb_259_4 : List Nat := [59,73,66,66,71,72,66,66,72,72,69,99,122,107,42,70,61,105,61,114,42,103,61,114,43,91,73,66,67,71,72,66,67,74,72,69,72,66,99,107,73,66,69,72,69,74,72,66,72,69,72,69,99,33,38,117,36,44,63,45]
private def lb_259_5 : List Nat := [83,51,54,123,118,65,80,75,72,66,65,72,71,74,64,48,58,115,74,71,74,67,72,66,74,71,99,90,73,37,49,56,49,99,35,38,118,37,49,37,49,37,49,99,90,78,49,58,48,103,64,59,49,58,65,48,49,58,99,35]
private def lb_259_6 : List Nat := [38,119,48,103,69,72,69,72,99,33,38,119,36,44,63,45,83,51,54,125,81,64,73,37,74,71,99,75,99,122,107,61,105,40,59,56,49,40,59,40,59,40,59,56,49,73,66,71,79,66,72,72,76,61,105,59,60,61,38,99]
private def lb_259_7 : List Nat := [107,59,60,73,66,69,72,69,74,72,66,72,76,59,60,73,66,99,122,107,61,105,61,114,59,60,61,38,61,114,40,59,40,59,59,60,73,66,66,71,72,66,66,72,72,76,99,122,107,42,70,61,105,61,114,59,60,61,114,43]
private def lb_259_8 : List Nat := [91,42,103,59,60,73,66,67,71,72,66,67,74,72,76,72,66,99,107,73,66,69,72,69,74,72,66,72,76,72,76,99,33,38,118,36,44,63,45,83,51,54,125,55,64,76,59,72,66,65,72,72,76]
private def lf_259 : LTree := LTree.leaf (List.append lh_259_0 lh_259_1) (List.append (List.append (List.append lb_259_0 lb_259_1) (List.append lb_259_2 lb_259_3)) (List.append (List.append lb_259_4 lb_259_5) (List.append lb_259_6 (List.append lb_259_7 lb_259_8))))
private def lf_260 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,57,90,45,114,94,50,58,63,55,41,73,124] : List Nat) ([107,42,69,61,114,40,59,61,114,67,71,72,66,66,72,67,74] : List Nat)
private def lb_261_0 : List Nat := [73,99,75,58,116,99,122,107,58,116,37,49,36,80,36,114,61,114,72,69,65,71,72,66,72,66,73,74,99,122,107,58,116,71,48,71,70,71,48,61,114,76,72,72,69,76,69,72,66,72,66,73,74,99,122,107,43,37,43,70]
private def lb_261_1 : List Nat := [67,66,72,69,72,66,72,66,73,74,99,122,107,42,69,40,59,61,114,67,71,72,66,73,74,61,114,99,122,107,58,116,37,49,36,80,36,114,61,114,72,69,65,71,72,66,72,66,73,74,72,69,99,122,107,58,116,42,69,43]
private def lb_261_2 : List Nat := [70,61,114,67,71,72,69,72,66,72,66,73,74,72,66,72,66,73,74,37,49,99,35,38,121,99,75,58,116,99,122,107,58,116,61,114,58,115,37,69,36,114,72,76,65,71,72,66,65,72,65,73,61,114,58,115,99,33,37,68]
private def lb_261_3 : List Nat := [36,44,63,47,100,55,55,42,51,99,122,107,58,116,61,114,58,115,37,69,36,114,72,76,65,71,72,66,65,72,65,73,72,76,99,122,107,58,116,42,69,61,114,58,115,67,71,72,76,72,66,67,76,67,74,72,66,99,109,65]
private def lb_261_4 : List Nat := [48,43,91,64,59,64,59,65,48,65,48,43,37,74,71,74,67,74,71,67,76,67,74,99,109,71,59,71,59,71,48,71,48,71,59,43,70,42,69,76,66,76,72,76,66,67,76,67,74,99,90,75,99,107,61,105,40,38,40,59]
private def lb_261_5 : List Nat := [40,38,73,66,71,77,66,72,71,74,61,105,61,114,99,109,40,36,36,60,61,93,56,38,67,71,65,72,71,67,61,38,58,37,61,114,73,66,99,109,77,81,37,49,39,73,77,81,67,71,65,72,71,74,99,75,73,66,67,71]
private def lb_261_6 : List Nat := [72,66,99,109,56,38,37,49,62,104,40,36,36,60,67,71,65,72,71,74,67,74,72,66,99,109,56,38,37,49,62,93,40,36,36,60,67,71,65,72,71,74,99,109,40,36,37,49,42,116,62,93,36,60,67,71,65,72,71,74]
private def lb_261_7 : List Nat := [99,33,38,121,36,44,63,45,83,51,54,123,91,72,66,65,72,71,74]
private def lf_261 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,57,90,45,114,94,50,58,63,57,77,100,124] : List Nat) (List.append (List.append (List.append lb_261_0 lb_261_1) (List.append lb_261_2 lb_261_3)) (List.append (List.append lb_261_4 lb_261_5) (List.append lb_261_6 lb_261_7)))
private def lb_262_0 : List Nat := [74,43,37,99,73,99,75,58,116,99,122,107,58,116,61,114,36,80,36,114,72,69,65,71,72,66,72,66,65,72,61,114,99,122,107,43,37,67,66,72,69,72,66,72,66,67,69,99,122,107,42,69,61,114,67,71,72,66,66,72]
private def lb_262_1 : List Nat := [99,122,107,58,116,61,114,36,80,36,114,72,69,65,71,72,66,72,66,65,72,72,69,99,122,107,58,116,42,69,61,114,67,71,72,69,72,66,72,66,67,69,72,66,72,66,99,122,107,58,116,52,69,61,114,52,91,52,69,70]
private def lb_262_2 : List Nat := [72,72,69,70,69,72,66,72,66,98,69,99,35,38,109,99,90,75,99,107,61,105,40,38,40,38,73,66,71,76,66,72,66,72,61,105,61,114,61,114,61,38,58,37,73,66,99,122,107,61,105,61,114,61,114,61,38,73,66,66]
private def lb_262_3 : List Nat := [71,72,66,66,72,66,72,99,90,75,42,70,61,105,61,114,61,114,73,66,67,71,72,66,99,108,56,38,40,36,62,93,36,60,67,71,65,72,65,72,98,69,72,66,99,108,56,38,40,36,62,81,36,60,67,71,65,72,65,72]
private def lb_262_4 : List Nat := [98,69,99,33,38,109,36,44,63,45,83,51,54,123,79,72,66,65,72,65,72,99,73,99,69,42,69,99,33,38,107,36,44,116,40,125,102,54,112,59,75,58,116,58,38,99,90,75,58,116,58,38,61,103,57,116,58,115,72,71]
private def lb_262_5 : List Nat := [72,69,99,109,58,116,58,38,58,115,72,71,72,69,72,66,72,66,72,66,72,66,99,109,68,36,68,36,68,36,68,36,67,69,67,69,68,69,75,72,75,72,67,71,75,72,61,103,57,116,58,115,72,71,72,69,99,75,72,71]
private def lb_262_6 : List Nat := [72,69,72,66,72,66,99,90,76,61,104,61,104,62,59,64,49,61,103,61,114,61,114,64,70,73,72,73,72,73,71,73,71,99,122,108,61,104,61,104,62,59,61,114,61,114,64,70,73,72,73,72,73,71,73,71,73,75,73,75]
private def lb_262_7 : List Nat := [72,66,72,66,99,90,76,61,104,61,104,65,71,64,49,61,103,61,114,64,70,73,72,73,72,73,71,73,71,99,122,108,61,104,61,104,65,71,61,114,64,70,73,72,73,72,73,71,73,71,73,75,73,75,99,75,99,35,38,110]
private def lb_262_8 : List Nat := [58,38,61,103,61,103,57,116,72,71,72,71,99,122,107,43,36,58,38,61,103,72,71,72,71,72,66,73,71,72,66,72,66,73,71,72,66,36,116,72,71,65,74,72,66,65,72,99,35,38,111,67,66,99,76,99,90,68,40,61]
private def lb_262_9 : List Nat := [40,59,99,105,57,115,71,59,37,49,72,69,76,74,72,66,65,72,72,65,55,37,40,39,68,90,69,58,36,99,105,37,49,71,59,37,49,57,115,57,115,72,69,76,74,72,66,65,72,71,74,58,115,57,115,57,115,79,65,48]
private def lb_262_10 : List Nat := [64,59,64,59,99,105,55,60,71,59,37,49,57,115,57,115,37,49,72,69,76,74,72,66,65,72,76,69,65,48,64,48,65,49,64,48,64,48,74,71,74,67,74,66,74,71,99,90,73,99,122,111,65,48,64,59,64,59,64,59]
private def lb_262_11 : List Nat := [65,48,64,48,65,49,64,48,64,48,74,71,74,67,74,66,74,71,74,67,71,59,37,49,57,115,57,115,37,49,37,49,72,69,76,74,72,66,65,72,99,122,111,65,48,64,59,64,59,65,48,65,48,64,48,65,49,64,48,64]
private def lb_262_12 : List Nat := [48,64,59,74,71,74,67,74,66,74,71,76,73,99,122,105,72,49,71,59,37,49,57,115,57,115,37,49,55,60,72,69,76,74,72,66,65,72,76,79,99,35,38,112,99,35,38,114,58,115,99,73,59,59,99,109,40,36,66,71]
private def lb_262_13 : List Nat := [74,71,65,72,71,67,74,70,72,76,77,74,72,66,65,72,99,77,55,105,40,36,66,71,74,71,65,72,99,110,43,91,80,81,80,81,81,48,80,81,42,69,79,66,79,66,79,76,66,77,72,66,72,66,99,73,59,59,56,49]
private def lb_262_14 : List Nat := [99,35,38,115,99,90,75,58,38,58,38,59,59,59,59,61,38,58,37,61,114,58,37,72,76,99,122,107,58,38,59,59,59,59,61,38,58,37,72,76,66,71,72,66,73,76,72,76,99,122,107,58,38,58,38,59,59,59,59,61]
private def lb_262_15 : List Nat := [114,58,37,72,76,67,71,72,66,73,76,72,76,72,66,73,76,72,76,99,33,38,115,36,44,63,45,83,51,54,123,118,65,80,75,72,66,65,72,72,76,67,66,99,69,58,36,58,36,99,73,37,49,37,49,99,35,38,116,37]
private def lb_262_16 : List Nat := [49,99,122,108,65,48,65,48,64,59,64,48,58,115,65,48,74,71,74,67,72,66,74,71,99,33,38,116,36,44,63,45,83,51,54,123,91,72,66,65,72,71,74,64,48,58,115,35,38,120,99,35,38,122]
private def lf_262 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,112,41,57,90,45,114,116,52,103,116,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,68,67,69,67,70,67,71,67,74,68,71,68,72,69,71,69,72,70,71,70,72,72,73] : List Nat) (List.append (List.append (List.append (List.append lb_262_0 lb_262_1) (List.append lb_262_2 lb_262_3)) (List.append (List.append lb_262_4 lb_262_5) (List.append lb_262_6 lb_262_7))) (List.append (List.append (List.append lb_262_8 lb_262_9) (List.append lb_262_10 lb_262_11)) (List.append (List.append lb_262_12 lb_262_13) (List.append lb_262_14 (List.append lb_262_15 lb_262_16)))))
private def lf_263 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,72,125,43,51,52,45,114,90,50,58,63,59,102,75,124] : List Nat) ([122,107,58,116,58,60,58,115,58,37,58,37,58,59,72,69,72,69,72,66,72,65,72,66] : List Nat)
private def lb_264_0 : List Nat := [90,73,37,48,99,75,58,116,58,60,58,115,58,37,58,37,99,122,107,58,115,58,37,58,59,72,69,72,69,72,66,72,65,72,66,58,59,99,35,38,125,72,69,72,69,99,33,38,125,36,44,63,45,83,51,54,123,40,72,66]
private def lb_264_1 : List Nat := [72,65,72,66,46,47,46,58,46,58,74,71,68,71,65,72,99,77,49,60,49,58,40,36,39,91,40,36,40,36,69,72,66,71,99,122,106,46,47,55,103,46,69,46,71,56,69,73,78,68,77,71,66,71,73,99,110,61,115,74]
private def lb_264_2 : List Nat := [59,74,59,73,115,73,81,74,59,61,114,61,114,77,66,73,68,73,71,77,66,73,65]
private def lf_264 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,41,72,125,43,51,52,45,114,116,52,103,116,124] : List Nat) (List.append lb_264_0 (List.append lb_264_1 lb_264_2))
private def lf_265 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,72,125,45,82,88,45,114,95,48,80,67,52,98,98,59,102,75,124] : List Nat) ([122,107,58,116,42,103,58,38,58,37,58,115,42,58,58,71,58,71,72,73,72,69,72,66,72,66,72,73] : List Nat)
private def lf_266 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,93,41,49,119,41,81,53,45,106,94,48,72,75,50,58,63,55,41,76,124] : List Nat) ([107,49,60,58,38,58,37,48,94,40,36,39,95,39,95,72,79,66,71,72,66,66,74] : List Nat)
private def lf_267 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,45,106,94,45,122,39,48,41,99,50,58,63,59,97,113,124] : List Nat) ([76,68,60,61,103,64,59,68,60,74,71,74,71,73,71,73,71,99,77,61,115,61,103,49,58,77,93,77,48,69,66,78,69,73,71,73,71,99,110,61,115,61,103,49,58,74,81,74,37,69,66,77,69,73,71,73,71,69,77] : List Nat)
private def lb_268_0 : List Nat := [76,61,105,61,103,61,105,48,93,73,72,73,72,73,71,73,71,99,77,77,93,77,104,77,104,49,58,77,93,77,93,69,66,78,69,69,74,69,66,99,110,74,81,74,93,74,93,49,58,74,81,74,81,69,66,77,69,69,74,69]
private def lb_268_1 : List Nat := [66,69,77]
private def lf_268 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,45,106,94,45,122,39,48,72,96,52,98,98,59,97,113,124] : List Nat) (List.append lb_268_0 lb_268_1)
private def lf_269 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,112,41,97,42,43,89,67,45,106,94,45,122,65,48,72,96,52,98,100,62,44,112,124] : List Nat) ([110,58,116,58,115,57,116,58,115,58,37,58,115,36,114,72,68,65,71,72,66,72,66,65,73] : List Nat)
private def lh_270_0 : List Nat := [76,36,43,100,36,82,76,38,122,112,45,106,94,45,122,87,52,103,116,124,65,69,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,69,67,71,67,73,68,69,68,71,68,72,68,73,69,70,69,71,69,72,70,71,70,72]
private def lh_270_1 : List Nat := [72,73]
private def lb_270_0 : List Nat := [73,99,75,99,74,61,103,99,107,40,60,74,71,73,71,66,72,68,69,99,33,38,110,36,44,116,40,125,102,54,107,110,56,37,55,103,99,107,40,60,64,59,74,71,73,71,66,72,76,69,99,122,107,40,60,64,59,61,103,74]
private def lb_270_1 : List Nat := [71,66,74,66,72,74,66,73,71,71,66,75,66,61,103,64,59,99,74,61,103,99,107,73,71,73,71,66,68,72,69,99,107,73,71,73,71,65,73,72,69,99,107,73,71,73,71,66,76,72,69,71,69,73,71,71,66,75,66,64]
private def lb_270_2 : List Nat := [48,61,103,74,71,74,71,73,71,73,71,99,75,74,71,74,71,73,71,73,71,99,35,39,39,99,75,74,71,74,71,73,71,73,71,99,33,39,39,36,44,63,45,83,51,54,123,40,63,56,100,99,75,61,105,61,103,61,105,99]
private def lb_270_3 : List Nat := [90,75,61,105,61,103,61,105,99,90,67,64,58,55,59,64,58,55,103,76,58,116,58,70,58,38,58,37,58,71,99,122,108,58,38,58,71,72,73,72,69,72,66,72,66,72,69,58,70,58,115,72,73,72,69,99,122,108,58,116]
private def lb_270_4 : List Nat := [58,70,58,38,58,37,58,71,58,70,58,115,72,73,72,69,72,66,72,66,72,69,72,66,72,66,72,69,73,72,73,72,73,71,73,71,99,108,61,105,61,103,61,105,48,93,73,72,73,72,73,71,73,71,99,108,67,69,68,47]
private def lb_270_5 : List Nat := [68,69,67,69,67,69,67,69,75,73,75,74,75,74,69,66,99,75,73,71,73,71,65,73,99,76,49,58,49,58,55,103,48,93,69,66,69,72,69,74,69,66,99,109,71,70,71,81,71,81,70,81,71,70,70,70,70,81,76,71]
private def lb_270_6 : List Nat := [76,69,76,71,76,71,75,66,73,72,73,72,73,71,73,71,99,75,73,72,73,72,73,71,73,71,99,35,39,40,99,75,73,72,73,72,73,71,73,71,99,33,39,40,36,44,63,45,83,51,54,123,40,63,56,100,37,49,74,71]
private def lb_270_7 : List Nat := [99,67,64,58,99,74,61,103,42,71,42,71,55,103,67,73,99,108,49,59,58,38,58,37,40,36,48,93,72,77,66,71,72,66,73,71,71,66,99,108,52,48,49,59,58,37,40,36,49,48,69,72,66,71,72,66,55,103,55,103]
private def lb_270_8 : List Nat := [74,42,70,99,77,58,116,99,108,49,59,58,37,74,69,74,36,69,72,66,71,72,66,66,72,71,48,58,37,99,108,74,37,49,59,58,37,50,37,40,36,69,72,66,71,72,66,66,72,70,70,58,115,58,37,76,66,72,69,99]
private def lb_270_9 : List Nat := [122,109,58,116,42,103,71,48,58,37,42,104,58,115,76,66,72,69,72,66,72,66,76,69,72,66,72,66,76,69,42,70,55,103,67,73,99,76,49,59,58,38,58,37,99,110,36,60,61,115,72,76,73,74,69,66,71,67,48,93]
private def lb_270_10 : List Nat := [40,36,72,78,66,71,72,66,99,110,56,49,61,115,36,60,72,76,73,74,69,66,69,76,73,71,71,66,99,77,58,116,99,109,37,49,37,49,61,116,72,69,73,74,72,66,65,72,71,74,71,48,58,37,71,81,70,70,58,115]
private def lb_270_11 : List Nat := [58,37,99,122,109,58,116,65,81,71,48,71,81,58,115,58,37,76,66,72,69,74,73,72,66,72,66,76,66,72,69,99,122,109,58,116,42,103,71,48,58,37,71,81,58,115,42,104,76,66,72,69,72,66,72,66,67,74,72,66]
private def lb_270_12 : List Nat := [72,66,99,122,109,58,116,52,47,71,48,58,37,71,81,70,70,58,115,58,37,76,66,72,69,70,74,72,66,72,66,74,71,65,72,99,74,61,103,99,76,48,81,40,58,40,36,40,36,39,81,69,72,66,71,66,72,99,90,67]
private def lb_270_13 : List Nat := [55,103,64,59,55,114,55,103,55,103,64,58,55,103,90,67,55,103,64,59,55,114,55,103,55,103,64,58,55,103,90,68,58,37,56,48,55,60,56,48,99,35,39,41,98,78,80,64,59,99,33,39,41,36,44,63,45,83,51,54]
private def lb_270_14 : List Nat := [123,39,64,88,43,37,69,37,49,37,38,37,38,64,60,37,69,36,114,36,114,74,71,65,71,99,122,112,46,47,37,69,37,49,37,38,64,60,37,69,36,114,36,114,74,71,65,71,65,66,65,73,65,66,65,73,55,103,99,33]
private def lb_270_15 : List Nat := [38,111,36,44,116,40,125,102,54,107,96,55,103,99,77,49,58,58,37,58,115,55,60,69,66,99,110,58,116,58,115,57,116,58,115,58,37,72,69,65,71,72,66,72,66,65,73,71,73,99,76,49,59,99,109,36,60,72,76,73]
private def lb_270_16 : List Nat := [74,69,66,71,67,49,59,40,36,48,93,69,72,66,71,99,110,61,115,37,47,37,38,36,80,37,47,37,38,37,47,36,114,73,74,65,71,73,71,65,77,99,110,61,115,71,48,71,48,71,81,70,70,71,48,62,47,61,114,76]
private def lb_270_17 : List Nat := [66,73,74,73,71,76,66,73,77,73,71,71,66,71,73]
private def lf_270 : LTree := LTree.leaf (List.append lh_270_0 lh_270_1) (List.append (List.append (List.append (List.append lb_270_0 lb_270_1) (List.append lb_270_2 lb_270_3)) (List.append (List.append lb_270_4 lb_270_5) (List.append lb_270_6 (List.append lb_270_7 lb_270_8)))) (List.append (List.append (List.append lb_270_9 lb_270_10) (List.append lb_270_11 lb_270_12)) (List.append (List.append lb_270_13 lb_270_14) (List.append lb_270_15 (List.append lb_270_16 lb_270_17)))))
private def lf_271 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,112,41,65,62,41,97,89,46,64,38,48,64,103,50,58,63,54,123,41,60,36,79,124] : List Nat) ([111,64,114,64,114,64,114,64,60,43,58,43,58,43,58,74,72,74,72,74,71,78,72,67,74] : List Nat)
private def lf_272 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,41,72,125,45,114,68,48,41,120,52,98,98,59,97,113,124] : List Nat) ([109,43,58,71,47,64,59,64,59,43,58,42,69,74,71,74,71,74,71,76,72,67,74] : List Nat)
private def lf_273 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,88,39,56,116,41,80,97,45,114,90,48,80,48,50,58,63,55,41,72,124] : List Nat) ([108,59,48,61,116,58,115,58,115,72,75,73,74,72,66,65,72,72,66] : List Nat)
private def lf_274 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,88,41,49,120,41,88,118,48,41,100,48,88,39,52,98,73,55,41,72,124] : List Nat) ([122,108,58,38,58,37,58,37,58,115,58,115,72,75,72,75,72,66,71,75,72,66] : List Nat)
private def lf_275 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,88,41,49,120,41,88,118,46,71,99,48,80,48,50,58,63,55,41,72,62,40,89,124] : List Nat) ([112,64,60,43,80,64,59,64,59,64,60,64,48,42,69,65,49,65,49,74,71,74,71,74,71,77,72,74,66] : List Nat)
private def lf_276 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,88,41,49,120,41,88,118,48,41,100,48,88,39,52,98,99,57,65,103,124] : List Nat) ([90,76,58,38,43,80,58,38,59,48,58,37,58,37,58,37,58,115,58,115,72,75,72,75,72,66,99,35,39,47,72,66] : List Nat)
private def lf_277 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,88,41,50,57,45,114,90,50,58,63,55,41,100,124] : List Nat) ([76,61,103,36,114,99,68,40,39,56,38,33,38,75,36,44,63,47,100,55,59,98,72,61,103,65,71,73,71,65,72,65,75] : List Nat)
private def lf_278 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,108,41,49,119,45,114,67,46,48,95,50,58,63,55,41,73,124] : List Nat) ([108,58,114,64,81,64,59,65,70,64,48,64,59,74,67,74,71,72,65,74,71,72,75] : List Nat)
private def lf_279 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,41,72,125,45,114,67,46,48,95,50,58,63,55,42,38,124] : List Nat) ([109,71,47,65,70,64,59,65,70,71,69,64,48,74,71,74,71,74,71,76,75] : List Nat)
private def lf_280 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,112,41,73,37,45,114,67,46,48,95,48,87,110,50,58,63,55,41,73,62,52,83,124] : List Nat) ([90,78,49,58,49,58,68,37,58,37,58,37,58,115,58,115,75,66,69,72,99,113,77,81,77,81,68,37,58,37,43,91,58,115,58,115,75,66,67,71,72,66,67,74,72,66,72,66,72,66] : List Nat)
private def lf_281 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,112,41,73,37,45,114,67,46,48,95,48,87,110,50,58,63,55,41,73,124] : List Nat) ([90,76,58,114,65,70,64,59,65,70,64,48,64,59,99,35,39,52,58,114,58,114,74,71,74,71,99,33,39,52,36,44,63,45,83,51,54,123,39,64,96,120,74,71,72,75] : List Nat)
private def lb_282_0 : List Nat := [68,61,103,61,114,61,103,76,99,75,71,47,36,114,70,80,99,108,56,37,40,38,40,70,56,37,66,75,66,72,71,75,71,47,65,71,66,65,65,72,68,37,36,114,99,108,67,59,68,37,73,68,65,71,73,71,65,72,65,66]
private def lb_282_1 : List Nat := [67,59,68,37,99,90,76,68,37,36,114,67,59,68,37,99,109,46,47,46,58,46,47,75,65,68,71,65,72,65,75,65,71,65,72,65,66,99,75,71,48,36,114,99,122,108,68,38,36,114,67,70,68,38,37,38,65,71,66,70]
private def lb_282_2 : List Nat := [65,72,65,73,70,70,71,48,65,71,99,122,108,68,37,36,114,40,69,67,59,68,37,65,71,66,75,65,72,65,66,65,72,65,71,99,75,99,122,108,36,114,45,80,37,58,68,38,75,72,65,71,65,72,65,66,36,114,99,122]
private def lb_282_3 : List Nat := [108,68,38,36,114,67,70,68,38,68,70,65,71,65,72,65,73,99,122,108,37,58,36,114,37,60,37,58,75,71,65,71,65,72,65,66,99,122,108,68,37,36,114,45,80,37,58,75,72,65,71,65,72,65,66,65,71,99,122,108]
private def lb_282_4 : List Nat := [68,37,36,114,45,80,67,59,68,37,68,75,65,71,65,72,65,66,65,72,65,72,65,66]
private def lf_282 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,122,112,43,98,61,48,41,120,52,98,99,124] : List Nat) (List.append (List.append lb_282_0 lb_282_1) (List.append lb_282_2 (List.append lb_282_3 lb_282_4)))
private def lb_283_0 : List Nat := [73,99,67,64,116,99,67,75,52,81,52,81,52,70,58,115,58,37,51,93,70,66,99,122,107,52,81,52,70,58,115,58,37,51,93,70,66,66,71,70,66,66,72,99,122,107,52,81,52,81,52,70,58,115,70,66,67,71,70,66]
private def lb_283_1 : List Nat := [67,73,70,66,99,122,107,52,81,52,81,52,70,58,115,58,37,51,93,70,66,69,72,69,73,70,66,99,90,67,64,117,90,70,64,114,64,114,40,36,40,36,90,70,64,114,64,114,40,36,40,36,90,75,58,38,99,107,55,105]
private def lb_283_2 : List Nat := [55,105,74,71,65,72,72,66,65,72,71,74,58,38,58,37,58,115,58,115,72,73,74,71,99,90,75,58,38,43,37,58,38,58,37,58,115,58,115,72,73,74,71,72,66,99,35,39,43,72,66,72,66,99,90,75,58,38,49,69]
private def lb_283_3 : List Nat := [58,38,58,37,58,115,58,115,72,73,74,71,99,33,39,43,36,44,63,45,83,51,54,123,39,64,80,71,72,66,72,66,72,66,67,75,58,38,99,33,38,112,36,44,63,45,83,51,59,81,103,58,38,58,115,58,37,99,90,75]
private def lb_283_4 : List Nat := [58,38,58,37,72,73,99,109,58,115,42,58,67,71,67,71,65,72,71,74,72,66,71,73,72,66,99,107,40,36,72,73,66,71,72,66,66,72,99,75,72,73,67,71,72,66,99,35,39,44,72,66,72,73,99,107,72,73,66,71]
private def lb_283_5 : List Nat := [72,66,66,72,72,66,99,75,72,73,67,71,72,66,99,33,39,44,36,44,63,45,83,51,54,123,40,67,105,51,72,66,72,66,99,75,72,73,69,72,99,33,39,44,36,44,63,45,83,51,54,123,41,65,80,75,72,66,72,66]
private def lb_283_6 : List Nat := [72,66,99,75,99,74,55,103,43,37,56,36,42,70,67,66,99,108,61,116,72,75,72,66,72,66,72,75,67,66,99,108,65,70,65,70,64,59,65,70,65,70,64,48,74,71,74,67,72,66,74,71,72,75,67,66,40,36,99,67]
private def lb_283_7 : List Nat := [64,116,56,36,55,103,67,70,68,38,40,36,40,36,40,36,70,90,76,58,38,99,35,39,45,58,38,59,48,58,37,99,35,39,46,58,37,58,37,99,35,39,48,58,115,58,115,72,75,72,75,99,33,39,48,36,44,63,45,83]
private def lb_283_8 : List Nat := [51,54,123,39,71,56,53,72,66,99,76,72,75,72,75,99,33,39,47,36,44,63,45,83,51,54,123,39,73,79,108,72,66,72,66,72,66,66,71,99,35,39,49,65,72,99,69,58,114,99,107,58,60,40,59,57,115,58,37,39]
private def lb_283_9 : List Nat := [91,72,69,66,71,72,66,72,65,58,37,58,37,69,67,99,90,74,55,103,42,69,42,71,43,36,99,35,39,50,98,76,67,73,67,65,99,122,107,46,60,40,36,46,58,45,80,40,103,40,59,40,59,72,78,66,71,66,72,99]
private def lb_283_10 : List Nat := [33,39,50,36,44,63,45,83,51,54,123,41,63,56,100,71,66,61,103,99,76,99,107,59,60,59,60,58,37,39,91,40,36,59,59,72,69,66,71,72,66,72,65,65,70,68,37,58,37,58,37,99,35,39,51,75,66,74,71,99]
private def lb_283_11 : List Nat := [110,71,59,71,59,68,37,58,37,75,66,67,71,72,66,72,66,72,66,99,33,39,51,36,44,63,45,83,51,54,123,39,67,105,51,72,66,98,76,74,42,70,99,78,58,116,99,122,107,52,70,77,80,58,37,77,58,40,59,40]
private def lb_283_12 : List Nat := [59,70,72,66,71,72,66,66,72,68,37,99,107,77,59,52,70,58,37,53,59,40,59,40,59,40,36,70,72,66,71,72,66,66,72,58,37,67,59,58,37,68,70,68,70,75,66,72,70,99,122,110,58,116,42,114,68,37,42,115]
private def lb_283_13 : List Nat := [58,37,68,70,68,70,75,66,72,70,72,66,75,70,72,66,72,66,75,70,72,66,42,70,99,70,68,36,40,36,40,36,40,59,40,36,70,35,39,53,98,76,67,73,99,90,75,99,111,61,116,59,48,72,75,72,66,72,66,72]
private def lb_283_14 : List Nat := [75,58,38,59,93,58,37,99,111,61,116,36,60,37,60,72,75,65,72,72,66,71,75,40,59,40,59,40,36,72,79,66,71,72,66,66,72,99,122,107,58,60,40,59,40,114,58,37,40,114,40,59,40,59,40,36,57,115,72,79]
private def lb_283_15 : List Nat := [66,71,72,66,66,72,99,70,68,36,40,36,40,59,40,59,40,36,40,36,70,33,39,53,36,44,63,45,83,51,54,123,42,62,49,78,71,66,99,35,39,54,65,72,99,75,61,103,99,35,39,54,61,114,99,68,40,71,40,38]
private def lb_283_16 : List Nat := [40,70,40,71,68,69,58,117,58,37,57,115,57,115,69,90,70,67,70,40,36,67,59,67,59,40,59,40,59,80,61,105,61,103,61,105,61,114,99,122,112,61,114,61,36,61,36,62,49,62,49,73,71,73,71,73,72,65,73,61]
private def lb_283_17 : List Nat := [103,61,36,61,36,62,49,62,49,73,72,73,72,73,71,73,71,73,72,99,122,112,61,105,61,103,61,105,61,114,51,104,61,103,61,36,61,36,62,49,62,49,73,72,73,72,73,71,73,71,73,72,61,103,99,108,52,69,52,69]
private def lb_283_18 : List Nat := [61,114,52,69,70,66,73,71,66,72,73,71,73,71,66,72]
private def lf_283 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,122,112,45,114,90,50,58,63,124,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,71,67,73,68,71,68,72,68,73,69,71,69,72,69,73,70,71,70,72,72,73] : List Nat) (List.append (List.append (List.append (List.append lb_283_0 lb_283_1) (List.append lb_283_2 lb_283_3)) (List.append (List.append lb_283_4 lb_283_5) (List.append lb_283_6 (List.append lb_283_7 lb_283_8)))) (List.append (List.append (List.append lb_283_9 lb_283_10) (List.append lb_283_11 (List.append lb_283_12 lb_283_13))) (List.append (List.append lb_283_14 lb_283_15) (List.append lb_283_16 (List.append lb_283_17 lb_283_18)))))
private def lf_284 : LTree := LTree.leaf ([86,36,43,100,36,82,76,38,122,88,40,38,39,41,88,69,44,55,51,45,114,74,46,103,77,48,87,110,50,58,63,52,114,41,55,41,100,73,112,52,124] : List Nat) ([117,46,47,61,116,68,48,61,116,61,116,37,71,37,71,37,49,37,49,82,65,73,76,65,72,65,72] : List Nat)
private def lf_285 : LTree := LTree.leaf ([85,36,43,100,36,82,76,38,122,88,41,49,121,41,97,70,44,63,41,46,95,87,48,64,105,48,96,100,52,98,73,54,122,74,59,99,98,124] : List Nat) ([90,81,37,47,36,114,36,114,37,58,36,114,37,69,36,114,37,47,36,114,36,114,37,69,37,69,37,47,37,47,99,35,39,56,65,71,65,73,65,75] : List Nat)
private def lb_286_0 : List Nat := [90,69,58,39,58,39,59,48,61,38,58,37,61,114,61,114,62,69,62,69,57,115,57,115,90,69,58,39,58,39,59,48,61,38,58,37,61,114,61,114,62,69,62,69,57,115,57,115,90,81,99,122,113,40,82,40,39,40,38,40]
private def lb_286_1 : List Nat := [82,40,61,40,38,40,38,40,81,40,81,40,59,40,59,66,74,66,72,66,72,37,47,36,114,36,114,37,58,36,114,37,69,36,114,37,47,36,114,36,114,37,69,37,69,99,35,39,57,37,47,37,47,99,81,65,71,99,33,39]
private def lb_286_2 : List Nat := [56,36,44,63,45,83,51,54,123,39,64,72,116,74,54,79,83,95,59,65,73,65,75,65,71,99,33,39,57,36,44,63,45,83,51,54,123,39,64,72,116,74,46,108,65,73,65,75]
private def lf_286 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,122,88,41,49,121,41,97,70,44,63,41,48,64,105,48,96,100,52,98,73,54,122,74,59,102,75,124] : List Nat) (List.append lb_286_0 (List.append lb_286_1 lb_286_2))
private def lf_287 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,88,41,49,121,41,97,89,48,64,105,48,96,100,52,98,98,55,41,100,62,60,55,124] : List Nat) ([79,70,81,71,48,71,48,71,70,70,81,70,70,71,48,68,47,68,47,76,66,99,113,71,48,52,91,68,48,68,48,70,75,75,74,76,66,65,72,75,71,76,66,76,73] : List Nat)
private def lf_288 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,88,39,72,59,45,114,93,48,64,103,50,58,63,54,122,74,62,40,87,124] : List Nat) ([110,52,69,52,91,77,75,75,74,70,66,65,72] : List Nat)
private def lf_289 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,88,41,50,81,48,57,41,48,72,96,52,98,98,55,42,38,124] : List Nat) ([90,76,68,49,68,36,68,38,68,47,68,69,67,60,68,36,75,66,99,35,39,60,75,71,75,71,75,73] : List Nat)
private def lf_290 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,41,73,85,48,57,41,48,72,96,52,98,98,55,42,38,124] : List Nat) ([122,108,68,36,68,36,68,36,52,80,51,103,67,60,68,38,75,72,75,72,75,74,75,66,75,72] : List Nat)
private def lf_291 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,112,41,97,42,45,114,71,48,57,41,48,72,96,52,98,98,55,41,72,66,105,37,124] : List Nat) ([112,64,61,43,80,64,59,43,58,64,61,42,69,43,80,43,80,74,71,74,71,74,71,79,72,67,74] : List Nat)
private def lf_292 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,112,41,97,42,45,114,93,48,64,103,50,58,63,54,122,74,57,66,68,124] : List Nat) ([90,78,58,38,43,80,58,38,58,115,58,115,42,58,58,37,59,49,59,49,72,73,72,75,72,66,99,35,39,63,72,73] : List Nat)
private def lb_293_0 : List Nat := [77,68,48,68,48,68,37,68,37,99,122,109,68,48,68,48,64,116,64,59,70,81,68,37,74,71,74,71,75,74,74,71,76,73,74,75,70,81,67,59,68,37,75,66,99,122,109,68,48,68,37,68,37,40,36,67,59,68,37,75]
private def lb_293_1 : List Nat := [66,75,74,75,66,76,73,66,75,75,74,75,66,76,73,99,122,109,68,48,68,48,68,37,68,37,52,93,70,81,67,59,68,37,75,66,70,75,75,74,75,66,76,73]
private def lf_293 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,45,114,93,48,64,103,50,58,63,54,122,74,59,102,75,124] : List Nat) (List.append lb_293_0 lb_293_1)
private def lb_294_0 : List Nat := [75,99,76,68,49,68,36,68,38,68,47,68,69,67,60,68,36,99,122,108,68,36,68,38,68,47,67,60,75,66,75,71,75,71,75,73,99,35,39,61,75,66,99,76,75,66,75,71,75,71,75,73,99,33,39,60,36,44,63,45]
private def lb_294_1 : List Nat := [83,51,54,123,39,68,125,100,75,71,75,71,75,73,99,33,39,61,36,44,63,45,83,51,54,123,39,67,105,51,99,76,68,36,68,36,68,36,99,122,108,68,36,65,70,64,59,64,71,68,38,64,59,65,70,74,71,74,71,75]
private def lb_294_2 : List Nat := [74,74,71,75,72,74,67,99,122,108,58,114,67,60,40,38,37,58,75,74,75,66,75,72,65,73,67,60,68,38,99,122,108,68,36,68,36,61,114,43,58,75,72,75,72,75,66,75,72,99,35,39,62,75,72,75,72,75,74,75]
private def lb_294_3 : List Nat := [66,75,72,99,33,39,62,36,44,63,45,83,51,54,123,39,67,105,51,64,59,99,90,67,64,116,55,103,64,61,55,103,56,37,56,37,90,67,64,116,55,103,64,61,55,103,56,37,56,37,78,58,38,99,110,58,115,37,49,37]
private def lb_294_4 : List Nat := [49,56,38,56,38,61,116,72,75,73,74,72,66,65,72,71,74,58,38,58,115,58,115,99,122,110,58,38,58,115,59,49,59,49,72,73,72,75,72,66,71,73,72,73,99,122,110,68,38,58,38,59,49,59,49,40,36,72,73,66]
private def lb_294_5 : List Nat := [71,72,66,66,72,72,73,58,37,59,49,59,49,99,35,39,64,72,73,72,75,99,33,39,64,36,44,63,45,83,51,54,123,39,64,73,63,72,66,99,78,72,73,72,75,99,33,39,63,36,44,63,45,83,51,54,123,39,64,73]
private def lb_294_6 : List Nat := [79,72,66,72,73,72,73,99,35,39,65,98,76,74,71,66,71,74,71,66,72,99,33,39,65,36,44,63,45,83,51,54,123,41,63,56,100]
private def lf_294 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,45,114,93,48,64,103,50,58,63,54,122,74,124] : List Nat) (List.append (List.append lb_294_0 (List.append lb_294_1 lb_294_2)) (List.append (List.append lb_294_3 lb_294_4) (List.append lb_294_5 lb_294_6)))
private def lb_295_0 : List Nat := [73,99,75,99,67,64,116,99,33,38,108,36,44,63,45,83,51,59,81,41,33,38,114,36,44,63,45,83,51,59,81,103,99,67,64,116,55,103,56,36,67,70,61,104,40,36,40,36,40,36,70,90,76,58,38,99,33,39,45,36]
private def lb_295_1 : List Nat := [44,63,45,83,51,59,80,116,64,73,37,58,38,58,115,58,37,99,33,39,46,36,44,63,45,83,51,59,80,116,64,73,37,58,37,58,37,99,33,39,48,36,44,63,45,83,51,59,80,116,64,73,37,59,48,59,48,72,73,72]
private def lb_295_2 : List Nat := [73,99,33,39,48,36,44,63,45,83,51,59,80,116,71,56,53,72,66,99,76,72,73,72,73,99,33,39,47,36,44,63,45,83,51,59,80,116,73,79,108,72,66,72,66,72,66,66,71,74,71,65,72,99,67,64,116,56,36,56]
private def lb_295_3 : List Nat := [36,55,103,67,70,68,48,68,37,68,47,68,36,68,47,68,47,70,90,76,61,103,61,104,40,36,99,90,68,40,82,40,39,40,38,40,82,40,61,40,38,40,38,40,81,40,81,90,68,40,82,40,39,40,38,40,82,40,61,40]
private def lb_295_4 : List Nat := [38,40,38,40,81,40,81,35,39,58,40,36,40,36,99,35,39,59,98,79,73,72,66,71,73,71,66,72,99,33,39,59,36,44,63,45,83,51,54,123,39,64,73,78,99,67,64,116,99,75,99,33,38,108,36,44,63,45,83,51]
private def lb_295_5 : List Nat := [59,81,41,58,38,40,36,72,73,66,71,72,66,66,72,75,99,33,38,114,36,44,63,45,83,51,59,81,103,58,38,99,76,58,38,68,49,58,38,58,115,67,60,58,37,72,73,99,122,108,68,49,58,38,58,115,67,60,58,37]
private def lb_295_6 : List Nat := [72,73,66,71,72,66,66,72,72,73,99,122,108,58,38,68,49,58,38,58,115,72,73,67,71,72,66,67,73,72,73,72,66,99,122,108,58,38,68,49,58,38,58,115,67,60,58,37,72,73,69,72,69,73,72,66,72,73,72,73]
private def lb_295_7 : List Nat := [40,36,72,73,66,71,72,66,66,72,99,77,43,58,61,103,42,69,61,114,43,58,42,58,67,71,67,71,67,71,99,110,68,36,65,70,64,59,65,70,64,71,68,37,64,59,68,48,74,71,74,71,75,74,74,71,75,72,99,110]
private def lb_295_8 : List Nat := [74,70,74,70,73,93,74,70,73,93,73,93,68,37,68,48,77,73,75,72,75,74,75,66,77,73,72,66,99,70,61,104,61,103,61,104,61,114,70,35,39,66]
private def lf_295 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,122,112,45,114,116,52,98,98,124,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,71,67,73,68,71,68,72,68,73,69,71,69,72,69,73,70,71,70,72,70,73,71,73,72,73] : List Nat) (List.append (List.append (List.append lb_295_0 lb_295_1) (List.append lb_295_2 lb_295_3)) (List.append (List.append lb_295_4 lb_295_5) (List.append lb_295_6 (List.append lb_295_7 lb_295_8))))
private def lf_296 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,88,41,50,57,43,113,94,48,64,125,52,98,99,55,49,72,124] : List Nat) ([109,71,49,36,114,70,71,71,49,65,71,73,71,65,72,65,73] : List Nat)
private def lf_297 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,88,41,50,57,43,113,94,48,80,67,52,98,99,55,49,72,62,52,83,124] : List Nat) ([109,71,48,36,114,37,69,70,70,71,48,65,71,73,71,65,72,66,76] : List Nat)
private def lb_298_0 : List Nat := [68,61,103,61,114,99,75,71,47,40,36,99,33,39,49,36,44,63,45,83,51,59,80,116,71,47,66,71,99,108,74,59,36,114,67,58,73,81,74,59,65,71,75,71,65,72,65,72,66,65,61,103,76,68,36,36,114,99,75,71]
private def lb_298_1 : List Nat := [47,40,36,71,47,99,35,39,68,66,71,99,33,39,68,36,44,63,45,83,51,54,123,39,67,105,51,65,72,71,68,99,77,70,82,37,69,36,114,99,107,56,47,36,115,55,49,56,47,37,71,65,76,65,72,65,72,71,68,37]
private def lb_298_2 : List Nat := [69,37,71,37,60,76,71,65,71,99,90,75,56,47,36,115,99,122,109,37,69,36,114,37,38,37,69,37,71,76,71,65,71,65,72,65,73,56,47,37,71,37,71,65,76,65,72,65,72,99,122,109,37,69,36,114,37,58,37,69]
private def lb_298_3 : List Nat := [37,71,37,38,76,71,65,71,65,72,65,75,65,72,99,122,107,56,47,36,115,56,58,56,47,37,71,55,49,65,76,65,72,65,72,65,77,68,36,67,58,65,71,75,71,65,72,99,75,71,47,40,36,56,47,71,47,99,35,39]
private def lb_298_4 : List Nat := [69,66,71,99,33,39,69,36,44,63,45,83,51,54,123,39,68,125,100,65,72,65,76]
private def lf_298 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,88,41,50,57,45,114,116,52,98,99,55,53,125,124] : List Nat) (List.append (List.append lb_298_0 lb_298_1) (List.append lb_298_2 (List.append lb_298_3 lb_298_4)))
private def lf_299 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,88,41,49,119,41,120,70,43,121,65,46,63,108,48,64,125,52,98,73,55,41,47,57,101,104,124] : List Nat) ([79,65,70,65,70,64,59,58,114,65,70,64,48,64,48,64,48,59,48,74,71,74,67,72,66,74,71,99,114,71,93,71,93,70,81,70,81,71,93,70,70,65,70,70,70,70,70,71,94,76,71,76,67,76,66,76,71,69,72] : List Nat)
private def lb_300_0 : List Nat := [90,75,99,90,67,71,49,61,103,70,71,70,71,40,59,40,59,90,74,55,103,43,37,42,70,56,36,42,59,42,59,99,35,39,71,98,79,67,66,99,114,61,115,61,115,57,115,57,115,68,49,72,75,75,76,72,66,65,72,67]
private def lb_300_1 : List Nat := [66,99,33,39,71,36,44,63,45,83,51,54,123,39,64,73,105,74,87,67,67,73,40,36,99,90,67,64,116,64,60,55,103,56,36,64,49,64,49,55,115,55,115,90,67,64,116,64,60,55,103,56,36,64,49,64,49,55,115,55]
private def lb_300_2 : List Nat := [115,33,39,58,36,44,63,47,100,55,55,49,69,73,111,83,64,76,59,70,70,70,70,37,49,37,49,66,71,76,71,65,72,65,72]
private def lf_300 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,88,41,50,58,43,121,65,46,63,108,48,64,125,52,98,73,55,41,47,124] : List Nat) (List.append lb_300_0 (List.append lb_300_1 lb_300_2))
private def lf_301 : LTree := LTree.leaf ([78,36,43,100,36,82,56,38,107,54,39,49,55,45,114,94,50,58,63,55,41,47,62,44,112,124] : List Nat) ([107,71,49,40,36,71,49,66,71,73,77,65,72,71,77] : List Nat)
private def lb_302_0 : List Nat := [75,99,111,61,115,71,48,70,73,70,73,76,66,65,72,40,36,99,111,71,48,52,114,70,73,73,74,76,66,65,72,40,84,66,71,99,79,71,48,99,112,40,62,36,114,37,69,36,80,37,105,37,69,37,69,65,71,73,71,65]
private def lb_302_1 : List Nat := [66,65,73,71,48,70,73,99,112,37,105,36,114,37,69,38,36,39,73,37,69,37,69,36,114,65,71,73,71,65,72,65,73,76,66,65,72,65,72,66,77]
private def lf_302 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,88,39,79,120,45,114,94,48,72,75,50,58,63,55,41,47,62,40,115,124] : List Nat) (List.append lb_302_0 lb_302_1)
private def lf_303 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,88,41,49,119,45,114,70,46,71,102,48,72,75,50,58,63,55,41,47,57,105,50,64,83,120,124] : List Nat) ([112,65,70,65,70,64,59,58,114,65,70,64,48,65,70,49,115,74,71,74,67,72,66,74,71,69,77] : List Nat)
private def lf_304 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,88,41,50,81,46,64,41,48,72,75,50,58,63,55,41,47,59,113,82,64,83,120,124] : List Nat) ([110,71,48,71,48,40,36,70,70,71,48,76,66,66,71,76,66,66,72,66,76] : List Nat)
private def lf_305 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,88,41,49,118,44,47,98,46,56,46,48,64,103,48,80,67,52,98,99,55,49,75,62,40,115,124] : List Nat) ([122,110,64,114,64,114,64,114,80,104,71,48,64,114,64,49,74,72,74,72,77,69,74,71,97,77,73,75,68,71,67,97,74,72,65,80,66,76] : List Nat)
private def lf_306 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,88,41,49,118,44,47,98,46,64,41,48,72,75,48,104,71,52,98,99,55,49,75,62,40,115,66,125,39,124] : List Nat) ([122,110,70,81,52,93,71,48,71,48,97,70,76,66,80,65,72,67,70,81,70,70,71,48,52,93,70,70,76,66,77,73,77,69,76,66,70,77] : List Nat)
private def lf_307 : LTree := LTree.leaf ([82,36,43,100,36,82,60,38,107,54,39,49,55,44,47,98,46,64,41,48,72,75,50,58,63,55,41,47,57,112,87,62,40,115,124] : List Nat) ([122,112,40,58,36,114,37,69,41,48,61,103,37,69,37,69,37,69,65,71,73,71,65,72,65,73] : List Nat)
private def lf_308 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,88,41,50,61,45,114,70,46,79,73,48,72,75,50,58,63,55,41,47,57,112,87,62,40,115,124] : List Nat) ([113,80,104,81,48,64,59,58,115,64,48,64,48,64,59,49,115,64,48,74,71,74,71,97,79,70,73,75,68,71,74,71,69,77] : List Nat)
private def lh_309_0 : List Nat := [79,36,43,100,36,82,76,38,122,88,41,50,81,48,64,103,48,80,67,52,98,99,55,49,99,124,65,70,65,72,65,73,65,76,66,67,66,68,66,69,66,70,66,72,66,76,67,70,67,71,67,73,67,76,68,70,68,71,68,72]
private def lh_309_1 : List Nat := [68,73,68,76,69,70,69,71,69,72,69,73,69,76,70,71,70,72,70,73,70,74,70,75,71,73,71,76,72,73,72,76,73,74,74,76,75,76]
private def lb_309_0 : List Nat := [77,70,81,71,48,71,48,61,114,70,81,70,70,71,48,76,66,99,35,39,74,73,71,76,66,99,75,99,74,80,104,43,37,80,104,43,93,43,93,67,66,79,76,67,66,99,35,39,75,67,73,62,82,62,105,99,35,39,76,37]
private def lb_309_1 : List Nat := [49,66,71,99,90,74,99,78,70,81,97,76,79,74,72,65,80,75,71,48,71,48,99,35,39,77,70,81,70,70,71,48,70,70,76,66,77,73,77,69,76,66,97,77,73,75,68,71,67,99,35,39,78,56,36,55,103,80,104,56]
private def lb_309_2 : List Nat := [91,81,48,56,36,56,48,56,48,80,104,99,35,39,79,79,76,71,75,99,35,39,80,71,73,65,72,99,33,39,76,36,44,63,45,83,51,54,123,39,64,88,69]
private def lf_309 : LTree := LTree.leaf (List.append lh_309_0 lh_309_1) (List.append lb_309_0 (List.append lb_309_1 lb_309_2))
private def lb_310_0 : List Nat := [90,74,55,103,55,103,42,71,43,36,42,69,67,73,67,65,99,109,42,71,36,114,37,38,36,60,42,70,67,71,72,66,65,73,99,75,99,90,76,40,36,40,36,39,81,39,69,40,36,66,67,66,71,66,72,66,72,99,90,77]
private def lb_310_1 : List Nat := [65,70,64,81,64,59,58,114,65,70,64,48,65,70,58,114,74,67,74,67,72,65,74,71,99,110,70,81,70,70,71,48,61,114,70,81,70,70,71,48,76,66,97,70,77,74,71,68,75,76,66,76,66,70,77,40,36,46,58,39]
private def lb_310_2 : List Nat := [81,45,80,46,58,99,110,40,59,46,70,39,71,40,59,67,71,66,72,71,73,66,71,66,72,99,122,109,58,114,64,81,64,59,65,70,64,48,64,59,65,70,58,115,74,67,74,71,72,65,74,71,72,75,67,73]
private def lf_310 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,108,41,49,119,45,114,94,50,58,63,55,41,47,124] : List Nat) (List.append lb_310_0 (List.append lb_310_1 lb_310_2))
private def lb_311_0 : List Nat := [77,58,116,99,33,38,122,36,44,63,45,83,51,64,40,120,68,37,99,107,74,70,71,49,71,116,58,37,40,36,76,72,66,71,72,66,66,72,77,74,58,115,67,59,58,37,58,37,75,66,72,76,99,122,109,58,116,43,91,68]
private def lb_311_1 : List Nat := [37,43,93,58,115,58,37,75,66,72,76,72,66,75,76,67,74,72,66,75,76,99,109,75,66,72,76,70,73,72,66,75,76]
private def lf_311 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,122,112,41,73,36,45,114,94,50,58,63,55,41,47,57,77,100,124] : List Nat) (List.append lb_311_0 lb_311_1)
private def lf_312 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,91,41,49,119,41,88,87,45,114,94,50,58,63,55,41,47,57,94,43,124] : List Nat) ([107,70,69,58,38,59,81,70,69,58,37,40,36,72,78,66,71,72,66,66,72,72,65] : List Nat)
private def lf_313 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,88,39,72,59,41,73,36,45,114,94,48,87,110,50,58,63,55,41,47,57,88,109,124] : List Nat) ([122,110,61,115,58,114,59,48,58,114,69,38,72,75,72,66,72,66,75,76] : List Nat)
private def lf_314 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,91,41,49,119,41,88,118,48,64,105,48,96,100,52,98,99,55,49,47,59,121,57,124] : List Nat) ([112,80,93,71,48,71,48,72,37,70,93,70,70,71,48,61,114,80,93,76,66,70,75,73,71,76,66,73,78] : List Nat)
private def lb_315_0 : List Nat := [90,76,80,93,79,115,80,93,79,115,79,115,40,36,99,35,39,86,79,73,66,71,99,113,52,93,37,47,36,114,37,58,37,58,36,60,51,115,36,114,36,114,70,75,65,71,73,71,65,78,66,72,99,33,39,86,36,44,63,45]
private def lb_315_1 : List Nat := [83,51,54,123,39,64,72,117]
private def lf_315 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,91,41,49,119,41,88,118,48,64,105,48,96,100,52,98,99,55,49,47,60,36,79,124] : List Nat) (List.append lb_315_0 lb_315_1)
private def lb_316_0 : List Nat := [75,99,90,76,68,37,40,36,99,122,110,61,115,61,115,68,49,37,71,37,71,72,75,75,76,72,66,65,72,68,36,40,36,99,35,39,85,98,79,75,72,66,71,75,71,66,72,99,33,39,85,36,44,63,45,83,51,54,123,39]
private def lb_316_1 : List Nat := [64,73,78,58,38,59,81,99,122,110,61,115,55,105,36,60,37,60,59,61,59,61,72,75,65,72,72,66,72,73,58,37,40,36,99,35,39,87,98,79,72,78,66,71,72,66,66,72,99,33,39,87,36,44,63,45,83,51,54,123]
private def lb_316_2 : List Nat := [39,64,73,78]
private def lf_316 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,91,41,49,119,41,88,118,48,64,105,48,96,100,52,98,99,55,49,47,124] : List Nat) (List.append lb_316_0 (List.append lb_316_1 lb_316_2))
private def lf_317 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,73,36,43,121,65,48,64,125,52,98,99,55,49,47,124] : List Nat) ([110,58,114,36,114,37,38,37,58,36,60,36,114,58,37,36,114,72,75,65,71,72,66,65,73] : List Nat)
private def lb_318_0 : List Nat := [77,77,70,65,70,68,37,58,115,58,37,58,37,75,66,74,71,99,111,74,70,74,70,68,37,58,115,58,37,75,66,67,71,72,66,67,73,72,66,99,111,74,58,65,70,64,59,74,80,74,80,64,48,65,70,74,71,74,71,74]
private def lb_318_1 : List Nat := [71,67,73,99,122,108,80,93,68,36,80,93,81,70,67,103,40,36,80,93,39,70,75,72,66,71,97,79,69,74,67,73,71,66,72,75,77]
private def lf_318 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,122,112,41,73,36,45,114,68,46,56,69,50,58,63,55,41,47,57,94,43,124] : List Nat) (List.append lb_318_0 lb_318_1)
private def lf_319 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,112,41,73,36,45,114,69,46,64,41,50,58,63,52,114,42,55,49,47,64,83,120,124] : List Nat) ([122,109,58,39,68,48,58,39,68,48,58,115,67,59,58,37,72,73,69,72,69,74,72,66,69,72] : List Nat)
private def lb_320_0 : List Nat := [90,77,58,39,68,48,58,39,68,48,58,115,67,59,58,37,68,48,99,35,39,91,72,73,99,122,107,71,115,58,39,40,36,58,37,40,36,40,59,72,73,66,71,72,66,66,72,66,72,99,122,109,58,39,68,48,58,39,68,48]
private def lb_320_1 : List Nat := [58,115,68,48,43,114,72,73,67,71,72,66,67,74,67,73,72,66,99,33,39,91,36,44,63,45,83,51,54,123,39,64,73,63,99,122,107,74,115,58,39,40,36,40,36,40,36,40,59,72,73,66,71,72,66,66,72,66,72]
private def lf_320 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,122,112,41,73,36,45,114,69,46,64,41,50,58,63,52,114,42,55,49,47,124] : List Nat) (List.append lb_320_0 lb_320_1)
private def lb_321_0 : List Nat := [90,75,70,71,99,112,68,36,36,114,37,38,37,58,68,38,36,114,36,114,37,49,75,72,65,71,73,71,65,72,40,36,70,71,58,37,40,36,40,36,40,59,99,112,61,115,37,38,36,114,37,38,37,58,36,60,36,61,36,114]
private def lb_321_1 : List Nat := [36,114,37,49,65,75,65,71,73,71,65,72,66,71,72,66,66,72,99,112,52,93,37,38,36,114,37,58,37,58,36,60,51,115,36,114,36,114,37,49,70,75,65,71,73,71,65,72]
private def lf_321 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,112,41,73,36,44,47,98,46,56,46,48,64,125,52,98,99,55,49,47,62,67,116,124] : List Nat) (List.append lb_321_0 lb_321_1)
private def lf_322 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,112,41,73,36,45,114,69,46,64,41,48,96,82,50,58,63,55,41,47,57,88,84,62,64,83,124] : List Nat) ([122,110,80,104,65,70,64,59,65,70,64,48,64,59,65,70,97,69,80,70,75,66,71,72,80,104,74,71,74,71,97,69,80,70,75,66,71,74,71,69,80] : List Nat)
private def lb_323_0 : List Nat := [90,75,99,33,39,75,36,44,63,45,83,51,54,123,39,71,79,45,99,122,110,65,70,65,70,64,59,58,114,64,48,64,48,65,70,97,69,80,76,75,65,71,72,49,116,74,71,74,71,97,69,80,76,75,65,71,74,67,69,80]
private def lb_323_1 : List Nat := [40,36,70,116,58,37,40,36,40,36,40,59,99,35,39,95,99,122,110,65,70,65,70,64,59,58,114,64,48,64,48,65,70,97,69,80,76,75,65,71,72,49,116,64,59,74,71,74,71,97,69,80,76,75,65,71,74,71,69,80]
private def lb_323_2 : List Nat := [66,71,72,66,66,72,99,33,39,95,36,44,63,45,83,51,54,123,39,64,72,116,76,112,43]
private def lf_323 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,122,112,41,73,36,45,114,69,46,64,41,48,96,82,50,58,63,55,41,47,57,88,110,69,51,43,124] : List Nat) (List.append lb_323_0 (List.append lb_323_1 lb_323_2))
private def lb_324_0 : List Nat := [90,70,61,115,61,103,71,48,61,114,70,93,70,70,61,103,61,114,61,114,99,79,77,70,65,70,71,48,64,59,70,93,64,59,84,48,74,71,74,71,80,73,74,71,99,113,77,70,65,70,80,104,64,59,80,104,64,48,64,59]
private def lb_324_1 : List Nat := [49,70,74,71,74,71,69,74,74,71,99,113,80,91,80,91,71,48,71,48,70,93,70,70,80,91,80,91,76,66,69,72,79,74,76,66,80,61,115,71,48,71,48,61,114,70,93,70,70,71,48,61,114,61,114,99,35,39,96,76]
private def lb_324_2 : List Nat := [66,99,90,75,99,114,37,49,71,48,52,114,37,49,37,49,70,73,70,73,76,66,65,72,70,82,40,36,70,82,58,37,40,36,40,36,40,59,40,83,76,82,66,71,72,66,66,72,66,80,73,71,76,66,99,33,39,96,36,44]
private def lb_324_3 : List Nat := [63,45,83,51,54,123,39,64,73,106,74,87,67]
private def lf_324 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,122,112,41,73,36,45,114,69,46,64,41,48,96,100,52,98,99,55,49,47,62,67,116,124] : List Nat) (List.append (List.append lb_324_0 lb_324_1) (List.append lb_324_2 lb_324_3))
private def lb_325_0 : List Nat := [68,61,103,61,114,99,75,99,108,46,60,46,58,45,82,46,47,68,73,68,71,66,72,66,65,36,114,51,104,99,108,46,60,46,47,46,58,45,82,68,73,68,71,66,72,66,65,65,71,99,108,67,60,46,47,46,58,45,82,46]
private def lb_325_1 : List Nat := [47,68,73,68,71,66,72,66,65,65,72,61,103,77,99,75,74,58,36,114,99,109,56,37,40,38,55,105,56,37,40,70,66,75,66,72,68,73,74,58,73,91,65,71,66,65,65,72,65,73,68,37,36,114,37,38,67,59,68,37]
private def lb_325_2 : List Nat := [99,90,77,68,37,36,114,37,38,67,59,68,37,99,110,46,47,46,58,37,37,46,47,75,65,68,71,65,72,68,73,65,71,65,72,65,73,99,109,73,68,65,71,73,71,65,72,99,75,74,59,36,114,73,81,74,59,99,122,109]
private def lb_325_3 : List Nat := [68,37,36,114,37,58,67,59,68,37,37,38,65,71,66,76,65,72,65,73,65,71,99,122,109,68,37,36,114,37,38,67,59,68,37,40,69,65,71,66,75,65,72,65,73,65,72,65,73,65,71,99,75,99,122,109,36,114,37,38]
private def lb_325_4 : List Nat := [37,58,68,38,45,80,75,72,65,71,65,72,65,73,36,114,99,122,109,37,58,36,114,37,38,37,58,37,60,75,71,65,71,65,72,65,73,99,122,109,68,37,36,114,37,38,37,58,45,80,75,72,65,71,65,72,65,73,99,122]
private def lb_325_5 : List Nat := [109,68,37,36,114,37,58,67,59,68,37,68,76,65,71,65,72,65,73,65,71,99,122,109,68,37,36,114,37,38,67,59,68,37,45,80,68,75,65,71,65,72,65,73,65,72,65,73,65,72,65,73]
private def lf_325 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,122,112,43,98,61,48,64,125,52,98,99,55,53,125,124] : List Nat) (List.append (List.append lb_325_0 (List.append lb_325_1 lb_325_2)) (List.append lb_325_3 (List.append lb_325_4 lb_325_5)))
private def lh_326_0 : List Nat := [79,36,43,100,36,82,76,38,122,89,41,50,81,48,57,42,48,80,67,52,98,99,55,49,72,124,65,70,65,72,65,73,65,75,66,67,66,68,66,69,66,70,66,72,66,75,67,70,67,71,67,73,67,75,68,70,68,71,68,72]
private def lh_326_1 : List Nat := [68,73,68,75,69,70,69,71,69,72,69,73,69,75,70,71,70,72,70,73,70,74,70,76,71,73,71,75,72,73,72,75,73,74,74,75,75,76]
private def lb_326_0 : List Nat := [77,67,70,68,37,68,37,61,114,67,70,67,59,68,37,75,66,99,33,39,74,36,44,63,45,83,51,54,123,64,64,73,37,73,71,75,66,99,76,99,74,80,104,43,37,80,104,43,81,43,81,67,66,79,75,67,66,99,33,39]
private def lb_326_1 : List Nat := [75,36,44,63,45,83,51,54,123,64,64,72,116,67,73,62,81,62,104,99,33,39,76,36,44,63,45,83,51,54,123,64,64,73,37,37,49,66,71,99,90,74,99,78,67,70,97,75,79,74,72,65,80,76,68,37,68,37,99,33]
private def lb_326_2 : List Nat := [39,77,36,44,63,45,83,51,54,123,64,64,72,116,67,70,67,59,68,37,67,59,75,66,77,73,77,69,75,66,97,77,73,76,68,71,67,99,33,39,78,36,44,63,45,83,51,54,123,64,64,72,116,74,87,67,56,47,55,103]
private def lb_326_3 : List Nat := [80,104,56,91,56,47,81,37,56,37,56,37,80,104,99,33,39,79,36,44,63,45,83,51,54,123,64,64,72,116,74,87,67,79,75,71,76,99,33,39,80,36,44,63,45,83,51,54,123,64,64,72,116,74,87,67,71,73,65,72]
private def lb_326_4 : List Nat := [99,33,39,76,36,44,63,45,83,51,54,123,64,64,88,69]
private def lf_326 : LTree := LTree.leaf (List.append lh_326_0 lh_326_1) (List.append (List.append lb_326_0 lb_326_1) (List.append lb_326_2 (List.append lb_326_3 lb_326_4)))
private def lh_327_0 : List Nat := [76,36,43,100,36,82,76,38,122,112,45,114,93,50,58,63,55,46,63,124,65,72,65,73,66,67,66,68,66,69,66,70,66,72,67,71,67,73,68,71,68,72,68,73,69,71,69,72,69,73,70,71,70,72,70,73,71,73,72,73]
private def lh_327_1 : List Nat := [73,74]
private def lb_327_0 : List Nat := [73,99,75,71,47,99,33,39,70,36,44,63,45,83,51,54,123,64,40,36,99,68,40,72,40,38,55,104,40,72,68,69,58,39,58,115,58,37,57,115,57,115,69,33,39,72,36,44,63,45,83,51,54,123,64,64,72,116,71,47]
private def lb_327_1 : List Nat := [99,33,39,73,36,44,63,45,83,51,54,123,64,65,80,75,66,71,76,71,66,72,99,90,70,67,70,61,103,61,105,61,114,67,70,61,38,61,103,35,39,99,99,67,99,33,39,82,36,44,63,45,83,51,54,123,64,55,103,61]
private def lb_327_2 : List Nat := [103,74,42,70,55,103,42,70,99,33,39,83,36,44,63,45,83,51,54,123,64,65,80,75,67,73,99,70,61,116,99,33,39,84,36,44,63,45,83,51,54,123,64,64,76,59,61,114,61,114,61,114,70,33,39,88,36,44,63,45]
private def lb_327_3 : List Nat := [83,51,54,123,64,64,72,116,99,33,39,89,36,44,63,45,83,51,54,123,64,64,76,59,99,90,69,58,114,65,81,64,59,58,114,64,48,58,37,58,37,99,33,39,90,36,44,63,45,83,51,54,123,64,64,76,59,75,71,47]
private def lb_327_4 : List Nat := [71,47,99,33,39,93,36,44,63,45,83,51,54,123,64,64,73,37,40,36,40,36,40,36,40,59,76,72,66,71,99,33,39,94,36,44,63,45,83,51,54,123,64,64,72,116,66,72,99,33,39,97,36,44,63,45,83,51,54,123]
private def lb_327_5 : List Nat := [64,64,72,116,67,73,99,33,39,98,36,44,63,45,83,51,54,123,64,65,72]
private def lf_327 : LTree := LTree.leaf (List.append lh_327_0 lh_327_1) (List.append (List.append lb_327_0 (List.append lb_327_1 lb_327_2)) (List.append lb_327_3 (List.append lb_327_4 lb_327_5)))
private def lb_328_0 : List Nat := [73,99,67,99,68,40,38,99,73,36,115,99,107,36,115,36,60,55,36,65,72,65,72,71,67,99,107,46,58,67,71,66,72,72,65,65,72,71,67,73,36,115,99,75,99,107,40,38,39,70,55,37,66,72,71,67,99,107,46,58]
private def lb_328_1 : List Nat := [67,71,65,72,68,66,36,114,36,60,36,58,67,71,99,122,107,36,114,36,60,36,58,67,71,65,72,65,66,65,72,65,66,99,74,56,47,99,108,36,115,36,115,55,36,36,60,65,72,65,72,65,72,42,71,42,60,42,69,67]
private def lb_328_2 : List Nat := [66,67,65,67,66,99,90,75,42,71,37,71,36,114,99,122,108,36,115,55,49,55,36,36,60,36,115,65,72,65,72,71,68,36,58,36,60,36,114,67,71,99,75,67,71,65,72,99,122,108,36,115,37,59,55,36,36,60,36,115]
private def lb_328_3 : List Nat := [36,60,56,69,65,72,65,72,65,75,65,72,99,122,108,36,115,56,36,55,36,36,60,36,115,55,49,65,72,65,72,65,75,99,122,108,36,115,37,49,55,36,36,60,36,115,65,72,65,72,71,74,99,74,55,103,99,108,46,58]
private def lb_328_4 : List Nat := [46,58,67,71,66,72,66,72,42,72,42,60,67,66,67,65,67,66,99,76,46,58,99,109,65,48,64,81,64,59,65,48,64,48,64,48,64,59,74,67,74,67,72,65,74,71,74,67,46,58,67,71,66,72,99,122,109,65,48,64]
private def lb_328_5 : List Nat := [81,64,59,65,81,64,48,64,48,64,59,65,48,74,67,74,67,72,65,74,71,72,76,99,108,46,58,40,59,46,58,67,71,66,72,67,74,65,72,99,75,99,107,40,38,55,105,55,37,39,70,66,72,68,73,99,107,46,58,46]
private def lb_328_6 : List Nat := [69,67,71,65,72,65,73,36,114,37,38,36,58,36,60,67,71,99,122,107,36,114,37,38,36,58,36,60,67,71,65,72,65,73,65,72,65,73,99,73,99,74,61,104,99,35,38,107,73,72,73,72,73,71,71,66,71,73,99,74]
private def lb_328_7 : List Nat := [55,103,42,69,42,69,67,73,99,107,61,116,36,60,72,70,72,66,72,66,65,72,67,66,99,107,65,48,64,104,64,59,64,59,64,48,74,71,74,67,72,66,74,71,74,67,71,66,99,75,40,36,99,35,38,108,67,71,65,72]
private def lb_328_8 : List Nat := [65,72,99,107,42,70,61,114,67,71,72,66,66,72,72,66,65,72,99,68,39,70,99,105,57,115,74,71,65,72,72,66,65,72,72,65,55,37,68,69,58,36,99,105,37,49,57,115,57,115,74,71,65,72,72,66,65,72,71,74]
private def lb_328_9 : List Nat := [42,58,42,58,69,73,99,90,70,43,38,40,36,42,69,40,36,42,58,42,58,40,59,40,59,79,61,104,61,104,61,114,99,122,111,61,114,36,58,61,36,61,36,62,48,62,48,73,71,73,71,73,72,72,67,99,122,111,61,104]
private def lb_328_10 : List Nat := [64,58,61,36,61,36,62,48,62,48,73,72,73,72,73,71,73,72,71,66,99,122,111,61,104,61,114,61,36,61,36,62,48,62,48,73,72,73,71,73,72,61,103,61,36,61,36,62,48,62,48,73,72,73,72,73,71,73,71,73]
private def lb_328_11 : List Nat := [72,99,122,111,61,104,61,104,61,114,52,103,51,91,61,103,61,36,61,36,62,48,62,48,73,72,73,72,73,71,73,71,73,72,57,115,57,115,37,49,37,49,74,71,65,72,72,66,65,72,99,79,43,38,40,36,42,69,40,36]
private def lb_328_12 : List Nat := [42,58,42,58,40,59,40,59,67,71,67,71,66,72,99,112,80,93,80,81,80,93,80,115,79,104,80,81,79,104,79,104,80,115,80,115,79,66,73,72,73,71,79,66,79,67,35,38,123,99,69,99,90,67,55,103,99,122,105,37]
private def lb_328_13 : List Nat := [48,46,58,46,47,74,71,68,71,65,72,65,72,64,47,55,48,55,103,67,35,39,36,99,67,64,58,55,103,55,103,67,70,99,33,39,36,36,44,65,45,67,108,54,123,39,64,59,64,48,61,103,61,114,61,114,70,73,99,90]
private def lb_328_14 : List Nat := [75,58,116,99,122,107,37,49,37,49,61,115,55,60,55,60,72,69,73,74,72,66,65,72,71,74,58,38,58,37,58,115,99,122,107,58,38,58,115,58,71,58,71,72,73,72,69,72,66,72,66,72,73,99,122,107,49,60,58,38]
private def lb_328_15 : List Nat := [40,36,58,71,58,71,72,73,66,71,72,66,72,73,99,35,39,37,58,71,58,71,72,73,72,69,99,33,39,37,36,44,63,45,83,51,54,123,42,64,76,59,72,66,72,66,72,73,99,74,42,70,42,70,67,73,99,35,39,38]
private def lb_328_16 : List Nat := [73,71,71,66,98,75,74,71,99,74,42,72,42,72,67,73,99,33,39,38,36,44,63,45,83,51,54,125,54,64,73,63,73,71,71,66,74,71,65,72,35,39,42,99,35,39,55,99,35,39,67,99,73,66,71,99,35,39,70,65]
private def lb_328_17 : List Nat := [72,99,76,68,36,99,35,39,70,40,36,99,68,40,83,40,38,55,104,40,83,68,69,58,39,58,115,58,37,57,115,57,115,69,35,39,72,68,36,99,35,39,73,66,71,75,71,66,72,99,90,70,70,81,61,103,61,104,61,114]
private def lb_328_18 : List Nat := [70,81,61,37,61,103,35,39,81,99,73,67,71,67,71,65,72,99,67,99,35,39,82,55,103,61,103,74,42,70,55,103,42,70,99,35,39,83,67,73,99,70,61,115,99,35,39,84,61,114,61,114,61,114,70,35,39,88,99,35]
private def lb_328_19 : List Nat := [39,89,99,90,69,58,114,65,70,64,59,58,114,64,48,58,37,58,37,99,35,39,90,76,68,36,68,36,99,35,39,93,40,36,40,36,40,36,40,59,75,72,66,71,99,35,39,94,66,72,99,35,39,97,67,73,99,73,99,33]
private def lb_328_20 : List Nat := [39,70,36,44,63,45,83,51,54,123,64,68,71,65,72,99,35,39,98,65,72,99,35,39,100]
private def lf_328 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,122,112,45,114,116,52,103,116,124,65,72,66,67,66,68,66,69,66,70,66,72,67,71,68,71,68,72,69,71,69,72,70,71,70,72,72,73] : List Nat) (List.append (List.append (List.append (List.append lb_328_0 lb_328_1) (List.append lb_328_2 (List.append lb_328_3 lb_328_4))) (List.append (List.append lb_328_5 lb_328_6) (List.append lb_328_7 (List.append lb_328_8 lb_328_9)))) (List.append (List.append (List.append lb_328_10 lb_328_11) (List.append lb_328_12 (List.append lb_328_13 lb_328_14))) (List.append (List.append lb_328_15 (List.append lb_328_16 lb_328_17)) (List.append lb_328_18 (List.append lb_328_19 lb_328_20)))))
private def lb_329_0 : List Nat := [72,99,35,37,50,98,69,99,35,38,56,99,68,99,35,38,61,98,69,73,55,114,99,35,38,74,98,69,99,73,99,76,55,114,99,35,38,75,98,69,37,49,65,74,65,72,99,77,40,58,40,36,99,35,38,76,39,81,40,59]
private def lb_329_1 : List Nat := [66,74,66,71,66,72,99,35,38,85,99,35,38,88,98,69,65,74,99,76,99,35,38,75,40,58,99,75,99,107,55,115,55,105,55,105,40,59,66,74,68,73,68,73,37,47,37,38,37,38,99,122,107,37,38,37,38,74,71,65]
private def lb_329_2 : List Nat := [71,65,73,65,73,37,49,74,71,65,71,99,122,107,37,47,37,38,37,38,37,49,74,71,65,71,65,73,65,73,65,73,65,73,99,75,64,61,37,47,37,47,99,90,75,64,61,37,47,37,47,37,38,74,71,65,71,99,109,37]
private def lb_329_3 : List Nat := [47,37,47,74,71,65,71,65,73,65,73,99,109,68,47,68,36,68,58,68,58,67,69,68,36,67,69,68,72,75,65,75,74,75,74,37,38,74,71,65,71,99,75,74,71,65,71,65,73,99,35,38,89,65,73,99,75,74,71,65]
private def lb_329_4 : List Nat := [71,99,33,38,89,36,44,63,45,83,51,54,123,39,66,93,63,65,73,40,59,74,71,66,71,66,72,99,35,38,90,99,90,75,99,122,107,55,115,55,105,46,104,40,59,55,105,66,74,68,73,66,76,37,47,37,38,37,69,99]
private def lb_329_5 : List Nat := [122,107,37,38,37,69,37,38,74,71,65,71,65,73,74,76,37,49,37,38,74,71,65,71,99,122,107,37,47,37,38,37,69,37,49,37,38,74,71,65,71,65,73,74,76,65,73,74,76,98,69,37,49,99,73,65,74,65,72,99]
private def lb_329_6 : List Nat := [35,38,100,98,69,65,74,65,72,99,35,38,106,98,69,99,35,39,101,98,69]
private def lf_329 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,122,112,50,63,108,124,66,67,66,68,66,69,66,70,66,72,67,71,68,71,69,71,70,71] : List Nat) (List.append (List.append lb_329_0 (List.append lb_329_1 lb_329_2)) (List.append (List.append lb_329_3 lb_329_4) (List.append lb_329_5 lb_329_6)))
private def lf_330 : LTree := LTree.leaf ([73,36,43,100,36,82,76,41,51,43,124,67,71,68,71,69,71,70,71] : List Nat) ([66,99,35,36,100,98,69,35,39,102] : List Nat)
private def dagTree : LTree := (LTree.node 165 (LTree.node 82 (LTree.node 41 (LTree.node 20 (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_0 lf_1) (LTree.node 1 lf_2 (LTree.node 1 lf_3 lf_4))) (LTree.node 2 (LTree.node 1 lf_5 lf_6) (LTree.node 1 lf_7 (LTree.node 1 lf_8 lf_9)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_10 lf_11) (LTree.node 1 lf_12 (LTree.node 1 lf_13 lf_14))) (LTree.node 2 (LTree.node 1 lf_15 lf_16) (LTree.node 1 lf_17 (LTree.node 1 lf_18 lf_19))))) (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_20 lf_21) (LTree.node 1 lf_22 (LTree.node 1 lf_23 lf_24))) (LTree.node 2 (LTree.node 1 lf_25 lf_26) (LTree.node 1 lf_27 (LTree.node 1 lf_28 lf_29)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_30 lf_31) (LTree.node 1 lf_32 (LTree.node 1 lf_33 lf_34))) (LTree.node 3 (LTree.node 1 lf_35 (LTree.node 1 lf_36 lf_37)) (LTree.node 1 lf_38 (LTree.node 1 lf_39 lf_40)))))) (LTree.node 20 (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_41 lf_42) (LTree.node 1 lf_43 (LTree.node 1 lf_44 lf_45))) (LTree.node 2 (LTree.node 1 lf_46 lf_47) (LTree.node 1 lf_48 (LTree.node 1 lf_49 lf_50)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_51 lf_52) (LTree.node 1 lf_53 (LTree.node 1 lf_54 lf_55))) (LTree.node 2 (LTree.node 1 lf_56 lf_57) (LTree.node 1 lf_58 (LTree.node 1 lf_59 lf_60))))) (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_61 lf_62) (LTree.node 1 lf_63 (LTree.node 1 lf_64 lf_65))) (LTree.node 2 (LTree.node 1 lf_66 lf_67) (LTree.node 1 lf_68 (LTree.node 1 lf_69 lf_70)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_71 lf_72) (LTree.node 1 lf_73 (LTree.node 1 lf_74 lf_75))) (LTree.node 3 (LTree.node 1 lf_76 (LTree.node 1 lf_77 lf_78)) (LTree.node 1 lf_79 (LTree.node 1 lf_80 lf_81))))))) (LTree.node 41 (LTree.node 20 (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_82 lf_83) (LTree.node 1 lf_84 (LTree.node 1 lf_85 lf_86))) (LTree.node 2 (LTree.node 1 lf_87 lf_88) (LTree.node 1 lf_89 (LTree.node 1 lf_90 lf_91)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_92 lf_93) (LTree.node 1 lf_94 (LTree.node 1 lf_95 lf_96))) (LTree.node 2 (LTree.node 1 lf_97 lf_98) (LTree.node 1 lf_99 (LTree.node 1 lf_100 lf_101))))) (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_102 lf_103) (LTree.node 1 lf_104 (LTree.node 1 lf_105 lf_106))) (LTree.node 2 (LTree.node 1 lf_107 lf_108) (LTree.node 1 lf_109 (LTree.node 1 lf_110 lf_111)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_112 lf_113) (LTree.node 1 lf_114 (LTree.node 1 lf_115 lf_116))) (LTree.node 3 (LTree.node 1 lf_117 (LTree.node 1 lf_118 lf_119)) (LTree.node 1 lf_120 (LTree.node 1 lf_121 lf_122)))))) (LTree.node 21 (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_123 lf_124) (LTree.node 1 lf_125 (LTree.node 1 lf_126 lf_127))) (LTree.node 2 (LTree.node 1 lf_128 lf_129) (LTree.node 1 lf_130 (LTree.node 1 lf_131 lf_132)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_133 lf_134) (LTree.node 1 lf_135 (LTree.node 1 lf_136 lf_137))) (LTree.node 3 (LTree.node 1 lf_138 (LTree.node 1 lf_139 lf_140)) (LTree.node 1 lf_141 (LTree.node 1 lf_142 lf_143))))) (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_144 lf_145) (LTree.node 1 lf_146 (LTree.node 1 lf_147 lf_148))) (LTree.node 2 (LTree.node 1 lf_149 lf_150) (LTree.node 1 lf_151 (LTree.node 1 lf_152 lf_153)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_154 lf_155) (LTree.node 1 lf_156 (LTree.node 1 lf_157 lf_158))) (LTree.node 3 (LTree.node 1 lf_159 (LTree.node 1 lf_160 lf_161)) (LTree.node 1 lf_162 (LTree.node 1 lf_163 lf_164)))))))) (LTree.node 83 (LTree.node 41 (LTree.node 20 (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_165 lf_166) (LTree.node 1 lf_167 (LTree.node 1 lf_168 lf_169))) (LTree.node 2 (LTree.node 1 lf_170 lf_171) (LTree.node 1 lf_172 (LTree.node 1 lf_173 lf_174)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_175 lf_176) (LTree.node 1 lf_177 (LTree.node 1 lf_178 lf_179))) (LTree.node 2 (LTree.node 1 lf_180 lf_181) (LTree.node 1 lf_182 (LTree.node 1 lf_183 lf_184))))) (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_185 lf_186) (LTree.node 1 lf_187 (LTree.node 1 lf_188 lf_189))) (LTree.node 2 (LTree.node 1 lf_190 lf_191) (LTree.node 1 lf_192 (LTree.node 1 lf_193 lf_194)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_195 lf_196) (LTree.node 1 lf_197 (LTree.node 1 lf_198 lf_199))) (LTree.node 3 (LTree.node 1 lf_200 (LTree.node 1 lf_201 lf_202)) (LTree.node 1 lf_203 (LTree.node 1 lf_204 lf_205)))))) (LTree.node 21 (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_206 lf_207) (LTree.node 1 lf_208 (LTree.node 1 lf_209 lf_210))) (LTree.node 2 (LTree.node 1 lf_211 lf_212) (LTree.node 1 lf_213 (LTree.node 1 lf_214 lf_215)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_216 lf_217) (LTree.node 1 lf_218 (LTree.node 1 lf_219 lf_220))) (LTree.node 3 (LTree.node 1 lf_221 (LTree.node 1 lf_222 lf_223)) (LTree.node 1 lf_224 (LTree.node 1 lf_225 lf_226))))) (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_227 lf_228) (LTree.node 1 lf_229 (LTree.node 1 lf_230 lf_231))) (LTree.node 2 (LTree.node 1 lf_232 lf_233) (LTree.node 1 lf_234 (LTree.node 1 lf_235 lf_236)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_237 lf_238) (LTree.node 1 lf_239 (LTree.node 1 lf_240 lf_241))) (LTree.node 3 (LTree.node 1 lf_242 (LTree.node 1 lf_243 lf_244)) (LTree.node 1 lf_245 (LTree.node 1 lf_246 lf_247))))))) (LTree.node 41 (LTree.node 20 (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_248 lf_249) (LTree.node 1 lf_250 (LTree.node 1 lf_251 lf_252))) (LTree.node 2 (LTree.node 1 lf_253 lf_254) (LTree.node 1 lf_255 (LTree.node 1 lf_256 lf_257)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_258 lf_259) (LTree.node 1 lf_260 (LTree.node 1 lf_261 lf_262))) (LTree.node 2 (LTree.node 1 lf_263 lf_264) (LTree.node 1 lf_265 (LTree.node 1 lf_266 lf_267))))) (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_268 lf_269) (LTree.node 1 lf_270 (LTree.node 1 lf_271 lf_272))) (LTree.node 2 (LTree.node 1 lf_273 lf_274) (LTree.node 1 lf_275 (LTree.node 1 lf_276 lf_277)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_278 lf_279) (LTree.node 1 lf_280 (LTree.node 1 lf_281 lf_282))) (LTree.node 3 (LTree.node 1 lf_283 (LTree.node 1 lf_284 lf_285)) (LTree.node 1 lf_286 (LTree.node 1 lf_287 lf_288)))))) (LTree.node 21 (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_289 lf_290) (LTree.node 1 lf_291 (LTree.node 1 lf_292 lf_293))) (LTree.node 2 (LTree.node 1 lf_294 lf_295) (LTree.node 1 lf_296 (LTree.node 1 lf_297 lf_298)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_299 lf_300) (LTree.node 1 lf_301 (LTree.node 1 lf_302 lf_303))) (LTree.node 3 (LTree.node 1 lf_304 (LTree.node 1 lf_305 lf_306)) (LTree.node 1 lf_307 (LTree.node 1 lf_308 lf_309))))) (LTree.node 10 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_310 lf_311) (LTree.node 1 lf_312 (LTree.node 1 lf_313 lf_314))) (LTree.node 2 (LTree.node 1 lf_315 lf_316) (LTree.node 1 lf_317 (LTree.node 1 lf_318 lf_319)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_320 lf_321) (LTree.node 1 lf_322 (LTree.node 1 lf_323 lf_324))) (LTree.node 3 (LTree.node 1 lf_325 (LTree.node 1 lf_326 lf_327)) (LTree.node 1 lf_328 (LTree.node 1 lf_329 lf_330)))))))))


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
private theorem chk_17 : verifyRange dagTree 255 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_18 : verifyRange dagTree 270 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_19 : verifyRange dagTree 285 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_20 : verifyRange dagTree 300 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_21 : verifyRange dagTree 315 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_22 : verifyRange dagTree 330 1 = true := rfl
private theorem chk_all : verifyRange dagTree 0 331 = true := by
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
  have h17 : verifyRange dagTree 0 270 = true := verifyRange_append dagTree 255 15 0 h16 chk_17
  have h18 : verifyRange dagTree 0 285 = true := verifyRange_append dagTree 270 15 0 h17 chk_18
  have h19 : verifyRange dagTree 0 300 = true := verifyRange_append dagTree 285 15 0 h18 chk_19
  have h20 : verifyRange dagTree 0 315 = true := verifyRange_append dagTree 300 15 0 h19 chk_20
  have h21 : verifyRange dagTree 0 330 = true := verifyRange_append dagTree 315 15 0 h20 chk_21
  have h22 : verifyRange dagTree 0 331 = true := verifyRange_append dagTree 330 1 0 h21 chk_22
  exact h22


private theorem root_hdr_eq : parseHdr (dagTree.getHdr 330) =
    (8,
     [[1, 3, 6], [0, 6], [7], [0], [], [], [0, 1, 7], [2, 6]],
     [[], [], [6], [6], [6], [6], [2, 3, 4, 5], []]) := by
  rfl

end LeafProof

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1.H3 := by
  intro n G _ hdeg D hD hdom a b c w d2 d3 ha hb hc hw hd2 hd3 hwc hd2a hd2b hd3a hd3b hd32 hab hbc hca hcw hwd2 had3 hcD
  by_contra hNoC
  have hNoC' : ¬ DagSoundness.HasPow2Cycle G := by
    rintro ⟨k, v, γ, hk, hcyc, hlen⟩
    exact hNoC ⟨k, v, γ, hk, hcyc, hlen⟩
  have hroot := DagSoundness.verifyRange_sound hdeg hD hdom hNoC' dagTree 331 chk_all 330 (by omega)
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
      have : DagSoundness.getRow [[1, 3, 6], [0, 6], [7], [0], [], [], [0, 1, 7], [2, 6]] i = [] :=
        DagSoundness.getRow_ge _ i (by simp; omega)
      simp [DagSoundness.isAdj, this, DagSoundness.memNat] at hij
    have hj_mem := (DagSoundness.memNat_iff j _).mp hij
    match i, hi with
    | 0, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl
              · exact hab
              · exact had3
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
              exact had3.symm
    | 4, _ => simp [DagSoundness.getRow] at hj_mem
    | 5, _ => simp [DagSoundness.getRow] at hj_mem
    | 6, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl
              · exact hca
              · exact hbc.symm
              · exact hcw
    | 7, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl
              · exact hwd2
              · exact hcw.symm
  · intro i j hij hGij
    have hi : i < 8 := by
      by_contra hge
      have : DagSoundness.getRow [[], [], [6], [6], [6], [6], [2, 3, 4, 5], []] i = [] :=
        DagSoundness.getRow_ge _ i (by simp; omega)
      simp [DagSoundness.isAdj, this, DagSoundness.memNat] at hij
    have hj_mem := (DagSoundness.memNat_iff j _).mp hij
    match i, hi with
    | 0, _ => simp [DagSoundness.getRow] at hj_mem
    | 1, _ => simp [DagSoundness.getRow] at hj_mem
    | 2, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl
              rcases hcD d2 hd2 hGij.symm with h | h <;> [exact hd2a h; exact hd2b h]
    | 3, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl
              rcases hcD d3 hd3 hGij.symm with h | h <;> [exact hd3a h; exact hd3b h]
    | 4, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl
              rcases hcD d4 h4D hGij.symm with h | h <;> [exact h4a h; exact h4b h]
    | 5, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl
              rcases hcD d5 h5D hGij.symm with h | h <;> [exact h5a h; exact h5b h]
    | 6, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl | rfl
              · rcases hcD d2 hd2 hGij with h | h <;> [exact hd2a h; exact hd2b h]
              · rcases hcD d3 hd3 hGij with h | h <;> [exact hd3a h; exact hd3b h]
              · rcases hcD d4 h4D hGij with h | h <;> [exact h4a h; exact h4b h]
              · rcases hcD d5 h5D hGij with h | h <;> [exact h5a h; exact h5b h]
    | 7, _ => simp [DagSoundness.getRow] at hj_mem
