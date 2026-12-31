import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Proof of step Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.H4.R1.H2 (subcase B3b-u1). -/

-- PROVENANCE by Odysseus, source erdos64/proofs/Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.H4.R1.H2.lean, 2026-12-30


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

private def lf_0 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,89,41,73,58,43,105,99,45,122,41,46,64,39,50,58,64,62,44,112,124] : List Nat) ([122,108,61,104,61,114,61,47,61,48,62,47,61,114,61,103,62,59,62,59,73,72,73,72,73,66,73,72,73,66] : List Nat)
private def lf_1 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,57,89,41,73,58,43,105,99,45,122,41,46,64,45,50,58,64,57,105,50,124] : List Nat) ([122,108,61,104,61,114,62,47,61,48,62,47,61,114,61,103,62,59,62,59,61,47,73,72,73,72,73,66,73,72,73,74] : List Nat)
private def lf_2 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,61,41,49,117,41,73,58,45,122,63,50,58,64,57,77,100,124] : List Nat) ([108,40,36,36,59,36,59,55,36,65,72,71,67,65,72] : List Nat)
private def lf_3 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,41,57,90,43,81,119,48,49,69,50,58,64,57,77,100,124] : List Nat) ([76,64,114,64,47,65,36,65,47,65,36,64,114,99,109,39,70,40,70,52,69,70,66,66,72,71,67,66,72,74,65,74,65,66,72] : List Nat)
private def lb_4_0 : List Nat := [76,40,36,36,59,36,59,55,36,65,72,71,67,65,72,99,77,76,93,76,93,40,36,76,93,77,70,77,70,78,66,66,71,66,65,66,72,99,110,73,81,73,81,40,36,73,81,74,59,74,59,77,66,66,71,66,65,66,72,66]
private def lb_4_1 : List Nat := [77]
private def lf_4 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,61,41,49,117,41,73,58,45,122,66,50,58,64,57,72,111,124] : List Nat) (List.append lb_4_0 lb_4_1)
private def lb_5_0 : List Nat := [90,74,56,36,36,59,37,59,55,36,99,109,56,36,36,59,37,59,55,36,65,72,71,67,71,75,65,72,71,67,71,75,99,77,64,114,64,47,64,47,65,47,65,36,64,114,65,36,99,110,40,70,39,70,70,66,66,72,71,67]
private def lb_5_1 : List Nat := [71,75,74,65,74,65,74,65]
private def lf_5 : LTree := LTree.leaf ([77,36,43,103,36,98,87,38,107,55,41,49,117,41,73,58,46,40,125,50,58,64,59,102,75,124] : List Nat) (List.append lb_5_0 lb_5_1)
private def lb_6_0 : List Nat := [77,56,36,36,59,37,59,55,36,65,72,71,67,71,75,99,78,79,104,79,104,79,104,79,104,80,81,79,104,80,81,79,66,66,71,66,65,66,65,99,111,76,93,76,93,76,93,76,93,77,70,76,93,77,70,78,66,66,71,66]
private def lb_6_1 : List Nat := [65,66,65,66,78]
private def lf_6 : LTree := LTree.leaf ([79,36,43,103,36,98,87,38,107,55,39,64,87,41,57,90,43,81,120,48,80,67,52,106,99,57,88,79,124] : List Nat) (List.append lb_6_0 lb_6_1)
private def lf_7 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,66,41,49,117,41,73,37,43,81,97,44,47,100,46,48,73,48,72,79,50,58,64,57,112,63,59,98,50,124] : List Nat) ([122,110,71,59,67,70,58,37,58,115,58,115,58,37,58,37,75,71,75,71,77,75,72,65,72,76,72,76] : List Nat)
private def lf_8 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,66,41,49,117,41,73,58,44,39,106,46,40,101,46,56,70,48,112,43,52,106,47,57,112,63,59,98,50,124] : List Nat) ([122,110,70,93,71,70,71,48,71,70,71,70,71,48,42,70,76,67,76,72,76,67,67,76,67,76] : List Nat)
private def lf_9 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,66,41,49,117,41,73,58,44,39,106,46,40,101,46,56,70,48,112,43,52,106,103,57,120,55,62,41,55,124] : List Nat) ([113,40,36,36,59,37,59,55,36,36,59,37,59,55,105,55,105,65,72,71,67,71,75,82,69] : List Nat)
private def lh_10_0 : List Nat := [81,36,43,103,36,98,109,39,41,83,41,57,90,43,81,97,44,47,100,46,48,73,48,72,96,52,106,125,62,44,112,124,65,67,65,68,65,69,65,70,65,72,65,75,65,76,65,77,66,67,66,68,66,69,66,70,66,72,66,73]
private def lh_10_1 : List Nat := [66,75,66,76,66,77,67,68,67,69,67,71,67,76,67,77,68,69,68,70,68,71,68,72,68,74,68,75,68,76,68,77,68,78,69,70,69,71,69,72,69,73,69,74,69,75,70,71,70,72,70,75,70,76,71,75,71,76,72,73]
private def lh_10_2 : List Nat := [72,74,72,76,73,75,73,76,74,75,74,76]
private def lb_10_0 : List Nat := [90,74,99,122,106,37,59,56,49,37,59,56,49,55,105,55,105,75,71,65,72,71,67,71,75,72,76,36,59,37,59,56,49,55,36,36,59,37,59,56,49,55,105,55,105,99,90,74,40,36,36,59,37,59,56,49,55,36,36,59]
private def lb_10_1 : List Nat := [37,59,56,49,55,105,55,105,65,72,71,67,71,75,99,90,78,71,59,71,59,99,35,36,43,70,93,71,70,99,35,36,44,71,48,71,48,71,70,71,70,71,48,99,35,36,45,76,67,76,72,77,75,76,67,99,110,76,67,76]
private def lb_10_2 : List Nat := [72,77,75,76,67,97,77,75,67,65,66,74,97,77,75,67,65,66,74,65,72,71,67,71,75,99,90,74,53,36,36,59,37,59,56,49,55,36,36,59,56,49,55,105,55,105,99,90,78,71,59,71,59,99,33,36,43,36,44,63]
private def lb_10_3 : List Nat := [45,83,51,54,123,39,64,72,116,76,41,120,70,93,71,70,99,33,36,44,36,44,63,45,83,51,54,123,39,64,72,116,76,41,120,71,48,71,48,71,70,71,70,99,33,36,45,36,44,63,45,83,51,54,123,39,64,72,116,76]
private def lb_10_4 : List Nat := [41,120,71,48,76,67,76,72,77,75,76,67,99,110,76,67,76,72,77,75,76,67,97,77,75,67,65,66,74,97,77,75,67,65,66,74,65,72,71,67,71,75]
private def lf_10 : LTree := LTree.leaf (List.append lh_10_0 (List.append lh_10_1 lh_10_2)) (List.append (List.append lb_10_0 lb_10_1) (List.append lb_10_2 (List.append lb_10_3 lb_10_4)))
private def lb_11_0 : List Nat := [90,68,43,38,36,114,37,59,43,105,42,58,36,114,37,59,43,91,43,91,90,79,48,103,49,69,99,90,74,99,122,106,37,59,56,49,37,59,55,105,55,105,75,71,65,72,71,67,71,75,65,67,36,59,37,59,36,59,55,36]
private def lb_11_1 : List Nat := [36,59,36,59,56,49,37,59,55,105,55,105,99,122,106,40,36,36,59,37,59,36,59,55,36,36,59,36,59,56,49,37,59,55,105,55,105,65,72,71,67,71,75,65,67,65,72,71,67,71,75,65,67,48,103,48,103,99,90,74]
private def lb_11_2 : List Nat := [99,122,106,37,59,36,116,37,59,56,49,55,105,55,105,75,71,65,72,71,67,71,75,65,72,36,59,37,59,36,116,55,36,36,59,37,59,56,49,37,60,55,105,55,105,99,122,106,40,36,36,59,37,59,36,116,55,36,36,59]
private def lb_11_3 : List Nat := [37,59,56,49,37,60,55,105,55,105,65,72,71,67,71,75,65,72,65,72,71,67,71,75,65,72,49,69,71,48,71,70,71,70,76,67,76,72,69,75,76,67,99,90,78,71,59,71,59,99,122,110,71,59,59,71,67,70,67,59]
private def lb_11_4 : List Nat := [58,115,58,115,59,71,75,71,75,71,77,75,72,65,72,76,75,77,70,93,99,122,110,71,59,71,59,81,48,70,93,71,70,81,48,71,48,71,48,71,70,71,70,76,67,76,72,77,75,76,67,82,77,76,79,71,70,99,122,110]
private def lb_11_5 : List Nat := [70,93,43,105,71,70,71,48,71,70,71,70,43,105,76,67,76,72,76,67,67,76,76,79,71,48,71,48,71,70,71,70,99,122,110,71,59,71,59,53,36,70,93,71,70,53,36,71,48,71,48,71,70,71,70,76,67,76,72,77]
private def lb_11_6 : List Nat := [75,76,67,70,77,76,67,76,72,77,75,76,67,99,122,110,71,59,71,59,49,104,70,93,50,58,71,70,49,104,71,48,71,48,71,70,71,70,50,58,76,67,76,72,77,75,76,67,76,79,76,79]
private def lf_11 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,57,90,43,81,98,46,40,101,46,56,72,50,58,64,59,98,50,64,83,120,124] : List Nat) (List.append (List.append lb_11_0 (List.append lb_11_1 lb_11_2)) (List.append (List.append lb_11_3 lb_11_4) (List.append lb_11_5 lb_11_6)))
private def lb_12_0 : List Nat := [80,40,36,36,59,37,59,55,36,36,59,37,59,55,105,55,105,65,72,71,67,71,75,99,81,89,48,73,104,40,70,89,48,74,70,89,115,40,70,40,48,40,48,82,66,77,75,66,65,99,114,86,37,73,104,40,70,86,37,74]
private def lb_12_1 : List Nat := [70,86,104,40,70,40,48,40,48,81,66,77,75,66,65,66,81,97,74,71,73,72,76,83,99,114,86,37,73,104,40,70,86,37,74,70,86,104,40,70,40,48,40,48,81,66,77,75,66,65,97,83,74,66,65,67,75,66,81]
private def lf_12 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,65,41,49,117,41,73,58,43,121,44,46,41,38,48,104,71,52,106,102,57,112,83,62,44,112,124] : List Nat) (List.append lb_12_0 lb_12_1)
private def lh_13_0 : List Nat := [77,36,43,103,36,98,109,39,41,83,41,57,90,43,81,120,50,58,64,59,102,75,124,65,67,65,68,65,69,65,70,65,72,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,71,68,71,68,72,68,75,69,71,69]
private def lh_13_1 : List Nat := [72,69,75,70,71,70,72,70,75,71,75,72,73,72,74,73,75,74,75]
private def lb_13_0 : List Nat := [76,99,90,74,56,36,36,59,37,59,99,35,36,41,55,36,99,74,65,72,71,67,71,75,99,35,36,42,65,72,71,67,71,75,99,74,99,33,36,42,36,44,63,45,83,51,54,123,39,66,93,63,65,72,71,67,71,75,57,114]
private def lb_13_1 : List Nat := [42,58,99,90,74,99,106,37,59,37,59,75,71,65,72,71,67,71,75,71,75,36,59,37,59,37,59,55,36,36,59,99,122,106,40,36,36,59,37,59,37,59,55,36,36,59,65,72,71,67,71,75,71,75,65,72,71,67,71,75]
private def lb_13_2 : List Nat := [71,75,42,58,67,71,67,71,72,65,99,90,69,68,36,68,36,67,59,99,77,71,59,71,59,70,93,71,70,71,48,71,48,76,67,76,72,99,110,49,70,67,70,67,59,75,71,75,71,69,75,72,65,72,76,76,67,67,58,68]
private def lb_13_3 : List Nat := [36,68,36,77,71,59,71,59,70,93,99,90,68,43,38,36,114,37,59,43,91,42,58,36,114,37,59,43,91,90,68,43,38,36,114,37,59,43,91,42,58,36,114,37,59,43,91,35,36,46,71,70,71,48,71,48,76,67,76,72]
private def lb_13_4 : List Nat := [99,79,49,69,99,90,74,99,122,106,37,59,56,49,37,59,75,71,65,72,71,67,71,75,65,67,36,59,37,59,36,59,55,36,36,59,36,59,56,49,37,59,99,122,106,40,36,36,59,37,59,36,59,55,36,36,59,36,59,56]
private def lb_13_5 : List Nat := [49,37,59,65,72,71,67,71,75,65,67,65,72,71,67,71,75,65,67,67,70,67,59,75,71,75,71,69,75,72,65,99,78,71,59,71,59,99,122,110,71,59,69,38,67,70,67,59,75,71,75,71,77,75,72,65,72,76,76,79]
private def lb_13_6 : List Nat := [70,93,72,48,71,70,70,94,71,48,71,48,70,93,76,67,76,72,77,75,76,67,99,122,110,71,59,71,59,49,104,70,93,72,48,71,70,70,94,71,48,71,48,70,93,76,67,76,72,77,75,76,67,76,79,76,79,76,67,99]
private def lb_13_7 : List Nat := [90,68,43,38,36,114,37,59,43,105,42,58,36,114,37,59,43,91,43,91,35,36,47,99,90,68,43,38,36,114,37,59,43,91,42,58,36,114,37,59,90,68,43,38,36,114,37,59,43,91,42,58,36,114,37,59,90,74,99,106]
private def lb_13_8 : List Nat := [37,59,56,49,37,59,55,105,55,105,75,71,65,72,71,67,71,75,72,76,36,59,37,59,56,49,55,36,36,59,37,59,55,105,55,105,99,90,74,40,36,36,59,37,59,56,49,55,36,36,59,37,59,55,105,55,105,65,72,71]
private def lb_13_9 : List Nat := [67,71,75,99,35,36,48,65,72,71,67,71,75,99,90,74,52,114,36,59,37,59,56,49,55,36,36,59,55,105,55,105,99,33,36,48,36,44,63,45,83,51,54,123,39,64,72,117,72,63,91,65,72,71,67,71,75]
private def lf_13 : LTree := LTree.leaf (List.append lh_13_0 lh_13_1) (List.append (List.append (List.append lb_13_0 lb_13_1) (List.append lb_13_2 (List.append lb_13_3 lb_13_4))) (List.append (List.append lb_13_5 lb_13_6) (List.append lb_13_7 (List.append lb_13_8 lb_13_9))))
private def lb_14_0 : List Nat := [75,99,74,99,90,68,43,39,36,114,36,114,99,106,55,105,75,71,65,72,71,67,65,72,71,73,68,90,69,58,36,57,114,42,58,99,106,37,59,55,105,55,105,75,71,65,72,71,67,65,72,71,75,58,115,58,115,69,74,99]
private def lb_14_1 : List Nat := [90,76,61,104,61,114,61,47,61,48,62,47,99,122,108,61,114,61,47,62,59,62,59,73,72,73,72,73,66,61,114,61,103,99,35,36,36,62,59,62,59,73,72,73,72,73,66,99,33,36,36,36,44,63,45,83,51,54,123,39]
private def lb_14_2 : List Nat := [71,56,53,73,72,73,66,55,105,55,105,37,59,37,59,75,71,65,72,71,67,65,72,99,90,76,61,104,61,114,62,47,61,48,62,47,99,122,108,61,114,62,47,62,59,62,59,61,47,73,72,73,72,73,74,61,114,61,103,99]
private def lb_14_3 : List Nat := [35,36,37,62,59,62,59,61,47,73,72,73,72,73,66,99,33,36,37,36,44,63,45,83,51,54,123,39,73,79,108,73,72,73,74,36,59,36,59,99,74,55,36,99,35,36,38,65,72,71,67,65,72,99,35,36,39,55,36,99]
private def lb_14_4 : List Nat := [74,65,72,71,67,65,72,99,35,36,40,65,72,71,67,65,72,99,74,99,33,36,40,36,44,63,45,83,51,54,123,40,63,56,100,65,72,71,67,65,72,98,69,43,37,99,76,99,90,74,56,36,36,59,37,59,99,35,36,41]
private def lb_14_5 : List Nat := [55,36,99,74,65,72,71,67,71,75,99,35,36,42,65,72,71,67,71,75,99,74,99,33,36,42,36,44,63,45,83,51,54,123,39,66,93,63,65,72,71,67,71,75,98,69,67,71,71,67,99,77,68,36,36,59,99,90,74,56]
private def lb_14_6 : List Nat := [36,36,59,56,49,56,49,55,36,37,59,99,122,106,56,36,36,59,56,49,56,49,55,36,37,59,65,72,71,67,71,76,71,76,65,72,71,67,71,76,71,76,68,36,36,114,75,72,65,71,75,67,99,90,68,43,38,36,114,43]
private def lb_14_7 : List Nat := [91,99,110,74,70,74,59,73,104,74,81,73,104,73,93,74,70,74,59,76,67,77,65,77,65,77,65,76,73,42,58,37,59,43,91,68,90,69,71,59,71,47,70,93,99,122,110,74,70,74,59,73,104,73,104,73,93,74,70,74]
private def lb_14_8 : List Nat := [59,74,81,74,81,76,67,77,65,77,65,77,65,70,91,70,91,71,58,71,48,71,70,71,70,90,78,74,70,74,59,73,104,99,90,74,56,36,36,59,56,58,36,83,55,36,37,59,56,58,55,105,55,105,37,95,99,122,106,56]
private def lb_14_9 : List Nat := [36,36,59,56,58,36,83,55,36,37,59,56,58,55,105,55,105,37,95,65,72,71,67,65,77,65,77,65,72,71,67,65,77,65,77,73,104,73,93,74,70,74,59,74,81,74,81,76,67,77,65,77,65,77,65,99,90,74,56,36]
private def lb_14_10 : List Nat := [36,59,56,58,37,95,55,36,37,59,56,58,55,105,55,105,37,95,36,83,99,122,106,56,36,36,59,56,58,37,95,55,36,37,59,56,58,55,105,55,105,37,95,36,83,65,72,71,67,65,77,97,66,65,67,75,77,78,65,72]
private def lb_14_11 : List Nat := [71,67,65,77,99,122,106,56,36,36,59,56,58,37,95,55,36,37,59,56,58,55,105,55,105,37,95,97,70,78,77,65,67,72,65,72,71,67,65,77,99,90,74,56,36,36,59,56,49,56,58,55,36,37,59,56,49,99,122,106]
private def lb_14_12 : List Nat := [56,36,36,59,56,49,56,58,55,36,37,59,56,49,65,72,71,67,71,76,65,77,65,72,71,67,71,76,65,77,98,69,67,65,72,65,99,35,36,49,98,69]
private def lf_14 : LTree := LTree.leaf ([76,36,43,103,36,98,109,39,41,83,41,57,90,43,82,79,52,111,87,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,68,71,68,72,69,71,69,72,70,71,70,72,72,73,72,74] : List Nat) (List.append (List.append (List.append lb_14_0 (List.append lb_14_1 lb_14_2)) (List.append lb_14_3 (List.append lb_14_4 lb_14_5))) (List.append (List.append lb_14_6 (List.append lb_14_7 lb_14_8)) (List.append (List.append lb_14_9 lb_14_10) (List.append lb_14_11 lb_14_12))))
private def lf_15 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,41,57,90,43,105,123,48,64,125,52,106,71,124] : List Nat) ([74,99,106,55,105,55,105,75,71,65,72,71,73,65,72,71,73,55,105,36,59,55,105,55,36,36,59,99,122,106,40,36,55,105,36,59,55,105,55,36,36,59,65,72,71,73,65,72,71,73,65,72,71,73,65,72,71,73] : List Nat)
private def lf_16 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,67,41,49,117,41,73,61,43,113,71,45,122,42,46,71,107,48,119,104,52,106,71,57,120,36,62,40,117,124] : List Nat) ([115,87,70,40,80,40,36,87,37,40,36,87,37,39,70,40,80,40,70,40,70,40,80,81,76,81,76,66,73,66,72,97,82,65,72,67,76,77] : List Nat)
private def lb_17_0 : List Nat := [90,77,71,59,71,59,99,90,74,99,122,106,56,47,36,71,56,47,37,82,37,59,37,59,75,71,65,72,65,76,65,72,65,76,56,47,36,59,36,71,55,36,36,59,56,47,37,82,37,59,37,59,99,122,106,40,36,56,47,36]
private def lb_17_1 : List Nat := [59,36,71,55,36,36,59,56,47,37,82,37,59,37,59,65,72,65,76,65,72,65,76,65,72,65,76,65,72,65,76,71,93,70,81,71,48,71,48,71,93,71,93,73,72,76,65,73,71,76,67,99,90,74,99,122,106,56,47,37]
private def lb_17_2 : List Nat := [82,56,47,37,82,37,59,37,59,36,71,75,71,65,72,65,76,65,72,73,77,56,47,36,59,37,82,55,36,36,59,56,47,37,82,37,59,37,59,36,71,99,90,74,40,36,56,47,36,59,37,82,55,36,36,59,56,47,37,82]
private def lb_17_3 : List Nat := [37,59,37,59,36,71,65,72,65,76,65,72,99,35,36,52,65,72,65,76,65,72,99,90,74,53,36,56,47,36,59,37,82,55,36,36,59,56,47,37,82,37,59,37,59,99,33,36,52,36,44,63,45,83,51,54,123,39,64,72]
private def lb_17_4 : List Nat := [116,73,120,55,65,72,65,76,65,72]
private def lf_17 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,57,90,43,105,99,43,121,66,46,63,108,50,58,64,55,49,99,124] : List Nat) (List.append (List.append lb_17_0 lb_17_1) (List.append lb_17_2 (List.append lb_17_3 lb_17_4)))
private def lb_18_0 : List Nat := [90,74,99,106,55,105,56,47,55,105,75,71,65,72,71,73,65,72,65,76,55,105,36,59,56,47,55,36,36,59,55,105,99,122,106,40,36,55,105,36,59,56,47,55,36,36,59,55,105,65,72,71,73,65,72,65,76,65,72,71]
private def lb_18_1 : List Nat := [73,65,72,65,76]
private def lf_18 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,57,90,43,105,123,48,72,96,52,106,71,62,44,112,124] : List Nat) (List.append lb_18_0 lb_18_1)
private def lf_19 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,66,41,49,117,41,73,61,43,121,44,46,48,102,48,112,43,52,106,71,57,112,63,59,105,112,66,116,67,124] : List Nat) ([114,84,59,40,80,40,70,83,115,40,36,83,115,39,70,40,36,40,80,40,80,80,76,80,76,66,73,97,80,68,73,66,72,75,97,81,65,72,67,76,78] : List Nat)
private def lb_20_0 : List Nat := [76,43,38,36,114,37,59,99,90,74,99,106,55,105,37,59,55,105,75,71,65,72,71,73,71,75,71,73,55,105,37,59,55,105,55,36,36,59,36,59,99,122,106,40,36,55,105,37,59,55,105,55,36,36,59,36,59,65,72,71]
private def lb_20_1 : List Nat := [73,71,75,71,73,65,72,71,73,71,75,71,73,42,58,36,114,67,71,99,90,68,61,104,62,59,99,110,71,59,71,93,71,93,70,81,71,48,71,48,71,59,73,72,76,65,73,71,73,75,71,93,70,81,61,104,61,103,61,114]
private def lb_20_2 : List Nat := [78,71,59,71,93,99,90,74,99,122,106,56,47,37,59,36,71,56,47,37,94,75,71,65,72,65,76,71,75,65,76,56,47,37,59,36,71,55,36,36,59,36,59,56,47,37,94,99,122,106,40,36,56,47,37,59,36,71,55,36]
private def lb_20_3 : List Nat := [36,59,36,59,56,47,37,94,65,72,65,76,71,75,65,76,65,72,65,76,71,75,65,76,71,93,70,81,71,48,71,48,71,59,73,72,76,65,73,71,73,75,99,90,74,99,122,106,56,47,37,59,37,94,56,47,37,94,36,71]
private def lb_20_4 : List Nat := [75,71,65,72,65,76,71,75,73,78,56,47,37,59,37,94,55,36,36,59,36,59,56,47,37,94,36,71,99,90,74,40,36,56,47,37,59,37,94,55,36,36,59,36,59,56,47,37,94,36,71,65,72,65,76,71,75,99,35,36]
private def lb_20_5 : List Nat := [55,65,72,65,76,71,75,99,90,74,53,36,56,47,37,59,37,94,55,36,36,59,36,59,56,47,37,94,99,33,36,55,36,44,63,45,83,51,54,123,39,64,72,116,76,41,120,65,72,65,76,71,75,67,75,99,90,74,99,106]
private def lb_20_6 : List Nat := [55,105,37,59,56,47,55,105,75,71,65,72,71,73,71,75,65,76,55,105,37,59,56,47,55,36,36,59,36,59,55,105,99,122,106,40,36,55,105,37,59,56,47,55,36,36,59,36,59,55,105,65,72,71,73,71,75,65,76,65]
private def lb_20_7 : List Nat := [72,71,73,71,75,65,76]
private def lf_20 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,57,90,43,106,36,50,58,64,55,49,72,124] : List Nat) (List.append (List.append (List.append lb_20_0 lb_20_1) (List.append lb_20_2 lb_20_3)) (List.append (List.append lb_20_4 lb_20_5) (List.append lb_20_6 lb_20_7)))
private def lh_21_0 : List Nat := [77,36,43,103,36,98,109,39,41,83,41,57,90,43,106,83,52,106,71,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,68,71,68,72,68,73,69,71,69,72,69,73,70,71,70,72]
private def lh_21_1 : List Nat := [70,73,71,73,72,73,72,74,73,74,73,75]
private def lb_21_0 : List Nat := [75,58,115,99,76,43,38,36,114,36,114,99,35,36,51,42,58,67,71,99,90,68,61,104,61,114,99,109,71,59,71,59,71,93,70,81,71,48,71,48,73,72,76,65,73,71,76,67,71,93,70,81,61,104,61,103,69,99,109,71]
private def lb_21_1 : List Nat := [59,71,59,71,93,71,93,70,81,71,48,71,48,73,72,76,65,73,71,76,67,73,75,42,58,59,58,43,104,69,35,36,53,65,72,99,35,36,54,98,69,43,37,99,77,55,105,99,76,43,38,36,114,37,59,99,90,74,56,36]
private def lb_21_2 : List Nat := [55,105,37,59,55,105,55,36,36,59,99,122,106,56,36,55,105,37,59,55,105,55,36,36,59,65,72,71,73,71,75,71,73,65,72,71,73,71,75,71,73,42,58,67,71,99,90,68,61,104,62,59,99,110,71,59,71,93,71,93]
private def lb_21_3 : List Nat := [70,81,71,48,71,48,71,59,73,72,76,65,73,71,76,65,62,58,62,58,61,104,61,103,61,114,90,69,68,36,68,91,99,110,71,59,71,93,71,115,71,93,70,81,71,48,71,48,71,59,73,72,76,65,73,71,76,65,73,77]
private def lb_21_4 : List Nat := [68,36,36,114,36,59,68,91,37,94,69,90,78,71,59,71,93,99,90,74,56,36,56,47,37,59,36,71,55,36,36,59,56,47,37,94,56,60,56,60,99,122,106,56,36,56,47,37,59,36,71,55,36,36,59,56,47,37,94,56]
private def lb_21_5 : List Nat := [60,56,60,65,72,65,76,71,75,65,76,65,72,65,76,71,75,65,76,71,93,70,81,71,48,71,48,71,59,71,115,71,115,73,72,76,65,73,71,76,65,99,90,74,56,36,56,47,37,59,37,94,55,36,36,59,56,47,37,94]
private def lb_21_6 : List Nat := [56,60,56,60,36,71,99,122,106,56,36,56,47,37,59,37,94,55,36,36,59,56,47,37,94,56,60,56,60,36,71,65,72,65,76,71,75,97,66,65,75,67,76,78,65,72,65,76,71,75,99,122,106,56,36,56,47,37,59,37]
private def lb_21_7 : List Nat := [94,55,36,36,59,56,47,37,94,56,60,56,60,97,70,78,76,65,75,72,65,72,65,76,71,75,67,75,99,90,74,56,36,55,105,37,59,56,47,55,36,36,59,55,105,99,122,106,56,36,55,105,37,59,56,47,55,36,36,59]
private def lb_21_8 : List Nat := [55,105,65,72,71,73,71,75,65,76,65,72,71,73,71,75,65,76,98,69,67,71,72,73,99,76,43,38,36,114,43,103,99,90,74,56,36,55,105,56,60,55,105,55,36,36,59,37,59,99,122,106,56,36,55,105,56,60,55,105]
private def lb_21_9 : List Nat := [55,36,36,59,37,59,65,72,71,73,71,77,71,73,65,72,71,73,71,77,71,73,42,58,37,59,67,71,99,90,68,61,104,62,81,99,111,71,59,71,115,71,93,70,81,71,48,71,48,71,59,71,93,73,72,76,65,73,71,73]
private def lb_21_10 : List Nat := [77,62,58,62,58,61,104,61,103,61,114,62,59,90,78,68,36,68,91,99,111,71,59,71,115,71,115,71,93,70,81,71,48,71,48,71,59,71,93,73,72,76,65,73,71,73,77,73,77,68,36,36,114,36,59,68,91,37,105,75]
private def lb_21_11 : List Nat := [72,65,71,65,76,99,90,79,71,59,71,115,99,113,77,81,77,70,77,93,74,114,76,115,76,104,77,81,77,70,76,115,77,93,74,114,77,67,78,65,78,65,77,73,97,78,65,71,75,73,68,71,93,70,81,71,48,71,48,71]
private def lb_21_12 : List Nat := [59,71,93,71,115,73,72,76,65,73,71,73,77,99,122,113,77,81,77,70,77,93,97,78,65,71,75,73,68,79,76,115,76,104,77,81,77,70,76,115,77,93,74,114,74,114,77,67,78,65,78,65,77,73,97,78,65,71,67,76]
private def lb_21_13 : List Nat := [79,99,90,74,56,36,56,47,56,60,56,69,55,36,36,59,37,59,56,47,37,105,56,60,99,122,106,56,36,56,47,56,60,56,69,55,36,36,59,37,59,56,47,37,105,56,60,65,72,65,76,71,77,65,78,65,72,65,76,71]
private def lb_21_14 : List Nat := [77,65,78,67,77,99,90,74,56,36,55,105,56,60,56,47,55,36,36,59,37,59,55,105,99,122,106,56,36,55,105,56,60,56,47,55,36,36,59,37,59,55,105,65,72,71,73,71,77,65,76,65,72,71,73,71,77,65,76,98]
private def lb_21_15 : List Nat := [69,67,65,71,73,99,35,36,56,98,69]
private def lf_21 : LTree := LTree.leaf (List.append lh_21_0 lh_21_1) (List.append (List.append (List.append (List.append lb_21_0 lb_21_1) (List.append lb_21_2 lb_21_3)) (List.append (List.append lb_21_4 lb_21_5) (List.append lb_21_6 lb_21_7))) (List.append (List.append (List.append lb_21_8 lb_21_9) (List.append lb_21_10 lb_21_11)) (List.append (List.append lb_21_12 lb_21_13) (List.append lb_21_14 lb_21_15))))
private def lf_22 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,80,41,49,117,43,81,93,43,106,59,50,58,38,52,111,87,124] : List Nat) ([76,61,104,61,114,61,47,67,71,61,104,61,103,73,72,73,72,73,71,99,122,108,61,104,61,114,61,47,61,104,73,72,73,72,73,71,75,72,73,66,75,72,73,66] : List Nat)
private def lb_23_0 : List Nat := [77,36,70,36,59,36,115,37,59,65,75,65,72,65,72,99,78,79,104,79,104,40,36,79,104,80,81,79,104,40,69,79,66,66,71,66,71,66,73,99,111,76,93,76,93,40,36,76,93,77,70,76,93,40,69,78,66,66,71,66]
private def lb_23_1 : List Nat := [71,66,73,66,78]
private def lf_23 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,62,40,115,112,41,57,115,43,98,37,48,80,67,50,81,68,57,80,83,124] : List Nat) (List.append lb_23_0 lb_23_1)
private def lb_24_0 : List Nat := [69,61,114,99,74,99,106,36,116,69,65,71,73,65,72,65,67,36,116,36,59,36,59,36,60,99,122,106,40,48,36,116,36,59,36,59,36,60,71,73,65,72,65,72,65,67,71,73,65,72,65,72,65,67,42,59,75,55,104,99]
private def lb_24_1 : List Nat := [90,74,99,106,36,116,36,116,69,65,71,73,65,72,65,72,36,116,36,59,36,116,36,60,36,59,99,122,106,40,48,36,116,36,59,36,116,36,60,36,59,71,73,65,72,65,72,65,72,71,73,65,72,65,72,65,72,42,58,42]
private def lb_24_2 : List Nat := [58,55,36,99,90,74,56,36,36,116,36,59,99,109,61,116,58,37,39,70,39,70,72,69,72,65,66,72,72,66,36,60,36,59,99,74,65,75,65,72,65,72,99,109,61,116,55,115,39,70,39,70,58,37,72,69,72,65,66,72]
private def lb_24_3 : List Nat := [66,74,65,75,65,72,65,72,99,109,61,116,59,37,39,70,39,70,58,37,72,69,72,65,66,72,71,74,67,73,99,90,68,67,104,58,114,58,115,99,109,67,104,68,59,67,59,67,70,67,59,68,59,75,67,75,71,72,65,75]
private def lb_24_4 : List Nat := [67,67,70,57,114,58,115,77,67,104,68,59,67,59,99,90,74,99,122,106,37,59,37,59,37,59,37,59,69,65,71,73,65,72,71,75,37,59,36,59,37,59,36,60,36,59,37,59,37,59,99,122,106,40,48,37,59,36,59,37]
private def lb_24_5 : List Nat := [59,36,60,36,59,37,59,37,59,71,73,65,72,65,72,71,75,71,73,65,72,65,72,71,75,67,70,67,59,68,59,75,67,75,71,72,65,75,67,99,79,45,91,46,47,67,59,45,91,68,59,45,91,46,47,45,91,68,72,68]
private def lb_24_6 : List Nat := [72,99,90,76,61,104,43,106,43,104,99,122,108,43,106,43,104,61,114,43,104,42,93,67,75,66,73,73,80,42,59,43,38,61,114,43,104,42,93,67,71,67,71,67,75,99,122,108,61,104,43,106,43,104,48,80,42,59,43,38]
private def lb_24_7 : List Nat := [61,114,43,104,42,93,67,71,67,71,67,75,73,80,73,80,68,72,99,90,74,99,122,106,37,59,56,60,37,59,37,59,37,59,56,60,69,65,71,73,65,72,72,77,37,59,36,59,56,60,36,60,36,59,37,59,37,59,37,59]
private def lb_24_8 : List Nat := [56,60,99,122,106,40,48,37,59,36,59,56,60,36,60,36,59,37,59,37,59,37,59,56,60,71,73,65,72,65,72,97,66,65,69,72,68,79,71,73,65,72,65,72,99,122,106,52,114,37,59,36,59,56,60,36,60,36,59,37]
private def lb_24_9 : List Nat := [59,37,59,97,70,79,68,72,69,65,71,73,65,72,65,72,71,73,99,90,74,99,106,36,116,37,59,36,116,69,65,71,73,65,72,71,75,36,116,36,59,37,59,36,60,36,59,36,116,99,122,106,40,48,36,116,36,59,37,59]
private def lb_24_10 : List Nat := [36,60,36,59,36,116,71,73,65,72,65,72,71,75,71,73,65,72,65,72,71,75]
private def lf_24 : LTree := LTree.leaf ([76,36,43,103,36,98,109,39,41,80,41,49,117,43,98,60,50,58,64,124] : List Nat) (List.append (List.append (List.append lb_24_0 lb_24_1) (List.append lb_24_2 (List.append lb_24_3 lb_24_4))) (List.append (List.append lb_24_5 (List.append lb_24_6 lb_24_7)) (List.append lb_24_8 (List.append lb_24_9 lb_24_10))))
private def lf_25 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,80,41,49,117,41,65,88,43,105,99,45,114,90,50,58,64,59,102,75,124] : List Nat) ([108,68,70,67,104,67,70,67,59,67,70,67,59,75,67,75,67,72,65,75,67,75,67] : List Nat)
private def lb_26_0 : List Nat := [77,37,60,36,116,36,117,36,61,65,75,65,72,65,72,99,78,79,104,40,36,40,36,79,104,79,104,79,104,79,104,79,66,66,71,66,76,66,73,99,111,76,93,40,36,40,36,76,93,76,93,76,93,76,93,78,66,66,71,66]
private def lb_26_1 : List Nat := [76,66,73,66,78]
private def lf_26 : LTree := LTree.leaf ([79,36,43,103,36,98,87,38,107,55,39,64,84,41,49,117,43,98,91,50,58,64,55,49,46,57,88,79,124] : List Nat) (List.append lb_26_0 lb_26_1)
private def lf_27 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,80,41,49,117,41,65,88,43,113,71,45,114,94,48,87,110,50,58,64,55,49,72,124] : List Nat) ([122,109,68,70,67,104,67,70,68,59,67,70,67,59,67,59,59,58,59,58,75,67,75,67,72,65,75,67,72,73] : List Nat)
private def lh_28_0 : List Nat := [76,36,43,103,36,98,109,39,41,80,41,49,117,43,98,112,52,111,87,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,71,68,71,68,72,69,71,69,72,70,71,70,72,72,73]
private def lh_28_1 : List Nat := [72,74]
private def lb_28_0 : List Nat := [73,99,68,99,74,37,60,36,59,99,122,106,37,60,36,59,37,59,55,36,67,71,65,72,65,72,71,73,37,59,55,36,99,122,106,37,60,36,59,40,36,37,59,55,36,66,71,65,72,65,72,71,73,99,122,106,37,60,36,59]
private def lb_28_1 : List Nat := [37,59,55,36,67,71,65,72,65,72,71,73,65,72,65,72,71,73,42,59,75,99,90,74,37,60,36,59,99,122,106,37,60,36,59,36,116,55,36,37,59,67,71,65,72,65,72,65,72,36,116,55,36,37,59,99,122,106,37,60]
private def lb_28_2 : List Nat := [36,59,40,36,36,116,55,36,37,59,66,71,65,72,65,72,65,72,99,122,106,37,60,36,59,36,116,55,36,37,59,67,71,65,72,65,72,65,72,65,72,65,72,65,72,99,90,74,36,70,36,59,36,115,99,35,36,58,37,59]
private def lb_28_3 : List Nat := [99,74,65,75,65,72,65,72,99,35,36,59,65,75,65,72,65,72,99,74,99,33,36,59,36,44,63,45,83,51,54,123,39,66,93,63,65,75,65,72,65,72,61,104,55,104,73,72,73,72,71,65,71,73,99,90,74,37,60,36]
private def lb_28_4 : List Nat := [59,99,122,106,37,60,36,59,37,59,55,36,37,59,36,116,67,71,65,72,65,72,71,75,37,59,55,36,37,59,36,116,99,122,106,37,60,36,59,40,36,37,59,55,36,37,59,36,116,66,71,65,72,65,72,71,75,99,122,106]
private def lb_28_5 : List Nat := [37,60,36,59,37,59,55,36,37,59,36,116,67,71,65,72,65,72,71,75,65,72,65,72,71,75,99,35,36,60,99,68,58,115,57,115,57,114,68,90,74,99,90,74,36,116,99,75,55,114,42,61,42,69,99,35,36,61,98,76]
private def lb_28_6 : List Nat := [67,74,67,65,99,33,36,61,36,44,63,45,83,51,54,123,41,63,56,100,71,66,71,65,37,59,37,59,99,110,36,116,36,59,55,36,37,59,37,59,65,72,65,72,71,67,99,110,61,114,40,70,40,70,67,71,66,72,72,65]
private def lb_28_7 : List Nat := [65,72,71,67,36,116,99,106,36,59,55,36,37,59,37,59,67,71,65,72,65,72,71,67,36,59,55,36,37,59,37,59,99,106,66,71,65,72,65,72,71,67,99,106,67,71,65,72,65,72,71,67,65,72,65,72,71,67,99,76]
private def lb_28_8 : List Nat := [36,114,99,74,99,106,36,116,55,103,55,105,73,65,71,76,65,72,71,73,36,116,55,103,55,105,36,61,99,122,106,40,81,36,116,55,103,55,105,36,61,71,76,65,72,65,72,71,73,71,76,65,72,65,72,71,73,99,74,37]
private def lb_28_9 : List Nat := [60,36,116,36,117,99,90,74,37,60,36,116,36,117,36,61,99,109,37,60,36,116,36,117,36,61,65,75,65,72,65,72,65,75,65,72,65,72,99,77,64,114,65,80,65,47,65,47,64,47,64,114,64,47,99,110,71,59,61,116]
private def lb_28_10 : List Nat := [70,66,73,75,66,72,66,72,74,65,66,76,66,73,36,61,99,74,65,75,65,72,65,72,99,35,36,62,65,75,65,72,65,72,99,74,99,33,36,62,36,44,63,45,83,51,54,123,39,66,93,63,65,75,65,72,65,72,66,72]
private def lb_28_11 : List Nat := [66,72,99,74,99,106,36,116,55,103,56,47,55,105,73,65,71,76,65,72,65,76,36,116,55,103,56,47,36,61,55,105,99,122,106,40,81,36,116,55,103,56,47,36,61,55,105,71,76,65,72,65,72,65,76,71,76,65,72,65]
private def lb_28_12 : List Nat := [72,65,76,99,68,58,115,99,108,61,114,37,59,42,59,67,71,65,72,67,75,57,114,58,115,68,90,76,61,114,99,90,74,99,122,106,36,116,56,47,37,59,37,59,76,65,71,73,65,72,65,67,36,116,56,47,36,59,36,60]
private def lb_28_13 : List Nat := [36,59,37,59,37,59,99,122,106,40,48,36,116,56,47,36,59,36,60,36,59,37,59,37,59,71,73,65,72,65,72,65,67,71,73,65,72,65,72,65,67,42,59,37,59,37,59,67,71,65,72,99,90,74,99,122,106,36,116,56]
private def lb_28_14 : List Nat := [47,37,71,37,59,37,59,76,65,71,73,65,72,65,76,36,116,56,47,37,71,36,60,36,59,37,59,37,59,36,59,99,122,106,40,48,36,116,56,47,37,71,36,60,36,59,37,59,37,59,36,59,71,73,65,72,65,72,65,76]
private def lb_28_15 : List Nat := [71,73,65,72,65,72,65,76,66,72,99,68,58,115,58,115,57,114,57,115,68,70,61,114,61,104,61,103,62,59,62,59,70,90,74,99,90,74,36,116,99,90,75,55,114,55,104,42,69,42,61,99,35,36,63,98,77,56,47,56]
private def lb_28_16 : List Nat := [47,67,74,67,65,99,33,36,63,36,44,63,45,83,51,54,123,39,73,72,47,71,66,71,73,55,105,37,59,37,59,56,47,56,47,99,113,36,116,55,105,55,36,36,59,37,59,37,59,56,47,56,47,65,72,65,72,71,73,99]
private def lb_28_17 : List Nat := [113,61,114,58,115,40,70,40,70,40,80,40,80,67,71,66,72,66,73,65,72,71,73,36,116,99,106,55,36,36,59,37,59,37,59,56,47,56,47,67,71,65,72,65,72,71,73,55,105,55,36,36,59,37,59,37,59,56,47,56]
private def lb_28_18 : List Nat := [47,99,106,66,71,65,72,65,72,71,73,99,106,67,71,65,72,65,72,71,73,65,72,65,72,71,73]
private def lf_28 : LTree := LTree.leaf (List.append lh_28_0 lh_28_1) (List.append (List.append (List.append (List.append lb_28_0 lb_28_1) (List.append lb_28_2 lb_28_3)) (List.append (List.append lb_28_4 lb_28_5) (List.append lb_28_6 (List.append lb_28_7 lb_28_8)))) (List.append (List.append (List.append lb_28_9 lb_28_10) (List.append lb_28_11 (List.append lb_28_12 lb_28_13))) (List.append (List.append lb_28_14 lb_28_15) (List.append lb_28_16 (List.append lb_28_17 lb_28_18)))))
private def lb_29_0 : List Nat := [75,56,47,42,60,99,108,36,116,36,59,36,116,55,36,65,72,71,67,65,72,42,71,42,70,67,66,67,65,99,90,76,37,59,36,59,99,109,68,70,68,59,67,59,68,70,67,70,67,59,68,70,75,67,75,67,72,65,75,67]
private def lb_29_1 : List Nat := [72,74,55,36,37,59,65,72,71,67,99,90,77,68,70,68,59,67,59,59,58,67,70,67,59,68,70,68,70,75,67,75,67,72,65,75,67,99,78,40,36,39,70,40,48,80,93,39,69,40,70,66,67,79,75,66,72,66,65,99]
private def lb_29_2 : List Nat := [111,76,104,45,91,76,93,76,93,76,104,77,70,46,47,78,66,80,76,78,66,75,67,97,68,72,73,71,74,78,71,65,99,122,108,36,116,36,59,37,59,55,36,36,116,65,72,71,67,71,75]
private def lf_29 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,61,41,49,117,41,65,88,45,107,55,52,106,98,124] : List Nat) (List.append lb_29_0 (List.append lb_29_1 lb_29_2))
private def lb_30_0 : List Nat := [75,55,114,42,60,99,108,61,114,61,114,67,71,66,72,72,65,66,72,42,72,67,66,67,65,99,76,61,114,99,109,68,70,68,59,67,59,68,70,67,70,67,59,67,70,75,67,75,67,72,65,75,67,75,67,61,114,67,71,66]
private def lb_30_1 : List Nat := [72,72,65,99,122,109,68,70,68,59,67,59,68,93,67,70,67,59,67,70,68,70,75,67,75,67,72,65,75,67,72,76,71,65,99,108,61,114,40,70,61,114,67,71,66,72,72,65,67,75]
private def lf_30 : LTree := LTree.leaf ([77,36,43,103,36,98,109,39,41,83,41,57,89,41,80,121,45,107,55,52,106,98,124] : List Nat) (List.append lb_30_0 lb_30_1)
private def lb_31_0 : List Nat := [75,56,48,55,114,99,108,40,38,55,116,40,38,55,37,39,70,66,72,71,74,66,72,42,59,42,60,42,70,67,66,67,65,99,90,76,40,70,55,116,99,110,68,59,68,59,68,70,68,59,67,59,67,59,68,59,67,70,75,67]
private def lb_31_1 : List Nat := [75,67,72,65,72,74,72,73,55,37,39,70,40,70,66,72,71,74,99,90,77,42,59,40,81,40,36,40,80,39,69,39,70,40,36,40,48,67,71,66,72,99,90,78,68,59,68,59,68,70,59,58,67,59,67,59,68,59,67,70]
private def lb_31_2 : List Nat := [68,59,68,70,75,67,75,67,72,65,72,74,99,122,112,74,70,74,70,65,80,74,81,73,81,73,81,74,59,73,81,74,70,73,81,65,70,77,66,74,72,74,65,74,72,97,77,66,76,67,75,78,66,76,71,74,99,122,108,40]
private def lb_31_3 : List Nat := [38,55,116,40,70,55,37,39,70,40,38,66,72,71,74,71,75]
private def lf_31 : LTree := LTree.leaf ([78,36,43,103,36,98,87,38,107,55,41,49,117,41,65,88,46,48,120,52,106,71,57,85,71,124] : List Nat) (List.append (List.append lb_31_0 lb_31_1) (List.append lb_31_2 lb_31_3))
private def lb_32_0 : List Nat := [75,55,104,55,114,99,108,61,114,59,37,61,114,67,71,65,72,65,74,65,72,42,61,42,70,67,66,67,65,99,76,61,114,59,37,99,110,68,70,68,59,68,70,68,59,67,70,67,59,67,59,67,70,75,67,75,67,72,65,72]
private def lb_32_1 : List Nat := [74,75,67,61,114,67,71,65,72,65,74,99,122,110,68,70,68,59,68,70,68,93,67,70,67,59,67,59,67,70,68,59,75,67,75,67,72,65,72,74,72,76,71,74,99,108,61,114,59,37,37,59,61,114,67,71,65,72,65,74]
private def lb_32_2 : List Nat := [67,75]
private def lf_32 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,57,89,41,80,121,46,48,120,52,106,71,57,85,71,124] : List Nat) (List.append lb_32_0 (List.append lb_32_1 lb_32_2))
private def lf_33 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,83,41,57,89,41,73,60,43,121,44,46,40,104,46,79,74,48,111,117,50,58,64,55,49,46,62,67,116,124] : List Nat) ([122,112,71,59,71,59,71,81,71,81,70,81,71,48,71,48,70,81,71,93,71,93,62,81,62,81,73,72,76,65,73,66,76,67,73,74] : List Nat)
private def lf_34 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,83,41,57,89,43,98,39,44,40,39,46,71,80,48,72,79,48,119,104,50,81,68,55,49,46,62,67,116,124] : List Nat) ([122,112,71,59,71,48,71,81,71,59,70,81,71,48,70,81,70,81,62,58,62,58,62,81,62,81,73,72,76,65,73,66,73,71,73,74] : List Nat)
private def lf_35 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,83,41,57,89,43,98,39,44,40,39,46,71,80,48,72,79,48,119,104,52,106,71,57,80,110,124] : List Nat) ([122,110,68,70,68,59,68,59,68,70,67,70,67,59,67,59,67,70,59,58,59,58,59,69,59,69,75,67,75,67,72,65,72,73,72,74] : List Nat)
private def lh_36_0 : List Nat := [80,36,43,103,36,98,109,39,41,83,41,57,89,43,98,39,44,40,39,48,72,96,52,106,71,57,85,71,124,65,67,65,68,65,69,65,70,65,72,65,74,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67]
private def lh_36_1 : List Nat := [71,68,69,68,70,68,71,68,72,68,73,68,74,68,76,68,77,69,71,69,72,69,73,69,74,70,71,70,72,70,73,70,74,71,73,71,74,72,73,72,74,73,74,73,75,74,75,74,76]
private def lb_36_0 : List Nat := [69,62,47,61,103,61,47,62,59,62,59,69,70,64,114,64,47,65,70,65,70,65,81,65,81,70,90,75,99,90,76,43,39,36,114,36,114,37,48,36,59,37,59,37,59,99,35,36,69,98,80,37,80,37,80,67,71,65,72,99]
private def lb_36_1 : List Nat := [33,36,69,36,44,63,45,83,51,54,123,39,64,72,120,71,88,45,65,74,55,104,55,114,99,90,76,43,36,37,58,36,114,37,48,36,58,36,59,37,58,37,58,99,35,36,70,98,80,37,80,37,80,67,71,65,71,99,33,36]
private def lb_36_2 : List Nat := [70,36,44,63,45,83,51,54,123,39,64,72,120,71,88,45,65,74,42,60,42,70,99,35,36,71,98,78,56,47,56,47,56,59,56,59,67,66,67,65,99,33,36,71,36,44,63,45,83,51,54,123,39,64,119,98,73,112,110,71]
private def lb_36_3 : List Nat := [73,71,74]
private def lf_36 : LTree := LTree.leaf (List.append lh_36_0 lh_36_1) (List.append (List.append lb_36_0 lb_36_1) (List.append lb_36_2 lb_36_3))
private def lh_37_0 : List Nat := [76,36,43,103,36,98,109,39,41,83,41,57,89,43,98,112,52,111,87,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,68,71,68,72,69,71,69,72,70,71]
private def lh_37_1 : List Nat := [70,72,72,73,72,74]
private def lb_37_0 : List Nat := [73,40,38,99,74,36,116,99,68,57,115,58,37,68,69,36,59,36,58,37,59,37,59,78,61,104,61,114,61,47,61,48,62,47,99,122,110,61,114,61,47,61,103,62,59,62,59,73,72,73,72,73,66,61,114,61,103,62,59,62]
private def lb_37_1 : List Nat := [59,73,72,73,72,73,66,73,72,99,122,110,61,104,61,114,61,47,61,48,62,47,61,114,61,103,62,59,62,59,73,72,73,72,73,66,73,72,73,66,73,66,99,35,36,65,99,35,36,66,65,72,71,67,99,68,57,115,59,37]
private def lb_37_2 : List Nat := [58,37,68,69,37,48,36,58,36,59,37,59,37,59,79,61,104,61,114,62,47,61,48,62,47,99,122,111,61,114,62,47,61,103,61,47,62,59,62,59,73,72,73,72,73,74,61,114,61,103,61,47,62,59,62,59,73,72,73,72]
private def lb_37_3 : List Nat := [73,66,73,72,99,122,111,61,104,61,114,62,47,61,48,62,47,61,114,61,103,61,47,62,59,62,59,73,72,73,72,73,66,73,72,73,74,73,74,98,69,99,74,36,116,99,33,36,65,38,60,67,45,83,51,57,50,43,98,69]
private def lb_37_4 : List Nat := [73,65,71,76,65,72,99,35,36,67,98,69,99,74,36,116,99,33,36,66,38,60,67,45,83,51,57,50,43,98,69,76,65,71,73,65,72,99,35,36,68,98,69,66,72,99,74,36,116,55,105,99,68,58,115,58,37,57,115,68]
private def lb_37_5 : List Nat := [69,61,47,61,103,62,59,62,59,69,70,39,69,39,70,40,70,40,70,40,80,40,80,81,64,115,65,36,65,47,64,48,65,47,65,36,99,122,113,65,36,65,47,64,114,64,47,65,70,65,70,65,81,65,81,74,72,74,72,74]
private def lb_37_6 : List Nat := [73,64,114,64,47,65,70,65,70,65,81,65,81,74,72,74,72,74,65,74,72,74,73,99,122,113,64,115,65,36,65,47,64,48,65,47,65,36,64,114,64,47,65,70,65,70,65,81,65,81,74,72,74,72,74,65,74,72,74,73]
private def lb_37_7 : List Nat := [99,33,36,67,38,60,67,45,83,51,57,50,44,63,56,100,99,33,36,68,38,60,67,45,83,51,57,50,44,63,56,100,65,72,71,73,99,68,58,115,59,37,57,115,58,37,68,35,36,72,98,69]
private def lf_37 : LTree := LTree.leaf (List.append lh_37_0 lh_37_1) (List.append (List.append (List.append lb_37_0 lb_37_1) (List.append lb_37_2 lb_37_3)) (List.append (List.append lb_37_4 lb_37_5) (List.append lb_37_6 lb_37_7)))
private def lf_38 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,57,91,43,98,62,48,49,70,48,80,67,52,106,71,124] : List Nat) ([122,108,61,114,61,114,58,37,42,58,59,37,59,37,67,71,65,72,65,72,72,66] : List Nat)
private def lb_39_0 : List Nat := [76,58,116,61,114,39,80,40,36,58,37,72,68,66,71,72,65,66,72,99,77,77,81,77,81,77,81,76,104,76,104,77,93,78,67,66,71,78,67,66,72,99,111,73,104,73,81,73,81,77,81,73,104,73,81,74,59,74,59,77]
private def lb_39_1 : List Nat := [66,70,76,74,65,78,67,97,70,76,66,71,67,68]
private def lf_39 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,57,91,43,81,93,45,122,66,50,58,64,57,72,111,124] : List Nat) (List.append lb_39_0 lb_39_1)
private def lf_40 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,66,41,49,117,41,80,119,43,98,41,45,122,66,48,80,48,50,58,64,57,80,86,62,56,57,124] : List Nat) ([122,108,58,116,61,114,59,37,51,103,51,103,58,37,58,115,58,37,72,68,70,74,97,70,77,81,65,72,68,72,65,97,70,74,66,71,67,68] : List Nat)
private def lb_41_0 : List Nat := [90,76,58,116,61,114,59,37,99,122,108,59,37,58,37,58,37,59,37,56,59,58,115,58,37,72,68,67,65,72,65,67,68,71,74,99,122,108,61,114,59,37,58,37,58,37,59,37,37,80,58,37,67,71,65,72,65,74,58,37]
private def lb_41_1 : List Nat := [58,37,59,37,99,35,36,76,58,115,58,37,72,68,99,122,108,58,116,61,114,59,37,39,80,40,36,58,37,59,37,40,105,58,115,72,68,66,71,72,65,66,72,66,77,99,122,108,58,116,61,114,59,37,58,37,58,37,59,37]
private def lb_41_2 : List Nat := [97,67,75,73,71,81,77,78,58,115,58,37,72,68,67,71,72,65,67,68,97,67,75,73,71,81,77,72,65,99,122,108,58,116,61,114,59,37,49,80,49,58,58,37,58,37,59,37,97,69,68,67,71,66,77,78,58,115,58,37]
private def lb_41_3 : List Nat := [72,68,69,72,69,68,72,65,97,69,68,67,71,66,77,99,33,36,76,36,44,63,45,83,51,54,123,39,64,73,106,74,87,67]
private def lf_41 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,66,41,49,117,41,80,119,43,98,41,45,122,66,48,80,48,50,58,64,57,80,86,64,76,59,124] : List Nat) (List.append (List.append lb_41_0 lb_41_1) (List.append lb_41_2 lb_41_3))
private def lf_42 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,83,41,57,91,41,120,66,43,98,41,45,122,66,48,80,48,50,58,64,57,80,86,62,52,83,124] : List Nat) ([122,109,77,81,77,81,77,81,39,80,40,36,77,93,39,69,87,91,77,93,40,36,78,67,66,71,78,67,66,72,81,76] : List Nat)
private def lh_43_0 : List Nat := [81,36,43,103,36,98,109,39,41,83,41,57,91,43,81,93,44,47,99,48,72,75,48,88,39,52,106,99,124,65,67,65,68,65,69,65,70,65,72,65,74,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67]
private def lh_43_1 : List Nat := [69,67,70,67,71,67,74,67,75,68,69,68,70,68,71,68,72,68,74,68,76,68,77,68,78,68,79,69,70,69,71,69,72,69,74,70,71,70,72,70,73,70,74,70,75,70,76,71,74,72,73,72,74,73,74,74,75,74,76]
private def lb_43_0 : List Nat := [74,37,59,99,90,77,86,103,40,36,40,36,39,80,40,36,39,69,40,36,99,35,36,77,98,78,40,48,99,113,37,60,36,59,36,116,55,36,40,36,56,58,56,58,37,59,66,71,65,72,65,72,71,82,66,71,66,65,66,72]
private def lb_43_1 : List Nat := [99,33,36,77,36,44,63,45,83,51,54,123,39,64,104,65,74,87,67,99,90,76,58,116,61,114,59,37,86,37,86,104,58,37,99,35,36,78,98,78,58,115,58,37,72,68,99,76,72,68,66,71,72,65,66,72,99,122,109,94]
private def lb_43_2 : List Nat := [48,94,48,94,48,93,70,93,70,94,59,41,72,41,72,94,59,93,70,39,69,83,67,66,71,83,67,66,72,66,76,99,122,108,58,116,61,114,59,37,58,37,43,106,43,106,58,115,72,68,67,71,72,65,67,68,67,74,72,65]
private def lb_43_3 : List Nat := [99,122,108,58,116,61,114,59,37,86,37,86,104,58,37,97,69,68,65,71,67,74,77,97,69,68,65,71,67,74,77,58,115,58,37,72,68,69,72,69,68,72,65,97,69,68,65,71,67,74,99,33,36,78,36,44,63,45,83,51]
private def lb_43_4 : List Nat := [54,123,39,64,104,65,74,87,67,65,72,65,72]
private def lf_43 : LTree := LTree.leaf (List.append lh_43_0 lh_43_1) (List.append (List.append lb_43_0 lb_43_1) (List.append lb_43_2 (List.append lb_43_3 lb_43_4)))
private def lf_44 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,91,43,98,62,48,72,75,48,88,39,52,106,71,57,85,71,124] : List Nat) ([122,108,61,114,61,114,59,37,42,58,58,37,37,80,37,80,67,71,65,72,65,72,65,74] : List Nat)
private def lf_45 : LTree := LTree.leaf ([82,36,43,103,36,98,91,38,107,55,39,96,63,41,57,91,43,98,62,48,72,75,48,88,39,52,106,75,57,80,86,60,39,117,64,76,59,124] : List Nat) ([122,108,57,116,59,104,59,104,59,37,61,49,57,115,58,37,58,37,72,80,72,80,97,70,77,81,65,72,80,73,80,73,80] : List Nat)
private def lb_46_0 : List Nat := [90,76,57,116,59,104,59,104,59,37,61,49,57,115,58,37,58,37,59,37,99,35,36,81,58,37,72,80,72,80,99,122,108,57,116,59,104,59,104,59,37,58,37,58,37,59,37,97,67,75,73,71,81,77,78,58,37,72,80,72]
private def lb_46_1 : List Nat := [80,73,80,73,80,97,67,75,73,71,81,77,73,80,73,80,99,33,36,81,36,44,63,45,83,51,54,123,39,64,73,106,74,87,67]
private def lf_46 : LTree := LTree.leaf ([82,36,43,103,36,98,91,38,107,55,39,96,63,41,57,91,43,98,62,48,72,75,48,88,39,52,106,75,57,80,86,60,40,53,124] : List Nat) (List.append lb_46_0 lb_46_1)
private def lh_47_0 : List Nat := [77,36,43,103,36,98,109,39,41,83,41,57,91,43,98,62,50,58,64,124,65,67,65,68,65,69,65,70,65,72,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67,69,67,70,67,71,67,74,67,75,68,71]
private def lh_47_1 : List Nat := [68,72,69,71,69,72,70,71,70,72,72,73,72,74]
private def lb_47_0 : List Nat := [74,36,116,36,116,99,70,40,36,40,36,40,36,39,69,40,36,70,90,73,99,90,76,58,116,61,114,58,37,99,122,108,58,37,43,37,59,37,59,37,72,68,67,65,72,65,67,68,72,66,99,122,108,61,114,58,37,42,58,59]
private def lb_47_1 : List Nat := [37,59,37,67,71,65,72,72,66,99,122,108,58,116,61,114,58,37,39,80,40,36,72,68,66,71,72,65,66,72,59,37,59,37,72,68,99,122,108,58,116,61,114,58,37,39,80,40,36,59,37,59,37,72,68,66,71,72,65,66]
private def lb_47_2 : List Nat := [72,72,66,99,122,108,58,116,61,114,58,37,42,58,59,37,59,37,72,68,67,71,72,65,67,68,72,66,72,65,99,122,108,58,116,61,114,58,37,49,80,49,58,49,58,59,37,59,37,72,68,69,72,69,68,72,65,72,66,72]
private def lb_47_3 : List Nat := [66,98,68,58,37,99,35,36,74,59,37,59,37,99,90,76,99,108,36,116,36,116,61,105,59,37,59,37,73,65,71,79,65,72,65,72,72,66,61,114,61,114,58,37,61,49,57,115,61,105,59,37,59,37,99,122,108,61,114,61]
private def lb_47_4 : List Nat := [114,58,37,61,49,61,105,59,37,59,37,73,65,65,71,65,72,65,72,72,66,73,65,99,90,76,42,59,61,114,61,114,58,37,61,105,59,37,59,37,67,71,73,65,99,111,56,49,36,114,42,69,63,37,37,48,37,48,39,70]
private def lb_47_5 : List Nat := [66,72,66,72,65,66,98,68,72,66,99,111,56,49,36,114,42,69,62,115,37,48,37,48,39,70,66,72,66,72,65,66,98,68,72,66,99,33,36,74,36,44,63,45,83,51,54,123,42,64,76,59,66,72,66,72,72,66,55,36]
private def lb_47_6 : List Nat := [99,73,99,74,67,71,65,72,65,72,99,35,36,75,98,68,99,106,67,71,65,72,65,72,71,67,58,37,76,66,71,74,66,72,66,72,99,106,36,59,67,71,65,72,65,72,71,73,99,74,66,71,65,72,65,72,99,77,99,105]
private def lb_47_7 : List Nat := [40,39,40,39,55,115,56,59,56,60,77,66,71,74,66,72,66,72,66,74,36,116,36,116,55,36,40,36,66,71,65,72,65,72,99,78,79,104,40,36,40,36,79,104,80,81,80,81,40,36,79,66,66,71,66,72,66,72,99,111]
private def lb_47_8 : List Nat := [76,93,40,36,40,36,76,93,77,70,77,70,40,36,78,66,66,71,66,72,66,72,66,78,99,73,99,74,67,71,65,72,65,72,99,33,36,75,36,44,63,45,83,51,54,123,40,67,105,51,98,68,99,106,67,71,65,72,65,72]
private def lb_47_9 : List Nat := [71,67,56,59,58,37,77,66,71,74,66,72,66,72,99,106,36,59,67,71,65,72,65,72,71,73,65,72,65,72,99,70,65,36,65,36,65,36,64,114,65,47,70,90,73,99,68,36,114,42,69,37,80,37,80,35,36,79,98,68]
private def lb_47_10 : List Nat := [59,37,99,35,36,80,58,37,56,59,56,59,99,74,99,80,36,114,36,114,55,115,99,90,77,40,69,40,36,40,36,41,36,40,36,39,69,40,36,99,35,36,82,98,78,40,36,99,113,37,60,36,116,36,116,36,61,36,117,56]
private def lb_47_11 : List Nat := [58,56,58,65,75,65,72,65,72,71,82,66,71,66,80,66,80,99,33,36,82,36,44,63,45,83,51,54,123,39,64,104,65,74,87,67,38,37,40,95,40,95,66,72,66,72,66,74,71,80,65,72,65,72,99,33,36,80,36,44]
private def lb_47_12 : List Nat := [63,45,83,51,54,123,43,64,73,37,66,72,66,72,71,74]
private def lf_47 : LTree := LTree.leaf (List.append lh_47_0 lh_47_1) (List.append (List.append (List.append lb_47_0 (List.append lb_47_1 lb_47_2)) (List.append lb_47_3 (List.append lb_47_4 lb_47_5))) (List.append (List.append lb_47_6 (List.append lb_47_7 lb_47_8)) (List.append (List.append lb_47_9 lb_47_10) (List.append lb_47_11 lb_47_12))))
private def lf_48 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,63,41,49,117,41,80,100,43,81,93,43,113,99,46,79,75,50,58,38,52,106,100,57,97,81,62,75,87,124] : List Nat) ([111,40,69,86,115,39,80,40,36,86,115,87,37,40,36,39,69,81,67,66,71,81,67,97,78,65,72,68,67,76,97,81,67,71,68,65,74] : List Nat)
private def lb_49_0 : List Nat := [90,76,58,116,59,37,58,37,61,103,58,38,58,37,58,115,58,37,58,37,72,68,72,71,99,90,76,58,116,59,37,58,37,58,37,58,115,58,37,58,37,72,68,72,71,72,65,99,35,36,84,72,66,72,65,99,90,76,58,116]
private def lb_49_1 : List Nat := [59,37,58,37,61,103,58,38,58,37,58,115,58,37,72,68,72,71,99,33,36,84,36,44,63,45,83,51,54,123,39,64,72,117,72,63,91,72,65,72,66,72,66]
private def lf_49 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,63,41,49,117,41,80,119,43,98,38,46,64,43,50,58,38,52,106,100,57,101,104,124] : List Nat) (List.append lb_49_0 lb_49_1)
private def lb_50_0 : List Nat := [79,82,115,82,115,99,112,79,105,79,105,51,104,51,104,51,104,40,36,40,69,70,74,66,71,66,71,66,79,82,115,83,93,82,115,40,36,40,69,80,66,66,71,66,71,99,112,79,104,79,104,41,49,79,104,80,81,79,104,40]
private def lb_50_1 : List Nat := [36,40,69,79,66,66,71,66,71,66,79]
private def lf_50 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,63,41,49,117,41,80,119,43,98,38,45,82,95,46,71,125,50,81,68,57,88,56,66,116,67,124] : List Nat) (List.append lb_50_0 lb_50_1)
private def lf_51 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,63,41,49,117,41,80,119,43,98,38,46,63,108,46,79,76,50,58,38,52,106,100,57,98,45,71,82,79,124] : List Nat) ([113,79,116,79,105,79,105,79,116,79,105,80,82,79,105,77,91,77,91,79,66,69,74,78,65,78,65,80,74] : List Nat)
private def lb_52_0 : List Nat := [90,76,58,116,59,37,59,37,61,103,58,38,58,37,58,115,58,37,58,37,58,37,97,72,75,73,66,79,82,80,59,81,72,68,72,71,99,122,108,58,116,59,37,59,37,58,37,58,115,58,37,58,37,58,37,97,72,75,73,66]
private def lb_52_1 : List Nat := [79,82,80,59,81,72,68,72,71,72,65,97,72,75,73,66,79,82,97,72,75,73,66,78,69,72,65,97,72,75,73,66,79,82,97,72,75,73,66,78,69]
private def lf_52 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,63,41,49,117,41,80,119,43,98,38,46,63,108,46,79,76,48,112,43,50,81,68,57,88,56,66,113,63,124] : List Nat) (List.append lb_52_0 lb_52_1)
private def lf_53 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,63,41,49,117,41,80,119,43,98,38,46,63,108,46,79,79,50,58,38,52,106,100,57,98,45,69,55,100,124] : List Nat) ([113,79,115,79,104,79,104,81,93,79,115,79,104,80,81,79,104,65,47,65,47,79,66,69,78,74,65,74,65,74,80] : List Nat)
private def lf_54 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,63,41,49,117,41,80,119,43,98,38,46,63,108,46,79,96,50,81,68,57,88,56,66,113,36,124] : List Nat) ([80,79,104,79,104,99,33,36,87,36,44,63,45,83,51,55,64,104,64,42,76,74,87,67,79,104,80,81,79,104,40,36,40,69,79,66,66,71,66,71,66,79,99,35,36,89] : List Nat)
private def lb_55_0 : List Nat := [79,82,115,82,115,99,80,79,105,79,105,79,105,80,82,79,105,40,36,40,69,99,35,36,87,79,66,66,71,66,71,99,33,36,87,36,44,63,45,83,51,54,123,39,64,72,116,76,112,43,99,35,36,88,82,115,83,93,82,115]
private def lb_55_1 : List Nat := [40,36,40,69,99,35,36,90,80,66,66,71,66,71,99,33,36,90,36,44,63,45,83,51,54,123,39,64,72,116,76,112,43,99,80,79,104,79,104,99,33,36,88,36,44,63,45,83,51,55,64,104,64,42,76,73,114,116,79,104]
private def lb_55_2 : List Nat := [80,81,79,104,40,36,40,69,99,33,36,89,36,44,63,45,83,51,55,64,104,64,42,76,73,114,116,79,66,66,71,66,71,99,33,36,89,36,44,63,45,83,51,55,64,104,64,42,76,78,73,67,66,79]
private def lf_55 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,63,41,49,117,41,80,119,43,98,38,46,63,108,46,79,96,50,81,68,57,88,56,66,116,67,124] : List Nat) (List.append lb_55_0 (List.append lb_55_1 lb_55_2))
private def lf_56 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,63,41,49,117,41,80,101,43,81,93,43,113,99,46,87,49,50,58,38,52,106,100,57,97,82,62,79,89,124] : List Nat) ([111,40,69,90,37,97,82,67,71,68,65,74,78,39,80,40,36,90,37,90,48,40,36,39,69,82,67,66,71,82,67,97,78,65,72,68,67,76,97,82,67,71,68,65,78] : List Nat)
private def lf_57 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,63,41,49,117,41,80,101,43,81,93,43,113,99,48,96,100,50,81,68,57,88,56,62,71,118,124] : List Nat) ([90,76,58,116,59,37,59,81,58,37,58,115,58,37,58,37,58,37,72,68,72,71,72,65,99,35,36,93,99,33,36,93,36,44,63,47,100,55,55,64,104,64,42,76,73,114,116] : List Nat)
private def lf_58 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,63,41,49,117,41,80,119,43,98,38,46,63,109,48,96,100,50,81,68,57,88,56,62,71,118,124] : List Nat) ([90,77,61,104,62,47,62,91,67,71,61,47,61,103,61,114,61,47,62,91,62,47,67,81,73,72,73,72,73,71,99,33,36,94,36,44,88,45,83,54,54,122,50,62,49,51,76,112,43,73,76,97,73,71,67,81,79,78] : List Nat)
private def lf_59 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,63,41,49,117,41,80,119,43,98,38,46,64,45,50,58,38,52,106,100,57,98,45,124] : List Nat) ([90,76,58,116,59,37,59,81,61,103,58,38,58,37,58,115,58,37,58,37,58,37,72,68,72,71,99,35,36,94,72,65,99,35,36,95,99,33,36,95,36,44,63,47,100,55,55,64,104,64,42,76,74,87,67] : List Nat)
private def lf_60 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,83,41,57,91,41,112,95,43,98,38,44,55,73,46,87,48,50,58,38,52,106,100,57,97,81,62,79,64,124] : List Nat) ([122,109,61,104,62,47,62,47,61,104,61,114,61,47,61,47,61,114,67,81,73,72,73,72,73,71,73,76,97,73,66,72,76,69,74] : List Nat)
private def lf_61 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,83,41,57,91,41,112,95,43,98,38,46,56,48,48,88,39,50,81,68,57,88,56,62,63,121,124] : List Nat) ([122,108,58,116,59,37,59,37,57,116,58,115,58,37,58,37,58,59,72,68,72,71,72,65,73,77,97,72,66,73,77,69,74] : List Nat)
private def lf_62 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,57,91,43,81,93,43,113,98,46,71,105,50,58,38,52,106,100,57,97,81,124] : List Nat) ([90,77,61,104,62,47,62,47,67,71,61,104,61,103,61,114,61,47,61,47,67,81,73,72,73,72,73,71,99,33,36,98,36,44,88,45,83,54,54,122,50,62,49,52,72,63,91,73,76,97,73,66,72,76,69,74] : List Nat)
private def lh_63_0 : List Nat := [78,36,43,103,36,98,109,39,41,83,41,57,91,43,81,93,43,114,55,50,81,68,124,65,67,65,68,65,69,65,70,65,72,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67,69,67,70,67,71,67,74,67]
private def lh_63_1 : List Nat := [75,68,69,68,70,68,71,68,72,68,74,68,76,69,71,69,72,69,75,70,71,70,72,70,75,72,73,72,74]
private def lb_63_0 : List Nat := [90,74,36,70,36,59,99,76,58,116,58,37,99,77,61,104,61,47,67,81,67,71,61,104,61,103,61,114,73,72,73,72,73,71,99,122,109,61,104,61,47,67,81,61,104,61,114,73,72,73,72,73,71,73,66,75,67,73,66,75]
private def lb_63_1 : List Nat := [67,61,103,58,38,57,116,58,115,72,68,72,71,99,76,72,68,72,71,72,65,72,66,99,90,77,61,104,61,47,62,70,67,71,61,104,61,103,61,114,61,114,67,81,73,72,73,72,73,71,99,122,109,61,104,61,47,62,70,61]
private def lb_63_2 : List Nat := [104,61,114,61,114,67,81,73,72,73,72,73,71,73,66,73,76,73,66,73,76,72,65,72,66,99,90,77,61,104,61,47,68,94,67,71,61,104,61,103,61,114,67,81,73,72,73,72,73,71,99,122,109,61,104,61,47,68,94,61]
private def lb_63_3 : List Nat := [104,61,114,67,81,73,72,73,72,73,71,73,66,73,76,73,66,73,76,98,69,36,115,37,59,99,74,65,75,65,72,99,78,36,70,36,59,99,35,36,85,36,115,37,59,65,75,65,72,99,69,99,35,36,86,65,36,65,47,65]
private def lb_63_4 : List Nat := [47,35,36,91,99,35,36,96,98,69,65,75,65,72,99,74,99,79,36,70,36,59,99,33,36,85,36,44,63,45,83,51,54,123,39,64,80,71,36,115,37,59,65,75,65,72,99,69,99,33,36,86,36,44,63,45,83,51,54,123]
private def lb_63_5 : List Nat := [39,64,80,61,65,36,65,47,65,47,33,36,91,36,44,63,45,83,51,54,123,39,64,80,61,74,87,67,99,33,36,96,36,44,63,45,83,51,54,123,39,64,80,61,65,75,65,72,99,90,76,58,116,59,37,59,37,61,103,58]
private def lb_63_6 : List Nat := [38,57,116,58,115,58,37,58,37,72,68,72,71,99,90,77,61,104,62,47,62,47,67,71,61,104,61,103,61,114,61,47,61,47,61,114,73,72,73,72,73,71,99,90,76,58,116,59,37,59,37,57,116,58,115,58,37,58,37,58]
private def lb_63_7 : List Nat := [115,72,68,72,71,72,65,99,35,36,97,99,33,36,97,36,44,63,47,100,55,54,123,39,64,80,61,73,114,116,99,35,36,98,99,33,36,98,36,44,63,47,100,55,54,123,39,64,80,61,74,87,67,72,65,99,35,36,99,99]
private def lb_63_8 : List Nat := [33,36,99,36,44,63,47,100,55,54,123,39,64,80,61,98,69]
private def lf_63 : LTree := LTree.leaf (List.append lh_63_0 lh_63_1) (List.append (List.append (List.append lb_63_0 lb_63_1) (List.append lb_63_2 lb_63_3)) (List.append (List.append lb_63_4 lb_63_5) (List.append lb_63_6 (List.append lb_63_7 lb_63_8))))
private def lb_64_0 : List Nat := [77,40,69,36,116,36,59,36,115,65,75,65,72,71,67,99,78,79,104,80,81,79,104,79,104,80,81,79,104,40,36,79,66,66,71,66,71,66,65,99,111,76,93,77,70,76,93,76,93,77,70,76,93,40,36,78,66,66,71,66]
private def lb_64_1 : List Nat := [71,66,65,66,78]
private def lf_64 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,62,41,49,117,41,80,121,45,106,125,50,58,38,52,106,99,57,94,43,124] : List Nat) (List.append lb_64_0 lb_64_1)
private def lb_65_0 : List Nat := [78,40,69,36,116,55,105,36,115,36,59,65,75,65,72,71,73,99,79,82,115,83,93,40,48,82,115,83,93,82,115,40,36,82,115,80,66,66,71,66,71,66,73,99,112,79,104,80,81,40,48,79,104,80,81,79,104,40,36,79]
private def lb_65_1 : List Nat := [104,79,66,66,71,66,71,66,73,66,79]
private def lf_65 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,63,41,49,117,41,80,121,46,48,101,50,58,38,52,106,72,57,88,56,124] : List Nat) (List.append lb_65_0 lb_65_1)
private def lh_66_0 : List Nat := [77,36,43,103,36,98,109,39,41,83,41,57,91,43,98,112,50,81,68,124,65,67,65,68,65,69,65,70,65,72,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67,69,67,70,67,71,67,74,67,75,68,71]
private def lh_66_1 : List Nat := [68,72,69,71,69,72,69,75,70,71,70,72,70,75,72,73,72,74]
private def lb_66_0 : List Nat := [73,99,68,99,90,74,36,70,36,59,37,59,99,33,36,58,36,44,88,45,83,54,54,122,49,36,115,99,74,65,75,65,72,65,75,99,33,36,59,36,44,88,45,83,54,54,122,49,64,76,59,65,75,65,72,65,75,99,74,99]
private def lb_66_1 : List Nat := [33,36,59,36,44,88,45,83,54,54,122,49,66,93,63,65,75,65,72,65,75,98,69,42,58,35,36,100,99,74,36,116,36,59,99,76,99,108,36,116,57,116,72,71,65,75,65,72,71,67,72,66,61,103,58,37,61,103,58,38]
private def lb_66_2 : List Nat := [57,116,72,71,72,71,99,122,108,43,36,61,103,58,37,57,116,72,71,72,71,73,71,72,65,72,66,73,71,72,65,72,66,36,115,99,74,65,75,65,72,71,67,99,35,36,101,65,75,65,72,71,67,99,74,99,33,36,101,36]
private def lb_66_3 : List Nat := [44,63,45,83,51,54,123,39,66,93,63,65,75,65,72,71,67,98,69,40,37,72,71,66,75,66,72,99,74,36,116,55,105,99,74,36,115,36,59,99,110,40,69,36,116,55,105,36,115,36,59,65,75,65,72,71,73,65,75,65]
private def lb_66_4 : List Nat := [72,71,73,99,90,77,43,36,37,58,36,114,37,48,42,58,99,90,76,58,116,61,103,58,115,58,37,61,103,58,38,57,116,58,37,72,71,72,71,99,122,108,58,116,61,103,58,115,58,37,57,116,58,37,72,71,72,71,73,71]
private def lb_66_5 : List Nat := [72,75,72,66,73,71,72,75,72,66,37,48,67,71,65,71,99,111,74,70,74,59,73,93,74,70,73,93,74,59,73,93,61,114,73,93,73,72,77,65,73,71,73,71,73,66,65,74,36,115,36,59,99,74,65,75,65,72,71,73]
private def lb_66_6 : List Nat := [99,35,36,102,65,75,65,72,71,73,99,74,99,33,36,102,36,44,63,45,83,51,54,123,39,64,80,71,65,75,65,72,71,73,98,69]
private def lf_66 : LTree := LTree.leaf (List.append lh_66_0 lh_66_1) (List.append (List.append lb_66_0 (List.append lb_66_1 lb_66_2)) (List.append (List.append lb_66_3 lb_66_4) (List.append lb_66_5 lb_66_6)))
private def lf_67 : LTree := LTree.leaf ([80,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,61,48,88,39,52,106,71,57,88,80,66,108,96,124] : List Nat) ([122,108,59,70,58,37,59,81,58,37,58,37,58,37,72,77,73,77,72,66,65,78] : List Nat)
private def lf_68 : LTree := LTree.leaf ([84,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,42,39,40,44,47,78,45,114,97,48,119,104,52,106,72,57,88,80,62,79,40,66,108,96,124] : List Nat) ([122,111,40,69,94,48,40,91,40,36,94,59,94,48,40,69,40,69,40,36,39,69,83,67,66,71,66,77,97,83,67,75,73,71,78,97,74,65,72,77,67,76] : List Nat)
private def lb_69_0 : List Nat := [73,59,70,58,37,56,70,99,35,36,104,99,90,68,57,114,58,37,59,81,73,93,57,114,58,115,57,115,57,114,58,37,90,68,57,114,58,37,59,81,73,93,57,114,58,115,57,115,57,114,58,37,90,76,57,116,59,70,58,37]
private def lb_69_1 : List Nat := [59,81,61,49,57,115,58,37,58,37,58,37,62,58,62,58,72,77,72,77,99,90,76,57,116,59,70,58,37,59,81,58,37,58,37,58,37,62,58,62,58,72,77,72,77,73,77,72,66,99,35,36,105,73,77,72,66,99,90,76]
private def lb_69_2 : List Nat := [57,116,59,70,58,37,59,81,61,49,57,115,58,37,58,37,62,58,62,58,72,77,72,77,99,33,36,105,36,44,63,45,83,51,54,123,39,64,72,116,73,120,55,73,77,72,66,58,37,99,109,83,104,58,37,56,70,58,115,58]
private def lb_69_3 : List Nat := [37,72,73,72,65,71,78,66,78,99,33,36,104,36,44,63,45,83,51,54,123,43,64,73,37,66,72,71,78,66,78]
private def lf_69 : LTree := LTree.leaf ([80,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,61,48,88,39,52,106,100,59,106,76,124] : List Nat) (List.append (List.append lb_69_0 lb_69_1) (List.append lb_69_2 lb_69_3))
private def lf_70 : LTree := LTree.leaf ([80,36,43,103,36,98,88,38,107,55,41,49,117,41,80,121,45,114,69,46,64,43,50,58,64,55,49,47,59,110,47,124] : List Nat) ([122,108,59,70,58,37,59,37,57,116,58,37,59,37,72,77,73,77,72,66,65,74] : List Nat)
private def lf_71 : LTree := LTree.leaf ([83,36,43,103,36,98,88,38,107,55,41,49,117,41,80,121,44,47,78,45,114,69,46,64,43,48,112,43,52,106,72,57,88,80,62,80,54,124] : List Nat) ([122,112,68,59,68,59,67,59,67,70,68,93,68,59,67,59,67,59,68,60,67,70,97,75,71,77,67,82,78,74,67,82,75,67,75,71,75,65,97,75,71,77,67,82,78,97,68,72,73,65,66,69] : List Nat)
private def lb_72_0 : List Nat := [90,76,57,116,59,70,58,37,59,37,61,49,57,115,57,116,58,37,59,37,62,58,62,58,72,77,72,77,99,90,76,57,116,59,70,58,37,59,37,57,116,58,37,59,37,62,58,62,58,72,77,72,77,73,77,72,66,99,90,79]
private def lb_72_1 : List Nat := [97,74,70,76,67,77,72,71,64,114,65,91,97,74,70,76,67,75,73,65,65,47,64,47,64,114,65,47,64,47,97,74,70,76,72,65,77,75,97,74,70,76,72,65,77,75,65,47,99,122,111,52,103,65,91,52,103,65,47,64]
private def lb_72_2 : List Nat := [47,64,114,65,47,64,47,71,91,71,91,78,66,70,69,74,65,76,72,97,76,67,75,73,71,74,78,66,97,74,70,76,72,77,65,74,65,97,74,70,76,72,65,77,99,122,111,48,93,64,114,65,91,48,93,65,47,64,47,64]
private def lb_72_3 : List Nat := [114,65,47,64,47,97,74,70,76,72,65,77,75,97,74,70,76,72,65,77,75,65,47,97,69,74,65,72,77,67,82,78,66,97,74,70,76,72,77,65,74,65,97,74,70,76,72,65,77,97,74,65,72,77,67,76,97,74,65,72]
private def lb_72_4 : List Nat := [77,67,76,73,77,72,66,99,90,80,68,59,68,59,67,59,67,70,68,93,68,59,67,59,67,59,99,122,112,68,59,67,70,68,93,67,59,68,60,67,70,59,37,67,82,75,67,75,71,75,65,72,66,72,76,68,60,67,70,97]
private def lb_72_5 : List Nat := [75,71,77,67,82,78,74,99,35,36,108,67,82,75,67,75,71,75,65,99,33,36,108,36,44,63,45,83,51,54,123,39,64,72,116,78,73,67,97,75,71,77,67,82,78,99,122,112,68,59,68,59,67,59,67,70,68,93,68,59]
private def lb_72_6 : List Nat := [67,59,67,59,51,115,68,60,97,75,71,77,67,82,78,74,97,70,69,66,71,67,77,75,75,67,75,71,75,65,97,70,69,66,71,67,77,97,75,71,77,67,82,78]
private def lf_72 : LTree := LTree.leaf ([82,36,43,103,36,98,88,38,107,55,41,49,117,41,80,121,44,47,78,45,114,69,46,64,43,50,58,64,55,56,108,59,110,47,124] : List Nat) (List.append (List.append lb_72_0 (List.append lb_72_1 lb_72_2)) (List.append (List.append lb_72_3 lb_72_4) (List.append lb_72_5 lb_72_6)))
private def lf_73 : LTree := LTree.leaf ([81,36,43,103,36,98,88,38,107,55,41,49,117,41,80,121,45,114,69,46,64,45,50,58,64,55,49,47,59,106,77,124] : List Nat) ([122,109,61,116,58,37,40,105,39,70,58,37,56,70,55,59,72,76,72,65,71,74,66,78] : List Nat)
private def lh_74_0 : List Nat := [80,36,43,103,36,98,88,38,107,55,41,49,117,41,80,121,45,114,69,46,64,63,52,106,100,59,110,47,124,65,67,65,68,65,69,65,70,65,72,65,74,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67]
private def lh_74_1 : List Nat := [69,67,70,67,71,67,74,67,75,68,69,68,71,68,72,68,74,69,70,69,71,69,72,69,73,69,75,69,76,69,77,70,71,70,72,70,74,70,75,71,74,71,75,72,73,72,74,73,74,73,75,74,75,74,76,74,77,75,76]
private def lb_74_0 : List Nat := [78,64,114,65,91,99,90,73,59,70,58,37,55,59,99,35,36,107,99,90,68,57,114,58,37,59,37,73,93,57,114,58,115,57,115,58,37,59,37,90,68,57,114,58,37,59,37,73,93,57,114,58,115,57,115,58,37,59,37,35]
private def lb_74_1 : List Nat := [36,109,58,37,56,70,99,122,109,83,104,58,37,55,59,58,115,58,37,56,70,72,73,72,65,71,74,66,69,99,33,36,107,36,44,63,45,83,51,54,123,43,64,73,37,66,72,71,74,66,69,65,47,65,36,64,114,65,47,65]
private def lb_74_2 : List Nat := [36,99,80,65,91,99,90,76,57,116,59,70,58,37,57,115,99,122,105,59,70,58,37,70,81,56,70,55,59,76,71,66,72,66,72,71,74,66,78,99,122,108,59,70,58,37,57,115,59,104,58,37,59,37,72,77,73,77,72,66]
private def lb_74_3 : List Nat := [72,65,59,104,61,114,58,37,59,37,59,37,99,108,72,77,65,71,73,77,72,66,72,65,72,77,99,122,108,57,116,59,70,58,37,57,115,59,104,61,114,58,37,59,37,59,37,67,71,72,77,73,77,72,66,72,65,73,77,72]
private def lb_74_4 : List Nat := [66,72,65,49,58,65,47,49,58,69,66,74,65,66,72,99,90,76,57,116,59,70,58,37,59,104,99,122,105,59,70,58,37,41,38,70,81,56,70,55,59,76,71,66,72,66,72,71,74,97,76,75,65,66,69,80,99,122,108,59]
private def lb_74_5 : List Nat := [70,58,37,59,104,59,104,58,37,59,37,57,115,72,77,73,77,72,66,73,80,59,104,61,114,58,37,59,37,59,37,57,115,99,108,72,77,65,71,73,77,72,66,73,80,72,77,99,122,108,57,116,59,70,58,37,59,104,59,104]
private def lb_74_6 : List Nat := [61,114,58,37,59,37,59,37,57,115,67,71,72,77,73,77,72,66,73,80,73,77,72,66,73,80,74,65,66,77,99,90,73,59,70,58,37,40,105,99,35,36,110,99,90,76,57,116,59,70,58,37,99,90,76,57,116,59,70,58]
private def lb_74_7 : List Nat := [37,61,49,57,115,57,116,59,37,59,37,72,77,72,77,99,122,112,71,47,71,114,70,69,70,69,71,47,70,69,65,47,71,47,76,72,76,72,74,65,76,72,97,69,66,71,75,73,81,73,77,72,66,99,112,71,47,71,114,70]
private def lb_74_8 : List Nat := [69,70,69,71,47,70,69,71,47,76,72,76,72,74,65,76,72,97,69,66,71,75,73,76,61,49,57,115,57,116,58,37,59,37,59,37,72,77,72,77,99,108,72,77,72,77,73,77,72,66,97,67,75,73,71,74,78,73,77,72]
private def lb_74_9 : List Nat := [66,99,108,72,77,72,77,97,70,78,74,65,72,77,73,77,72,66,58,37,56,70,55,59,99,122,109,86,115,58,37,40,105,58,115,58,37,56,70,55,59,72,73,72,65,71,74,66,78,99,33,36,110,36,44,63,45,83,51,54]
private def lb_74_10 : List Nat := [123,44,64,72,116,66,72,71,74,66,78]
private def lf_74 : LTree := LTree.leaf (List.append lh_74_0 lh_74_1) (List.append (List.append (List.append lb_74_0 lb_74_1) (List.append lb_74_2 (List.append lb_74_3 lb_74_4))) (List.append (List.append lb_74_5 (List.append lb_74_6 lb_74_7)) (List.append lb_74_8 (List.append lb_74_9 lb_74_10))))
private def lf_75 : LTree := LTree.leaf ([79,36,43,103,36,98,88,38,107,55,41,49,117,41,80,121,45,114,96,50,58,64,55,49,47,59,110,47,124] : List Nat) ([122,108,59,70,58,37,59,37,57,116,58,37,72,77,73,77,72,66,65,74] : List Nat)
private def lf_76 : LTree := LTree.leaf ([83,36,43,103,36,98,88,38,107,55,41,49,117,41,80,101,43,98,40,44,47,98,48,80,51,50,58,64,55,56,108,59,105,115,62,79,116,124] : List Nat) ([122,111,68,59,68,59,67,59,67,70,68,93,68,59,67,59,67,59,68,60,67,70,68,60,69,59,75,67,75,71,75,65,97,75,71,73,81,82,78,97,68,72,66,77,67,76] : List Nat)
private def lb_77_0 : List Nat := [90,79,68,59,68,59,67,59,67,70,68,93,68,59,67,59,67,59,99,122,111,68,59,67,70,68,93,67,59,68,60,67,70,68,60,69,59,75,67,75,71,75,65,72,66,72,76,68,60,67,70,99,35,36,113,68,60,69,59,75]
private def lb_77_1 : List Nat := [67,75,71,75,65,99,33,36,113,36,44,63,45,83,51,54,123,39,64,72,119,73,114,116,97,75,71,73,81,82,78,99,122,111,68,59,68,59,67,59,67,70,68,93,68,59,67,59,67,59,51,115,68,60,97,70,76,67,71,65]
private def lb_77_2 : List Nat := [77,75,68,60,75,67,75,71,75,65,97,70,76,67,71,65,77,97,75,71,73,81,82,78]
private def lf_77 : LTree := LTree.leaf ([83,36,43,103,36,98,88,38,107,55,41,49,117,41,80,101,43,98,40,44,47,98,48,80,51,50,58,64,55,56,108,59,105,115,62,83,59,124] : List Nat) (List.append lb_77_0 (List.append lb_77_1 lb_77_2))
private def lb_78_0 : List Nat := [79,82,115,40,36,99,112,79,105,40,36,51,104,51,104,79,105,40,36,51,104,70,74,66,71,66,77,66,79,82,115,83,93,82,115,40,36,83,93,80,66,66,71,66,77,99,112,79,104,40,36,41,49,79,104,80,81,79,104,40]
private def lb_78_1 : List Nat := [36,80,81,79,66,66,71,66,77,66,79]
private def lf_78 : LTree := LTree.leaf ([81,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,57,46,63,108,50,58,64,57,88,56,59,106,77,124] : List Nat) (List.append lb_78_0 lb_78_1)
private def lf_79 : LTree := LTree.leaf ([82,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,66,46,71,80,48,88,39,52,106,71,57,88,56,59,106,77,124] : List Nat) ([122,108,59,70,59,37,59,37,58,37,58,37,58,37,58,37,37,103,72,77,73,77,65,74,65,74] : List Nat)
private def lf_80 : LTree := LTree.leaf ([82,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,66,46,71,80,48,88,39,52,106,72,57,88,56,59,106,77,71,82,79,124] : List Nat) ([113,79,116,79,105,78,47,79,116,79,105,79,105,79,105,77,91,79,105,79,66,69,74,78,65,97,69,74,66,71,67,77,80,74] : List Nat)
private def lb_81_0 : List Nat := [90,76,57,116,59,70,59,37,59,37,61,49,57,115,58,37,58,37,58,37,58,37,97,72,77,71,74,80,70,79,59,81,72,77,72,77,99,122,108,57,116,59,70,59,37,59,37,58,37,58,37,58,37,58,37,97,72,77,71,74]
private def lb_81_1 : List Nat := [80,70,79,59,81,72,77,72,77,73,77,97,72,77,71,74,80,70,97,72,77,71,78,79,80,73,77,97,72,77,71,74,80,70,97,72,77,71,78,79,80]
private def lf_81 : LTree := LTree.leaf ([83,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,66,46,71,80,48,87,112,50,58,64,55,56,108,57,97,52,66,113,63,124] : List Nat) (List.append lb_81_0 lb_81_1)
private def lb_82_0 : List Nat := [90,73,59,70,56,70,39,95,99,35,36,116,99,80,79,105,40,36,79,105,79,105,79,105,40,36,79,105,99,35,36,117,79,66,66,71,66,77,99,33,36,117,36,44,63,45,83,51,54,123,39,64,72,116,76,112,43,99,35,36]
private def lb_82_1 : List Nat := [118,41,38,40,117,41,38,99,122,109,90,37,56,70,39,95,58,115,41,38,40,117,41,38,72,73,72,65,66,78,66,74,99,33,36,116,36,44,63,45,83,51,54,123,45,64,72,116,74,87,67,66,72,66,78,66,74]
private def lf_82 : LTree := LTree.leaf ([82,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,66,46,71,80,48,88,39,52,106,100,57,97,52,66,116,67,124] : List Nat) (List.append lb_82_0 lb_82_1)
private def lf_83 : LTree := LTree.leaf ([83,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,66,46,71,80,48,112,43,52,106,100,57,97,52,66,113,36,71,90,51,124] : List Nat) ([113,79,115,79,104,65,91,81,93,79,115,79,104,80,81,79,104,65,47,80,81,79,66,69,78,74,65,97,69,78,66,72,73,77,74,80] : List Nat)
private def lf_84 : LTree := LTree.leaf ([82,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,66,46,71,80,50,58,64,57,88,56,59,106,77,69,58,104,124] : List Nat) ([80,79,104,40,36,99,33,36,119,36,44,63,45,83,51,55,64,104,64,42,76,74,87,67,79,104,80,81,79,104,40,36,80,81,79,66,66,71,66,77,66,79,99,35,36,120] : List Nat)
private def lf_85 : LTree := LTree.leaf ([83,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,66,46,71,80,48,112,43,52,106,71,57,88,56,59,106,77,69,66,75,124] : List Nat) ([122,108,59,70,59,37,37,103,58,37,58,37,58,37,58,37,37,103,59,37,72,77,73,77,65,74,97,72,77,71,74,80,79] : List Nat)
private def lb_86_0 : List Nat := [79,82,115,40,36,99,35,36,119,82,115,83,93,82,115,40,36,83,93,99,35,36,121,80,66,66,71,66,77,99,33,36,121,36,44,63,45,83,51,54,123,39,64,72,116,76,112,43,99,90,73,59,70,56,70,40,117,99,35,36]
private def lb_86_1 : List Nat := [122,99,80,79,104,40,36,99,33,36,118,36,44,63,45,83,51,55,64,104,64,42,76,73,114,116,79,104,79,104,79,104,40,36,79,104,99,33,36,120,36,44,63,45,83,51,55,64,104,64,42,76,73,114,116,79,66,66,71,66]
private def lb_86_2 : List Nat := [77,99,115,79,115,79,104,78,47,84,93,79,115,79,104,79,104,79,104,77,91,79,104,79,66,69,74,78,65,97,69,74,66,71,67,77,78,79,66,79,41,38,40,117,41,38,39,95,99,122,109,94,48,56,70,40,117,58,115,41]
private def lb_86_3 : List Nat := [38,40,117,41,38,39,95,72,73,72,65,66,78,66,79,99,33,36,122,36,44,63,45,83,51,54,123,46,64,72,116,73,114,116,66,72,66,78,66,79]
private def lf_86 : LTree := LTree.leaf ([82,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,66,46,71,80,50,58,64,57,88,56,59,106,77,124] : List Nat) (List.append (List.append lb_86_0 lb_86_1) (List.append lb_86_2 lb_86_3))
private def lf_87 : LTree := LTree.leaf ([81,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,66,48,96,100,52,106,71,57,88,56,59,106,77,124] : List Nat) ([122,108,59,70,59,37,59,81,58,37,58,37,58,37,58,37,72,77,73,77,65,74,65,78] : List Nat)
private def lf_88 : LTree := LTree.leaf ([85,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,42,46,101,44,55,51,46,63,112,48,96,100,52,106,72,57,88,56,59,105,117,62,95,122,124] : List Nat) ([122,111,40,69,100,59,97,84,67,75,73,71,74,78,40,91,40,36,100,70,100,59,40,69,40,69,40,36,39,69,84,67,66,71,66,77,97,78,65,72,77,67,76,97,84,67,75,65,66,78] : List Nat)
private def lb_89_0 : List Nat := [90,79,40,69,94,48,97,83,67,75,73,71,74,78,40,91,40,36,94,59,94,48,40,69,40,69,39,69,83,67,66,71,66,77,99,115,79,115,43,103,79,104,43,104,81,70,79,115,79,104,79,104,42,58,96,81,43,81,43,81]
private def lb_89_1 : List Nat := [79,66,84,74,67,77,97,67,75,73,71,78,79,79,78,97,83,67,75,65,66,78]
private def lf_89 : LTree := LTree.leaf ([84,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,42,44,63,46,46,95,110,50,58,64,55,56,108,57,97,52,62,87,61,124] : List Nat) (List.append lb_89_0 lb_89_1)
private def lb_90_0 : List Nat := [73,59,70,55,115,56,70,99,35,36,125,99,90,68,57,114,59,37,59,81,73,93,57,114,58,115,57,115,57,114,58,37,58,37,90,68,57,114,59,37,59,81,73,93,57,114,58,115,57,115,57,114,58,37,58,37,90,76,57,116]
private def lb_90_1 : List Nat := [59,70,59,37,59,81,61,49,57,115,58,37,58,37,58,37,58,37,62,58,62,58,72,77,72,77,99,90,76,57,116,59,70,59,37,59,81,58,37,58,37,58,37,58,37,62,58,62,58,72,77,72,77,73,77,99,35,37,36,99]
private def lb_90_2 : List Nat := [33,37,36,36,44,63,47,100,55,55,64,104,64,42,76,73,112,104,73,77,99,35,37,37,99,33,37,37,36,44,63,47,100,55,55,64,104,64,42,76,73,112,110,58,37,58,37,99,109,86,115,55,115,56,70,58,115,58,37,58]
private def lb_90_3 : List Nat := [37,72,73,72,65,66,74,66,78,99,33,36,125,36,44,63,45,83,51,54,123,44,64,72,116,66,72,66,74,66,78]
private def lf_90 : LTree := LTree.leaf ([81,36,43,103,36,98,88,38,107,55,39,72,59,41,57,91,43,98,66,48,96,100,52,106,100,57,97,52,66,116,67,124] : List Nat) (List.append (List.append lb_90_0 lb_90_1) (List.append lb_90_2 lb_90_3))
private def lf_91 : LTree := LTree.leaf ([80,36,43,103,36,98,88,38,107,55,41,49,117,41,80,121,46,56,72,50,58,64,55,49,47,57,97,52,124] : List Nat) ([122,108,59,70,59,37,59,37,57,116,58,37,58,37,72,77,73,77,65,74,65,74] : List Nat)
private def lf_92 : LTree := LTree.leaf ([84,36,43,103,36,98,88,38,107,55,41,49,117,41,80,102,43,98,41,44,55,73,46,95,109,50,58,64,55,56,108,57,97,52,62,79,40,71,82,79,124] : List Nat) ([122,112,68,59,68,59,67,59,68,93,97,75,71,73,82,83,78,74,68,59,67,59,67,59,68,60,67,70,67,70,68,60,69,70,75,67,75,71,75,65,97,68,72,66,77,67,76,97,75,71,73,76,69,74] : List Nat)
private def lb_93_0 : List Nat := [90,80,68,59,68,59,67,59,68,93,97,75,71,73,82,83,78,74,68,59,67,59,67,59,99,122,112,68,59,68,93,59,37,67,59,68,60,67,70,67,70,68,60,69,70,75,67,75,71,75,65,72,76,97,75,71,73,76,69,74]
private def lb_93_1 : List Nat := [68,60,67,70,67,70,99,35,37,40,68,60,69,70,75,67,75,71,75,65,99,33,37,40,36,44,63,45,83,51,54,123,39,64,72,116,80,96,37,99,122,112,68,59,68,59,67,59,68,93,97,75,71,73,82,83,78,74,68,59]
private def lb_93_2 : List Nat := [67,59,67,59,48,104,68,60,67,70,97,69,76,67,71,65,77,75,68,60,75,67,75,71,75,65,97,69,76,67,71,65,77,69,74,97,75,71,73,76,69,74]
private def lf_93 : LTree := LTree.leaf ([84,36,43,103,36,98,88,38,107,55,41,49,117,41,80,102,43,98,41,44,55,73,46,95,109,50,58,64,55,56,108,57,97,52,62,79,40,124] : List Nat) (List.append lb_93_0 (List.append lb_93_1 lb_93_2))
private def lf_94 : LTree := LTree.leaf ([83,36,43,103,36,98,88,38,107,55,41,49,117,41,80,121,44,47,78,46,56,49,48,88,39,52,106,72,57,88,56,59,105,116,124] : List Nat) ([90,76,57,116,59,70,59,37,59,37,61,49,57,115,57,116,58,37,62,58,62,58,72,77,72,77,99,33,37,41,36,44,63,45,83,51,54,123,39,64,72,116,73,120,55,73,77,69,74] : List Nat)
private def lh_95_0 : List Nat := [78,36,43,103,36,98,88,38,107,55,41,49,117,41,80,121,50,58,64,59,110,47,124,65,67,65,68,65,69,65,70,65,72,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67,69,67,70,67,71,67,74,67]
private def lh_95_1 : List Nat := [75,68,71,68,72,69,71,69,72,69,75,70,71,70,72,70,75,71,75,72,73,72,74,73,75,74,75,75,76]
private def lb_95_0 : List Nat := [90,74,56,36,36,116,99,90,74,56,36,36,116,99,76,57,116,59,70,58,37,58,37,99,105,59,70,58,37,58,37,70,81,76,71,66,72,66,72,72,66,72,66,99,122,108,59,70,58,37,58,37,57,116,72,77,73,77,72,66]
private def lb_95_1 : List Nat := [72,66,57,116,61,114,99,108,72,77,65,71,73,77,72,66,72,66,72,77,99,122,108,57,116,59,70,58,37,58,37,57,116,61,114,67,71,72,77,73,77,72,66,72,66,73,77,72,66,72,66,55,36,36,117,99,78,56,36,36]
private def lb_95_2 : List Nat := [116,99,90,76,57,116,59,70,58,37,58,37,99,105,59,70,58,37,58,37,70,81,76,71,66,72,66,72,71,78,71,74,99,122,108,59,70,58,37,58,37,58,37,58,37,72,77,73,77,72,66,72,66,58,37,61,114,58,37,99]
private def lb_95_3 : List Nat := [108,72,77,65,71,73,77,72,66,72,66,72,77,99,122,108,57,116,59,70,58,37,58,37,58,37,61,114,58,37,67,71,72,77,73,77,72,66,72,66,73,77,72,66,72,66,55,36,36,117,65,75,65,72,99,35,36,106,65,75]
private def lb_95_4 : List Nat := [65,72,99,90,69,40,69,40,36,99,78,64,114,65,91,65,47,65,36,64,114,65,47,65,36,99,111,65,91,49,59,65,47,49,59,69,66,74,65,66,72,66,78,74,65,66,77,40,48,40,36,39,69,40,36,40,36,35,36,111]
private def lb_95_5 : List Nat := [99,73,59,70,58,37,59,37,99,35,36,112,99,90,68,57,114,58,37,59,37,73,93,57,114,58,115,57,115,58,37,90,68,57,114,58,37,59,37,73,93,57,114,58,115,57,115,58,37,90,76,57,116,59,70,58,37,59,37,61]
private def lb_95_6 : List Nat := [49,57,115,57,116,58,37,62,58,62,58,72,77,72,77,99,90,76,57,116,59,70,58,37,59,37,57,116,58,37,62,58,62,58,72,77,72,77,73,77,72,66,99,35,36,114,73,77,72,66,99,90,76,57,116,59,70,58,37,59]
private def lb_95_7 : List Nat := [37,61,49,57,115,57,116,62,58,62,58,72,77,72,77,99,33,36,114,36,44,63,45,83,51,54,123,39,64,72,116,76,41,120,73,77,72,66,58,37,99,109,80,93,58,37,59,37,58,115,58,37,72,73,72,65,72,66,71,74]
private def lb_95_8 : List Nat := [99,33,36,112,36,44,63,45,83,51,54,123,42,64,76,59,66,72,72,66,71,74,98,69,55,36,36,117,99,74,65,75,65,72,99,78,56,36,36,116,99,33,36,106,36,44,63,47,100,55,55,64,104,64,42,61,55,36,36,117]
private def lb_95_9 : List Nat := [65,75,65,72,99,69,65,91,99,35,36,115,65,36,65,47,65,36,35,36,123,99,35,37,38,98,69,65,75,65,72,99,74,99,79,56,36,36,116,99,33,36,106,36,44,63,47,100,55,55,72,75,64,41,125,55,36,36,117,65]
private def lb_95_10 : List Nat := [75,65,72,99,69,65,91,99,33,36,115,36,44,63,45,83,51,54,123,39,64,80,61,65,36,65,47,65,36,33,36,123,36,44,63,45,83,51,54,123,39,64,80,61,74,87,67,99,33,37,38,36,44,63,45,83,51,54,123,39]
private def lb_95_11 : List Nat := [64,80,61,65,75,65,72,99,73,59,70,59,37,59,37,99,35,37,39,99,90,68,57,114,59,37,59,37,73,93,57,114,58,115,57,115,58,37,58,37,90,68,57,114,59,37,59,37,73,93,57,114,58,115,57,115,58,37,58,37]
private def lb_95_12 : List Nat := [90,76,57,116,59,70,59,37,59,37,61,49,57,115,57,116,58,37,58,37,62,58,62,58,72,77,72,77,99,90,76,57,116,59,70,59,37,59,37,57,116,58,37,58,37,62,58,62,58,72,77,72,77,73,77,99,35,37,41,99]
private def lb_95_13 : List Nat := [33,37,41,36,44,63,47,100,55,54,123,39,64,80,61,73,112,110,73,77,99,35,37,42,99,33,37,42,36,44,63,47,100,55,54,123,39,64,80,61,73,114,116,58,37,58,37,99,109,83,104,59,37,59,37,58,115,58,37,58]
private def lb_95_14 : List Nat := [37,72,73,72,65,71,74,71,74,99,33,37,39,36,44,63,45,83,51,54,123,43,64,73,37,66,72,71,74,71,74,98,69]
private def lf_95 : LTree := LTree.leaf (List.append lh_95_0 lh_95_1) (List.append (List.append (List.append lb_95_0 (List.append lb_95_1 lb_95_2)) (List.append (List.append lb_95_3 lb_95_4) (List.append lb_95_5 lb_95_6))) (List.append (List.append (List.append lb_95_7 lb_95_8) (List.append lb_95_9 lb_95_10)) (List.append (List.append lb_95_11 lb_95_12) (List.append lb_95_13 lb_95_14))))
private def lf_96 : LTree := LTree.leaf ([78,36,43,103,36,98,109,39,41,83,41,57,91,43,50,117,43,113,123,50,58,64,57,73,48,124] : List Nat) ([105,40,70,40,70,40,70,58,37,40,70,76,66,71,74,66,72,71,75,71,75] : List Nat)
private def lf_97 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,57,91,43,50,117,43,113,125,50,58,64,55,49,72,64,76,59,124] : List Nat) ([122,108,61,114,37,59,59,71,42,58,61,114,37,59,67,71,65,72,72,77,72,77] : List Nat)
private def lf_98 : LTree := LTree.leaf ([80,36,43,103,36,98,90,38,107,55,41,49,117,41,80,115,43,98,38,48,80,67,52,106,74,59,105,112,64,76,59,124] : List Nat) ([111,40,70,40,70,56,49,62,93,40,70,39,70,66,72,71,75,73,76] : List Nat)
private def lh_99_0 : List Nat := [78,36,43,103,36,98,109,39,41,83,41,57,91,43,50,117,43,114,55,52,107,36,124,65,67,65,68,65,69,65,70,65,72,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67,69,67,70,67,71,67,74,67]
private def lh_99_1 : List Nat := [75,68,71,68,72,69,71,69,72,69,75,70,71,70,72,70,75,71,75,72,73,72,74,73,75,74,75,75,76]
private def lb_99_0 : List Nat := [77,99,90,74,37,61,37,59,37,59,99,105,40,70,58,37,74,70,40,70,72,68,77,75,66,72,71,75,72,66,55,36,36,117,99,73,40,70,99,122,106,37,61,37,59,37,59,36,59,55,36,36,117,65,75,65,72,65,75,71]
private def lb_99_1 : List Nat := [67,74,70,40,70,72,68,77,75,66,72,71,75,99,122,106,37,61,37,59,37,59,55,105,55,36,36,117,36,59,65,75,65,72,65,75,71,73,65,75,65,72,65,75,99,105,40,70,59,37,74,70,40,70,58,37,72,68,77,75]
private def lb_99_2 : List Nat := [66,72,71,75,71,74,68,59,99,74,37,59,37,59,37,59,99,35,37,44,37,59,99,106,66,71,65,72,71,75,71,75,99,33,37,44,36,44,63,45,83,51,54,123,41,65,80,75,65,72,71,75,71,75,67,70,67,59,58,115]
private def lb_99_3 : List Nat := [75,67,75,71,72,65,99,90,73,40,70,40,70,56,60,99,35,37,45,40,70,40,70,99,90,78,45,93,46,48,67,59,68,59,46,48,46,48,99,35,37,46,45,93,68,72,68,72,99,33,37,46,36,44,63,45,83,51,54,123]
private def lb_99_4 : List Nat := [43,64,73,37,99,74,37,59,37,59,56,60,55,103,55,49,99,122,106,40,115,37,59,37,59,56,60,36,61,55,103,37,59,37,59,55,49,71,79,65,72,71,75,97,71,79,67,75,68,80,71,79,65,72,71,75,97,71,79,67]
private def lb_99_5 : List Nat := [75,68,80,99,74,37,59,37,59,56,60,55,103,56,60,99,122,106,40,115,37,59,37,59,56,60,36,61,55,103,37,59,37,59,56,60,71,79,65,72,71,75,97,66,65,73,72,68,78,71,79,65,72,71,75,99,122,106,52,114]
private def lb_99_6 : List Nat := [37,59,37,59,56,60,36,61,55,103,37,59,97,70,78,68,72,73,65,71,79,65,72,71,75,99,33,37,45,36,44,63,45,83,51,54,123,42,64,76,59,66,72,71,75,72,77]
private def lf_99 : LTree := LTree.leaf (List.append lh_99_0 lh_99_1) (List.append (List.append lb_99_0 (List.append lb_99_1 lb_99_2)) (List.append (List.append lb_99_3 lb_99_4) (List.append lb_99_5 lb_99_6)))
private def lb_100_0 : List Nat := [90,76,59,71,59,70,59,37,61,69,59,71,58,37,61,114,59,70,58,37,58,37,72,68,72,77,99,122,108,59,71,59,70,59,37,58,37,61,114,59,70,58,37,58,37,72,68,72,77,72,65,72,65,97,67,65,68,72,66,74]
private def lb_100_1 : List Nat := [72,65,72,65,99,122,108,59,71,59,70,59,37,61,69,59,71,58,37,61,114,59,70,58,37,72,68,72,77,97,70,74,66,72,68,65,72,65,72,65]
private def lf_100 : LTree := LTree.leaf ([81,36,43,103,36,98,88,38,107,55,39,79,120,41,57,91,43,98,38,43,121,64,48,96,100,52,106,101,57,104,113,124] : List Nat) (List.append lb_100_0 lb_100_1)
private def lh_101_0 : List Nat := [79,36,43,103,36,98,88,38,107,55,41,49,117,41,80,121,43,113,71,50,58,64,59,110,47,124,65,67,65,68,65,69,65,70,65,72,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67,69,67,70,67,71]
private def lh_101_1 : List Nat := [67,74,67,75,68,69,68,70,68,71,68,72,68,73,68,74,68,76,69,71,69,72,69,75,70,71,70,72,70,75,71,75,72,73,72,74,73,75,74,75,75,76]
private def lb_101_0 : List Nat := [73,99,90,74,37,61,37,59,36,59,99,90,76,59,71,59,70,58,37,61,69,59,71,57,116,61,114,59,70,72,68,72,77,99,122,108,59,71,59,70,58,37,57,116,61,114,59,70,72,68,72,77,72,65,72,65,72,66,72,65]
private def lb_101_1 : List Nat := [72,65,72,66,55,36,36,117,37,59,99,74,65,75,65,72,71,67,99,35,37,48,65,75,65,72,71,67,99,74,99,33,37,48,36,44,63,45,83,51,54,123,39,64,73,52,65,75,65,72,71,67,98,69,74,70,40,70,40,70]
private def lb_101_2 : List Nat := [72,68,77,75,66,72,99,79,42,91,37,61,36,114,99,90,74,37,61,37,59,55,105,55,105,55,36,36,117,37,59,36,59,99,122,106,37,61,37,59,55,105,55,105,55,36,36,117,37,59,36,59,65,75,65,72,71,73,71,73]
private def lb_101_3 : List Nat := [65,75,65,72,71,73,71,73,42,58,42,58,37,59,67,71,65,72,99,90,74,37,61,37,59,56,80,99,112,80,93,81,59,79,115,62,58,79,115,80,81,80,81,61,114,80,93,81,59,73,72,79,65,73,71,79,65,73,66,55]
private def lb_101_4 : List Nat := [36,36,117,37,59,36,59,56,80,99,74,65,75,65,72,65,79,99,122,112,80,93,81,59,62,47,62,58,79,115,79,115,80,81,61,114,80,93,81,59,79,115,79,115,73,72,79,65,73,71,79,65,97,79,65,68,72,66,74,65]
private def lb_101_5 : List Nat := [75,65,72,65,79,99,122,112,80,93,81,59,62,47,62,58,79,115,80,81,80,81,61,114,80,93,81,59,79,115,73,72,79,65,73,71,79,65,97,79,67,75,77,71,74,99,90,74,37,61,37,59,55,105,56,80,55,36,36,117]
private def lb_101_6 : List Nat := [37,59,36,59,55,105,99,122,106,37,61,37,59,55,105,56,80,55,36,36,117,37,59,36,59,55,105,65,75,65,72,71,73,65,79,65,75,65,72,71,73,65,79,98,69]
private def lf_101 : LTree := LTree.leaf (List.append lh_101_0 lh_101_1) (List.append (List.append lb_101_0 (List.append lb_101_1 lb_101_2)) (List.append (List.append lb_101_3 lb_101_4) (List.append lb_101_5 lb_101_6)))
private def lf_102 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,68,48,49,91,52,106,71,59,110,47,124] : List Nat) ([122,108,61,114,37,59,58,37,42,58,61,114,37,59,67,71,65,72,72,68,72,66] : List Nat)
private def lf_103 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,64,41,49,117,41,80,121,43,113,71,46,48,102,50,58,64,55,49,48,57,104,113,124] : List Nat) ([122,108,61,114,37,59,59,37,58,37,61,114,37,59,58,37,58,37,67,71,65,72,72,68,65,74] : List Nat)
private def lf_104 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,68,48,88,39,52,106,71,57,97,52,124] : List Nat) ([122,108,61,114,37,59,59,37,42,58,61,114,37,59,58,37,67,71,65,72,72,68,65,74] : List Nat)
private def lb_105_0 : List Nat := [80,37,60,37,59,37,59,36,61,36,117,37,59,37,59,65,75,65,72,65,75,99,81,89,48,40,36,40,69,89,48,89,48,89,48,40,36,40,36,40,69,89,48,82,66,66,71,66,79,97,82,66,71,67,79,68,99,114,86,37]
private def lb_105_1 : List Nat := [40,36,40,69,86,37,86,37,86,37,40,36,40,36,40,69,86,37,81,66,66,71,66,79,97,81,66,71,67,79,68,66,81]
private def lf_105 : LTree := LTree.leaf ([82,36,43,103,36,98,90,38,107,55,39,87,91,41,57,91,43,98,38,43,121,68,48,104,71,52,106,74,57,104,90,59,105,86,124] : List Nat) (List.append lb_105_0 lb_105_1)
private def lh_106_0 : List Nat := [79,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,68,50,58,64,59,110,47,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,66,67,66,68,66,69,66,70,66,72,66,73,66,75,66,77,67,68,67,69]
private def lh_106_1 : List Nat := [67,70,67,71,67,74,67,75,67,77,68,69,68,70,68,71,68,72,68,73,68,74,68,76,69,71,69,72,69,75,70,71,70,72,70,75,71,75,72,73,72,74,73,75,74,75,75,76]
private def lb_106_0 : List Nat := [90,73,40,70,40,70,99,74,37,59,36,59,99,106,37,59,37,59,67,71,65,72,71,75,71,67,37,59,37,59,99,106,66,71,65,72,71,75,71,67,99,106,67,71,65,72,71,75,71,67,65,72,71,75,71,67,99,74,37,59]
private def lb_106_1 : List Nat := [99,35,37,50,36,59,37,59,37,59,99,74,71,73,65,72,71,75,99,35,37,51,71,73,65,72,71,75,99,35,37,52,40,70,40,70,99,79,40,70,40,70,99,74,37,59,55,105,55,103,37,59,37,59,99,122,106,40,115,37]
private def lb_106_2 : List Nat := [59,37,59,55,105,36,61,55,103,37,59,37,59,71,79,65,72,71,75,71,73,71,79,65,72,71,75,71,73,99,90,74,37,60,37,59,37,59,99,90,76,57,116,59,93,62,58,58,37,61,49,57,115,57,116,59,93,62,58,72]
private def lb_106_3 : List Nat := [79,72,79,99,122,108,57,116,59,93,62,58,58,37,57,116,59,93,62,58,72,79,72,79,73,79,72,68,72,66,73,79,72,68,72,66,36,61,36,117,37,59,37,59,99,74,65,75,65,72,65,75,99,35,37,53,65,75,65,72]
private def lb_106_4 : List Nat := [65,75,99,74,99,33,37,53,36,44,63,45,83,51,54,123,39,64,72,117,72,63,91,65,75,65,72,65,75,40,70,40,70,66,72,71,75,99,74,37,59,56,80,55,103,37,59,37,59,55,105,99,122,106,40,115,37,59,37,59]
private def lb_106_5 : List Nat := [56,80,36,61,55,103,37,59,37,59,55,105,71,79,65,72,71,75,65,79,71,79,65,72,71,75,65,79,99,74,37,59,99,33,37,50,36,44,63,45,83,51,54,123,42,64,76,59,56,80,37,59,37,59,36,59,99,74,71,73]
private def lb_106_6 : List Nat := [65,72,71,75,99,33,37,51,36,44,63,45,83,51,54,123,42,64,73,54,71,73,65,72,71,75,99,33,37,52,36,44,63,45,83,51,54,123,42,64,73,63,66,72,71,75,99,74,37,59,55,105,99,106,37,59,37,59,36,59]
private def lb_106_7 : List Nat := [67,71,65,72,71,75,71,73,37,59,37,59,36,59,99,106,66,71,65,72,71,75,71,73,99,106,67,71,65,72,71,75,71,73,65,72,71,75,71,73]
private def lf_106 : LTree := LTree.leaf (List.append lh_106_0 lh_106_1) (List.append (List.append (List.append lb_106_0 lb_106_1) (List.append lb_106_2 lb_106_3)) (List.append (List.append lb_106_4 lb_106_5) (List.append lb_106_6 lb_106_7)))
private def lf_107 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,46,87,42,48,96,82,50,58,64,57,120,56,62,48,60,64,83,120,124] : List Nat) ([122,106,49,103,37,59,37,71,36,59,55,36,55,49,37,59,36,59,55,105,55,105,97,69,76,68,75,67,65,97,69,76,68,75,71,65,65,72,71,67] : List Nat)
private def lf_108 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,47,46,64,38,48,96,82,50,58,64,59,105,113,64,80,63,124] : List Nat) ([122,110,73,104,68,59,67,59,68,93,67,59,68,59,67,70,67,59,46,59,68,59,68,59,75,67,75,71,75,79,68,77,75,67] : List Nat)
private def lf_109 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,46,87,42,48,96,82,50,58,64,59,105,112,64,80,89,124] : List Nat) ([122,110,73,104,68,59,67,59,43,103,67,59,68,59,67,59,68,59,68,59,43,103,75,67,75,71,67,75,75,79,75,67] : List Nat)
private def lh_110_0 : List Nat := [82,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,48,41,102,48,104,71,52,107,36,64,83,120,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,66,67,66,68,66,69,66,70,66,72,66,73,66,75]
private def lh_110_1 : List Nat := [66,77,67,68,67,69,67,70,67,71,67,74,67,75,67,77,68,69,68,70,68,71,68,72,68,73,68,74,68,76,69,70,69,71,69,72,69,73,69,75,69,77,70,71,70,72,70,74,70,75,70,76,70,77,70,78,70,79,71,75]
private def lh_110_2 : List Nat := [71,77,72,73,72,74,72,77,73,75,73,77,74,75,74,77,75,76,76,77,77,78]
private def lb_110_0 : List Nat := [90,79,45,91,46,47,67,59,45,91,68,59,46,47,46,47,99,90,78,73,104,68,59,67,59,68,93,67,59,68,59,67,70,67,59,99,74,37,71,55,49,55,105,55,105,99,106,66,71,65,72,97,66,65,67,75,68,76,71,67]
private def lb_110_1 : List Nat := [99,106,67,71,65,72,97,67,65,71,75,68,76,71,67,65,72,99,35,37,55,71,67,68,59,68,59,75,67,75,71,75,79,99,35,37,56,99,110,75,67,75,71,75,79,69,77,75,67,75,67,68,59,68,59,68,72,68,72,99]
private def lb_110_2 : List Nat := [90,78,73,104,68,59,67,59,69,70,67,59,68,59,67,70,67,59,69,71,68,59,68,59,99,74,38,49,99,106,55,105,55,105,67,71,65,72,97,67,65,71,75,68,82,71,67,55,105,55,105,55,49,99,106,66,71,65,72,97]
private def lb_110_3 : List Nat := [66,65,67,75,68,82,71,67,99,106,67,71,65,72,97,67,65,71,75,68,82,71,67,65,72,99,33,37,55,36,44,63,45,83,51,54,123,45,64,72,116,73,122,87,71,67,75,67,75,71,75,79,99,33,37,56,36,44,63,45]
private def lb_110_4 : List Nat := [83,51,54,123,45,64,72,116,73,122,87,99,110,75,67,75,71,75,79,69,77,75,67,75,67,99,90,78,73,104,68,59,67,59,99,122,110,73,104,68,59,67,59,67,59,68,59,67,70,67,59,80,93,68,59,68,59,75,67,75]
private def lb_110_5 : List Nat := [71,79,75,82,77,75,79,75,67,67,59,68,59,67,70,67,59,99,35,37,57,68,59,68,59,99,122,110,73,104,68,59,67,59,67,59,68,59,67,70,67,59,80,93,68,59,68,59,75,67,75,71,79,75,69,77,75,67,75,67]
private def lb_110_6 : List Nat := [75,71,99,33,37,57,36,44,63,45,83,51,54,123,46,64,72,116,73,114,116,99,122,110,73,104,68,59,67,59,47,47,67,59,68,59,67,70,67,59,46,59,68,59,68,59,47,47,75,67,75,71,68,75,75,79,75,67,75,79]
private def lb_110_7 : List Nat := [75,67,75,67]
private def lf_110 : LTree := LTree.leaf (List.append lh_110_0 (List.append lh_110_1 lh_110_2)) (List.append (List.append (List.append lb_110_0 lb_110_1) (List.append lb_110_2 lb_110_3)) (List.append (List.append lb_110_4 lb_110_5) (List.append lb_110_6 lb_110_7)))
private def lf_111 : LTree := LTree.leaf ([85,36,43,103,36,98,109,39,41,68,41,49,117,41,80,102,43,98,38,43,121,70,46,103,77,48,96,82,50,58,64,55,49,52,58,46,88,64,80,89,124] : List Nat) ([122,114,74,69,59,37,70,82,58,37,61,114,97,76,65,66,74,69,77,75,97,72,68,79,84,66,73,76,97,72,68,79,84,66,73,76,58,37,69,74,76,65,77,75,97,76,65,66,74,69,77,97,72,68,79,84,66,73] : List Nat)
private def lf_112 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,83,41,57,91,42,39,40,43,113,71,46,63,111,48,64,106,48,104,71,52,106,71,58,38,117,64,80,89,124] : List Nat) ([122,114,74,69,59,37,70,82,71,49,61,114,97,69,74,71,73,67,75,77,97,72,68,79,83,66,73,76,97,72,68,79,83,66,73,76,69,74,76,65,77,75,97,69,74,71,73,67,75,97,72,68,79,83,66,73] : List Nat)
private def lb_113_0 : List Nat := [90,78,68,93,68,59,67,59,99,122,110,68,93,68,59,67,59,68,93,68,59,67,70,67,59,68,59,67,59,67,70,75,67,75,71,79,75,97,82,81,71,73,67,75,97,77,72,76,65,66,74,97,75,79,82,66,73,76,68,93]
private def lb_113_1 : List Nat := [68,59,67,70,67,59,67,59,68,59,67,59,67,70,75,67,75,71,97,75,79,82,81,71,73,99,122,110,68,93,68,59,67,59,97,68,75,67,73,71,81,74,68,93,68,59,67,70,67,59,67,59,68,59,67,59,67,70,75,67]
private def lb_113_2 : List Nat := [75,71,68,75,68,77,97,75,79,82,66,73,76,97,77,72,76,65,66,74,97,75,79,82,66,73,76]
private def lf_113 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,66,41,49,117,41,80,121,43,113,71,46,63,110,48,96,100,52,106,71,57,112,63,59,105,114,64,83,120,124] : List Nat) (List.append lb_113_0 (List.append lb_113_1 lb_113_2))
private def lf_114 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,66,41,49,117,41,80,121,43,113,71,46,64,45,50,58,64,55,49,50,59,105,114,64,83,120,124] : List Nat) ([90,74,40,48,37,59,56,60,37,71,36,60,36,59,37,59,37,59,37,59,36,59,71,73,65,72,99,35,37,61,65,76] : List Nat)
private def lf_115 : LTree := LTree.leaf ([82,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,46,79,77,50,58,64,55,49,50,59,105,114,64,83,120,124] : List Nat) ([90,74,49,103,37,59,56,60,37,71,36,60,36,59,37,59,37,59,36,59,99,33,37,61,36,44,63,45,83,51,54,123,39,64,72,116,76,41,120,71,73,65,72,65,76] : List Nat)
private def lh_116_0 : List Nat := [80,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,50,58,64,55,49,72,64,83,120,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,66,67,66,68,66,69,66,70,66,72,66,73,66,75,66,77,67]
private def lh_116_1 : List Nat := [68,67,69,67,70,67,71,67,74,67,75,67,77,68,69,68,70,68,71,68,72,68,73,68,74,68,76,69,71,69,72,69,73,69,75,69,77,70,71,70,72,70,73,70,75,70,77,71,73,71,75,71,77,72,73,72,74,72,77,73]
private def lh_116_2 : List Nat := [74,73,75,73,77,74,75,74,77,75,76,76,77,77,78]
private def lb_116_0 : List Nat := [90,76,61,114,59,71,99,70,43,103,42,58,43,103,42,91,70,90,79,45,91,46,47,67,59,45,91,68,59,45,91,46,47,45,91,68,93,68,93,68,72,68,72,99,74,38,49,36,59,37,59,37,71,37,71,56,47,99,90,74]
private def lb_116_1 : List Nat := [40,48,37,59,38,49,36,59,36,60,36,59,37,59,37,59,36,59,37,71,37,71,56,47,71,73,65,72,99,35,37,59,65,67,71,73,65,72,99,35,37,60,65,67,99,74,56,60,36,59,37,59,37,71,37,71,56,60,99,122]
private def lb_116_2 : List Nat := [106,40,48,37,59,56,60,36,59,36,60,36,59,37,59,37,59,37,59,37,71,37,71,56,60,71,73,65,72,97,66,65,76,72,68,79,65,67,71,73,65,72,99,122,106,49,103,37,59,56,60,36,59,36,60,36,59,37,59,37]
private def lb_116_3 : List Nat := [59,37,71,37,71,97,69,79,68,72,76,65,71,73,65,72,65,67,65,67,75,67,42,58,61,114,37,59,37,59,67,71,65,72,72,77,99,74,56,60,37,71,37,59,37,59,36,59,99,35,37,62,71,73,65,72,99,35,37,63]
private def lb_116_4 : List Nat := [65,76]
private def lf_116 : LTree := LTree.leaf (List.append lh_116_0 (List.append lh_116_1 lh_116_2)) (List.append (List.append lb_116_0 lb_116_1) (List.append lb_116_2 (List.append lb_116_3 lb_116_4)))
private def lf_117 : LTree := LTree.leaf ([82,36,43,103,36,98,91,38,107,55,41,49,117,41,80,121,43,113,71,46,63,109,48,96,100,52,106,75,57,112,84,62,48,86,124] : List Nat) ([122,106,49,103,37,59,56,60,55,105,36,61,55,103,37,59,36,59,97,69,77,68,76,73,65,71,80,65,72,71,73] : List Nat)
private def lf_118 : LTree := LTree.leaf ([83,36,43,103,36,98,91,38,107,55,41,49,117,41,80,121,43,113,71,46,63,109,46,87,45,50,58,64,55,79,116,59,105,87,64,80,88,124] : List Nat) ([122,106,37,60,37,59,37,83,36,59,36,61,36,117,37,59,37,59,97,69,79,68,72,73,65,65,75,65,72,65,67] : List Nat)
private def lh_119_0 : List Nat := [83,36,43,103,36,98,91,38,107,55,41,49,117,41,80,121,43,113,71,46,63,109,46,87,67,52,106,75,59,105,87,64,80,88,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,65,79,66,67,66,68,66,69,66,70,66]
private def lh_119_1 : List Nat := [72,66,73,66,75,66,77,66,79,66,80,67,68,67,69,67,70,67,71,67,74,67,75,67,77,67,79,67,80,68,69,68,70,68,71,68,72,68,73,68,74,68,76,68,79,68,80,69,70,69,71,69,72,69,73,69,74,69,75,69]
private def lh_119_2 : List Nat := [76,69,77,69,78,69,80,70,71,70,72,70,73,70,75,70,77,70,79,70,80,71,73,71,75,71,77,71,79,71,80,72,73,72,74,72,77,72,79,72,80,73,74,73,75,73,76,73,77,73,78,73,79,74,75,74,77,74,79,74]
private def lh_119_3 : List Nat := [80,75,76,75,79,76,77,76,79,77,78,78,79,79,80]
private def lb_119_0 : List Nat := [90,76,57,116,59,104,59,71,99,90,74,37,60,37,59,37,83,36,59,36,61,36,117,37,59,37,59,37,59,37,83,99,35,37,66,99,122,106,37,60,37,59,37,83,36,59,36,61,36,117,37,59,37,59,37,59,37,83,97,66]
private def lb_119_1 : List Nat := [71,67,80,68,79,81,65,75,65,72,97,66,71,67,80,68,79,65,67,65,75,65,72,99,33,37,66,36,44,63,45,83,51,54,123,39,64,72,116,73,122,87,65,67,61,49,57,115,57,116,59,104,62,58,62,58,59,71,59,94]
private def lb_119_2 : List Nat := [72,80,72,80,99,76,72,80,72,80,73,80,72,77,99,78,68,59,68,59,67,59,68,93,68,59,67,59,99,122,110,68,59,68,59,67,59,68,93,68,59,67,59,67,59,68,61,68,61,69,81,75,67,75,71,75,65,69,77,97]
private def lb_119_3 : List Nat := [77,72,66,80,67,76,69,60,68,61,69,81,75,67,75,71,75,65,99,122,110,68,59,68,59,67,59,47,47,68,93,68,59,67,59,67,59,68,61,47,47,69,60,68,61,69,81,75,67,75,71,75,65,75,79,97,77,72,66,80]
private def lb_119_4 : List Nat := [67,76,75,79,97,77,72,66,80,67,76,73,80,72,77,99,78,68,59,68,59,67,59,68,93,68,59,67,59,99,122,110,68,59,68,59,67,59,68,93,68,59,67,59,67,59,68,61,67,83,75,67,75,71,75,65,69,77,97,69]
private def lb_119_5 : List Nat := [77,75,71,73,76,69,60,67,83,75,67,75,71,75,65,99,122,110,68,59,68,59,67,59,47,47,68,93,68,59,67,59,67,59,68,61,47,47,69,60,67,83,75,67,75,71,75,65,75,79,97,68,75,71,65,73,76,75,79,99]
private def lb_119_6 : List Nat := [122,108,57,116,59,104,59,71,59,82,61,49,57,115,57,116,59,104,62,58,62,58,59,71,59,94,72,80,72,80,97,70,78,77,72,66,80,73,80,72,77]
private def lf_119 : LTree := LTree.leaf (List.append (List.append lh_119_0 lh_119_1) (List.append lh_119_2 lh_119_3)) (List.append (List.append lb_119_0 (List.append lb_119_1 lb_119_2)) (List.append (List.append lb_119_3 lb_119_4) (List.append lb_119_5 lb_119_6)))
private def lf_120 : LTree := LTree.leaf ([82,36,43,103,36,98,91,38,107,55,41,49,117,41,80,121,43,113,71,46,63,109,48,88,39,52,106,75,59,105,112,64,80,115,124] : List Nat) ([122,108,46,47,61,114,59,104,59,71,61,49,57,115,61,105,63,36,58,115,68,72,73,65,68,75,72,77,72,77] : List Nat)
private def lh_121_0 : List Nat := [83,36,43,103,36,98,91,38,107,55,41,49,117,41,80,121,43,113,71,46,63,109,46,87,67,52,106,75,59,106,50,69,63,70,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,65,79,66,67,66,68,66,69,66,70,66]
private def lh_121_1 : List Nat := [72,66,73,66,75,66,77,66,79,66,80,67,68,67,69,67,70,67,71,67,74,67,75,67,77,67,79,67,80,68,69,68,70,68,71,68,72,68,73,68,74,68,76,68,79,68,80,69,71,69,72,69,73,69,75,69,77,69,80,70]
private def lh_121_2 : List Nat := [71,70,72,70,73,70,75,70,77,70,79,70,80,71,73,71,75,71,77,71,79,71,80,72,73,72,74,72,77,72,79,72,80,73,74,73,75,73,76,73,77,73,78,73,79,74,75,74,77,74,79,74,80,75,76,75,79,75,80,76]
private def lh_121_3 : List Nat := [77,76,79,76,80,77,78,77,80,78,79,78,80,79,80,79,81]
private def lb_121_0 : List Nat := [81,36,114,99,74,56,91,56,91,55,103,37,59,55,105,38,38,99,122,106,41,37,37,59,56,91,56,91,36,61,55,103,37,59,37,59,37,59,55,105,38,38,71,80,65,72,65,80,65,80,71,80,65,72,65,80,65,80,89,81]
private def lb_121_1 : List Nat := [61,104,61,103,80,93,90,70,73,72,79,75,82,77,99,83,80,93,81,37,50,38,99,90,74,97,65,72,68,79,69,81,80,37,59,38,38,38,38,36,61,55,103,37,59,37,59,37,59,55,105,38,38,38,38,99,122,106,41,37]
private def lb_121_2 : List Nat := [37,59,38,38,38,38,36,61,55,103,37,59,37,59,37,59,55,105,38,38,38,38,71,80,65,72,65,80,65,81,71,80,65,72,65,80,65,81,81,37,86,48,86,104,86,104,80,93,90,70,99,90,74,97,65,72,68,79,69,81]
private def lb_121_3 : List Nat := [80,37,59,38,38,99,116,40,70,86,48,84,94,49,81,40,70,40,70,69,80,69,80,66,72,97,73,81,79,68,72,66,36,61,55,103,37,59,37,59,37,59,57,36,38,38,38,38,99,74,71,80,65,72,65,80,99,116,40,70]
private def lb_121_4 : List Nat := [55,115,84,94,49,81,40,70,40,70,86,48,69,80,69,80,66,72,66,74,71,80,65,72,65,80,99,116,40,70,97,73,81,79,68,72,66,74,84,94,49,81,40,70,40,70,86,48,69,80,69,80,66,72,71,74,81,65,79,75]
private def lb_121_5 : List Nat := [82,77,99,90,74,97,65,72,68,79,69,81,80,37,59,38,38,38,61,36,61,55,103,37,59,37,59,37,59,55,105,38,38,38,38,38,38,99,122,106,41,37,37,59,38,38,38,61,36,61,55,103,37,59,37,59,37,59,55,105]
private def lb_121_6 : List Nat := [38,38,38,38,38,38,71,80,65,72,65,80,97,65,72,68,79,69,83,71,80,65,72,65,80,97,65,72,68,79,69,83,99,74,56,91,38,38,55,103,37,59,38,38,56,91,99,122,106,41,37,37,59,56,91,38,38,36,61,55]
private def lb_121_7 : List Nat := [103,37,59,37,59,37,59,55,105,38,38,56,91,71,80,65,72,65,80,65,81,71,80,65,72,65,80,65,81]
private def lf_121 : LTree := LTree.leaf (List.append (List.append lh_121_0 lh_121_1) (List.append lh_121_2 lh_121_3)) (List.append (List.append (List.append lb_121_0 lb_121_1) (List.append lb_121_2 lb_121_3)) (List.append (List.append lb_121_4 lb_121_5) (List.append lb_121_6 lb_121_7)))
private def lf_122 : LTree := LTree.leaf ([83,36,43,103,36,98,91,38,107,55,41,49,117,41,80,121,43,113,71,46,63,109,48,112,43,52,106,75,59,105,112,64,80,89,71,82,79,124] : List Nat) ([122,108,46,47,61,114,59,104,59,94,61,49,57,115,61,105,63,36,58,115,59,71,68,72,73,65,68,75,72,77,68,79] : List Nat)
private def lf_123 : LTree := LTree.leaf ([83,36,43,103,36,98,91,38,107,55,41,49,117,41,80,121,43,113,71,46,63,110,48,104,71,52,106,75,57,120,56,62,48,86,71,82,79,124] : List Nat) ([122,106,49,103,37,59,56,60,56,91,36,61,55,103,37,59,36,59,55,105,97,69,77,68,76,73,65,71,80,65,72,65,80] : List Nat)
private def lh_124_0 : List Nat := [81,36,43,103,36,98,91,38,107,55,41,49,117,41,80,121,43,113,71,46,64,63,52,106,75,59,106,50,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,66,67,66,68,66,69,66,70,66,72,66,73,66,75,66,77,67]
private def lh_124_1 : List Nat := [68,67,69,67,70,67,71,67,74,67,75,67,77,68,69,68,70,68,71,68,72,68,73,68,74,68,76,69,71,69,72,69,73,69,75,69,77,70,71,70,72,70,73,70,75,70,77,71,73,71,75,71,77,72,73,72,74,72,77,73]
private def lh_124_2 : List Nat := [74,73,75,73,76,73,77,73,78,73,79,74,75,74,77,75,76,76,77,77,78]
private def lb_124_0 : List Nat := [80,40,70,56,60,99,74,56,60,55,105,55,103,37,59,37,59,99,90,74,41,37,37,59,56,60,55,105,36,61,55,103,37,59,37,59,37,59,71,80,65,72,99,90,76,97,73,65,72,68,79,82,74,61,114,59,37,58,115,61]
private def lb_124_1 : List Nat := [49,57,115,58,37,61,114,97,73,65,66,74,69,77,75,99,122,108,74,69,59,37,58,115,61,49,57,115,58,37,61,114,97,73,65,66,74,69,77,75,58,37,69,74,73,65,77,75,97,73,65,66,74,69,77,72,65,58,37,58]
private def lb_124_2 : List Nat := [37,99,122,108,61,114,59,37,58,115,61,49,58,37,61,114,37,59,38,47,58,37,58,37,73,65,65,71,65,72,72,77,72,65,73,65,99,122,108,42,59,61,114,59,37,58,115,58,37,61,114,43,103,42,91,58,37,58,37,67]
private def lb_124_3 : List Nat := [71,73,65,67,75,72,77,72,65,97,73,65,66,74,69,77,72,77,72,65,71,73,71,80,65,72,99,90,76,99,122,106,37,59,56,60,55,105,36,61,55,103,37,59,37,59,97,69,77,75,71,80,67,71,80,65,72,71,73,61]
private def lb_124_4 : List Nat := [114,59,37,58,115,61,49,57,115,61,105,61,114,99,35,37,65,99,122,108,74,69,59,37,58,115,61,49,57,115,61,105,61,114,97,69,74,71,80,67,75,77,69,74,73,65,77,75,97,69,74,71,80,67,75,72,65,58,37,99]
private def lb_124_5 : List Nat := [122,108,61,114,59,37,58,115,61,49,61,105,61,114,37,59,38,36,58,37,73,65,65,71,65,72,72,77,72,65,73,65,99,122,108,42,59,61,114,59,37,58,115,61,105,61,114,43,103,42,91,58,37,67,71,73,65,67,75,72]
private def lb_124_6 : List Nat := [77,72,65,99,33,37,65,36,44,63,45,83,51,54,123,39,64,104,91,74,87,67,72,77,72,65,71,73,99,90,79,45,91,46,47,45,69,99,90,76,57,116,59,104,59,71,59,71,61,49,57,115,57,116,59,104,62,58,62,58]
private def lb_124_7 : List Nat := [72,80,72,80,99,122,108,57,116,59,104,59,71,59,71,57,116,59,104,62,58,62,58,72,80,72,80,73,80,72,77,72,77,73,80,72,77,72,77,45,69,46,47,46,47,46,69,68,72,68,72,68,80,99,90,69,74,69,74,69]
private def lb_124_8 : List Nat := [75,69,99,90,74,37,60,37,59,37,83,99,122,106,37,60,37,59,37,83,36,61,36,117,37,59,37,59,97,69,79,68,72,73,65,65,75,65,72,97,65,72,73,75,77,81,36,61,36,117,37,59,37,59,37,59,37,83,99,122]
private def lb_124_9 : List Nat := [106,37,60,37,59,37,83,97,66,71,67,80,68,79,81,36,61,36,117,37,59,37,59,37,59,37,83,65,75,65,72,97,66,71,67,80,68,79,97,65,72,73,75,77,81,65,75,65,72,99,122,106,37,60,37,59,37,83,36,61]
private def lb_124_10 : List Nat := [36,117,37,59,37,59,97,69,79,68,72,73,65,65,75,65,72,97,65,72,73,75,77,81,97,65,72,73,75,77,81,75,69,73,81,74,69,74,59,74,69,99,90,76,57,116,59,104,59,71,99,122,110,68,59,68,59,67,59,67]
private def lb_124_11 : List Nat := [83,68,59,67,59,67,59,68,61,75,67,75,71,75,65,81,77,75,79,75,67,61,49,57,115,57,116,59,104,59,94,59,82,59,71,72,80,72,80,99,76,72,80,72,80,73,80,72,68,99,122,110,68,59,68,59,67,59,68,93]
private def lb_124_12 : List Nat := [68,59,67,59,67,59,68,61,68,61,69,70,75,67,75,71,75,65,81,77,75,79,97,77,72,66,80,67,76,73,80,72,68,99,122,110,68,59,68,59,67,59,68,93,68,59,67,59,67,59,68,61,67,83,75,67,75,71,75,65]
private def lb_124_13 : List Nat := [81,77,75,79,97,79,68,72,65,73,76,73,104,35,37,67,99,90,76,57,116,59,104,59,71,59,94,61,49,57,115,57,116,59,104,62,58,62,58,59,71,72,80,72,80,99,122,108,57,116,59,104,59,71,59,94,57,116,59,104]
private def lb_124_14 : List Nat := [62,58,62,58,59,71,72,80,72,80,73,80,72,77,97,67,71,65,80,68,79,73,80,72,77,99,122,108,57,116,59,104,59,71,59,94,61,49,57,115,57,116,59,104,62,58,62,58,72,80,72,80,97,70,79,68,72,66,80,73]
private def lb_124_15 : List Nat := [80,72,77,40,70,40,70,40,70,66,72,99,90,79,45,91,86,37,86,104,99,90,76,99,122,108,37,59,56,91,36,83,61,105,37,59,37,59,37,59,55,105,73,65,71,80,65,72,65,80,72,77,61,114,59,104,59,71,61,49]
private def lb_124_16 : List Nat := [57,115,61,105,61,114,99,35,37,68,63,36,58,115,99,122,108,61,114,59,104,59,71,61,49,61,105,61,114,37,59,63,36,58,115,73,65,65,71,65,72,72,77,72,77,73,65,99,122,108,42,59,61,114,59,104,59,71,61,105]
private def lb_124_17 : List Nat := [61,114,43,103,63,36,58,115,67,71,73,65,67,75,72,77,72,77,99,33,37,68,36,44,63,45,83,51,54,123,39,64,104,91,74,87,67,72,77,72,77,86,37,46,47,86,104,87,37,68,59,68,72,81,65,81,65,99,35,37]
private def lb_124_18 : List Nat := [69,99,90,76,99,90,74,37,59,56,91,99,122,106,37,59,56,91,36,61,55,103,37,59,37,59,55,105,36,83,97,82,77,75,71,80,67,71,80,65,72,65,80,97,76,73,65,72,68,79,36,61,55,103,37,59,37,59,37,59]
private def lb_124_19 : List Nat := [55,105,36,83,99,122,106,37,59,56,91,97,66,67,80,71,75,77,79,36,61,37,59,37,59,37,59,55,105,36,83,71,80,65,72,65,80,97,76,73,65,72,68,79,71,80,65,72,65,80,97,76,73,65,72,68,79,61,114,59]
private def lb_124_20 : List Nat := [104,59,94,61,49,57,115,61,105,61,114,99,35,37,70,63,36,58,115,59,71,99,122,113,36,114,97,73,76,65,71,75,77,79,62,69,61,104,36,62,80,93,37,59,37,59,73,72,79,75,65,72,97,73,76,65,71,75,77,97]
private def lb_124_21 : List Nat := [73,76,65,71,75,79,73,65,99,122,108,42,59,61,114,59,104,59,94,61,105,61,114,43,103,63,36,58,115,59,71,67,71,73,65,67,75,72,77,97,67,80,66,72,68,79,99,33,37,70,36,44,63,45,83,51,54,123,39,64]
private def lb_124_22 : List Nat := [112,63,73,114,116,72,77,99,114,94,48,94,48,48,81,97,83,67,80,66,72,68,77,94,59,48,81,74,69,48,81,94,48,97,83,67,71,73,81,79,77,94,59,73,104,83,67,69,80,69,80,97,83,67,71,73,81,79,97,77]
private def lb_124_23 : List Nat := [75,71,65,73,76,99,74,56,60,56,91,55,103,37,59,37,59,55,105,99,90,74,41,37,37,59,56,60,56,91,36,61,55,103,37,59,37,59,37,59,55,105,71,80,65,72,99,90,76,97,73,65,72,68,79,83,74,61,114,59]
private def lb_124_24 : List Nat := [37,59,104,61,49,57,115,58,37,61,114,97,73,65,66,74,69,77,75,99,122,108,74,69,59,37,59,104,61,49,57,115,58,37,61,114,97,73,65,66,74,69,77,75,58,115,58,37,69,74,73,65,77,75,97,73,65,66,74,69]
private def lb_124_25 : List Nat := [77,73,80,58,115,58,37,58,37,99,122,108,61,114,59,37,59,104,61,49,58,37,61,114,37,59,38,58,58,115,58,37,58,37,73,65,65,71,65,72,72,77,73,80,73,65,99,122,108,42,59,61,114,59,37,59,104,58,37,61]
private def lb_124_26 : List Nat := [114,43,103,42,91,58,115,58,37,58,37,67,71,73,65,67,75,72,77,73,80,97,73,65,66,74,69,77,72,77,73,80,65,80,71,80,65,72,99,90,76,99,122,106,37,59,56,60,56,91,36,61,55,103,37,59,37,59,55,105]
private def lb_124_27 : List Nat := [97,69,77,75,71,80,67,71,80,65,72,65,80,61,114,59,37,59,104,61,49,57,115,61,105,61,114,99,35,37,71,99,122,108,74,69,59,37,59,104,61,49,57,115,61,105,61,114,97,69,74,71,80,67,75,77,58,115,69,74]
private def lb_124_28 : List Nat := [73,65,77,75,97,69,74,71,80,67,75,73,80,58,115,58,37,99,122,108,61,114,59,37,59,104,61,49,61,105,61,114,37,59,38,47,58,115,58,37,73,65,65,71,65,72,72,77,73,80,73,65,99,122,108,42,59,61,114,59]
private def lb_124_29 : List Nat := [37,59,104,61,105,61,114,43,103,42,91,58,115,58,37,67,71,73,65,67,75,72,77,73,80,99,33,37,71,36,44,63,45,83,51,54,123,39,64,112,63,73,114,116,72,77,73,80,65,80]
private def lf_124 : LTree := LTree.leaf (List.append lh_124_0 (List.append lh_124_1 lh_124_2)) (List.append (List.append (List.append (List.append lb_124_0 (List.append lb_124_1 lb_124_2)) (List.append (List.append lb_124_3 lb_124_4) (List.append lb_124_5 lb_124_6))) (List.append (List.append (List.append lb_124_7 lb_124_8) (List.append lb_124_9 lb_124_10)) (List.append (List.append lb_124_11 lb_124_12) (List.append lb_124_13 lb_124_14)))) (List.append (List.append (List.append lb_124_15 (List.append lb_124_16 lb_124_17)) (List.append (List.append lb_124_18 lb_124_19) (List.append lb_124_20 lb_124_21))) (List.append (List.append (List.append lb_124_22 lb_124_23) (List.append lb_124_24 lb_124_25)) (List.append (List.append lb_124_26 lb_124_27) (List.append lb_124_28 lb_124_29)))))
private def lf_125 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,83,41,57,91,41,112,97,43,113,71,46,63,111,48,96,82,48,112,43,52,106,75,58,38,117,62,48,86,124] : List Nat) ([122,106,49,103,37,59,56,60,36,59,36,60,56,91,37,59,36,59,36,59,37,116,37,116,97,69,77,68,76,80,65,71,73,65,72,65,67] : List Nat)
private def lf_126 : LTree := LTree.leaf ([81,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,61,46,64,45,50,58,64,55,80,48,62,56,58,124] : List Nat) ([112,48,104,49,104,36,114,43,103,42,58,48,104,36,114,49,104,67,71,69,77,67,79] : List Nat)
private def lf_127 : LTree := LTree.leaf ([85,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,46,79,53,48,96,84,49,38,75,52,106,75,57,112,84,62,48,60,64,83,120,124] : List Nat) ([122,106,49,103,37,59,37,71,55,105,55,36,55,49,37,59,36,59,36,59,56,91,56,91,97,69,76,68,75,67,65,97,69,76,68,75,71,65,65,72,71,73] : List Nat)
private def lf_128 : LTree := LTree.leaf ([85,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,46,79,53,48,96,84,49,38,75,52,106,75,59,105,113,64,80,62,124] : List Nat) ([122,113,80,93,80,93,81,38,80,93,80,104,80,104,46,104,80,94,46,47,45,91,45,91,47,47,97,68,77,76,72,66,73,80,97,68,77,76,72,66,73,80,79,67,68,72,79,75,68,77,97,68,77,76,72,66,73] : List Nat)
private def lb_129_0 : List Nat := [122,106,97,66,65,80,83,68,77,79,37,59,37,71,55,105,55,36,56,60,37,59,37,59,36,59,36,59,97,65,72,73,70,78,77,79,97,65,72,73,70,78,77,79,56,91,56,91,66,71,65,72,97,65,72,73,70,78,77,71]
private def lb_129_1 : List Nat := [73]
private def lf_129 : LTree := LTree.leaf ([86,36,43,103,36,98,109,39,41,70,41,49,117,41,80,121,43,113,71,46,63,109,46,87,49,48,119,89,50,58,64,55,79,119,59,105,113,64,80,64,124] : List Nat) (List.append lb_129_0 lb_129_1)
private def lf_130 : LTree := LTree.leaf ([86,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,50,46,63,109,46,87,49,48,119,89,50,58,64,55,80,48,62,56,58,67,65,104,124] : List Nat) ([122,110,73,104,68,59,67,59,68,93,68,59,68,59,67,70,67,59,46,59,67,59,47,47,47,47,97,68,77,76,72,66,73,80,97,68,77,76,72,66,73,80,75,67,75,71,75,79,68,77,97,68,77,76,72,66,73] : List Nat)
private def lh_131_0 : List Nat := [85,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,46,79,53,48,96,84,49,38,75,52,106,75,59,105,113,64,83,120,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,65,79,66,67,66,68,66,69]
private def lh_131_1 : List Nat := [66,70,66,72,66,73,66,75,66,77,66,79,67,68,67,69,67,70,67,71,67,74,67,75,67,77,67,79,68,69,68,70,68,71,68,72,68,73,68,74,68,76,68,79,69,70,69,71,69,72,69,73,69,74,69,75,69,76,69,77]
private def lh_131_2 : List Nat := [69,78,69,80,70,71,70,72,70,73,70,74,70,75,70,76,70,77,70,78,70,79,70,81,70,82,71,73,71,75,71,77,71,79,72,73,72,74,72,77,72,79,73,74,73,75,73,76,73,77,73,78,73,79,74,75,74,77,74,79]
private def lh_131_3 : List Nat := [75,76,75,79,76,77,77,78]
private def lb_131_0 : List Nat := [90,78,73,104,68,59,67,59,68,93,68,59,68,59,67,70,67,59,99,74,55,49,36,59,99,35,37,75,98,81,56,91,56,91,99,106,66,71,65,72,97,66,65,67,75,68,76,71,73,99,106,67,71,65,72,97,67,65,71,75]
private def lb_131_1 : List Nat := [68,76,71,73,65,72,99,33,37,75,36,44,63,45,83,51,54,123,39,64,72,116,82,111,125,71,73,67,59,99,35,37,76,98,81,99,74,56,60,36,59,97,65,72,73,70,78,77,79,97,65,72,73,70,78,77,79,56,91,56]
private def lb_131_2 : List Nat := [91,99,35,37,77,97,71,73,70,78,75,79,65,72,97,65,72,73,70,78,77,71,73,98,83,75,67,75,71,75,79,99,35,37,78,99,33,37,76,36,44,63,45,83,51,54,123,39,64,72,116,82,111,125,99,74,56,60,36,59]
private def lb_131_3 : List Nat := [97,65,72,73,70,78,77,79,97,65,72,73,70,78,77,79,56,91,56,91,56,91,99,33,37,77,36,44,63,45,83,51,54,123,39,64,72,116,73,113,66,85,118,125,97,71,73,70,78,75,79,65,72,97,65,72,73,70,78,77]
private def lb_131_4 : List Nat := [71,73]
private def lf_131 : LTree := LTree.leaf (List.append (List.append lh_131_0 lh_131_1) (List.append lh_131_2 lh_131_3)) (List.append (List.append lb_131_0 lb_131_1) (List.append lb_131_2 (List.append lb_131_3 lb_131_4)))
private def lh_132_0 : List Nat := [86,36,43,103,36,98,109,39,41,83,41,57,91,41,120,68,43,113,71,46,63,110,46,95,110,49,38,62,50,58,64,55,80,48,64,80,88,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,65,79,66,67,66,68,66,69]
private def lh_132_1 : List Nat := [66,70,66,72,66,73,66,75,66,77,66,79,67,68,67,69,67,70,67,71,67,74,67,75,67,77,67,79,68,69,68,70,68,71,68,72,68,73,68,74,68,76,68,79,69,70,69,71,69,72,69,73,69,74,69,75,69,76,69,77]
private def lh_132_2 : List Nat := [69,78,69,80,69,81,70,71,70,72,70,73,70,74,70,75,70,76,70,77,70,78,70,79,70,81,70,82,70,83,71,73,71,75,71,77,71,79,72,73,72,74,72,77,72,79,73,74,73,75,73,76,73,77,73,78,73,79,74,75]
private def lh_132_3 : List Nat := [74,77,74,79,75,76,75,79,76,77,76,79,77,78,78,79,79,80]
private def lb_132_0 : List Nat := [90,78,73,104,68,59,67,59,69,59,68,59,68,59,67,70,67,59,69,60,67,59,99,74,99,106,36,59,97,67,65,71,75,68,81,79,97,67,65,71,75,68,81,79,56,91,56,91,67,71,65,72,97,67,65,71,75,68,81,71]
private def lb_132_1 : List Nat := [73,36,59,55,49,99,33,37,75,36,44,63,45,83,51,54,123,44,64,72,116,76,55,78,98,82,56,91,56,91,99,106,66,71,65,72,97,66,65,67,75,68,81,71,73,99,106,67,71,65,72,97,67,65,71,75,68,81,71,73]
private def lb_132_2 : List Nat := [65,72,99,122,106,49,103,37,59,38,38,55,105,55,36,97,69,81,68,75,71,65,73,37,59,36,59,36,59,55,49,56,91,56,91,97,69,81,68,75,67,65,97,69,81,68,75,71,65,65,72,71,73,71,73,99,33,37,76,36]
private def lb_132_3 : List Nat := [44,63,45,83,51,54,123,44,64,72,116,76,55,78,98,82,99,74,97,71,73,70,78,75,79,81,36,59,56,60,97,65,72,73,70,78,77,79,97,65,72,73,70,78,77,79,56,91,56,91,99,33,37,77,36,44,63,45,83,51]
private def lb_132_4 : List Nat := [54,123,44,64,72,116,76,55,78,85,118,125,97,71,73,70,78,75,79,65,72,97,65,72,73,70,78,77,71,73,98,84,75,67,75,71,75,79,99,33,37,78,36,44,63,45,83,51,54,123,44,64,72,116,76,55,78,85,118,125]
private def lb_132_5 : List Nat := [99,118,80,93,80,93,81,37,80,94,80,105,81,37,47,70,80,93,46,47,80,93,45,91,45,91,47,47,47,47,97,68,77,81,72,66,73,80,97,68,77,81,72,66,73,80,79,67,68,72,79,75,68,77,97,68,77,81,72,66]
private def lb_132_6 : List Nat := [73,99,74,97,71,73,70,78,75,79,81,36,59,56,60,97,65,72,73,70,78,77,79,97,65,72,73,70,78,77,79,56,91,56,91,56,91,99,122,106,97,66,65,80,86,68,77,79,37,59,38,38,55,105,55,36,40,36,37,59]
private def lb_132_7 : List Nat := [37,59,36,59,36,59,56,60,97,65,72,73,70,78,77,79,97,65,72,73,70,78,77,79,56,91,56,91,56,91,66,71,65,72,97,65,72,73,70,78,77,71,73,97,71,73,70,78,75,79,65,72,97,65,72,73,70,78,77,71]
private def lb_132_8 : List Nat := [73]
private def lf_132 : LTree := LTree.leaf (List.append (List.append lh_132_0 lh_132_1) (List.append lh_132_2 lh_132_3)) (List.append (List.append (List.append lb_132_0 lb_132_1) (List.append lb_132_2 lb_132_3)) (List.append (List.append lb_132_4 lb_132_5) (List.append lb_132_6 (List.append lb_132_7 lb_132_8))))
private def lf_133 : LTree := LTree.leaf ([83,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,46,79,53,48,96,100,52,106,75,57,120,56,64,80,62,69,58,104,124] : List Nat) ([122,106,49,103,37,59,56,60,55,105,55,36,97,69,81,68,75,71,65,73,37,59,37,59,36,59,97,69,81,68,75,67,65,97,69,81,68,75,71,65,65,72,71,73] : List Nat)
private def lh_134_0 : List Nat := [83,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,46,79,53,48,96,100,52,106,75,59,106,50,69,58,104,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,65,79,66,67,66,68,66,69,66,70,66]
private def lh_134_1 : List Nat := [72,66,73,66,75,66,77,66,79,67,68,67,69,67,70,67,71,67,74,67,75,67,77,67,79,68,69,68,70,68,71,68,72,68,73,68,74,68,76,68,79,69,70,69,71,69,72,69,73,69,74,69,75,69,76,69,77,69,78,69]
private def lh_134_2 : List Nat := [80,70,71,70,72,70,73,70,75,70,77,70,79,71,73,71,75,71,77,71,79,72,73,72,74,72,77,72,79,73,74,73,75,73,76,73,77,73,78,73,79,74,75,74,77,74,79,75,76,75,79,76,77,76,79,77,78,78,79,79]
private def lh_134_3 : List Nat := [80]
private def lb_134_0 : List Nat := [81,80,93,80,93,81,37,99,76,99,122,108,37,59,36,94,55,105,97,72,68,79,81,80,65,71,37,59,37,59,37,59,56,91,59,94,97,72,68,79,81,80,65,97,65,72,68,79,81,80,65,72,72,77,71,73,58,115,99,122]
private def lb_134_1 : List Nat := [108,59,71,58,115,43,37,97,72,66,73,70,69,77,75,63,38,59,71,59,94,97,73,70,69,77,75,71,67,65,97,72,66,73,70,69,77,72,77,71,73,97,72,68,79,81,80,65,71,97,72,66,73,70,69,77,75,59,71,59]
private def lb_134_2 : List Nat := [94,97,73,70,69,77,75,71,97,72,68,79,81,80,65,99,122,108,97,67,75,77,69,70,73,65,61,114,59,71,58,115,42,58,61,114,43,103,63,38,59,71,59,94,67,71,67,71,67,75,72,77,97,67,65,71,75,77,69,97]
private def lb_134_3 : List Nat := [72,66,73,70,69,77,72,77,99,108,97,73,70,69,77,75,71,70,73,97,70,69,77,75,71,65,70,79,72,77,81,37,99,74,55,105,99,106,37,59,36,59,55,36,38,37,67,71,65,72,65,72,71,73,37,59,36,59,55,36]
private def lb_134_4 : List Nat := [38,37,99,106,66,71,65,72,65,72,71,73,99,106,67,71,65,72,65,72,71,73,65,72,65,72,71,73,80,93,74,59,80,93,99,74,55,105,99,106,37,59,36,59,97,67,65,71,75,68,81,79,67,71,65,72,97,67,65,71]
private def lb_134_5 : List Nat := [75,68,81,71,73,37,59,36,59,99,35,37,81,99,106,66,71,65,72,97,66,65,67,75,68,81,71,73,99,106,67,71,65,72,97,67,65,71,75,68,81,71,73,65,72,99,33,37,81,36,44,63,45,83,51,54,123,39,64,72]
private def lb_134_6 : List Nat := [116,73,122,87,71,73,73,104,77,72,77,72,79,75,99,74,55,105,99,106,37,59,36,59,97,67,65,71,75,68,81,79,37,59,67,71,65,72,97,67,65,71,75,68,81,71,73,37,59,36,59,99,33,37,81,36,44,63,45,83]
private def lb_134_7 : List Nat := [51,54,123,39,64,112,63,73,114,116,37,59,99,106,66,71,65,72,97,66,65,67,75,68,81,71,73,99,106,67,71,65,72,97,67,65,71,75,68,81,71,73,65,72,99,122,106,49,103,37,59,56,60,55,105,55,36,97,69,81]
private def lb_134_8 : List Nat := [68,75,71,65,73,37,59,37,59,36,59,37,59,97,69,81,68,75,67,65,97,69,81,68,75,71,65,65,72,71,73,71,73,99,76,97,72,68,79,81,70,73,65,58,115,99,122,108,59,71,58,115,43,37,97,72,65,80,83,69]
private def lb_134_9 : List Nat := [77,75,63,60,59,71,59,94,59,94,97,73,70,81,79,68,72,67,65,97,72,65,80,83,69,77,72,77,71,73,97,72,68,79,81,70,73,65,97,72,65,80,83,69,77,75,59,94,59,94,97,73,70,81,79,68,72,97,72,68]
private def lb_134_10 : List Nat := [79,81,70,73,99,122,108,97,72,68,79,81,70,73,65,61,114,59,71,58,115,42,58,61,114,43,103,63,60,59,71,59,94,59,94,67,71,67,71,67,75,72,77,97,73,66,72,68,79,81,97,72,65,80,83,69,77,72,77,97]
private def lb_134_11 : List Nat := [73,66,72,68,79,81]
private def lf_134 : LTree := LTree.leaf (List.append (List.append lh_134_0 lh_134_1) (List.append lh_134_2 lh_134_3)) (List.append (List.append (List.append lb_134_0 (List.append lb_134_1 lb_134_2)) (List.append lb_134_3 (List.append lb_134_4 lb_134_5))) (List.append (List.append lb_134_6 (List.append lb_134_7 lb_134_8)) (List.append lb_134_9 (List.append lb_134_10 lb_134_11))))
private def lb_135_0 : List Nat := [122,113,83,104,83,104,83,93,97,80,65,66,76,72,68,77,48,93,83,37,83,93,83,37,83,104,97,80,65,72,76,83,79,77,73,104,97,77,75,67,74,71,73,80,69,74,80,65,69,74,97,80,65,72,76,83,79,97,77,75]
private def lb_135_1 : List Nat := [67,74,71,73]
private def lf_135 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,46,95,110,48,104,55,50,58,64,55,79,110,58,38,117,64,80,88,124] : List Nat) (List.append lb_135_0 lb_135_1)
private def lh_136_0 : List Nat := [83,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,48,96,82,48,112,43,52,106,75,59,106,50,69,58,104,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,65,79,66,67,66,68,66,69,66,70,66]
private def lh_136_1 : List Nat := [72,66,73,66,75,66,77,66,79,67,68,67,69,67,70,67,71,67,74,67,75,67,77,67,79,68,69,68,70,68,71,68,72,68,73,68,74,68,76,68,79,69,70,69,71,69,72,69,73,69,75,69,77,70,71,70,72,70,73,70]
private def lh_136_2 : List Nat := [74,70,75,70,76,70,77,70,78,70,79,71,73,71,75,71,77,71,79,72,73,72,74,72,77,72,79,73,74,73,75,73,76,73,77,73,78,73,79,74,75,74,77,74,79,75,76,75,79,76,77,76,79,77,78,78,79,79,80]
private def lb_136_0 : List Nat := [74,56,60,99,74,37,59,36,59,56,91,56,91,67,71,65,72,99,35,37,83,71,73,37,59,36,59,56,91,56,91,99,74,66,71,65,72,99,76,99,122,108,37,59,56,60,55,105,37,59,37,59,37,59,56,91,56,91,97,72]
private def lb_136_1 : List Nat := [65,80,81,69,74,97,83,84,79,68,72,65,65,72,72,77,71,73,59,37,99,122,108,59,37,58,115,58,37,97,73,70,79,84,66,72,75,42,115,59,71,56,91,58,37,58,37,97,72,66,74,69,81,80,67,65,97,73,70,79]
private def lb_136_2 : List Nat := [84,66,72,72,77,71,73,97,73,70,79,84,66,72,75,59,71,97,72,68,79,84,66,73,80,58,37,58,37,97,72,66,74,69,81,80,97,72,65,80,81,69,74,99,122,108,97,67,71,73,70,79,84,74,61,114,59,37,58,115]
private def lb_136_3 : List Nat := [58,37,61,114,43,103,42,91,59,71,97,72,68,79,84,66,73,80,58,37,58,37,67,71,67,71,67,75,72,77,97,72,68,79,84,66,73,97,73,70,79,84,66,72,72,77,97,72,68,79,84,66,73,71,73,99,74,67,71,65]
private def lb_136_4 : List Nat := [72,99,33,37,83,36,44,63,45,83,51,54,123,46,64,72,116,73,113,47,71,73,65,72,99,90,78,73,104,68,59,67,59,97,75,79,70,73,72,66,74,68,59,68,59,67,70,67,59,97,75,71,74,69,81,80,73,67,59,97]
private def lb_136_5 : List Nat := [75,79,83,66,72,73,80,69,60,67,70,75,67,75,71,97,75,71,74,69,81,80,99,122,110,73,104,68,59,67,59,97,75,79,70,73,72,66,74,68,59,68,59,67,70,67,59,46,59,67,59,97,75,79,83,66,72,73,80,69]
private def lb_136_6 : List Nat := [60,67,70,75,67,75,71,68,75,68,77,75,79,97,75,79,70,73,71,74,75,79,71,73]
private def lf_136 : LTree := LTree.leaf (List.append lh_136_0 (List.append lh_136_1 lh_136_2)) (List.append (List.append lb_136_0 (List.append lb_136_1 lb_136_2)) (List.append (List.append lb_136_3 lb_136_4) (List.append lb_136_5 lb_136_6)))
private def lh_137_0 : List Nat := [81,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,48,96,100,52,106,75,59,106,50,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,66,67,66,68,66,69,66,70,66,72,66,73,66,75,66,77,67]
private def lh_137_1 : List Nat := [68,67,69,67,70,67,71,67,74,67,75,67,77,68,69,68,70,68,71,68,72,68,73,68,74,68,76,69,71,69,72,69,73,69,75,69,77,70,71,70,72,70,73,70,75,70,77,71,73,71,75,71,77,72,73,72,74,72,77,73]
private def lh_137_2 : List Nat := [74,73,75,73,76,73,77,73,78,73,79,74,75,74,77,75,76,76,77,77,78]
private def lb_137_0 : List Nat := [90,79,45,91,46,47,67,59,68,59,68,59,46,47,46,47,99,90,69,71,47,71,47,99,35,37,74,70,69,70,69,71,47,71,47,74,69,71,91,71,91,73,104,69,70,61,104,61,114,62,59,62,104,62,104,70,35,37,79,45]
private def lb_137_1 : List Nat := [91,68,72,68,72,99,90,69,74,69,74,69,99,33,37,74,36,44,63,45,83,51,54,123,44,64,72,116,86,36,86,36,74,69,74,59,74,69,87,58,87,58,73,104,74,69,69,70,61,104,61,114,62,59,61,114,62,104,62,104]
private def lb_137_2 : List Nat := [70,35,37,80,99,69,99,74,56,91,55,105,97,65,72,68,79,69,80,73,37,59,36,59,36,94,99,122,106,97,66,71,75,77,81,70,80,37,59,56,91,55,105,55,36,40,36,37,59,37,59,37,59,36,59,36,94,66,71,65]
private def lb_137_3 : List Nat := [72,65,80,71,73,97,65,72,68,79,69,80,65,72,65,80,71,73,74,59,74,69,99,90,78,73,104,68,59,67,59,68,59,68,59,67,70,67,59,80,93,67,59,75,67,75,71,79,75,81,77,75,79,99,113,77,80,77,80,77]
private def lb_137_4 : List Nat := [114,81,70,77,114,50,36,77,80,74,59,77,80,75,91,77,72,77,72,78,75,97,79,75,71,65,80,82,77,78,73,104,35,37,82,99,70,61,104,61,114,62,59,35,37,84]
private def lf_137 : LTree := LTree.leaf (List.append lh_137_0 (List.append lh_137_1 lh_137_2)) (List.append (List.append lb_137_0 lb_137_1) (List.append lb_137_2 (List.append lb_137_3 lb_137_4)))
private def lh_138_0 : List Nat := [80,36,43,103,36,98,109,39,41,83,41,57,91,43,98,38,43,121,70,50,58,64,59,106,50,124,65,67,65,68,65,69,65,70,65,72,65,75,65,77,66,67,66,68,66,69,66,70,66,72,66,73,66,75,66,77,67,68,67,69]
private def lh_138_1 : List Nat := [67,70,67,71,67,74,67,75,67,77,68,69,68,70,68,71,68,72,68,73,68,74,68,76,69,71,69,72,69,75,69,77,70,71,70,72,70,75,70,77,71,75,71,77,72,73,72,74,72,77,73,75,73,77,74,75,74,77,75,76]
private def lh_138_2 : List Nat := [76,77,77,78]
private def lb_138_0 : List Nat := [90,73,40,70,56,60,99,70,43,103,42,58,37,59,37,59,70,35,37,58,99,35,37,64,40,70,40,70,40,70,99,35,37,72,99,80,61,114,59,71,99,70,43,103,42,58,43,103,42,91,70,74,56,60,56,91,37,59,37,59]
private def lb_138_1 : List Nat := [36,59,37,116,37,116,99,90,74,40,48,37,59,56,60,36,59,36,60,56,91,37,59,37,59,37,59,36,59,37,116,37,116,71,73,65,72,99,90,76,97,80,65,72,68,79,84,74,61,114,59,37,83,38,58,37,61,114,97,80]
private def lb_138_2 : List Nat := [65,66,74,69,77,75,99,33,37,59,36,44,63,45,83,51,54,123,43,64,72,117,75,89,71,97,72,68,79,84,66,73,80,97,72,68,79,84,66,73,80,58,37,58,37,99,122,108,61,114,59,37,83,38,58,37,61,114,37,59]
private def lb_138_3 : List Nat := [38,69,37,116,37,116,58,37,58,37,80,65,65,71,65,72,72,77,65,67,80,65,99,122,108,42,61,61,114,59,37,58,37,61,114,43,103,42,91,97,72,68,79,84,66,73,80,97,72,68,79,84,66,73,80,58,37,58,37,67]
private def lb_138_4 : List Nat := [71,80,65,67,75,72,77,97,72,68,79,84,66,73,97,80,65,66,74,69,77,72,77,97,72,68,79,84,66,73,65,67,71,73,65,72,99,90,76,99,122,106,37,59,56,60,36,59,36,60,56,91,37,59,37,59,36,59,37,116]
private def lb_138_5 : List Nat := [37,116,97,69,77,75,71,73,67,71,73,65,72,65,67,61,114,59,37,83,38,83,94,61,114,99,35,37,73,99,33,37,60,36,44,63,45,83,51,54,123,43,64,72,117,75,89,77,97,72,68,79,83,66,73,80,97,72,68,79]
private def lb_138_6 : List Nat := [83,66,73,80,58,37,99,122,108,61,114,59,37,83,38,83,94,61,114,37,59,38,58,37,116,37,116,58,37,80,65,65,71,65,72,72,77,65,67,80,65,99,122,108,42,61,61,114,59,37,83,94,61,114,43,103,42,91,97,72]
private def lb_138_7 : List Nat := [68,79,83,66,73,80,97,72,68,79,83,66,73,80,58,37,67,71,80,65,67,75,72,77,97,72,68,79,83,66,73,99,33,37,73,36,44,63,45,83,51,54,123,39,64,119,125,73,112,110,72,77,97,72,68,79,83,66,73,65]
private def lb_138_8 : List Nat := [67,42,58,61,114,37,59,37,59,67,71,65,72,72,77,99,74,56,60,37,116,56,91,37,59,37,59,36,59,99,33,37,62,36,44,63,45,83,51,54,123,43,64,72,117,76,112,43,71,73,65,72,99,33,37,63,36,44,63,45]
private def lb_138_9 : List Nat := [83,51,54,123,43,64,72,117,76,112,43,65,80,66,72,72,77,99,35,37,85]
private def lf_138 : LTree := LTree.leaf (List.append lh_138_0 (List.append lh_138_1 lh_138_2)) (List.append (List.append (List.append lb_138_0 lb_138_1) (List.append lb_138_2 (List.append lb_138_3 lb_138_4))) (List.append (List.append lb_138_5 lb_138_6) (List.append lb_138_7 (List.append lb_138_8 lb_138_9))))
private def lf_139 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,91,43,98,64,48,49,71,48,88,39,52,106,71,59,110,47,124] : List Nat) ([122,108,61,114,37,59,58,37,42,58,61,114,59,37,59,37,67,71,65,72,67,75,72,66] : List Nat)
private def lf_140 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,83,41,57,91,43,98,41,44,55,72,46,86,115,48,49,71,48,88,39,52,106,72,57,73,48,124] : List Nat) ([122,108,58,116,61,114,58,115,58,37,40,91,40,36,40,70,40,70,40,91,40,91,72,77,66,71,66,72,66,73] : List Nat)
private def lf_141 : LTree := LTree.leaf ([84,36,43,103,36,98,109,39,41,83,41,57,91,43,98,41,44,55,72,46,86,115,48,49,71,48,88,39,52,106,72,57,88,80,124] : List Nat) ([90,78,64,114,65,36,65,47,65,47,65,36,64,114,65,47,64,47,40,70,40,70,40,91,40,91,99,116,65,36,40,70,40,70,55,105,61,116,40,70,40,70,56,60,56,60,70,66,73,75,66,72,71,75,74,65,66,72,66,73] : List Nat)
private def lh_142_0 : List Nat := [80,36,43,103,36,98,109,39,41,83,41,57,91,43,98,64,48,49,71,48,88,39,52,107,36,124,65,67,65,68,65,69,65,70,65,72,65,74,65,75,66,67,66,68,66,69,66,70,66,72,66,73,66,75,67,68,67,69,67,70]
private def lh_142_1 : List Nat := [67,71,67,74,67,75,68,70,68,71,68,72,68,74,69,70,69,71,69,72,69,74,69,75,70,71,70,72,70,73,70,75,70,76,70,77,71,75,72,73,72,74,73,75,74,75,75,76]
private def lb_142_0 : List Nat := [90,73,99,90,76,58,116,99,122,108,58,116,58,37,74,81,74,59,74,59,61,114,59,37,59,37,72,68,77,72,77,68,72,65,73,75,72,66,58,37,99,122,108,43,81,58,37,43,37,59,37,59,37,72,68,67,65,72,65,73]
private def lb_142_1 : List Nat := [75,72,66,99,122,108,37,59,58,37,42,58,61,114,59,37,59,37,67,71,73,75,72,66,99,122,108,58,116,40,70,58,37,39,80,40,36,61,114,72,68,66,71,72,65,73,75,61,114,59,37,59,37,72,68,99,122,108,58,116]
private def lb_142_2 : List Nat := [40,70,58,37,39,80,40,36,61,114,59,37,59,37,72,68,66,71,72,65,73,75,72,66,99,122,108,58,116,43,81,58,37,42,58,61,114,59,37,59,37,72,68,67,71,72,65,73,75,72,66,72,65,73,75,72,66,40,70,58]
private def lb_142_3 : List Nat := [37,99,35,37,87,99,90,68,74,70,57,114,58,37,73,93,57,114,58,115,57,115,59,37,59,37,90,68,74,70,57,114,58,37,73,93,57,114,58,115,57,115,59,37,59,37,90,69,61,104,61,47,68,59,67,70,61,104,61,103]
private def lb_142_4 : List Nat := [61,114,62,47,62,47,62,59,62,59,90,69,61,104,61,47,68,59,67,70,61,104,61,103,61,114,62,47,62,47,62,59,62,59,90,74,37,60,36,116,37,59,55,36,99,35,37,88,36,59,99,35,37,89,98,78,37,59,37,59]
private def lb_142_5 : List Nat := [56,58,56,58,99,116,37,60,36,116,37,59,55,36,40,36,36,59,37,59,37,59,56,58,56,58,66,71,65,72,71,73,99,33,37,88,36,44,63,45,83,51,54,123,47,64,72,116,73,112,110,65,72,71,73,99,33,37,89,36]
private def lb_142_6 : List Nat := [44,63,45,83,51,54,123,39,64,119,98,73,112,110,59,37,59,37,99,90,76,99,108,36,116,37,59,61,105,36,116,59,37,59,37,73,65,71,80,65,72,71,75,72,66,61,114,99,112,36,114,39,70,42,69,61,81,56,49,37]
private def lb_142_7 : List Nat := [48,37,48,66,72,71,67,65,66,58,37,61,49,57,115,61,105,61,114,59,37,59,37,99,112,86,115,40,70,42,69,36,62,86,115,37,48,37,48,66,72,71,75,65,66,73,65,99,76,67,71,73,65,99,112,56,49,40,70,42]
private def lb_142_8 : List Nat := [69,63,48,36,114,37,48,37,48,39,70,66,72,71,75,65,66,67,75,72,66,99,112,56,49,40,70,42,69,63,37,36,114,37,48,37,48,39,70,66,72,71,75,65,66,99,112,36,114,40,70,42,69,42,105,63,37,37,48,37]
private def lb_142_9 : List Nat := [48,39,70,66,72,71,75,65,66,72,66,99,33,37,87,36,44,63,45,83,51,54,123,43,64,73,37,66,72,71,75,72,66]
private def lf_142 : LTree := LTree.leaf (List.append lh_142_0 lh_142_1) (List.append (List.append (List.append lb_142_0 lb_142_1) (List.append lb_142_2 (List.append lb_142_3 lb_142_4))) (List.append (List.append lb_142_5 lb_142_6) (List.append lb_142_7 (List.append lb_142_8 lb_142_9))))
private def lf_143 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,61,41,49,117,41,80,121,46,48,100,50,58,64,57,72,112,59,110,47,124] : List Nat) ([105,40,39,40,70,55,115,40,39,56,49,76,66,71,74,66,72,71,75,66,74] : List Nat)
private def lf_144 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,83,41,57,91,43,98,64,46,64,43,50,58,64,57,72,112,59,105,113,124] : List Nat) ([122,105,71,116,40,70,59,37,58,37,40,116,56,49,76,66,71,74,66,72,66,76,71,74] : List Nat)
private def lb_145_0 : List Nat := [76,99,35,37,91,61,114,40,70,40,48,40,36,61,114,58,37,99,105,80,93,40,70,59,37,80,93,56,49,76,66,71,74,66,72,71,75,71,74,66,71,66,72,99,35,37,93,99,79,76,115,76,93,65,36,99,35,37,93,76]
private def lb_145_1 : List Nat := [115,77,70,65,36,78,66,67,71,99,122,105,40,116,40,70,56,48,39,105,70,105,40,116,40,70,76,66,71,74,66,72,71,75,66,76,67,75,99,112,76,115,80,93,80,93,71,91,76,115,76,93,77,70,77,70,80,93,78,66]
private def lb_145_2 : List Nat := [76,72,70,74,76,72,97,70,74,67,65,71,75]
private def lf_145 : LTree := LTree.leaf ([79,36,43,103,36,98,109,39,41,83,41,57,91,43,98,64,48,80,67,52,106,98,57,88,80,124] : List Nat) (List.append lb_145_0 (List.append lb_145_1 lb_145_2))
private def lb_146_0 : List Nat := [78,99,33,37,91,36,44,63,45,83,51,54,123,41,64,83,120,36,116,37,59,55,36,40,36,36,116,66,71,65,72,71,75,99,79,82,115,40,36,40,70,82,115,83,93,83,93,40,36,40,36,80,66,66,71,66,72,99,122,105]
private def lb_146_1 : List Nat := [97,72,65,74,80,79,69,77,40,70,56,70,97,71,74,80,79,69,75,72,41,49,41,38,40,117,39,106,97,72,77,81,70,78,66,97,71,74,80,79,69,75,66,72,66,79,66,78,99,112,79,104,40,36,40,70,79,104,80,81]
private def lb_146_2 : List Nat := [80,81,40,36,40,36,79,66,66,71,66,72,97,81,74,66,65,67,75,66,79]
private def lf_146 : LTree := LTree.leaf ([80,36,43,103,36,98,109,39,41,63,41,49,117,41,80,121,46,48,101,50,58,64,57,88,56,59,110,47,124] : List Nat) (List.append lb_146_0 (List.append lb_146_1 lb_146_2))
private def lh_147_0 : List Nat := [77,36,43,103,36,98,109,39,41,83,41,57,91,43,98,112,52,111,87,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,68,67,69,67,70,67,71,67,74,67,75,68,71,68,72,69,71]
private def lh_147_1 : List Nat := [69,72,70,71,70,72,72,73,72,74]
private def lb_147_0 : List Nat := [75,99,35,36,83,98,69,99,35,36,103,43,37,99,35,37,43,67,65,99,68,99,35,37,47,98,69,67,70,57,114,58,115,77,99,35,37,49,68,59,99,35,37,54,98,69,67,70,67,59,58,115,75,67,75,71,72,65,99,35]
private def lb_147_1 : List Nat := [37,86,98,69,99,74,36,116,37,59,99,70,40,36,40,70,40,36,40,36,40,36,70,35,37,90,99,74,36,116,67,71,65,72,71,75,99,35,37,94,36,116,99,74,66,71,65,72,71,75,99,35,37,95,99,74,67,71,65,72]
private def lb_147_2 : List Nat := [71,75,99,33,37,94,36,44,63,45,83,51,54,123,41,64,83,120,65,72,71,75,99,74,99,33,37,95,36,44,63,45,83,51,54,123,39,64,80,71,99,33,37,94,36,44,63,45,83,51,54,123,42,64,76,59,65,72,71,75]
private def lb_147_3 : List Nat := [98,69]
private def lf_147 : LTree := LTree.leaf (List.append lh_147_0 lh_147_1) (List.append (List.append lb_147_0 lb_147_1) (List.append lb_147_2 lb_147_3))
private def lb_148_0 : List Nat := [67,99,35,36,64,98,69,99,35,36,73,99,73,99,74,36,59,36,59,99,74,55,36,99,33,36,38,36,44,64,43,59,75,54,123,39,65,72,65,72,71,67,99,33,36,39,36,44,64,43,59,75,54,123,39,55,36,99,74,65]
private def lb_148_1 : List Nat := [72,65,72,71,67,99,33,36,40,36,44,64,43,59,75,54,123,39,65,80,75,65,72,65,72,71,67,99,74,99,33,36,40,36,44,64,43,59,75,54,123,40,63,56,100,65,72,65,72,71,67,98,69,75,71,66,72,66,72,99]
private def lb_148_2 : List Nat := [76,43,38,36,114,36,114,99,33,36,51,36,44,64,43,59,75,54,123,39,42,58,67,71,65,72,99,68,59,58,99,109,71,59,71,59,71,93,71,93,70,81,71,48,71,48,73,72,76,65,73,71,76,67,73,75,42,58,59,58]
private def lb_148_3 : List Nat := [68,90,69,61,104,61,114,99,122,109,71,59,71,59,71,93,70,81,71,48,71,48,71,93,71,93,73,72,76,65,73,71,76,67,71,93,70,81,61,104,61,103,62,59,62,59,33,36,53,36,44,64,43,59,75,54,123,39,64,87]
private def lb_148_4 : List Nat := [121,99,33,36,54,36,44,64,43,59,75,54,123,39,65,80,75,98,69,35,37,96]
private def lf_148 : LTree := LTree.leaf ([76,36,43,103,36,98,109,39,41,83,41,57,117,50,58,64,124,65,67,65,68,65,69,65,70,65,72,66,67,66,68,66,69,66,70,66,72,66,73,67,71,68,71,68,72,69,71,69,72,70,71,70,72,72,73,72,74] : List Nat) (List.append (List.append lb_148_0 lb_148_1) (List.append lb_148_2 (List.append lb_148_3 lb_148_4)))
private def lf_149 : LTree := LTree.leaf ([74,36,43,103,36,98,109,41,49,117,50,63,108,124,65,67,65,68,65,69,65,70,66,67,66,68,66,69,66,70,67,71,68,71,68,72,69,71,69,72,70,71,70,72] : List Nat) ([66,72,99,73,99,35,36,50,98,68,98,68,75,71,66,72,99,35,36,57,98,68,98,68,99,35,37,97,98,68,98,68] : List Nat)
private def dagTree : LTree := (LTree.node 75 (LTree.node 37 (LTree.node 18 (LTree.node 9 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_0 lf_1) (LTree.node 1 lf_2 lf_3)) (LTree.node 2 (LTree.node 1 lf_4 lf_5) (LTree.node 1 lf_6 (LTree.node 1 lf_7 lf_8)))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_9 lf_10) (LTree.node 1 lf_11 lf_12)) (LTree.node 2 (LTree.node 1 lf_13 lf_14) (LTree.node 1 lf_15 (LTree.node 1 lf_16 lf_17))))) (LTree.node 9 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_18 lf_19) (LTree.node 1 lf_20 lf_21)) (LTree.node 2 (LTree.node 1 lf_22 lf_23) (LTree.node 1 lf_24 (LTree.node 1 lf_25 lf_26)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_27 lf_28) (LTree.node 1 lf_29 (LTree.node 1 lf_30 lf_31))) (LTree.node 2 (LTree.node 1 lf_32 lf_33) (LTree.node 1 lf_34 (LTree.node 1 lf_35 lf_36)))))) (LTree.node 19 (LTree.node 9 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_37 lf_38) (LTree.node 1 lf_39 lf_40)) (LTree.node 2 (LTree.node 1 lf_41 lf_42) (LTree.node 1 lf_43 (LTree.node 1 lf_44 lf_45)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_46 lf_47) (LTree.node 1 lf_48 (LTree.node 1 lf_49 lf_50))) (LTree.node 2 (LTree.node 1 lf_51 lf_52) (LTree.node 1 lf_53 (LTree.node 1 lf_54 lf_55))))) (LTree.node 9 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_56 lf_57) (LTree.node 1 lf_58 lf_59)) (LTree.node 2 (LTree.node 1 lf_60 lf_61) (LTree.node 1 lf_62 (LTree.node 1 lf_63 lf_64)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_65 lf_66) (LTree.node 1 lf_67 (LTree.node 1 lf_68 lf_69))) (LTree.node 2 (LTree.node 1 lf_70 lf_71) (LTree.node 1 lf_72 (LTree.node 1 lf_73 lf_74))))))) (LTree.node 37 (LTree.node 18 (LTree.node 9 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_75 lf_76) (LTree.node 1 lf_77 lf_78)) (LTree.node 2 (LTree.node 1 lf_79 lf_80) (LTree.node 1 lf_81 (LTree.node 1 lf_82 lf_83)))) (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_84 lf_85) (LTree.node 1 lf_86 lf_87)) (LTree.node 2 (LTree.node 1 lf_88 lf_89) (LTree.node 1 lf_90 (LTree.node 1 lf_91 lf_92))))) (LTree.node 9 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_93 lf_94) (LTree.node 1 lf_95 lf_96)) (LTree.node 2 (LTree.node 1 lf_97 lf_98) (LTree.node 1 lf_99 (LTree.node 1 lf_100 lf_101)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_102 lf_103) (LTree.node 1 lf_104 (LTree.node 1 lf_105 lf_106))) (LTree.node 2 (LTree.node 1 lf_107 lf_108) (LTree.node 1 lf_109 (LTree.node 1 lf_110 lf_111)))))) (LTree.node 19 (LTree.node 9 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_112 lf_113) (LTree.node 1 lf_114 lf_115)) (LTree.node 2 (LTree.node 1 lf_116 lf_117) (LTree.node 1 lf_118 (LTree.node 1 lf_119 lf_120)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_121 lf_122) (LTree.node 1 lf_123 (LTree.node 1 lf_124 lf_125))) (LTree.node 2 (LTree.node 1 lf_126 lf_127) (LTree.node 1 lf_128 (LTree.node 1 lf_129 lf_130))))) (LTree.node 9 (LTree.node 4 (LTree.node 2 (LTree.node 1 lf_131 lf_132) (LTree.node 1 lf_133 lf_134)) (LTree.node 2 (LTree.node 1 lf_135 lf_136) (LTree.node 1 lf_137 (LTree.node 1 lf_138 lf_139)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_140 lf_141) (LTree.node 1 lf_142 (LTree.node 1 lf_143 lf_144))) (LTree.node 2 (LTree.node 1 lf_145 lf_146) (LTree.node 1 lf_147 (LTree.node 1 lf_148 lf_149))))))))


set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_0 : verifyRange dagTree 0 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_1 : verifyRange dagTree 10 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_2 : verifyRange dagTree 20 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_3 : verifyRange dagTree 30 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_4 : verifyRange dagTree 40 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_5 : verifyRange dagTree 50 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_6 : verifyRange dagTree 60 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_7 : verifyRange dagTree 70 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_8 : verifyRange dagTree 80 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_9 : verifyRange dagTree 90 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_10 : verifyRange dagTree 100 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_11 : verifyRange dagTree 110 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_12 : verifyRange dagTree 120 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_13 : verifyRange dagTree 130 10 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_14 : verifyRange dagTree 140 10 = true := rfl
private theorem chk_all : verifyRange dagTree 0 150 = true := by
  have h0 : verifyRange dagTree 0 10 = true := chk_0
  have h1 : verifyRange dagTree 0 20 = true := verifyRange_append dagTree 10 10 0 h0 chk_1
  have h2 : verifyRange dagTree 0 30 = true := verifyRange_append dagTree 20 10 0 h1 chk_2
  have h3 : verifyRange dagTree 0 40 = true := verifyRange_append dagTree 30 10 0 h2 chk_3
  have h4 : verifyRange dagTree 0 50 = true := verifyRange_append dagTree 40 10 0 h3 chk_4
  have h5 : verifyRange dagTree 0 60 = true := verifyRange_append dagTree 50 10 0 h4 chk_5
  have h6 : verifyRange dagTree 0 70 = true := verifyRange_append dagTree 60 10 0 h5 chk_6
  have h7 : verifyRange dagTree 0 80 = true := verifyRange_append dagTree 70 10 0 h6 chk_7
  have h8 : verifyRange dagTree 0 90 = true := verifyRange_append dagTree 80 10 0 h7 chk_8
  have h9 : verifyRange dagTree 0 100 = true := verifyRange_append dagTree 90 10 0 h8 chk_9
  have h10 : verifyRange dagTree 0 110 = true := verifyRange_append dagTree 100 10 0 h9 chk_10
  have h11 : verifyRange dagTree 0 120 = true := verifyRange_append dagTree 110 10 0 h10 chk_11
  have h12 : verifyRange dagTree 0 130 = true := verifyRange_append dagTree 120 10 0 h11 chk_12
  have h13 : verifyRange dagTree 0 140 = true := verifyRange_append dagTree 130 10 0 h12 chk_13
  have h14 : verifyRange dagTree 0 150 = true := verifyRange_append dagTree 140 10 0 h13 chk_14
  exact h14


private theorem root_hdr_eq : parseHdr (dagTree.getHdr 149) =
    (9,
     [[1, 6, 8], [0, 6], [7, 8], [], [], [], [0, 1, 7], [2, 6], [0, 2]],
     [[2, 3, 4, 5], [2, 3, 4, 5], [0, 1, 6], [0, 1, 6, 7], [0, 1, 6, 7], [0, 1, 6, 7], [2, 3, 4, 5], [3, 4, 5], []]) := by
  rfl

end LeafProof

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1_H4_R1.H2 := by
  intro n G _ hdeg D hD hdom a b c w d2 u ha hb hc hw hd2 hu hwc huc huw hd2a hd2b hab hbc hca hcw hwd2 hau hud2 hcD haD hbD hwD
  by_contra hNoC
  have hNoC' : ¬ DagSoundness.HasPow2Cycle G := by
    rintro ⟨k, v, γ, hk, hcyc, hlen⟩
    exact hNoC ⟨k, v, γ, hk, hcyc, hlen⟩
  have hroot := DagSoundness.verifyRange_sound hdeg hD hdom hNoC' dagTree 150 chk_all 149 (by omega)
  rw [root_hdr_eq] at hroot
  dsimp only at hroot
  have hab_ne : a ≠ b := G.ne_of_adj hab
  obtain ⟨d3, d4, d5, h3D, h4D, h5D, h3a, h3b, h32, h4a, h4b, h42, h43, h5a, h5b, h52, h53, h54⟩ :=
    DagSoundness.exists_three_rem hD ha hb hd2 hab_ne hd2a hd2b
  let φ : Nat → Fin n := fun
    | 0 => a | 1 => b | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5 | 6 => c | 7 => w | 8 => u | _ => a
  have hφD : ∀ i, i < 6 → φ i ∈ D := by
    intro i hi
    match i, hi with
    | 0, _ => exact ha | 1, _ => exact hb | 2, _ => exact hd2
    | 3, _ => exact h3D | 4, _ => exact h4D | 5, _ => exact h5D
  have hinj : ∀ i j, i < 9 → j < 9 → i ≠ j → φ i ≠ φ j := by
    intro i j hi hj hij
    have hD_ne : ∀ x y, x ∈ D → y ∉ D → x ≠ y := fun x y hx hy h => hy (h ▸ hx)
    match i, hi, j, hj with
    | 0, _, 0, _ => exact absurd rfl hij
    | 0, _, 1, _ => exact hab_ne
    | 0, _, 2, _ => exact hd2a.symm
    | 0, _, 3, _ => exact h3a.symm
    | 0, _, 4, _ => exact h4a.symm
    | 0, _, 5, _ => exact h5a.symm
    | 0, _, 6, _ => exact hD_ne _ _ ha hc
    | 0, _, 7, _ => exact hD_ne _ _ ha hw
    | 0, _, 8, _ => exact hD_ne _ _ ha hu
    | 1, _, 0, _ => exact hab_ne.symm
    | 1, _, 1, _ => exact absurd rfl hij
    | 1, _, 2, _ => exact hd2b.symm
    | 1, _, 3, _ => exact h3b.symm
    | 1, _, 4, _ => exact h4b.symm
    | 1, _, 5, _ => exact h5b.symm
    | 1, _, 6, _ => exact hD_ne _ _ hb hc
    | 1, _, 7, _ => exact hD_ne _ _ hb hw
    | 1, _, 8, _ => exact hD_ne _ _ hb hu
    | 2, _, 0, _ => exact hd2a
    | 2, _, 1, _ => exact hd2b
    | 2, _, 2, _ => exact absurd rfl hij
    | 2, _, 3, _ => exact h32.symm
    | 2, _, 4, _ => exact h42.symm
    | 2, _, 5, _ => exact h52.symm
    | 2, _, 6, _ => exact hD_ne _ _ hd2 hc
    | 2, _, 7, _ => exact hD_ne _ _ hd2 hw
    | 2, _, 8, _ => exact hD_ne _ _ hd2 hu
    | 3, _, 0, _ => exact h3a
    | 3, _, 1, _ => exact h3b
    | 3, _, 2, _ => exact h32
    | 3, _, 3, _ => exact absurd rfl hij
    | 3, _, 4, _ => exact h43.symm
    | 3, _, 5, _ => exact h53.symm
    | 3, _, 6, _ => exact hD_ne _ _ h3D hc
    | 3, _, 7, _ => exact hD_ne _ _ h3D hw
    | 3, _, 8, _ => exact hD_ne _ _ h3D hu
    | 4, _, 0, _ => exact h4a
    | 4, _, 1, _ => exact h4b
    | 4, _, 2, _ => exact h42
    | 4, _, 3, _ => exact h43
    | 4, _, 4, _ => exact absurd rfl hij
    | 4, _, 5, _ => exact h54.symm
    | 4, _, 6, _ => exact hD_ne _ _ h4D hc
    | 4, _, 7, _ => exact hD_ne _ _ h4D hw
    | 4, _, 8, _ => exact hD_ne _ _ h4D hu
    | 5, _, 0, _ => exact h5a
    | 5, _, 1, _ => exact h5b
    | 5, _, 2, _ => exact h52
    | 5, _, 3, _ => exact h53
    | 5, _, 4, _ => exact h54
    | 5, _, 5, _ => exact absurd rfl hij
    | 5, _, 6, _ => exact hD_ne _ _ h5D hc
    | 5, _, 7, _ => exact hD_ne _ _ h5D hw
    | 5, _, 8, _ => exact hD_ne _ _ h5D hu
    | 6, _, 0, _ => exact (hD_ne _ _ ha hc).symm
    | 6, _, 1, _ => exact (hD_ne _ _ hb hc).symm
    | 6, _, 2, _ => exact (hD_ne _ _ hd2 hc).symm
    | 6, _, 3, _ => exact (hD_ne _ _ h3D hc).symm
    | 6, _, 4, _ => exact (hD_ne _ _ h4D hc).symm
    | 6, _, 5, _ => exact (hD_ne _ _ h5D hc).symm
    | 6, _, 6, _ => exact absurd rfl hij
    | 6, _, 7, _ => exact hwc.symm
    | 6, _, 8, _ => exact huc.symm
    | 7, _, 0, _ => exact (hD_ne _ _ ha hw).symm
    | 7, _, 1, _ => exact (hD_ne _ _ hb hw).symm
    | 7, _, 2, _ => exact (hD_ne _ _ hd2 hw).symm
    | 7, _, 3, _ => exact (hD_ne _ _ h3D hw).symm
    | 7, _, 4, _ => exact (hD_ne _ _ h4D hw).symm
    | 7, _, 5, _ => exact (hD_ne _ _ h5D hw).symm
    | 7, _, 6, _ => exact hwc
    | 7, _, 7, _ => exact absurd rfl hij
    | 7, _, 8, _ => exact huw.symm
    | 8, _, 0, _ => exact (hD_ne _ _ ha hu).symm
    | 8, _, 1, _ => exact (hD_ne _ _ hb hu).symm
    | 8, _, 2, _ => exact (hD_ne _ _ hd2 hu).symm
    | 8, _, 3, _ => exact (hD_ne _ _ h3D hu).symm
    | 8, _, 4, _ => exact (hD_ne _ _ h4D hu).symm
    | 8, _, 5, _ => exact (hD_ne _ _ h5D hu).symm
    | 8, _, 6, _ => exact huc
    | 8, _, 7, _ => exact huw
    | 8, _, 8, _ => exact absurd rfl hij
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
    have hi : i < 9 := by
      by_contra hge
      have : DagSoundness.getRow [[1, 6, 8], [0, 6], [7, 8], [], [], [], [0, 1, 7], [2, 6], [0, 2]] i = [] :=
        DagSoundness.getRow_ge _ i (by simp; omega)
      simp [DagSoundness.isAdj, this, DagSoundness.memNat] at hij
    have hj_mem := (DagSoundness.memNat_iff j _).mp hij
    match i, hi with
    | 0, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl
              · exact hab
              · exact hca.symm
              · exact hau
    | 1, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl
              · exact hab.symm
              · exact hbc
    | 2, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl
              · exact hwd2.symm
              · exact hud2.symm
    | 3, _ => simp [DagSoundness.getRow] at hj_mem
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
    | 8, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl
              · exact hau.symm
              · exact hud2
  · intro i j hij hGij
    have hi : i < 9 := by
      by_contra hge
      have : DagSoundness.getRow [[2, 3, 4, 5], [2, 3, 4, 5], [0, 1, 6], [0, 1, 6, 7], [0, 1, 6, 7], [0, 1, 6, 7], [2, 3, 4, 5], [3, 4, 5], []] i = [] :=
        DagSoundness.getRow_ge _ i (by simp; omega)
      simp [DagSoundness.isAdj, this, DagSoundness.memNat] at hij
    have hj_mem := (DagSoundness.memNat_iff j _).mp hij
    match i, hi with
    | 0, _ =>
      simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
      rcases hj_mem with rfl | rfl | rfl | rfl
      · exact hd2b (haD d2 hd2 hGij)
      · exact h3b (haD d3 h3D hGij)
      · exact h4b (haD d4 h4D hGij)
      · exact h5b (haD d5 h5D hGij)
    | 1, _ =>
      simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
      rcases hj_mem with rfl | rfl | rfl | rfl
      · exact hd2a (hbD d2 hd2 hGij)
      · exact h3a (hbD d3 h3D hGij)
      · exact h4a (hbD d4 h4D hGij)
      · exact h5a (hbD d5 h5D hGij)
    | 2, _ =>
      simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
      rcases hj_mem with rfl | rfl | rfl
      · exact hd2b (haD d2 hd2 hGij.symm)
      · exact hd2a (hbD d2 hd2 hGij.symm)
      · rcases hcD d2 hd2 hGij.symm with h | h <;> [exact hd2a h; exact hd2b h]
    | 3, _ =>
      simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
      rcases hj_mem with rfl | rfl | rfl | rfl
      · exact h3b (haD d3 h3D hGij.symm)
      · exact h3a (hbD d3 h3D hGij.symm)
      · rcases hcD d3 h3D hGij.symm with h | h <;> [exact h3a h; exact h3b h]
      · exact h32 (hwD d3 h3D hGij.symm)
    | 4, _ =>
      simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
      rcases hj_mem with rfl | rfl | rfl | rfl
      · exact h4b (haD d4 h4D hGij.symm)
      · exact h4a (hbD d4 h4D hGij.symm)
      · rcases hcD d4 h4D hGij.symm with h | h <;> [exact h4a h; exact h4b h]
      · exact h42 (hwD d4 h4D hGij.symm)
    | 5, _ =>
      simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
      rcases hj_mem with rfl | rfl | rfl | rfl
      · exact h5b (haD d5 h5D hGij.symm)
      · exact h5a (hbD d5 h5D hGij.symm)
      · rcases hcD d5 h5D hGij.symm with h | h <;> [exact h5a h; exact h5b h]
      · exact h52 (hwD d5 h5D hGij.symm)
    | 6, _ =>
      simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
      rcases hj_mem with rfl | rfl | rfl | rfl
      · rcases hcD d2 hd2 hGij with h | h <;> [exact hd2a h; exact hd2b h]
      · rcases hcD d3 h3D hGij with h | h <;> [exact h3a h; exact h3b h]
      · rcases hcD d4 h4D hGij with h | h <;> [exact h4a h; exact h4b h]
      · rcases hcD d5 h5D hGij with h | h <;> [exact h5a h; exact h5b h]
    | 7, _ =>
      simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
      rcases hj_mem with rfl | rfl | rfl
      · exact h32 (hwD d3 h3D hGij)
      · exact h42 (hwD d4 h4D hGij)
      · exact h52 (hwD d5 h5D hGij)
    | 8, _ => simp [DagSoundness.getRow] at hj_mem
