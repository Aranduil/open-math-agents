import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Proof of step Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.H1 (subcase A1). -/

-- PROVENANCE by Odysseus, source erdos64/proofs/Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.H1.lean, 2026-12-30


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

private def lb_0_0 : List Nat := [68,73,99,72,99,105,55,93,71,69,66,67,66,72,61,103,99,105,55,93,71,74,68,74,66,72,73,66,71,65,73,71,57,114,99,105,72,71,67,66,72,71,65,71,99,122,105,57,114,72,71,72,71,65,71,72,71,99,105,72]
private def lb_0_1 : List Nat := [71,67,66,72,71,65,71,99,122,105,57,114,46,47,72,71,68,66,72,71,65,71,72,71,65,71]
private def lf_0 : LTree := LTree.leaf ([73,36,43,100,36,82,74,38,107,77,41,42,55,43,80,91,124] : List Nat) (List.append lb_0_0 lb_0_1)
private def lf_1 : LTree := LTree.leaf ([74,36,43,100,36,82,52,38,90,109,40,123,82,41,50,106,52,96,55,124] : List Nat) ([105,51,103,70,71,67,65] : List Nat)
private def lf_2 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,77,41,42,55,43,82,79,52,96,55,124] : List Nat) ([73,99,68,40,37,74,61,105,37,36,36,114,36,58,73,67,65,71,99,122,106,37,36,36,114,73,67,65,71,65,72,65,71,65,72,65,71,99,106,57,114,36,115,72,71,65,73,65,72,67,66,67,65,65,71] : List Nat)
private def lf_3 : LTree := LTree.leaf ([77,36,43,100,36,82,52,38,90,109,39,56,114,41,42,55,43,81,118,45,122,115,52,119,59,124] : List Nat) ([108,61,104,73,65,71,72,65,72] : List Nat)
private def lf_4 : LTree := LTree.leaf ([78,36,43,100,36,82,52,36,121,111,38,107,58,40,123,82,41,50,81,45,122,115,52,121,104,124] : List Nat) ([108,55,93,61,48,61,48,71,77,73,77,66,72] : List Nat)
private def lf_5 : LTree := LTree.leaf ([78,36,43,100,36,82,52,36,121,111,38,107,77,41,42,55,43,113,94,45,122,115,52,121,104,124] : List Nat) ([108,36,115,58,36,58,36,65,77,72,71,68,72] : List Nat)
private def lf_6 : LTree := LTree.leaf ([77,36,43,100,36,82,52,38,90,109,40,123,82,41,50,81,45,122,65,52,89,100,55,53,125,124] : List Nat) ([122,106,43,58,40,80,43,58,39,69,42,70,67,76,67,66,67,65,66,71] : List Nat)
private def lf_7 : LTree := LTree.leaf ([78,36,43,100,36,82,52,38,90,109,40,123,82,41,49,121,45,114,66,48,65,62,52,121,104,124] : List Nat) ([108,58,94,42,60,42,70,42,70,67,73,67,66,67,65,65,71] : List Nat)
private def lf_8 : LTree := LTree.leaf ([75,36,43,100,36,82,53,38,90,109,40,123,82,41,49,117,43,82,107,52,103,116,124] : List Nat) ([106,73,71,67,65,68,72] : List Nat)
private def lf_9 : LTree := LTree.leaf ([75,36,43,100,36,82,53,38,90,109,40,123,82,41,49,117,52,89,100,124] : List Nat) ([73,99,35,36,44,58,94,99,106,61,47,73,71,67,65,75,72,72,65,67,66,72,65] : List Nat)
private def lf_10 : LTree := LTree.leaf ([76,36,43,100,36,82,54,38,90,109,40,123,82,41,50,54,43,90,78,52,111,87,124] : List Nat) ([73,99,33,36,44,36,44,63,45,83,51,55,46,63,99,107,73,66,71,72,68,72,42,59,99,107,73,66,68,76,68,72,67,66,67,65,65,71] : List Nat)
private def lf_11 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,56,40,123,82,41,50,54,43,90,78,52,111,87,124] : List Nat) ([73,99,107,61,104,55,105,73,65,71,72,65,72,37,60,99,107,55,105,73,65,71,72,69,72,42,59,36,58,99,107,61,103,55,105,73,65,71,72,76,72,67,66,67,65,65,71] : List Nat)
private def lb_12_0 : List Nat := [72,99,35,36,36,99,33,36,36,38,60,68,43,59,75,99,72,99,35,36,37,99,33,36,37,38,60,68,43,59,75,56,73,83,67,66,67,65,99,72,99,35,36,38,99,33,36,38,38,60,68,43,59,75,56,73,83,99,69,55]
private def lb_12_1 : List Nat := [91,69,73,99,72,45,80,45,80,99,35,36,39,68,66,68,71,42,70,42,70,99,72,70,80,70,80,99,35,36,40,76,66,99,35,36,41,76,71,67,65,99,90,72,51,93,99,35,36,42,98,74,70,73,99,35,36,43,70,73]
private def lb_12_2 : List Nat := [99,33,36,42,36,44,63,45,83,51,55,56,106,99,68,55,93,68,73,99,72,48,80,48,80,99,33,36,39,38,60,68,43,59,75,54,123,39,69,65,69,71,42,59,42,59,99,72,70,69,70,69,99,33,36,40,38,60,68,43]
private def lb_12_3 : List Nat := [59,75,54,123,39,65,80,75,76,65,76,71,99,33,36,41,38,60,68,43,59,75,54,123,39,65,80,75,67,66,99,90,72,51,104,99,33,36,42,38,60,68,43,59,75,54,123,39,98,74,70,73,99,33,36,43,38,60,68,43]
private def lb_12_4 : List Nat := [59,75,54,123,39,65,80,75,99,33,36,42,38,60,68,43,59,75,55,56,106,70,73,99,72,99,35,36,45,99,33,36,45,38,60,68,43,59,75,55,38,91,67,66,67,65,99,68,99,104,68,67,70,65,68,66,70,65,72,99]
private def lb_12_5 : List Nat := [35,36,46,99,35,36,47,68,66,68,71,99,69,99,104,70,66,69,67,69,65,70,66,72,99,33,36,47,38,60,68,43,59,75,54,123,53,99,33,36,46,38,60,68,43,59,75,54,123,53,69,65,69,71]
private def lf_12 : LTree := LTree.leaf ([73,36,43,100,36,82,74,38,107,77,41,42,55,124] : List Nat) (List.append (List.append lb_12_0 (List.append lb_12_1 lb_12_2)) (List.append lb_12_3 (List.append lb_12_4 lb_12_5)))
private def lf_13 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,78,41,49,117,43,58,85,52,96,55,124] : List Nat) ([73,58,93,99,106,72,71,67,65,71,72,72,65,72,65,71,65] : List Nat)
private def lf_14 : LTree := LTree.leaf ([76,36,43,100,36,82,53,38,90,109,41,42,55,41,57,114,43,89,117,52,106,69,124] : List Nat) ([105,58,93,55,91,72,65,68,66,72,65,65,72] : List Nat)
private def lf_15 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,78,41,49,117,43,73,120,48,50,57,124] : List Nat) ([72,61,37,73,68,99,105,58,93,55,48,67,59,68,67,72,65,68,66,72,65,99,105,58,93,55,48,57,116,68,67,72,65,68,66,72,65,99,105,55,91,55,48,58,38,72,69,72,65,68,66,72,65,71,68] : List Nat)
private def lf_16 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,78,41,49,117,43,73,120,48,49,68,52,90,64,124] : List Nat) ([107,64,69,64,58,64,114,65,47,64,114,68,67,74,65,74,65,74,65] : List Nat)
private def lf_17 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,78,41,49,117,43,73,120,50,66,61,124] : List Nat) ([72,61,38,99,122,106,57,114,72,71,67,66,72,71,65,67,73,68,65,71,73,66,73,65,99,122,106,57,114,36,116,72,71,67,66,72,71,71,72] : List Nat)
private def lf_18 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,78,41,49,117,41,73,57,43,89,118,52,90,64,57,77,100,124] : List Nat) ([105,58,93,55,114,55,48,67,74,72,65,72,65,72,74] : List Nat)
private def lb_19_0 : List Nat := [72,67,59,55,114,99,35,36,54,75,68,99,33,36,54,36,44,63,45,83,51,64,40,120,99,107,58,93,57,116,46,47,55,48,68,67,72,65,68,66,72,65,72,74,99,107,55,91,58,38,46,47,55,48,72,69,72,65,68,66]
private def lb_19_1 : List Nat := [72,65,72,74,99,107,58,93,71,58,46,47,55,48,68,67,72,65,68,66,72,65,72,74]
private def lf_19 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,78,41,49,117,41,73,57,43,89,118,57,65,49,124] : List Nat) (List.append lb_19_0 lb_19_1)
private def lf_20 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,78,41,49,117,43,73,120,43,98,89,57,65,49,124] : List Nat) ([75,57,114,46,47,72,71,68,66,72,71,99,76,73,81,73,81,73,81,73,81,74,70,77,74,77,68,77,68,68,71,99,109,70,70,70,70,70,70,70,70,71,59,76,75,76,68,76,68,68,71,68,76] : List Nat)
private def lb_21_0 : List Nat := [74,99,72,99,73,99,106,39,70,55,93,71,69,66,67,66,67,57,115,55,115,55,93,72,66,72,65,99,73,72,66,72,65,71,65,71,68,99,122,106,40,49,39,70,39,70,39,70,71,69,66,67,71,73,71,65,71,68,99,122]
private def lb_21_1 : List Nat := [106,40,49,55,93,39,70,71,69,66,67,71,73,99,73,58,93,57,115,55,115,99,122,105,58,93,72,65,68,66,72,65,71,68,99,122,105,58,93,55,115,72,65,65,68,71,65,72,65,71,68,72,65,99,122,105,58,93,42,58]
private def lb_21_2 : List Nat := [67,68,72,65,71,65,72,65,71,68,71,65,72,65,71,68,64,114,99,74,99,107,46,49,55,49,68,65,71,68,55,93,71,75,68,75,99,107,46,49,55,114,55,49,68,65,65,74,74,66,71,65,74,71,99,74,40,38,99,35]
private def lb_21_3 : List Nat := [36,50,99,33,36,50,36,44,63,45,83,51,61,106,69,72,71,71,72,57,114,99,74,99,73,58,93,55,91,57,116,55,48,99,122,105,58,93,55,91,55,48,72,65,65,74,65,67,72,65,71,68,72,65,99,122,105,58,93,55]
private def lb_21_4 : List Nat := [91,67,74,72,65,67,66,72,65,71,68,99,122,105,58,93,55,91,57,116,68,67,72,65,68,66,72,65,71,68,72,65,71,68,99,35,36,51,72,71,99,33,36,51,36,44,63,45,83,51,59,86,43,99,107,57,114,46,47,72]
private def lb_21_5 : List Nat := [71,68,66,72,71,72,71,99,72,99,107,64,69,64,58,64,114,64,91,64,114,68,67,74,65,74,65,74,65,99,35,36,52,99,107,64,69,64,58,64,114,65,80,64,114,64,114,68,67,74,65,74,65,74,65,99,33,36,52,36]
private def lb_21_6 : List Nat := [44,63,45,83,51,61,106,69,99,107,64,69,64,58,64,114,65,36,64,114,68,67,74,65,74,65,74,65,99,107,64,69,64,58,64,114,45,115,64,114,64,58,68,67,74,65,74,65,74,65,71,68,99,74,72,71,72,71,99,73]
private def lb_21_7 : List Nat := [58,93,55,114,57,116,55,48,55,91,99,122,105,58,93,55,114,55,48,55,91,72,65,65,74,65,67,72,65,72,74,72,65,99,122,105,58,93,55,114,55,91,67,74,72,65,67,66,72,65,72,74,99,122,105,58,93,55,114,57]
private def lb_21_8 : List Nat := [116,55,91,68,67,72,65,68,66,72,65,72,74,72,65,72,74,99,73,58,93,99,106,72,71,67,66,72,71,99,35,36,53,68,67,72,65,68,66,72,65,99,106,36,58,72,71,67,66,72,71,72,73,72,71,99,74,72,71,67]
private def lb_21_9 : List Nat := [66,72,71,99,35,36,55,99,74,72,71,68,66,72,71,99,35,36,56,72,71,99,74,72,71,99,33,36,55,36,44,63,45,83,51,54,123,64,99,33,36,56,36,44,63,45,83,51,54,123,64,72,71]
private def lf_21 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,78,41,49,117,43,73,120,124] : List Nat) (List.append (List.append (List.append lb_21_0 lb_21_1) (List.append lb_21_2 (List.append lb_21_3 lb_21_4))) (List.append (List.append lb_21_5 lb_21_6) (List.append lb_21_7 (List.append lb_21_8 lb_21_9))))
private def lb_22_0 : List Nat := [68,99,72,99,73,55,93,99,122,105,55,93,71,69,71,68,71,65,99,105,72,66,72,65,71,65,72,66,72,65,99,122,105,55,93,72,66,72,65,71,69,71,68,71,65,71,69,71,68,71,65,99,73,58,93,57,116,55,48,99]
private def lb_22_1 : List Nat := [122,105,58,93,55,48,72,65,65,70,65,67,72,65,71,68,72,65,99,122,105,58,93,67,70,72,65,67,66,72,65,71,68,99,122,105,58,93,57,116,68,67,72,65,68,66,72,65,71,68,72,65,71,68,99,35,36,49,99,73]
private def lb_22_2 : List Nat := [58,93,55,93,99,122,105,55,93,71,74,72,65,71,65,72,66,72,65,99,122,105,58,93,55,93,72,66,72,65,71,74,72,65,71,65,71,74,72,65,71,65,99,33,36,49,36,44,63,45,83,51,58,98,59,99,106,57,114,72]
private def lb_22_3 : List Nat := [71,72,71,99,90,73,55,91,99,122,105,55,91,58,38,72,69,72,65,68,66,72,65,71,65,58,38,55,58,72,69,72,65,99,122,105,55,91,42,58,72,69,72,65,67,66,72,65,71,65,99,122,105,55,91,58,38,72,69,72]
private def lb_22_4 : List Nat := [65,68,66,72,65,71,65,72,65,71,65,35,36,57]
private def lf_22 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,78,41,49,117,43,80,91,124] : List Nat) (List.append (List.append lb_22_0 lb_22_1) (List.append lb_22_2 (List.append lb_22_3 lb_22_4)))
private def lf_23 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,78,41,49,117,43,82,53,50,63,108,124] : List Nat) ([73,99,68,39,70,74,61,103,36,58,37,36,36,114,73,71,65,69,99,122,106,36,58,37,36,73,71,65,69,65,67,65,71,65,67,65,71,99,106,42,59,36,59,67,71,65,67,65,71,72,66,72,65,65,71] : List Nat)
private def lf_24 : LTree := LTree.leaf ([76,36,43,100,36,82,53,38,90,109,39,49,54,41,49,117,47,123,59,54,122,74,124] : List Nat) ([106,42,70,39,72,67,71,67,65,66,67] : List Nat)
private def lf_25 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,78,41,49,117,41,66,49,48,57,63,54,122,74,124] : List Nat) ([107,64,114,64,114,58,36,57,114,72,71,72,71,72,71,72,71,74,71] : List Nat)
private def lf_26 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,78,41,49,117,43,82,53,52,96,55,124] : List Nat) ([68,74,61,105,61,36,36,58,36,58,73,71,99,122,106,61,105,61,36,36,58,73,71,67,66,73,71,65,67,99,122,106,61,36,36,58,73,71,68,66,73,71,65,67,73,71,65,67] : List Nat)
private def lf_27 : LTree := LTree.leaf ([75,36,43,100,36,82,53,38,90,109,41,42,55,41,58,77,52,90,37,124] : List Nat) ([106,58,36,72,71,67,65,66,67] : List Nat)
private def lf_28 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,78,41,49,117,47,123,86,124] : List Nat) ([73,99,35,36,62,99,33,36,62,38,60,68,43,59,75,56,73,83,99,35,36,63,99,33,36,63,38,60,68,43,59,75,55,38,91,67,66,67,65] : List Nat)
private def lf_29 : LTree := LTree.leaf ([75,36,43,100,36,82,53,38,90,109,41,42,55,41,58,49,47,123,87,124] : List Nat) ([106,52,69,42,69,70,66,71,72] : List Nat)
private def lb_30_0 : List Nat := [74,99,90,73,99,122,105,58,94,58,38,58,38,72,65,74,66,71,65,72,65,71,74,58,94,57,116,55,48,58,38,58,38,99,122,105,58,94,55,48,58,38,58,38,72,65,65,74,71,65,72,65,71,74,72,65,99,122,105,42]
private def lb_30_1 : List Nat := [58,58,94,58,38,58,38,67,74,72,65,71,65,72,65,71,74,71,65,72,65,71,74,99,90,73,99,122,105,57,115,55,115,58,38,58,38,72,74,65,70,72,74,72,65,71,74,57,115,57,115,55,115,58,38,58,38,99,122,105]
private def lb_30_2 : List Nat := [57,115,55,115,58,38,58,38,72,74,65,70,72,74,72,65,71,74,72,74,99,122,105,43,70,57,115,58,38,58,38,67,70,72,74,72,74,72,65,71,74,72,74,72,65,71,74,42,69,42,69,99,90,73,99,122,105,58,94,56]
private def lb_30_3 : List Nat := [59,58,38,58,38,72,65,65,74,72,77,72,65,71,74,58,94,57,116,56,59,58,38,58,38,99,122,105,58,94,58,38,58,38,72,65,74,66,72,77,72,65,71,74,99,122,105,58,94,56,59,58,38,58,38,72,65,65,74,72]
private def lb_30_4 : List Nat := [77,72,65,71,74,72,65,99,122,105,43,104,58,94,58,38,58,38,42,58,67,74,72,65,72,77,72,65,71,74,72,77,72,65,71,74,67,65]
private def lf_30 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,90,109,41,42,55,41,58,54,46,40,122,52,103,116,124] : List Nat) (List.append (List.append lb_30_0 lb_30_1) (List.append lb_30_2 (List.append lb_30_3 lb_30_4)))
private def lf_31 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,78,41,49,117,43,81,91,47,123,87,124] : List Nat) ([73,57,116,72,68,99,106,61,105,61,36,36,58,73,71,67,66,73,71,99,106,68,37,61,36,36,58,73,71,67,66,73,71,99,106,61,49,37,38,36,58,73,71,67,66,73,71,65,67] : List Nat)
private def lf_32 : LTree := LTree.leaf ([77,36,43,100,36,82,53,36,121,111,38,107,78,41,49,117,43,89,64,47,123,87,55,53,125,124] : List Nat) ([122,105,58,94,55,48,55,115,72,65,65,74,71,65,72,65,71,74] : List Nat)
private def lf_33 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,90,109,41,42,55,41,57,91,43,89,64,47,123,87,55,53,125,124] : List Nat) ([122,105,42,58,58,94,55,115,67,74,72,65,71,65,72,65,71,74] : List Nat)
private def lf_34 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,78,41,49,117,43,89,64,45,114,89,52,103,116,124] : List Nat) ([75,64,116,37,47,37,47,64,115,36,58,74,67,74,66,99,122,107,37,47,37,47,64,115,74,67,74,66,68,71,65,67,99,122,107,64,116,37,47,37,47,64,115,74,67,74,66,69,71,65,67,65,67] : List Nat)
private def lf_35 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,57,41,42,55,41,57,116,43,98,85,52,99,37,124] : List Nat) ([108,57,114,46,47,36,115,72,71,65,74,65,74] : List Nat)
private def lf_36 : LTree := LTree.leaf ([75,36,43,100,36,74,78,38,90,109,41,42,55,41,58,77,48,49,120,124] : List Nat) ([106,57,114,72,71,72,71,72,71] : List Nat)
private def lb_37_0 : List Nat := [90,73,99,122,105,57,115,55,115,55,91,72,74,65,70,72,74,72,65,71,74,57,115,57,115,55,115,55,91,99,122,105,57,115,55,115,55,91,72,74,65,70,72,74,72,65,71,74,72,74,99,122,105,43,70,57,115,55,91,67]
private def lb_37_1 : List Nat := [70,72,74,72,74,72,65,71,74,72,74,72,65,71,74]
private def lf_37 : LTree := LTree.leaf ([76,36,43,100,36,82,53,38,90,109,41,42,55,41,58,77,48,49,68,52,103,116,124] : List Nat) (List.append lb_37_0 lb_37_1)
private def lb_38_0 : List Nat := [72,99,73,99,35,36,59,99,33,36,59,38,60,68,43,59,75,56,73,83,99,73,99,35,36,60,65,71,72,66,72,65,65,71,99,73,99,33,36,60,36,44,63,45,83,51,55,41,87,66,71,72,66,72,65,66,71,99,90,73]
private def lb_38_1 : List Nat := [42,70,42,59,67,71,67,71,72,66,72,65,99,35,36,61,72,66,72,65,99,90,73,52,69,52,69,70,67,70,67,99,33,36,61,36,44,63,45,83,51,55,41,87,72,66,72,65,99,35,36,64,99,69,99,35,36,65,55,91]
private def lb_38_2 : List Nat := [69,35,36,66,99,68,99,33,36,65,38,60,68,43,59,75,55,38,91,55,93,68,33,36,66,38,60,68,43,59,75,54,123,39,99,33,36,64,36,44,63,45,83,51,58,98,59,99,68,99,35,36,67,74,99,73,58,94,57,116]
private def lb_38_3 : List Nat := [55,115,99,35,36,68,72,65,99,35,36,69,71,65,72,65,71,74,99,33,36,57,36,44,63,45,83,53,52,111,87,99,35,36,70,36,58,42,58,99,35,36,71,67,66,67,65,99,69,99,33,36,67,38,60,68,43,59,75,55]
private def lb_38_4 : List Nat := [38,91,74,99,73,58,94,58,38,55,114,72,66,99,33,36,68,38,60,68,43,59,75,54,123,39,99,33,36,69,38,60,68,43,59,75,54,123,39,72,66,71,66,71,74,99,33,36,57,38,60,68,43,59,77,52,111,87,99,33]
private def lb_38_5 : List Nat := [36,70,38,60,68,43,59,75,54,123,53,39,69,42,69,99,33,36,71,38,60,68,43,59,75,54,123,39,67,66,67,65,99,70,99,35,36,72,99,33,36,72,38,60,68,43,59,75,55,38,91,58,36,57,114,74,99,35,36,73]
private def lb_38_6 : List Nat := [99,33,36,73,38,60,68,43,59,75,54,123,53,58,36,57,114,72,71,72,71,72,71,72,71]
private def lf_38 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,78,41,49,117,48,40,43,124,65,67,65,72,66,67,66,68,66,72,67,68,67,69,67,70,68,72,69,72] : List Nat) (List.append (List.append lb_38_0 (List.append lb_38_1 lb_38_2)) (List.append (List.append lb_38_3 lb_38_4) (List.append lb_38_5 lb_38_6)))
private def lb_39_0 : List Nat := [74,99,76,55,58,55,48,55,115,71,74,71,74,71,69,71,68,99,77,77,70,77,70,77,70,77,70,77,70,42,58,78,67,78,67,67,66,67,65,99,110,74,59,74,59,74,59,74,59,74,59,42,58,77,67,77,67,67,66,67]
private def lb_39_1 : List Nat := [65,67,77,37,38,42,58,36,58,99,110,57,114,37,38,36,115,36,115,37,71,72,71,65,74,71,73,67,66,67,65,67,73]
private def lf_39 : LTree := LTree.leaf ([78,36,43,100,36,82,74,38,107,78,41,49,117,41,80,120,43,98,90,50,58,63,55,48,109,124] : List Nat) (List.append lb_39_0 lb_39_1)
private def lb_40_0 : List Nat := [68,99,73,99,33,36,53,36,44,63,45,83,52,52,103,116,57,116,57,115,71,74,72,68,99,122,105,42,70,57,116,57,115,71,74,72,68,72,66,72,65,71,65,72,66,72,65,71,65,99,33,36,53,36,44,63,45,83,52,52]
private def lb_40_1 : List Nat := [103,116,73,57,116,99,73,57,115,71,74,72,68,99,108,42,70,57,116,57,115,71,74,72,68,72,66,72,65,72,66,72,65,99,108,61,103,61,103,61,47,61,36,61,36,61,36,73,71,73,71,73,71,73,71,57,115,71,74,72]
private def lb_40_2 : List Nat := [68,99,73,71,74,72,68,72,66,72,65,99,35,36,75,72,66,72,65,99,73,71,74,72,68,99,33,36,75,36,44,63,45,83,51,54,123,40,63,56,100,72,66,72,65]
private def lf_40 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,78,41,49,117,43,90,51,52,103,116,124] : List Nat) (List.append lb_40_0 (List.append lb_40_1 lb_40_2))
private def lf_41 : LTree := LTree.leaf ([76,36,43,100,36,82,54,38,90,109,41,42,55,41,58,79,50,58,63,57,70,39,124] : List Nat) ([73,56,39,57,116,56,37,99,122,105,57,116,72,75,65,71,72,66,72,65,71,75,71,74,72,75,99,122,105,56,39,57,116,56,37,42,70,71,74,72,75,72,66,72,65,71,75,72,66,72,65,71,75] : List Nat)
private def lf_42 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,78,41,49,117,48,49,68,50,58,63,55,41,72,124] : List Nat) ([105,52,69,52,69,70,72,70,72,70,72,72,66,72,65] : List Nat)
private def lf_43 : LTree := LTree.leaf ([75,36,43,100,36,82,53,38,90,109,41,42,55,41,58,49,52,89,100,124] : List Nat) ([106,61,47,42,69,73,71,67,65,67,66] : List Nat)
private def lf_44 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,90,109,41,42,55,41,58,54,46,40,123,52,89,100,124] : List Nat) ([106,61,47,42,69,42,69,73,71,67,65,66,67] : List Nat)
private def lb_45_0 : List Nat := [90,73,99,68,99,106,42,69,42,69,73,71,67,65,71,73,42,69,42,69,77,61,105,61,36,99,106,55,49,42,69,42,69,73,71,67,65,67,68,36,58,61,47,61,47,73,71,65,72,99,74,99,122,109,61,36,36,116,61,47]
private def lb_45_1 : List Nat := [61,47,73,71,65,72,73,71,73,72,42,69,42,69,73,71,67,65,99,122,109,61,36,62,47,61,47,61,47,36,116,73,71,65,72,73,71,73,74,73,71,99,106,43,105,42,69,42,69,55,49,73,71,67,65,73,77,58,94,99]
private def lb_45_2 : List Nat := [35,36,80,58,38,58,38,99,74,61,47,99,109,58,36,42,69,42,69,72,71,67,65,71,72,42,69,42,69,73,71,67,65,99,109,58,36,55,116,42,69,42,69,72,71,67,65,67,74,72,65,67,66,72,65,99,106,61,47,40]
private def lb_45_3 : List Nat := [49,42,69,42,69,73,71,67,65,71,73]
private def lf_45 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,90,109,41,42,55,41,58,54,46,41,86,52,103,116,124] : List Nat) (List.append (List.append lb_45_0 lb_45_1) (List.append lb_45_2 lb_45_3))
private def lf_46 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,78,41,49,117,43,81,93,48,49,119,52,103,116,124] : List Nat) ([75,61,105,61,36,36,116,36,58,36,58,73,71,99,122,107,61,105,61,36,36,116,36,58,73,71,67,66,73,71,73,72,99,122,107,61,36,36,116,36,58,73,71,68,66,73,71,73,72,73,71,73,72] : List Nat)
private def lf_47 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,78,41,49,117,43,82,55,52,89,100,124] : List Nat) ([68,40,38,35,36,82] : List Nat)
private def lf_48 : LTree := LTree.leaf ([76,36,43,100,36,82,54,38,90,109,41,42,55,41,58,79,52,89,100,55,46,63,124] : List Nat) ([107,58,36,40,38,72,71,67,65,71,72] : List Nat)
private def lb_49_0 : List Nat := [73,99,35,36,83,99,33,36,83,38,60,68,43,59,75,55,38,91,99,35,36,84,99,33,36,84,38,60,68,43,59,75,54,123,53,67,66,67,65,99,74,68,37,68,37,68,37,68,37,75,67,75,67,67,66,67,65,99,107,64]
private def lb_49_1 : List Nat := [115,64,115,64,115,64,115,74,67,74,67,67,66,67,65,67,74]
private def lf_49 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,78,41,49,117,48,49,119,52,103,116,124] : List Nat) (List.append lb_49_0 lb_49_1)
private def lb_50_0 : List Nat := [90,73,55,93,58,93,99,107,64,115,36,61,74,65,71,72,65,67,57,115,55,48,72,66,72,65,99,73,72,66,72,65,71,65,72,65,99,107,64,115,37,38,37,71,74,65,71,72,71,73,71,65,72,65,99,107,64,115,37,38]
private def lb_50_1 : List Nat := [36,61,74,65,71,72,71,73]
private def lf_50 : LTree := LTree.leaf ([76,36,43,100,36,82,53,38,90,109,39,49,54,41,49,117,43,90,79,52,111,87,124] : List Nat) (List.append lb_50_0 lb_50_1)
private def lf_51 : LTree := LTree.leaf ([76,36,43,100,36,82,53,38,90,109,41,42,55,41,57,116,48,57,91,52,111,87,124] : List Nat) ([75,99,35,36,86,64,59,64,115,42,58,99,108,40,38,58,93,72,71,72,65,72,71,74,65,67,65,67,65,99,108,68,37,68,37,68,37,68,37,67,59,58,93,75,67,75,67,72,65,75,74,72,71] : List Nat)
private def lf_52 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,90,109,41,42,55,41,58,54,46,40,123,48,49,120,52,111,87,124] : List Nat) ([107,43,71,39,103,43,71,39,69,42,69,67,70,67,66,67,65,66,65] : List Nat)
private def lf_53 : LTree := LTree.leaf ([78,36,43,100,36,82,53,38,90,109,41,42,55,41,57,93,45,122,39,48,49,120,52,106,72,124] : List Nat) ([122,105,58,38,55,91,42,58,58,37,72,69,72,65,67,66,72,65,71,65] : List Nat)
private def lf_54 : LTree := LTree.leaf ([78,36,43,100,36,82,53,38,90,109,39,64,86,41,49,117,45,122,39,48,49,93,52,98,74,124] : List Nat) ([122,105,55,93,58,37,58,37,72,66,72,65,71,65] : List Nat)
private def lf_55 : LTree := LTree.leaf ([79,36,43,100,36,82,53,38,90,109,39,64,86,41,49,117,41,97,90,46,40,125,52,98,74,55,69,67,124] : List Nat) ([122,105,58,94,58,93,55,93,58,37,58,37,72,66,72,65,72,66,72,65,71,65] : List Nat)
private def lb_56_0 : List Nat := [90,73,99,122,105,58,93,36,116,58,37,58,37,72,65,65,72,77,74,72,65,71,65,58,93,99,122,105,64,116,58,93,73,81,58,37,58,37,74,67,72,65,74,66,77,74,72,65,71,65,73,81,58,37,58,37,99,122,105,58]
private def lb_56_1 : List Nat := [93,36,116,58,37,58,37,72,65,65,72,77,74,72,65,71,65,72,65,99,122,105,43,72,58,93,42,58,58,37,58,37,67,72,72,65,77,74,72,65,71,65,77,74,72,65,71,65]
private def lf_56 : LTree := LTree.leaf ([78,36,43,100,36,82,53,38,90,109,41,42,55,41,57,93,45,122,39,48,49,120,53,37,120,124] : List Nat) (List.append lb_56_0 lb_56_1)
private def lb_57_0 : List Nat := [90,73,55,91,58,93,57,116,57,116,55,48,58,37,58,37,99,122,105,58,93,57,116,55,48,58,37,58,37,72,65,65,77,65,72,72,65,71,65,72,65,99,122,105,55,91,58,93,57,116,58,37,58,37,67,77,72,65,67,66]
private def lb_57_1 : List Nat := [72,65,71,65,99,122,105,55,91,58,93,57,116,57,116,55,48,58,37,58,37,68,72,72,65,68,66,72,65,71,65,72,65,71,65]
private def lf_57 : LTree := LTree.leaf ([78,36,43,100,36,82,53,38,90,109,41,42,55,41,57,119,45,122,39,48,49,120,53,37,120,124] : List Nat) (List.append lb_57_0 lb_57_1)
private def lf_58 : LTree := LTree.leaf ([77,36,43,100,36,82,53,36,114,50,38,107,57,41,42,55,41,59,43,52,114,68,124] : List Nat) ([75,99,108,64,116,55,116,74,65,67,66,71,74,55,93,71,76,74,76,99,108,64,116,56,36,55,116,74,65,67,66,65,75] : List Nat)
private def lf_59 : LTree := LTree.leaf ([77,36,43,100,36,82,53,36,114,50,38,107,78,41,49,117,43,106,112,52,114,68,124] : List Nat) ([75,99,108,64,60,64,116,43,69,74,65,67,66,67,65,67,65,36,115,65,76,72,71,99,108,64,60,64,116,43,80,43,69,74,65,67,66,67,65,65,75] : List Nat)
private def lf_60 : LTree := LTree.leaf ([77,36,43,100,36,82,53,36,114,50,38,107,78,41,49,117,48,65,63,52,114,42,57,70,39,124] : List Nat) ([105,58,93,55,91,72,65,74,66,72,75,72,65,65,72] : List Nat)
private def lf_61 : LTree := LTree.leaf ([77,36,43,100,36,82,53,36,114,50,38,107,78,41,49,117,48,65,63,52,114,68,124] : List Nat) ([75,40,38,99,35,36,97,99,33,36,97,36,44,63,45,83,51,64,40,120,72,71,71,72] : List Nat)
private def lf_62 : LTree := LTree.leaf ([79,36,43,100,36,82,53,36,114,50,38,107,59,41,42,55,41,58,55,46,48,97,52,98,75,57,70,39,124] : List Nat) ([110,64,116,55,116,74,65,67,66,71,74] : List Nat)
private def lf_63 : LTree := LTree.leaf ([79,36,43,100,36,82,53,36,114,50,38,107,78,41,49,117,43,121,67,46,48,97,52,98,75,57,70,39,124] : List Nat) ([110,64,60,64,116,43,69,42,69,42,69,74,65,67,66,67,65,67,65] : List Nat)
private def lb_64_0 : List Nat := [90,73,99,122,105,58,93,55,91,55,115,58,37,58,37,72,65,65,75,72,74,72,65,71,74,58,93,55,91,57,116,55,115,58,37,58,37,99,122,105,58,93,55,91,55,115,58,37,58,37,72,65,65,75,72,74,72,65,71,74]
private def lb_64_1 : List Nat := [72,65,99,122,105,43,70,58,93,55,91,58,37,58,37,67,75,72,65,72,74,72,65,71,74,72,74,72,65,71,74]
private def lf_64 : LTree := LTree.leaf ([78,36,43,100,36,82,53,38,90,109,41,42,55,41,58,55,46,48,97,52,98,72,57,70,39,124] : List Nat) (List.append lb_64_0 lb_64_1)
private def lf_65 : LTree := LTree.leaf ([78,36,43,100,36,82,53,38,90,109,41,42,55,41,58,55,46,48,97,52,98,73,55,41,72,124] : List Nat) ([108,43,71,40,69,43,71,40,60,39,69,42,69,67,75,67,66,67,65,66,74] : List Nat)
private def lf_66 : LTree := LTree.leaf ([78,36,43,100,36,82,53,38,90,109,41,42,55,41,58,55,46,48,97,52,98,99,57,70,39,124] : List Nat) ([90,72,61,37,99,35,36,102,98,76,73,74,99,122,105,64,115,58,93,55,115,76,93,58,37,58,37,74,67,72,65,74,66,78,74,72,65,73,74,99,33,36,102,36,44,63,45,83,51,54,123,41,63,56,100,71,74] : List Nat)
private def lb_67_0 : List Nat := [78,67,81,67,70,64,115,68,37,99,122,104,68,36,68,36,37,91,67,71,67,71,75,78,75,78,75,71,75,71,71,74,68,37,67,70,67,70,74,67,75,65,75,65,99,111,67,81,51,91,51,91,68,37,52,80,67,70,67,70]
private def lb_67_1 : List Nat := [70,74,70,74,70,74,75,65,75,65]
private def lf_67 : LTree := LTree.leaf ([79,36,43,100,36,82,53,38,90,109,41,42,55,41,58,55,46,48,97,48,80,96,57,65,77,124] : List Nat) (List.append lb_67_0 lb_67_1)
private def lb_68_0 : List Nat := [74,99,72,99,35,36,86,68,66,68,71,99,35,36,87,99,69,36,116,55,91,69,72,99,90,73,58,38,55,91,99,35,36,88,58,38,55,58,58,37,72,69,72,65,99,35,36,89,99,105,72,69,72,65,68,66,72,65,71,65]
private def lb_68_1 : List Nat := [72,65,71,65,98,75,99,73,58,94,55,93,99,35,36,90,58,37,58,37,72,66,72,65,99,35,36,91,72,66,72,65,71,65,99,35,36,93,99,35,36,94,99,90,73,58,38,55,91,99,33,36,88,36,44,63,45,83,51,54]
private def lb_68_2 : List Nat := [123,90,58,38,55,58,58,37,58,37,72,69,72,65,99,33,36,89,36,44,63,45,83,51,54,123,90,67,105,51,99,105,72,69,72,65,68,66,72,65,71,65,72,65,71,65,99,72,99,35,36,95,75,66,99,35,36,96,75,71]
private def lb_68_3 : List Nat := [99,35,36,98,67,65,99,69,55,116,55,91,36,116,69,90,75,99,72,67,69,67,69,99,35,36,99,75,66,99,35,36,100,75,71,71,74,57,114,99,35,36,101,99,35,36,103,58,36,58,36,72,71,99,33,36,103,36,44,63]
private def lb_68_4 : List Nat := [45,83,51,66,64,96,65,80,75,72,71,72,71,99,35,36,104]
private def lf_68 : LTree := LTree.leaf ([75,36,43,100,36,82,53,38,90,109,41,42,55,41,59,43,124,65,67,65,72,66,67,66,68,66,72,67,68,67,69,67,70,68,72,69,72,70,72,71,72,72,73] : List Nat) (List.append (List.append lb_68_0 lb_68_1) (List.append lb_68_2 (List.append lb_68_3 lb_68_4)))
private def lb_69_0 : List Nat := [74,99,72,99,33,36,86,38,60,68,43,59,75,54,123,53,69,65,69,71,99,33,36,87,38,60,68,43,59,75,54,123,53,99,68,40,38,55,93,68,72,99,90,73,55,93,57,116,99,33,36,88,38,60,68,43,59,75,54,123]
private def lb_69_1 : List Nat := [39,57,116,55,48,57,115,72,66,72,68,99,33,36,89,38,60,68,43,59,75,54,123,39,65,80,75,72,66,99,105,72,66,72,68,69,65,72,66,71,66,71,66,98,75,99,73,58,94,55,91,99,33,36,90,38,60,68,43,59]
private def lb_69_2 : List Nat := [75,54,123,39,65,80,75,57,115,57,115,72,66,72,65,99,33,36,91,38,60,68,43,59,75,54,123,39,64,76,59,72,66,72,65,71,66,99,33,36,93,38,60,68,43,59,75,54,123,39,65,80,75,99,90,73,55,93,57,116]
private def lb_69_3 : List Nat := [99,33,36,88,38,60,68,43,59,75,54,123,90,57,116,55,48,57,115,57,115,72,66,72,68,99,33,36,89,38,60,68,43,59,75,54,123,90,67,105,51,72,66,99,105,72,66,72,68,69,65,72,66,71,66,71,66,99,33,36]
private def lb_69_4 : List Nat := [94,38,60,68,43,59,75,54,123,39,65,80,75,99,72,99,33,36,95,38,60,68,43,59,75,54,123,39,75,65,75,71,99,33,36,96,38,60,68,43,59,75,54,123,39,99,33,36,98,38,60,68,43,59,75,54,123,39,67,66]
private def lb_69_5 : List Nat := [99,68,55,116,55,93,40,38,68,90,75,99,72,67,58,67,58,99,33,36,99,38,60,68,43,59,75,54,123,39,64,76,59,75,65,75,71,99,33,36,100,38,60,68,43,59,75,54,123,39,64,76,59,71,66,58,36,99,33,36]
private def lb_69_6 : List Nat := [101,38,60,68,43,59,75,54,123,39,65,80,75,99,33,36,103,38,60,68,43,59,75,54,123,39,65,80,75,57,114,57,114,72,71,99,33,36,103,38,60,68,43,59,75,66,64,96,65,80,75,72,71,72,71,99,33,36,104,38]
private def lb_69_7 : List Nat := [60,68,43,59,75,54,123,39,64,76,59]
private def lf_69 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,55,41,42,55,41,59,43,124,65,67,65,72,66,67,66,68,66,72,67,68,67,69,67,70,68,72,69,72,70,72,71,72,72,73] : List Nat) (List.append (List.append (List.append lb_69_0 lb_69_1) (List.append lb_69_2 lb_69_3)) (List.append (List.append lb_69_4 lb_69_5) (List.append lb_69_6 lb_69_7)))
private def lf_70 : LTree := LTree.leaf ([77,36,43,100,36,82,54,38,90,109,41,42,55,41,57,116,43,106,60,52,98,72,55,53,125,124] : List Nat) ([122,105,55,91,57,115,57,115,57,115,55,48,68,72,72,68,68,66,72,65,71,65] : List Nat)
private def lf_71 : LTree := LTree.leaf ([78,36,43,100,36,82,54,38,90,109,41,42,55,41,57,116,43,106,62,52,98,72,55,49,72,124] : List Nat) ([122,105,55,91,57,115,56,37,57,115,55,48,57,115,68,72,72,68,68,66,72,65,71,75] : List Nat)
private def lb_72_0 : List Nat := [68,99,90,73,55,91,57,115,99,122,105,55,91,57,115,57,115,55,48,68,72,72,68,68,66,72,65,71,65,57,115,55,48,99,122,105,57,115,37,50,55,48,72,68,65,74,65,72,72,65,71,65,72,68,99,122,105,55,91,57]
private def lb_72_1 : List Nat := [115,42,58,67,74,72,68,67,66,72,65,71,65,99,122,105,55,91,57,115,57,115,55,48,68,72,72,68,68,66,72,65,71,65,72,65,71,65,58,94,75,99,90,73,55,91,57,115,57,115,57,115,55,48,99,35,36,107,99,122]
private def lb_72_2 : List Nat := [105,57,115,57,115,55,48,37,50,72,68,65,74,65,72,72,65,71,65,72,68,99,122,105,55,91,57,115,57,115,42,58,67,74,72,68,67,66,72,65,71,65,99,33,36,107,36,44,63,45,83,51,54,123,40,72,65,71,65,99]
private def lb_72_3 : List Nat := [33,36,96,36,44,63,45,83,51,55,42,61,67,65,99,90,73,55,91,57,115,56,37,57,115,55,48,99,35,36,108,57,115,99,122,105,57,115,56,37,55,48,37,50,57,115,72,68,65,74,65,72,72,65,71,75,72,68,99,122]
private def lb_72_4 : List Nat := [105,55,91,57,115,56,37,42,58,57,115,67,74,72,68,67,66,72,65,71,75,99,33,36,108,36,44,63,45,83,51,54,123,41,65,80,75,72,65,71,75]
private def lf_72 : LTree := LTree.leaf ([76,36,43,100,36,82,54,38,90,109,41,42,55,41,57,116,52,98,72,124] : List Nat) (List.append (List.append lb_72_0 lb_72_1) (List.append lb_72_2 (List.append lb_72_3 lb_72_4)))
private def lf_73 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,56,41,42,55,41,57,112,43,90,79,52,111,87,124] : List Nat) ([107,64,114,55,116,42,58,74,65,71,72,67,65] : List Nat)
private def lb_74_0 : List Nat := [76,64,115,37,60,64,115,99,107,64,114,42,91,42,58,55,116,74,65,71,72,71,68,36,114,36,58,36,58,74,67,65,75,99,90,75,64,114,99,122,108,37,60,64,115,36,116,36,114,36,58,74,67,65,75,74,75,65,66,42]
private def lb_74_1 : List Nat := [58,55,116,55,116,74,65,71,72,99,122,108,37,60,64,115,37,60,36,114,36,58,36,116,74,67,65,75,74,75,65,75,74,75,99,122,107,64,114,56,47,42,58,55,116,42,91,74,65,71,72,65,76]
private def lf_74 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,56,41,42,55,41,57,116,43,106,112,52,111,87,124] : List Nat) (List.append lb_74_0 lb_74_1)
private def lb_75_0 : List Nat := [73,57,115,36,116,72,68,99,106,61,105,61,36,36,58,73,71,67,66,73,71,73,72,99,106,71,48,61,36,36,58,73,71,67,66,73,71,73,72,99,106,61,49,37,38,36,58,73,71,67,66,73,71,73,72,99,106,68,58,61]
private def lb_75_1 : List Nat := [36,36,58,73,71,67,66,73,71,73,72]
private def lf_75 : LTree := LTree.leaf ([76,36,43,100,36,82,74,38,107,78,41,49,117,43,81,91,48,57,91,52,111,87,124] : List Nat) (List.append lb_75_0 lb_75_1)
private def lf_76 : LTree := LTree.leaf ([78,36,43,100,36,82,74,38,107,78,41,49,117,43,89,65,48,57,42,52,98,72,55,49,46,124] : List Nat) ([122,108,64,115,65,71,64,115,36,116,36,58,36,58,74,67,67,66,67,65,67,74] : List Nat)
private def lb_77_0 : List Nat := [74,99,35,36,87,99,33,36,82,36,44,63,45,83,51,57,65,116,99,76,64,116,37,47,36,116,64,115,36,58,37,47,74,67,74,66,99,122,108,37,47,36,116,64,115,37,47,74,67,74,66,68,71,68,72,99,122,108,64,116]
private def lb_77_1 : List Nat := [37,47,36,116,64,115,37,47,74,67,74,66,69,71,69,72,99,122,108,64,116,37,47,36,116,64,115,36,58,74,67,74,66,70,72,70,72,36,58,42,58,99,109,57,114,36,115,46,47,36,115,72,71,65,74,71,72,67,66,67]
private def lb_77_2 : List Nat := [65,99,90,73,59,71,57,115,55,114,57,115,55,48,99,35,36,113,55,48,99,110,40,38,40,38,43,104,40,38,67,74,67,65,68,72,72,68,99,122,105,59,71,57,115,55,114,42,58,55,48,67,74,72,68,67,66,67,65,67]
private def lb_77_3 : List Nat := [74,99,33,36,113,36,44,63,45,83,51,54,123,41,65,80,75,99,110,42,93,40,58,40,38,40,58,39,69,40,58,42,58,39,82,67,74,67,66,67,65,67,74,99,109,68,37,68,37,68,37,67,93,45,91,75,67,75,67,68]
private def lb_77_4 : List Nat := [66,68,71,72,73]
private def lf_77 : LTree := LTree.leaf ([77,36,43,100,36,82,74,38,107,78,41,49,117,43,89,65,48,57,91,52,111,87,124] : List Nat) (List.append (List.append lb_77_0 lb_77_1) (List.append lb_77_2 (List.append lb_77_3 lb_77_4)))
private def lf_78 : LTree := LTree.leaf ([76,36,43,100,36,82,54,38,90,109,41,42,55,41,58,53,48,49,120,52,111,87,124] : List Nat) ([107,64,114,42,69,74,66,71,72,71,69] : List Nat)
private def lf_79 : LTree := LTree.leaf ([78,36,43,100,36,82,54,38,90,109,39,41,82,41,49,117,46,40,101,48,49,93,52,98,72,124] : List Nat) ([122,105,55,91,58,38,58,38,72,66,72,65,71,66] : List Nat)
private def lf_80 : LTree := LTree.leaf ([79,36,43,100,36,82,54,38,90,109,39,41,82,41,49,117,41,97,91,46,48,96,52,98,72,55,69,67,124] : List Nat) ([122,105,58,93,58,94,55,91,58,38,58,38,72,66,72,65,72,66,72,65,71,66] : List Nat)
private def lb_81_0 : List Nat := [90,73,55,91,57,115,55,91,57,115,55,48,58,38,58,38,99,122,105,57,115,55,91,55,48,58,38,58,38,72,68,65,74,65,72,72,65,71,68,72,68,99,122,105,55,91,57,115,55,91,58,38,58,38,67,74,72,68,67,66]
private def lb_81_1 : List Nat := [72,65,71,68,99,122,105,55,91,57,115,55,91,57,115,55,48,58,38,58,38,68,72,72,68,68,66,72,65,71,68,72,65,71,68]
private def lf_81 : LTree := LTree.leaf ([78,36,43,100,36,82,54,38,90,109,41,42,55,41,57,116,46,40,101,48,49,120,52,111,87,124] : List Nat) (List.append lb_81_0 lb_81_1)
private def lf_82 : LTree := LTree.leaf ([79,36,43,100,36,82,54,37,48,54,38,107,78,41,49,117,46,40,101,48,49,120,52,106,100,124] : List Nat) ([110,58,36,40,38,58,94,58,36,58,36,72,71,72,65,72,71] : List Nat)
private def lf_83 : LTree := LTree.leaf ([79,36,43,100,36,82,54,38,90,109,39,72,58,41,49,117,46,40,101,48,49,120,52,106,100,124] : List Nat) ([122,107,64,116,42,69,42,69,42,69,74,66,67,65,71,78] : List Nat)
private def lf_84 : LTree := LTree.leaf ([79,36,43,100,36,82,54,38,90,109,41,42,55,41,58,55,46,48,96,48,80,96,52,106,100,124] : List Nat) ([110,64,115,64,115,64,115,64,115,64,48,58,94,58,36,58,36,74,67,74,67,72,65,74,75,72,71] : List Nat)
private def lb_85_0 : List Nat := [72,99,69,36,116,55,91,99,35,36,115,69,74,99,73,58,93,55,91,99,35,36,116,58,38,58,38,72,66,72,65,99,35,36,117,72,66,72,65,71,66,99,33,36,80,36,44,63,45,83,51,57,65,103,99,35,36,118,99,33]
private def lb_85_1 : List Nat := [36,101,36,44,63,45,83,51,55,41,73,65,80,75,42,69,42,69,99,35,36,119,99,35,36,120,67,66,67,65,99,35,36,121,99,68,40,38,55,93,99,33,36,115,38,60,68,43,59,75,54,123,53,68,74,99,73,58,93,55]
private def lb_85_2 : List Nat := [93,99,33,36,116,38,60,68,43,59,75,54,123,39,65,80,75,57,116,57,116,72,66,72,65,99,33,36,117,38,60,68,43,59,75,54,123,39,64,76,59,72,66,72,65,71,65,99,33,36,80,38,60,68,43,59,75,57,65,103]
private def lb_85_3 : List Nat := [99,33,36,118,38,60,68,43,59,75,54,123,39,65,80,75,99,33,36,101,38,60,68,43,59,75,55,41,73,65,80,75,42,58,42,58,99,33,36,120,38,60,68,43,59,75,54,123,39,64,76,59,99,33,36,119,38,60,68,43]
private def lb_85_4 : List Nat := [59,75,54,123,39,64,76,59,67,66,67,65,99,33,36,121,38,60,68,43,59,75,54,123,39,64,76,59,99,33,36,85,36,44,63,45,83,51,59,86,43,99,68,40,38,99,33,36,112,36,44,63,45,83,51,55,41,87,33,36]
private def lb_85_5 : List Nat := [114,36,44,63,45,83,51,55,41,73,99,69,36,116,99,33,36,112,38,60,68,43,59,75,55,41,87,33,36,114,38,60,68,43,59,75,55,41,73]
private def lf_85 : LTree := LTree.leaf ([75,36,43,100,36,82,74,38,107,78,41,49,117,48,49,120,124,65,67,65,72,66,67,66,68,66,72,67,68,67,69,67,70,68,72,69,72,70,72,71,72,72,73] : List Nat) (List.append (List.append lb_85_0 (List.append lb_85_1 lb_85_2)) (List.append lb_85_3 (List.append lb_85_4 lb_85_5)))
private def lb_86_0 : List Nat := [72,99,35,36,58,99,33,36,58,38,60,68,43,59,75,56,73,83,99,35,36,74,99,72,99,35,36,76,99,33,36,76,38,60,68,43,59,75,55,38,91,99,74,99,35,36,76,99,33,36,76,38,60,68,43,59,75,55,38,91]
private def lb_86_1 : List Nat := [99,35,36,77,99,33,36,77,38,60,68,43,59,75,54,123,53,67,66,67,65,99,75,64,115,64,115,64,115,64,115,99,35,36,78,74,67,74,67,99,33,36,78,36,44,63,45,83,51,61,106,69,74,71,74,71,99,72,99,69]
private def lb_86_2 : List Nat := [99,35,36,79,55,91,69,35,36,81,99,68,99,33,36,79,38,60,68,43,59,75,55,38,91,55,93,68,33,36,81,38,60,68,43,59,75,54,123,39,67,66,67,65,99,35,36,85,99,35,36,105,99,35,36,106,99,72,99,69]
private def lb_86_3 : List Nat := [99,33,36,79,36,44,63,45,83,51,57,70,39,37,50,55,91,69,33,36,81,36,44,63,45,83,51,57,65,103,99,68,99,33,36,79,38,60,68,43,59,75,57,70,39,40,61,55,93,68,33,36,81,38,60,68,43,59,75,57]
private def lb_86_4 : List Nat := [65,103,67,66,67,65,99,33,36,85,36,44,63,45,83,51,57,70,39,99,72,99,35,36,109,99,68,99,35,36,110,55,93,35,36,111,68,66,68,71,99,68,40,38,99,35,36,112,35,36,114,99,72,99,69,99,33,36,110,38]
private def lb_86_5 : List Nat := [60,68,43,59,75,54,123,53,55,91,33,36,111,38,60,68,43,59,75,54,123,39,99,33,36,109,38,60,68,43,59,75,54,123,53,69,65,69,71,99,69,36,116,99,33,36,112,38,60,68,43,59,75,54,123,53,33,36,114,38]
private def lb_86_6 : List Nat := [60,68,43,59,75,54,123,39,99,35,36,122]
private def lf_86 : LTree := LTree.leaf ([74,36,43,100,36,82,74,38,107,78,41,49,117,124,65,67,66,67,66,68,67,68,67,69,67,70] : List Nat) (List.append (List.append lb_86_0 (List.append lb_86_1 lb_86_2)) (List.append (List.append lb_86_3 lb_86_4) (List.append lb_86_5 lb_86_6)))
private def lf_87 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,115,48,41,42,56,45,98,121,48,40,43,124] : List Nat) ([73,49,59,69,66,99,106,69,71,67,66,71,69,69,66,71,66] : List Nat)
private def lf_88 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,117,40,115,111,41,57,91,45,98,122,47,123,115,55,53,125,124] : List Nat) ([107,70,69,43,48,76,69,67,66,67,66,71,69] : List Nat)
private def lf_89 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,41,57,89,43,98,37,45,99,57,52,90,37,124] : List Nat) ([90,74,61,104,61,37,61,37,73,66,99,109,42,58,42,58,73,71,67,66,71,73,71,73,73,66,71,66,71,66] : List Nat)
private def lf_90 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,41,57,89,43,98,37,45,98,122,47,123,86,55,46,63,124] : List Nat) ([122,106,55,104,61,38,61,37,73,66,73,68,72,65,73,66,71,66,71,66] : List Nat)
private def lf_91 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,57,89,41,88,93,43,105,120,47,123,86,55,41,74,124] : List Nat) ([122,106,55,104,42,69,42,69,61,37,73,66,73,68,73,66,71,66,71,66] : List Nat)
private def lf_92 : LTree := LTree.leaf ([76,36,43,100,36,82,54,38,107,53,41,42,56,41,65,112,47,123,114,55,46,63,124] : List Nat) ([107,64,58,42,69,42,69,74,71,67,66,67,66] : List Nat)
private def lf_93 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,117,41,42,56,41,65,112,47,123,114,55,46,63,124] : List Nat) ([107,64,47,74,71,67,66,67,66,67,66] : List Nat)
private def lf_94 : LTree := LTree.leaf ([77,36,43,100,36,82,54,38,107,53,39,56,115,41,57,89,45,99,57,50,73,123,55,53,125,124] : List Nat) ([122,106,61,48,61,48,73,66,71,66,71,66] : List Nat)
private def lf_95 : LTree := LTree.leaf ([78,36,43,100,36,82,54,38,107,53,39,56,115,41,57,89,41,88,116,47,123,115,55,49,46,124] : List Nat) ([122,106,61,105,61,48,61,48,61,104,73,66,73,65,73,66,71,66,71,66] : List Nat)
private def lb_96_0 : List Nat := [90,74,55,103,61,48,61,48,61,38,61,104,55,48,99,122,106,61,48,61,48,61,104,55,48,73,65,65,76,65,73,71,66,71,66,73,65,99,122,106,55,103,61,48,61,48,61,104,67,76,73,65,67,66,71,66,71,66,99,122]
private def lb_96_1 : List Nat := [106,55,103,61,48,61,48,61,38,61,104,55,48,68,73,73,65,68,66,71,66,71,66,71,66,71,66]
private def lf_96 : LTree := LTree.leaf ([77,36,43,100,36,82,54,38,107,53,41,42,56,41,65,89,45,99,57,55,41,47,124] : List Nat) (List.append lb_96_0 lb_96_1)
private def lf_97 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,117,41,42,56,41,65,89,45,99,57,55,41,47,124] : List Nat) ([107,71,47,42,58,76,65,71,73,67,66,67,66] : List Nat)
private def lb_98_0 : List Nat := [73,99,68,42,69,42,69,75,99,73,67,69,67,69,99,107,40,48,40,48,55,104,71,72,71,73,71,73,68,36,99,107,45,81,45,81,55,104,71,76,65,66,65,66,75,66,71,65,71,66,71,66,61,47,61,47,61,36,99,122]
private def lb_98_1 : List Nat := [107,61,47,61,47,61,36,73,71,65,66,65,66,99,107,73,71,67,66,65,66,65,66,73,71,99,107,73,71,67,66,65,66,65,66,99,122,107,61,47,61,47,61,36,46,47,73,71,68,66,65,66,65,66,65,66,65,66,99,69]
private def lb_98_2 : List Nat := [99,74,55,91,55,58,61,37,55,48,55,91,73,72,73,68,99,122,106,55,91,55,58,55,48,73,72,73,68,71,72,71,66,71,66,71,72,71,66,71,66,42,69,68,55,60,40,49,40,48,68,73,99,90,74,61,48,61,49,99]
private def lb_98_3 : List Nat := [122,106,61,48,61,49,61,38,61,38,73,72,66,71,73,66,55,91,61,38,61,38,73,72,71,69,99,122,106,61,48,61,49,42,59,55,91,61,38,61,38,73,72,71,69,73,66,71,66,71,66,73,66,71,66,71,66,99,90,74]
private def lb_98_4 : List Nat := [61,48,99,122,106,61,48,61,48,55,91,61,38,61,38,73,72,72,67,72,65,73,66,71,66,71,66,61,48,55,91,55,91,61,38,61,38,73,72,99,122,106,61,48,40,48,55,91,55,91,61,38,61,38,73,72,66,69,73,66]
private def lb_98_5 : List Nat := [71,66,71,66,99,122,106,61,48,42,69,55,91,61,38,61,38,73,72,67,69,73,66,71,66,71,66,73,66,71,66,71,66,58,91,55,91,57,114,57,114,99,110,49,58,42,69,55,60,69,66,67,66,99,90,74,61,48,99,122]
private def lb_98_6 : List Nat := [106,61,48,61,48,55,104,55,91,55,91,61,38,61,38,73,72,72,73,72,65,73,66,71,66,71,66,61,48,55,104,55,91,55,91,61,38,61,38,73,72,99,122,106,61,48,39,95,55,91,55,91,61,38,61,38,73,72,66,69]
private def lb_98_7 : List Nat := [73,66,71,66,71,66,99,122,106,61,48,42,69,55,104,55,91,61,38,61,38,73,72,67,69,73,66,71,66,71,66,73,66,71,66,71,66,72,65,72,71,71,66,71,66,98,69,99,73,99,74,99,106,61,48,61,48,61,38,73]
private def lb_98_8 : List Nat := [68,65,71,73,66,71,66,71,66,61,48,61,48,61,38,71,75,73,68,99,122,106,42,70,61,48,61,48,61,38,71,75,73,68,73,66,71,66,71,66,73,66,71,66,71,66,71,66,71,66,99,68,40,48,40,48,55,104,68,73]
private def lb_98_9 : List Nat := [99,35,37,37,99,90,74,55,104,99,35,37,38,98,69,61,38,55,48,61,37,73,66,73,68,99,35,37,39,73,66,71,66,71,66,98,75,99,74,55,103,55,103,99,122,106,55,103,55,103,61,37,61,37,73,66,71,66,71,66]
private def lb_98_10 : List Nat := [61,37,61,37,73,66,73,65,99,122,106,61,104,55,103,55,103,61,37,61,37,73,66,73,65,73,66,71,66,71,66,73,66,71,66,71,66,99,33,37,37,36,44,63,45,83,51,55,57,43,99,90,74,55,104,99,33,37,38,36]
private def lb_98_11 : List Nat := [44,63,45,83,51,54,123,90,98,69,61,38,55,48,61,37,61,37,73,66,73,68,99,33,37,39,36,44,63,45,83,51,54,123,90,67,105,51,73,66,71,66,71,66,99,73,99,35,37,40,99,35,37,41,67,66,71,66,71,66]
private def lb_98_12 : List Nat := [99,73,99,74,61,105,61,48,61,48,99,35,37,42,61,104,73,66,73,65,99,35,37,43,73,66,71,66,71,66,99,33,37,40,36,44,63,45,83,51,55,49,85,99,35,37,44,71,66,71,66,99,73,99,74,61,104,61,49,61]
private def lb_98_13 : List Nat := [49,99,33,37,42,36,44,63,45,83,51,54,123,64,61,105,73,66,73,65,99,33,37,43,36,44,63,45,83,51,54,123,64,65,80,75,73,66,71,66,71,66,99,33,37,41,36,44,63,45,83,51,55,49,85,99,35,37,45,71]
private def lb_98_14 : List Nat := [66,71,66,99,73,99,33,37,40,36,44,63,45,83,51,55,42,51,99,33,37,41,36,44,63,45,83,51,55,42,51,67,66,71,66,71,66,99,73,99,33,37,44,36,44,63,45,83,51,54,123,64,99,33,37,45,36,44,63,45]
private def lb_98_15 : List Nat := [83,51,54,123,64,68,66,71,66,71,66,71,66,71,66]
private def lf_98 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,50,41,57,89,45,99,57,124,65,67,65,72,66,67,66,68,66,69,66,70,67,68,67,69,67,70,67,72,68,72] : List Nat) (List.append (List.append (List.append (List.append lb_98_0 lb_98_1) (List.append lb_98_2 lb_98_3)) (List.append (List.append lb_98_4 lb_98_5) (List.append lb_98_6 lb_98_7))) (List.append (List.append (List.append lb_98_8 lb_98_9) (List.append lb_98_10 lb_98_11)) (List.append (List.append lb_98_12 lb_98_13) (List.append lb_98_14 lb_98_15))))
private def lb_99_0 : List Nat := [67,99,68,39,105,39,95,90,68,39,105,39,95,90,69,52,70,51,93,51,93,76,42,70,57,116,42,70,42,71,42,60,42,60,67,73,67,73,67,66,99,122,108,42,70,42,70,42,60,42,60,67,73,67,73,67,66,67,66,67]
private def lb_99_1 : List Nat := [66,74,49,59,55,103,55,91,48,93,99,122,106,49,59,55,91,69,66,72,65,69,66,69,66,99,122,106,49,59,55,103,55,91,69,66,66,72,69,66,69,66,99,122,106,49,59,55,91,42,70,69,66,67,72,69,66,69,66,69]
private def lb_99_2 : List Nat := [66,69,66]
private def lf_99 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,114,115,40,115,111,45,99,58,52,96,55,124] : List Nat) (List.append lb_99_0 (List.append lb_99_1 lb_99_2))
private def lf_100 : LTree := LTree.leaf ([77,36,43,100,36,82,55,38,107,53,38,122,111,41,65,62,45,99,58,52,89,100,57,77,100,124] : List Nat) ([108,58,94,55,94,72,66,71,73,71,72] : List Nat)
private def lf_101 : LTree := LTree.leaf ([77,36,43,100,36,82,55,38,107,53,38,122,111,41,65,62,45,99,58,52,90,64,57,77,100,124] : List Nat) ([108,67,69,42,69,42,69,75,71,71,73,71,72] : List Nat)
private def lf_102 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,39,56,115,41,65,62,45,99,58,52,90,64,57,77,100,124] : List Nat) ([108,75,71,67,66,67,66,67,66] : List Nat)
private def lf_103 : LTree := LTree.leaf ([78,36,43,100,36,82,55,38,107,53,38,122,90,41,42,57,41,73,83,48,41,123,52,90,65,57,85,71,124] : List Nat) ([122,107,55,103,55,91,74,66,71,66,71,66] : List Nat)
private def lf_104 : LTree := LTree.leaf ([79,36,43,100,36,82,55,38,107,53,38,122,90,41,42,57,41,73,37,45,99,58,52,90,65,57,80,110,124] : List Nat) ([122,107,64,116,55,103,55,91,64,59,64,59,74,66,74,65,74,66,71,66,71,66] : List Nat)
private def lb_105_0 : List Nat := [90,75,55,114,55,103,55,91,64,49,64,59,64,59,55,48,99,122,107,55,103,55,91,64,59,64,59,55,48,74,65,65,77,65,74,71,66,71,66,74,65,99,122,107,55,114,55,103,55,91,64,59,64,59,67,77,74,65,67,66]
private def lb_105_1 : List Nat := [71,66,71,66,99,122,107,55,114,55,103,55,91,64,49,64,59,64,59,55,48,68,74,74,65,68,66,71,66,71,66,71,66,71,66]
private def lf_105 : LTree := LTree.leaf ([78,36,43,100,36,82,55,38,107,53,38,122,111,41,65,62,43,113,91,48,42,58,57,72,111,124] : List Nat) (List.append lb_105_0 lb_105_1)
private def lf_106 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,39,56,115,41,65,62,43,113,91,48,42,58,57,72,111,124] : List Nat) ([108,42,58,77,65,71,74,67,66,67,66] : List Nat)
private def lb_107_0 : List Nat := [74,99,68,42,69,42,69,90,69,39,81,39,69,61,103,40,58,40,59,90,69,39,81,39,69,61,103,40,58,40,59,90,76,99,90,74,55,103,55,91,70,80,70,80,71,47,55,91,55,91,99,122,108,45,81,45,81,55,115,55]
private def lb_107_1 : List Nat := [93,55,93,71,79,71,73,71,72,76,66,71,65,71,66,71,66,37,38,36,116,64,47,64,47,99,122,108,37,38,36,116,64,47,64,47,36,114,36,114,74,71,65,73,65,72,99,108,36,114,36,114,74,71,67,66,65,73,65,72]
private def lb_107_2 : List Nat := [36,114,36,114,74,71,99,108,74,71,67,66,65,73,65,72,99,122,108,37,38,36,116,64,47,64,47,46,47,36,114,36,114,74,71,68,66,65,73,65,72,65,73,65,72,55,103,55,91,99,90,74,55,103,55,91,99,75,99,107]
private def lb_107_3 : List Nat := [55,103,55,91,64,59,64,59,74,68,65,71,74,66,71,66,71,66,55,103,55,91,64,59,64,59,71,76,74,68,99,122,107,42,70,55,103,55,91,64,59,64,59,71,76,74,68,74,66,71,66,71,66,74,66,71,66,71,66,71]
private def lb_107_4 : List Nat := [66,71,66,99,74,61,103,99,35,37,48,73,65,73,71,71,66,99,74,58,91,99,33,37,48,36,44,63,47,100,56,52,99,63,72,65,72,71,71,66,99,74,99,35,37,49,99,35,37,50,67,66,71,66,71,66,99,74,99,75]
private def lb_107_5 : List Nat := [64,116,55,103,55,91,99,35,37,51,64,59,64,59,74,66,74,65,99,35,37,52,74,66,71,66,71,66,99,33,37,49,36,44,63,45,83,51,54,123,91,99,35,37,53,71,66,71,66,99,74,99,75,64,115,55,103,55,91,99]
private def lb_107_6 : List Nat := [33,37,51,36,44,63,45,83,51,54,123,40,63,56,100,64,60,64,60,74,66,74,65,99,33,37,52,36,44,63,45,83,51,54,123,40,62,52,83,74,66,71,66,71,66,99,33,37,50,36,44,63,45,83,51,54,123,91,99,35]
private def lb_107_7 : List Nat := [37,54,71,66,71,66,99,74,99,33,37,49,36,44,63,45,83,51,54,123,66,99,33,37,50,36,44,63,45,83,51,54,123,66,67,66,71,66,71,66,99,74,99,33,37,53,36,44,63,45,83,51,54,123,40,63,56,100,99,33]
private def lb_107_8 : List Nat := [37,54,36,44,63,45,83,51,54,123,40,63,56,100,68,66,71,66,71,66,71,66,71,66]
private def lf_107 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,57,41,73,83,48,42,58,124] : List Nat) (List.append (List.append (List.append lb_107_0 lb_107_1) (List.append lb_107_2 lb_107_3)) (List.append (List.append lb_107_4 lb_107_5) (List.append lb_107_6 (List.append lb_107_7 lb_107_8))))
private def lf_108 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,114,115,41,42,108,48,42,58,124] : List Nat) ([67,99,35,37,47,99,33,37,47,36,44,63,47,100,56,54,49,108,67,35,37,55] : List Nat)
private def lb_109_0 : List Nat := [68,40,60,99,106,49,59,48,81,69,66,72,65,69,66,71,65,39,95,68,90,69,64,115,99,122,106,49,60,48,82,48,82,69,66,72,65,69,66,71,72,64,48,64,48,77,42,71,57,116,42,71,99,122,106,49,59,55,59,48]
private def lb_109_1 : List Nat := [81,48,81,69,66,72,65,69,66,66,69,42,70,42,59,42,59,67,73,67,73,67,66,99,90,74,49,59,99,122,109,42,71,42,71,43,59,42,59,42,59,67,73,67,73,67,66,72,73,48,81,48,81,69,66,72,65,69,66,99]
private def lb_109_2 : List Nat := [122,109,42,71,42,71,59,36,42,59,42,59,43,59,67,73,67,73,67,66,72,74,99,122,106,49,59,40,94,48,81,48,81,55,59,69,66,72,65,69,66,72,77]
private def lf_109 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,114,115,40,115,111,41,65,112,52,90,37,124] : List Nat) (List.append lb_109_0 (List.append lb_109_1 lb_109_2))
private def lf_110 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,40,123,82,41,65,87,43,98,59,52,90,37,124] : List Nat) ([75,64,60,37,38,37,47,37,49,36,116,74,71,65,73,99,122,107,37,38,37,47,37,49,74,71,65,73,65,73,65,71,65,73,65,71] : List Nat)
private def lf_111 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,114,115,40,123,82,41,65,112,52,90,37,124] : List Nat) ([74,99,68,55,105,35,37,58,58,91,99,107,61,104,55,105,73,66,71,73,66,74,72,65,72,71,71,66] : List Nat)
private def lf_112 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,57,41,72,125,43,58,87,45,99,111,54,123,39,124] : List Nat) ([122,107,55,103,55,115,55,114,74,66,74,65,71,73,71,66,71,65] : List Nat)
private def lb_113_0 : List Nat := [75,55,103,99,90,75,55,103,64,60,55,114,55,91,55,115,74,66,74,65,99,109,55,103,55,114,55,115,74,66,74,65,71,73,71,66,71,73,71,66,99,109,68,58,67,91,67,69,67,69,67,58,67,58,67,58,75,71,75,71]
private def lb_113_1 : List Nat := [75,71,67,66,64,60,55,114,55,91,55,115,74,66,74,65,99,75,74,66,74,65,71,73,71,66,99,90,76,64,60,37,38,37,60,37,49,36,116,36,58,36,58,36,58,74,71,65,73,99,122,108,37,38,37,60,37,49,36,58]
private def lb_113_2 : List Nat := [36,58,36,58,74,71,65,73,65,73,74,75,65,73,74,75,71,73,71,66,99,90,76,64,60,37,38,37,60,37,49,36,116,37,47,36,58,74,71,65,73,99,122,108,37,38,37,60,37,49,37,47,36,58,74,71,65,73,65,73]
private def lb_113_3 : List Nat := [74,75,65,73,74,75]
private def lf_113 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,57,41,73,59,43,105,120,52,90,37,124] : List Nat) (List.append (List.append lb_113_0 lb_113_1) (List.append lb_113_2 lb_113_3))
private def lf_114 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,57,41,73,59,45,99,111,55,38,91,124] : List Nat) ([68,55,105,99,75,55,103,55,115,64,60,55,114,55,91,74,66,74,65,99,35,37,60,71,73,71,66,71,65,35,37,61] : List Nat)
private def lb_115_0 : List Nat := [75,64,116,55,103,64,60,99,122,107,64,116,55,103,74,66,73,65,74,66,71,73,55,91,74,66,99,122,107,64,116,55,103,55,91,74,66,66,73,74,66,71,66,71,73,99,122,107,64,116,55,103,42,69,74,66,67,73,74,66]
private def lb_115_1 : List Nat := [71,66,71,73,74,66,71,66,71,73]
private def lf_115 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,57,41,73,83,48,49,119,55,38,91,124] : List Nat) (List.append lb_115_0 lb_115_1)
private def lb_116_0 : List Nat := [90,75,64,115,55,103,99,108,61,104,55,105,39,72,73,66,71,73,66,67,64,59,55,114,55,91,74,66,74,65,99,75,74,66,74,65,74,66,71,66,99,108,61,104,55,105,40,70,40,93,73,66,71,73,71,75,74,66,71,66]
private def lb_116_1 : List Nat := [99,108,61,104,55,105,40,70,39,72,73,66,71,73,71,75]
private def lf_116 : LTree := LTree.leaf ([77,36,43,100,36,82,55,38,107,53,38,122,111,41,65,62,45,99,111,54,122,102,124] : List Nat) (List.append lb_116_0 lb_116_1)
private def lf_117 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,57,41,73,83,48,65,62,54,122,102,124] : List Nat) ([76,99,35,37,64,61,37,61,104,42,69,42,69,73,66,99,109,37,49,64,115,74,71,74,66,74,71,74,66,67,66,67,66,99,109,71,48,71,48,71,48,70,81,70,81,71,48,64,115,76,67,76,67,74,66,74,71,76,73] : List Nat)
private def lf_118 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,57,41,73,83,52,90,37,124] : List Nat) ([74,99,35,37,62,99,35,37,63,58,91,99,35,37,64,72,65,72,71,71,66,99,35,37,65] : List Nat)
private def lf_119 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,114,115,41,42,57,45,99,111,55,38,91,124] : List Nat) ([67,99,35,37,57,99,35,37,59,35,37,66] : List Nat)
private def lf_120 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,58,41,80,115,43,89,87,48,49,119,55,38,91,124] : List Nat) ([90,69,64,49,64,116,64,116,77,45,82,58,94,46,69,45,82,45,80,46,47,46,47,68,73,68,73,68,66,99,122,109,45,82,46,69,45,82,46,47,46,47,68,73,68,73,68,66,72,73,72,73] : List Nat)
private def lb_121_0 : List Nat := [75,61,37,61,104,46,69,99,90,67,37,37,37,36,90,67,37,37,37,36,68,55,106,61,103,61,103,78,64,59,64,48,37,38,37,47,37,49,36,116,64,115,64,115,74,71,74,66,99,122,110,64,48,37,38,37,47,37,49,64]
private def lb_121_1 : List Nat := [115,64,115,74,71,74,66,65,73,65,71,65,73,65,71,45,80,73,66,99,108,55,114,74,65,74,65,74,66,74,66,68,66,68,66,99,108,67,70,67,59,67,59,67,70,67,59,67,59,75,73,75,68,74,65,74,66,75,73]
private def lf_121 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,83,45,99,60,52,90,37,57,70,39,124] : List Nat) (List.append lb_121_0 lb_121_1)
private def lb_122_0 : List Nat := [74,99,35,37,67,99,67,37,37,37,36,67,68,99,35,37,68,55,104,61,103,61,103,77,64,60,64,49,37,38,99,122,109,64,49,37,38,64,116,64,116,74,66,73,71,65,73,36,116,64,116,64,116,99,122,109,64,49,37,38]
private def lb_122_1 : List Nat := [36,116,64,116,64,116,74,66,66,73,65,73,65,73,74,66,99,122,109,64,49,37,38,45,80,64,116,64,116,68,73,74,66,65,73,65,73,65,73,65,73,72,65,72,71,65,73,99,35,37,69]
private def lf_122 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,114,115,41,42,83,45,99,111,55,38,91,124] : List Nat) (List.append lb_122_0 lb_122_1)
private def lb_123_0 : List Nat := [90,67,37,47,37,36,36,80,90,67,37,47,37,36,36,80,90,69,61,38,61,103,61,103,78,57,116,58,94,59,47,59,49,67,69,58,94,58,91,58,91,72,66,75,73,72,65,72,71,99,122,110,57,116,58,94,59,47,59,49]
private def lb_123_1 : List Nat := [58,91,58,91,72,66,75,73,72,65,72,71,72,73,72,73]
private def lf_123 : LTree := LTree.leaf ([76,36,43,100,36,82,54,38,107,53,38,122,111,45,98,123,48,49,119,54,122,101,124] : List Nat) (List.append lb_123_0 lb_123_1)
private def lb_124_0 : List Nat := [90,67,37,47,37,36,36,80,37,36,90,67,37,47,37,36,36,80,37,36,90,69,64,48,64,115,61,103,61,103,78,67,70,57,116,58,94,99,90,75,77,93,57,116,58,94,77,93,58,91,58,91,72,66,78,74,72,65,72,71]
private def lb_124_1 : List Nat := [99,122,110,67,70,57,116,58,94,67,70,80,104,58,91,58,91,72,66,75,73,72,65,72,71,74,66,72,73,67,70,99,110,58,91,58,91,72,66,72,65,72,71,72,73,99,122,110,67,70,57,116,58,94,67,70,58,91,58,91]
private def lb_124_2 : List Nat := [72,66,75,73,72,65,72,71,72,73,58,91,58,91,72,66,75,73,72,65,72,71,99,122,110,67,70,57,116,58,94,49,80,67,70,58,91,58,91,72,66,75,73,72,65,72,71,72,73,72,73]
private def lf_124 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,108,45,122,63,52,90,37,57,70,39,124] : List Nat) (List.append lb_124_0 (List.append lb_124_1 lb_124_2))
private def lb_125_0 : List Nat := [74,99,35,37,67,99,35,37,70,99,75,61,104,99,35,37,71,55,104,73,66,73,65,71,73,72,65,72,71,99,35,37,72,99,75,64,59,64,48,64,115,99,35,37,72,64,59,74,66,99,108,70,73,74,66,74,66,70,73,74]
private def lb_125_1 : List Nat := [66,74,66,74,66]
private def lf_125 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,114,115,41,42,108,48,49,119,55,38,91,124] : List Nat) (List.append lb_125_0 lb_125_1)
private def lf_126 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,49,41,42,56,43,81,91,45,99,111,124] : List Nat) ([74,99,106,40,48,55,104,71,72,71,73,66,73,37,38,37,36,99,106,73,71,65,66,65,71,73,71,65,72,99,122,106,37,38,37,36,73,71,65,72,65,66,65,71,65,66,65,71] : List Nat)
private def lf_127 : LTree := LTree.leaf ([75,36,43,100,36,82,53,38,107,53,40,123,82,41,57,116,45,99,111,55,38,91,124] : List Nat) ([68,40,48,55,104,75,36,116,37,38,37,36,36,58,65,73,65,72,99,122,107,36,116,37,38,37,36,36,58,65,73,65,72,65,66,65,71,65,66,65,71] : List Nat)
private def lb_128_0 : List Nat := [73,99,68,35,37,74,99,68,40,48,40,49,68,90,69,61,47,61,36,61,36,76,58,94,58,94,58,91,99,108,57,114,57,114,72,71,65,72,72,71,57,114,57,114,72,67,72,67,72,65,72,71,99,122,108,58,94,58,94,58]
private def lb_128_1 : List Nat := [91,48,93,57,114,57,114,72,67,72,67,72,65,72,71,72,71,72,71,99,68,40,48,55,104,68,90,69,61,104,61,47,39,69,61,36,61,36,76,58,94,99,108,51,104,51,104,61,38,61,38,70,72,72,67,72,65,73,66,71]
private def lb_128_2 : List Nat := [66,58,94,58,91,99,122,108,37,36,57,114,57,114,72,71,67,73,72,71,99,122,108,58,94,57,114,57,114,72,67,72,65,72,71,72,71,57,114,57,114,72,67,72,67,72,65,72,71,99,122,108,58,94,48,80,58,94,58,91]
private def lb_128_3 : List Nat := [49,47,57,114,57,114,72,67,72,67,72,65,72,71,72,71,72,71,99,74,99,35,37,75,99,107,40,48,55,104,71,72,71,73,66,73,71,73,66,73,99,74,61,104,73,66,99,107,73,71,67,66,71,73,72,74,73,66,71,66]
private def lb_128_4 : List Nat := [99,74,99,35,37,75,36,116,36,58,99,107,37,37,73,71,65,74,71,73,68,71,67,66,65,66,65,71]
private def lf_128 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,115,49,41,42,56,45,99,111,124] : List Nat) (List.append (List.append lb_128_0 lb_128_1) (List.append lb_128_2 (List.append lb_128_3 lb_128_4)))
private def lb_129_0 : List Nat := [90,74,61,104,68,60,99,109,61,104,64,60,64,60,73,66,70,67,76,74,73,66,71,66,99,109,61,104,52,91,64,60,73,66,70,67,76,74,73,66,71,66,73,66,75,67,99,109,61,104,52,91,72,36,72,36,73,66,70,67]
private def lb_129_1 : List Nat := [76,74,73,66,71,66,73,66,71,66,99,109,61,104,52,91,71,80,71,80,73,66,70,67,76,78,73,66,71,66]
private def lf_129 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,57,89,41,88,116,48,49,68,48,65,62,59,97,113,124] : List Nat) (List.append lb_129_0 lb_129_1)
private def lf_130 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,41,57,89,45,99,59,48,57,41,52,90,91,124] : List Nat) ([90,75,65,36,52,69,64,58,64,58,65,36,64,47,64,58,74,71,74,71,99,35,37,77,74,71,74,73] : List Nat)
private def lb_131_0 : List Nat := [73,99,75,43,47,42,69,42,91,67,72,67,68,67,66,67,66,99,76,68,37,68,37,68,37,68,59,68,37,67,59,75,67,75,67,99,109,55,103,64,59,73,66,73,65,70,74,71,72,71,66,75,67,74,73,64,59,40,58,99]
private def lb_131_1 : List Nat := [108,42,71,40,59,39,71,67,71,71,73,66,74,66,71,74,66,66,74]
private def lf_131 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,57,89,45,99,60,50,73,95,57,70,39,124] : List Nat) (List.append lb_131_0 lb_131_1)
private def lf_132 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,117,41,42,56,41,65,89,43,113,91,46,56,46,48,57,90,54,122,101,66,108,96,124] : List Nat) ([122,110,58,94,59,36,58,94,59,38,59,36,58,91,58,47,57,114,57,114,72,67,72,67,72,65,72,71,72,74] : List Nat)
private def lf_133 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,117,41,42,56,41,65,89,43,113,91,46,56,46,48,97,38,54,122,101,60,40,80,124] : List Nat) ([122,110,58,94,59,36,58,94,59,49,59,36,58,91,58,47,57,114,57,114,59,38,72,67,72,67,72,65,72,71,72,75] : List Nat)
private def lf_134 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,117,41,42,56,41,65,63,45,99,58,52,90,64,57,77,100,124] : List Nat) ([107,43,47,70,69,76,71,67,66,71,73,65,67] : List Nat)
private def lf_135 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,117,41,42,56,41,65,63,45,99,111,57,65,49,124] : List Nat) ([73,64,115,70,81,99,35,37,82,74,66,66,74,74,66,99,107,37,38,70,69,43,47,76,71,67,66,71,73,71,73] : List Nat)
private def lf_136 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,115,50,41,57,89,41,97,87,48,57,41,48,72,123,57,65,51,59,102,75,124] : List Nat) ([76,68,37,68,37,68,37,68,59,65,36,68,37,64,58,75,67,75,67,99,111,61,104,68,59,53,58,53,58,73,66,75,67,70,74,73,66,71,66,74,71,74,73] : List Nat)
private def lb_137_0 : List Nat := [74,61,104,99,69,61,47,99,73,64,59,74,72,99,122,106,61,104,55,91,67,70,73,66,72,67,72,65,73,66,71,66,99,122,106,55,104,55,91,61,38,73,66,73,68,72,65,73,66,71,66,71,72,90,74,61,104,99,73,64]
private def lb_137_1 : List Nat := [59,74,72,99,108,61,104,55,91,73,66,67,69,73,66,71,66,73,69,99,108,43,49,36,80,36,58,36,58,36,116,67,69,67,66,65,66,65,67,66,67,99,75,58,94,58,94,99,105,64,59,55,59,74,72,66,71,74,66,71]
private def lb_137_2 : List Nat := [69,64,47,58,91,72,67,72,67,72,65,72,71,99,73,64,59,99,122,107,58,94,58,94,58,47,72,67,72,67,72,65,72,71,74,67,74,72,66,71,74,66,99,122,107,58,94,58,94,65,49,58,47,72,67,72,67,72,65,72]
private def lb_137_3 : List Nat := [71,74,73,99,105,64,59,56,39,55,59,74,72,66,71,74,66,74,75,55,91,73,66,72,67,72,65,73,66,71,66,99,73,64,59,40,59,74,72,99,109,61,104,62,48,55,91,73,66,67,69,73,66,71,66,72,74,99,109,43]
private def lb_137_4 : List Nat := [49,36,80,37,49,36,58,36,116,36,58,67,69,67,66,65,66,72,74,99,108,74,59,74,59,73,93,74,59,42,69,43,47,77,67,77,67,67,66,69,73,99,70,42,70,42,70,42,69,70,75,65,36,99,73,64,59,64,59,56]
private def lb_137_5 : List Nat := [36,56,36,74,75,66,70,99,106,61,38,61,38,56,36,73,66,73,68,75,65,73,66,71,66,71,66,71,66,64,58,64,58,65,36,64,47,64,58,99,107,74,71,74,71,74,71,74,73,99,35,37,78,74,71,74,71,99,75,74]
private def lb_137_6 : List Nat := [71,74,71,74,71,74,73,99,33,37,77,36,44,63,45,83,51,54,123,41,65,80,75,74,71,74,73,99,33,37,78,36,44,63,45,83,51,54,123,40,99,74,73,66,71,66,99,35,37,79,99,74,73,66,99,90,68,40,48,99]
private def lb_137_7 : List Nat := [107,42,58,73,71,67,66,71,73,67,65,55,115,55,104,68,90,69,61,105,61,47,99,107,55,94,42,58,42,58,73,71,67,66,71,73,67,72,39,69,61,36,61,36,69,75,99,78,58,94,59,36,58,94,59,38,59,36,99,122]
private def lb_137_8 : List Nat := [110,58,94,59,38,57,114,57,114,72,67,72,65,72,71,72,74,58,91,58,47,57,114,57,114,99,35,37,80,72,67,72,67,72,65,72,71,99,33,37,80,36,44,63,45,83,51,54,123,39,64,73,63,72,74,42,58,42,58,55]
private def lb_137_9 : List Nat := [94,55,94,73,71,67,66,71,73,99,90,78,58,94,59,36,58,94,59,49,59,36,99,122,110,58,94,59,49,57,114,57,114,59,38,72,67,72,65,72,71,72,75,58,91,58,47,57,114,57,114,99,35,37,81,59,38,72,67,72]
private def lb_137_10 : List Nat := [67,72,65,72,71,99,33,37,81,36,44,63,45,83,51,54,123,39,64,73,79,72,75,73,66,71,66,99,90,69,61,105,61,47,40,59,39,69,39,69,76,58,94,99,108,61,104,59,38,64,59,73,66,72,67,72,65,73,66,71]
private def lb_137_11 : List Nat := [66,72,74,58,94,59,38,99,122,108,37,36,59,38,58,47,72,71,67,73,72,74,99,122,108,58,94,59,38,58,47,72,67,72,65,72,71,72,74,58,91,58,47,72,67,72,67,72,65,72,71,99,122,108,58,94,48,80,58,94]
private def lb_137_12 : List Nat := [59,38,49,91,58,91,58,47,72,67,72,67,72,65,72,71,72,74,72,74,73,66,99,74,73,66,99,35,37,83,73,66,71,66,99,73,64,115,99,107,37,38,58,48,67,69,67,66,65,67,71,74,55,115,74,66,99,107,37,82]
private def lb_137_13 : List Nat := [58,49,67,73,67,66,71,73,71,74,74,66,66,74,99,74,73,66,99,33,37,83,36,44,63,45,83,51,54,123,64,73,66,71,66,99,75,61,104,42,69,73,66,99,33,37,83,36,44,63,45,83,51,55,42,61,73,66,71,66]
private def lb_137_14 : List Nat := [99,76,74,59,74,59,74,59,74,81,74,59,77,67,77,67,67,66,67,66,99,109,71,48,71,48,71,48,71,70,71,48,76,67,76,67,67,66,67,66,67,76,73,66,71,66,99,70,65,36,64,58,64,58,65,36,64,58,70,74]
private def lb_137_15 : List Nat := [73,66,99,73,64,116,99,110,37,38,58,48,56,38,56,38,67,69,67,66,65,67,71,74,40,72,40,72,74,66,99,110,37,105,58,49,56,38,56,38,67,73,67,66,71,73,71,74,74,66,66,74,99,75,42,70,99,122,105,64]
private def lb_137_16 : List Nat := [115,76,104,40,59,56,36,56,36,74,66,66,74,74,66,71,66,42,70,42,69,76,91,99,35,37,84,98,76,67,72,78,71,67,66,67,66,99,33,37,84,36,44,63,45,83,51,54,123,42,62,52,83,73,66,71,66]
private def lf_137 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,50,41,57,89,45,99,111,124,65,67,65,72,66,67,66,68,66,69,66,70,67,68,67,69,67,70,67,72,68,72,70,72,71,72] : List Nat) (List.append (List.append (List.append (List.append lb_137_0 lb_137_1) (List.append lb_137_2 lb_137_3)) (List.append (List.append lb_137_4 lb_137_5) (List.append lb_137_6 lb_137_7))) (List.append (List.append (List.append lb_137_8 lb_137_9) (List.append lb_137_10 lb_137_11)) (List.append (List.append lb_137_12 lb_137_13) (List.append lb_137_14 (List.append lb_137_15 lb_137_16)))))
private def lb_138_0 : List Nat := [73,99,67,74,55,103,55,104,99,122,106,55,103,55,104,71,72,71,66,71,65,99,106,73,66,73,65,71,66,71,65,73,66,73,65,99,122,106,55,103,55,104,73,66,73,65,71,72,71,66,71,65,71,72,71,66,71,65,99,67]
private def lb_138_1 : List Nat := [40,47,37,36,67,90,69,61,47,61,103,61,103,76,99,108,58,91,58,91,73,66,72,65,71,72,66,73,57,116,57,114,57,116,58,91,58,91,73,66,72,68,72,65,72,71,99,122,108,48,93,57,116,57,114,57,116,58,91,58]
private def lb_138_2 : List Nat := [91,73,66,72,68,72,65,72,71,72,65,72,65,99,67,37,37,37,36,67,90,69,61,37,61,47,39,81,61,103,61,103,76,99,108,55,104,58,91,58,91,72,70,72,65,68,73,66,73,57,116,99,122,108,51,104,51,104,61,105]
private def lb_138_3 : List Nat := [61,105,72,68,73,66,72,71,65,66,58,58,57,116,99,122,108,57,116,58,91,58,91,72,70,72,65,72,71,72,65,58,91,58,91,72,70,72,68,72,65,72,71,99,122,108,49,47,57,116,49,58,58,58,57,116,58,91,58,91]
private def lb_138_4 : List Nat := [72,70,72,68,72,65,72,71,72,65,72,65,99,74,55,91,99,67,40,47,37,36,75,55,91,55,103,55,104,55,48,71,73,71,73,99,122,107,55,91,55,103,55,104,55,48,71,73,71,73,71,72,71,66,71,65,71,72,71,66]
private def lb_138_5 : List Nat := [71,65,55,48,99,107,55,105,73,66,67,66,66,73,99,107,55,105,73,65,71,74,65,73,67,65,68,66,71,66,71,65,99,74,61,37,99,107,73,65,68,66,65,73,72,74,73,66,65,66]
private def lf_138 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,115,50,43,58,86,45,99,111,124] : List Nat) (List.append (List.append lb_138_0 (List.append lb_138_1 lb_138_2)) (List.append lb_138_3 (List.append lb_138_4 lb_138_5)))
private def lb_139_0 : List Nat := [67,99,35,37,74,74,99,75,55,103,99,106,40,48,39,71,55,104,71,72,71,73,66,67,61,37,55,115,55,104,73,66,73,65,99,90,74,40,48,99,122,107,55,103,55,48,55,104,73,66,73,65,71,65,71,66,71,68,39,71]
private def lb_139_1 : List Nat := [39,71,71,72,71,73,99,122,107,55,103,55,114,55,104,55,48,73,66,73,65,71,65,71,66,71,74,71,65,71,66,99,122,106,40,48,40,70,55,104,39,71,71,72,71,73,71,75,37,38,99,75,55,103,55,48,99,122,107,55]
private def lb_139_2 : List Nat := [103,55,48,55,104,71,72,71,66,71,68,99,122,107,55,48,73,66,73,65,71,66,71,68,55,104,73,66,73,65,99,122,107,55,103,55,48,55,104,73,66,73,65,71,72,71,66,71,68,71,72,71,66,71,68,99,74,73,71,65]
private def lb_139_3 : List Nat := [66,99,75,55,103,55,114,61,39,55,48,55,103,73,66,73,65,99,122,107,55,103,55,114,55,103,73,66,73,65,71,72,71,66,73,74,71,72,71,66,73,74,37,36,73,71,65,72,99,74,73,71,65,72,65,66,99,90,75,55]
private def lb_139_4 : List Nat := [103,55,114,99,122,107,55,103,55,114,55,48,55,48,56,47,71,72,71,66,73,74,99,122,107,55,114,56,47,73,66,73,65,71,66,73,74,55,48,55,48,56,47,73,66,73,65,99,122,107,55,103,55,114,55,48,55,48,56,47]
private def lb_139_5 : List Nat := [73,66,73,65,71,72,71,66,73,74,71,72,71,66,73,74,65,66,99,90,75,55,103,55,114,99,122,107,55,103,55,114,55,104,55,48,71,72,71,66,73,74,99,122,107,55,114,55,48,73,66,73,65,71,66,73,74,55,104,55]
private def lb_139_6 : List Nat := [48,73,66,73,65,99,122,107,55,103,55,114,55,104,55,48,73,66,73,65,71,72,71,66,73,74,71,72,71,66,73,74]
private def lf_139 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,50,41,57,115,43,89,87,52,96,55,124] : List Nat) (List.append (List.append lb_139_0 (List.append lb_139_1 lb_139_2)) (List.append (List.append lb_139_3 lb_139_4) (List.append lb_139_5 lb_139_6)))
private def lb_140_0 : List Nat := [74,61,48,61,48,99,90,74,61,48,61,48,36,116,37,36,99,108,58,59,55,103,36,115,68,69,68,66,65,73,73,66,99,108,61,48,37,36,68,69,73,66,65,72,65,72,99,108,64,91,64,58,64,58,65,36,64,114,65,36]
private def lb_140_1 : List Nat := [68,72,74,65,74,65,74,73,36,116,37,36,99,74,73,66,66,69,65,72,99,108,55,103,36,115,58,59,68,69,68,66,65,73,65,74,73,66,99,74,68,69,73,66,65,72,99,90,75,99,107,59,38,39,82,73,66,72,65,71]
private def lb_140_2 : List Nat := [72,68,74,57,116,59,38,57,116,58,58,58,58,58,58,73,66,72,68,72,65,72,71,99,122,107,48,93,57,116,59,38,57,116,58,58,58,58,58,58,73,66,72,68,72,65,72,71,73,74,73,74,65,72,99,90,75,99,107,59]
private def lb_140_3 : List Nat := [38,39,82,73,66,72,65,71,72,73,74,57,116,59,38,57,116,57,114,58,58,73,66,72,68,72,65,72,71,99,122,107,48,93,57,116,59,38,57,116,57,114,58,58,73,66,72,68,72,65,72,71,73,74,73,74]
private def lf_140 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,43,81,91,45,98,121,45,122,115,124] : List Nat) (List.append (List.append lb_140_0 lb_140_1) (List.append lb_140_2 lb_140_3))
private def lf_141 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,117,41,42,82,43,89,65,45,99,58,52,90,64,57,77,100,124] : List Nat) ([107,46,58,71,47,76,65,68,66,65,73,71,68] : List Nat)
private def lb_142_0 : List Nat := [74,99,74,99,90,67,37,39,36,117,36,81,90,67,37,39,36,117,36,81,90,69,61,47,61,103,61,103,77,57,116,58,58,57,116,64,115,57,114,58,91,58,91,72,68,72,68,72,65,72,65,99,122,109,57,116,58,58,57,116]
private def lb_142_1 : List Nat := [58,91,58,91,72,68,72,68,72,65,72,65,74,68,74,68,73,66,65,66,71,72,61,38,99,106,72,68,73,66,72,71,65,66,65,72,99,90,74,61,38,99,107,73,65,68,66,65,73,65,74,73,66,65,66,99,74,73,66,99]
private def lb_142_2 : List Nat := [35,37,89,65,66,65,72,73,66,99,90,74,61,38,45,80,99,33,37,89,36,44,63,45,83,51,54,123,64,73,66,65,66,65,72,65,66,65,72]
private def lf_142 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,50,43,81,91,45,99,58,52,96,55,124] : List Nat) (List.append lb_142_0 (List.append lb_142_1 lb_142_2))
private def lb_143_0 : List Nat := [90,69,61,38,61,47,40,47,39,81,61,103,61,103,77,99,109,55,104,39,82,58,91,58,91,72,74,72,65,68,73,66,73,57,116,99,122,109,64,60,61,37,61,104,61,104,72,68,73,66,72,71,65,66,72,68,58,58,57,116]
private def lb_143_1 : List Nat := [99,122,109,57,116,58,58,58,91,58,91,72,74,72,65,72,71,72,68,58,58,58,91,58,91,72,74,72,68,72,65,72,71,99,122,109,49,91,57,116,49,58,58,58,57,116,58,58,58,91,58,91,72,74,72,68,72,65,72,71]
private def lb_143_2 : List Nat := [72,68,72,68]
private def lf_143 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,41,72,125,43,81,91,45,99,59,52,90,37,124] : List Nat) (List.append lb_143_0 (List.append lb_143_1 lb_143_2))
private def lf_144 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,117,40,123,82,43,81,91,45,99,111,54,122,101,124] : List Nat) ([107,46,47,73,65,68,66,65,73,68,71] : List Nat)
private def lf_145 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,117,41,42,59,41,88,90,43,89,85,45,99,111,54,122,101,124] : List Nat) ([107,36,115,46,47,46,47,73,65,68,66,65,73,68,72] : List Nat)
private def lf_146 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,117,41,42,59,41,88,90,43,89,87,46,56,46,48,57,90,54,122,101,66,108,96,124] : List Nat) ([122,110,59,36,57,116,59,36,59,38,57,116,58,58,58,58,58,91,58,91,72,74,72,68,72,65,72,71,72,74] : List Nat)
private def lf_147 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,117,41,42,59,41,88,90,43,89,87,46,56,46,48,97,38,54,122,101,60,40,80,124] : List Nat) ([122,110,59,36,57,116,59,36,59,49,57,116,58,58,58,58,58,91,58,91,59,38,72,74,72,68,72,65,72,71,72,75] : List Nat)
private def lb_148_0 : List Nat := [75,99,78,59,36,57,116,59,36,59,38,57,116,99,122,110,57,116,59,38,58,91,58,91,72,74,72,65,72,71,72,74,58,58,58,58,58,91,58,91,99,35,37,95,72,74,72,68,72,65,72,71,99,33,37,95,36,44,63,45]
private def lb_148_1 : List Nat := [83,51,54,123,39,64,73,63,72,74,46,47,46,47,36,115,36,115,73,65,68,66,65,73,99,90,78,59,36,57,116,59,36,59,49,57,116,99,122,110,57,116,59,49,58,91,58,91,59,38,72,74,72,65,72,71,72,75,58,58]
private def lb_148_2 : List Nat := [58,58,58,91,58,91,99,35,37,96,59,38,72,74,72,68,72,65,72,71,99,33,37,96,36,44,63,45,83,51,54,123,39,64,73,79,72,75]
private def lf_148 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,117,41,42,59,41,88,90,43,89,87,46,56,46,52,90,37,57,70,39,124] : List Nat) (List.append lb_148_0 (List.append lb_148_1 lb_148_2))
private def lb_149_0 : List Nat := [90,69,61,38,61,47,40,58,39,81,40,47,61,103,61,103,78,99,110,55,104,40,60,39,82,58,91,58,91,72,74,72,65,68,73,68,74,57,116,99,122,110,64,59,61,37,59,38,61,104,61,104,72,68,73,66,72,71,65,66]
private def lb_149_1 : List Nat := [72,74,59,38,57,116,99,122,110,57,116,59,38,58,58,58,91,58,91,72,74,72,65,72,71,72,74,58,58,58,58,58,91,58,91,72,74,72,68,72,65,72,71,99,122,110,49,91,57,116,49,58,59,38,57,116,58,58,58,58]
private def lb_149_2 : List Nat := [58,91,58,91,72,74,72,68,72,65,72,71,72,74,72,74]
private def lf_149 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,80,97,43,81,91,45,99,60,52,90,37,57,70,39,124] : List Nat) (List.append lb_149_0 (List.append lb_149_1 lb_149_2))
private def lb_150_0 : List Nat := [77,55,91,55,103,55,48,55,104,75,72,75,68,71,72,71,66,99,78,80,81,80,81,80,81,42,69,80,81,80,37,42,58,79,67,79,67,67,66,67,66,99,111,77,70,77,70,77,70,42,69,77,70,76,115,42,58,78,67,78]
private def lb_150_1 : List Nat := [67,67,66,67,66,67,78]
private def lf_150 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,115,50,41,72,125,41,88,90,43,89,87,48,80,95,55,42,38,62,52,83,124] : List Nat) (List.append lb_150_0 lb_150_1)
private def lf_151 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,118,41,42,82,43,89,66,45,99,60,52,90,38,57,72,111,124] : List Nat) ([108,55,103,74,58,46,58,77,65,68,66,65,73,65,73] : List Nat)
private def lf_152 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,43,81,91,43,105,120,48,57,42,52,90,38,57,72,111,124] : List Nat) ([109,67,59,67,59,45,80,67,59,67,59,46,58,75,72,75,68,68,66,68,66,76,73] : List Nat)
private def lf_153 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,43,81,91,43,105,120,48,57,90,55,41,73,124] : List Nat) ([90,74,61,37,45,80,37,36,99,33,37,100,36,44,63,45,83,51,54,123,40,63,56,100,73,66,65,66,99,35,37,101] : List Nat)
private def lb_154_0 : List Nat := [73,99,35,37,87,99,69,61,47,99,74,61,48,61,48,37,36,36,116,99,122,106,61,48,37,36,36,116,73,66,66,69,65,72,65,72,73,66,99,122,106,61,48,37,36,68,69,73,66,65,72,65,72,65,72,65,72,35,37,88]
private def lb_154_1 : List Nat := [99,35,37,90,99,74,61,37,99,67,37,37,37,36,67,35,37,91,99,90,67,37,37,99,35,37,93,37,47,37,36,67,90,69,61,38,61,47,99,35,37,94,39,81,61,103,61,103,69,35,37,97,73,66,65,66,99,67,37,37]
private def lb_154_2 : List Nat := [37,48,37,36,67,35,37,98,99,67,40,47,99,90,74,61,105,37,36,99,122,106,61,105,37,36,61,104,73,67,73,66,72,71,65,66,65,71,61,104,36,58,73,67,73,66,99,122,106,37,36,45,80,61,104,73,67,73,66,65]
private def lb_154_3 : List Nat := [66,65,71,65,66,65,71,37,36,76,55,91,55,103,99,90,74,61,105,37,36,99,122,106,61,105,37,36,36,58,61,104,73,67,73,66,72,71,65,66,65,67,36,58,36,58,61,104,73,67,73,66,99,122,106,37,36,45,80,36]
private def lb_154_4 : List Nat := [58,61,104,73,67,73,66,65,66,65,67,65,66,65,67,67,59,55,48,55,104,55,91,75,72,75,68,99,76,75,72,75,68,71,72,71,66,99,35,37,99,71,72,71,66,99,76,75,72,75,68,99,33,37,99,36,44,63,45,83]
private def lb_154_5 : List Nat := [51,54,123,39,66,93,63,71,72,71,66,99,75,61,37,99,67,37,37,37,36,37,36,67,33,37,91,36,44,63,45,83,51,55,42,38,99,90,67,37,37,99,33,37,93,36,44,63,45,83,51,55,42,51,37,58,37,36,37,36]
private def lb_154_6 : List Nat := [67,90,69,61,38,61,47,99,33,37,94,36,44,63,45,83,51,55,42,38,67,105,51,39,81,40,50,61,103,61,103,69,33,37,97,36,44,63,45,83,51,55,42,38,66,105,100,73,66,65,66,99,67,37,37,37,59,37,36,37]
private def lb_154_7 : List Nat := [36,67,33,37,98,36,44,63,45,83,51,55,42,38,67,105,51,99,74,99,74,99,75,45,82,57,114,46,60,46,49,72,74,68,65,68,66,68,66,99,108,67,70,67,59,67,59,67,59,67,59,67,70,75,68,75,68,73,65,73]
private def lb_154_8 : List Nat := [66,75,68,55,104,73,66,65,66,66,73,61,37,99,74,37,36,72,68,73,66,72,71,65,66,99,107,70,70,71,59,70,70,70,70,58,58,72,74,76,68,68,66,68,66,72,74,37,36,99,74,73,66,99,35,37,100,65,66,66]
private def lb_154_9 : List Nat := [73,73,66,99,35,37,102,65,66,99,74,70,73,73,66,99,33,37,101,36,44,63,45,83,51,54,123,40,63,56,100,65,66]
private def lf_154 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,50,43,81,91,45,99,111,124,65,72,66,67,66,68,66,69,66,70,67,68,67,72,68,69,68,70,68,71,68,72,70,72,71,72] : List Nat) (List.append (List.append (List.append lb_154_0 lb_154_1) (List.append lb_154_2 (List.append lb_154_3 lb_154_4))) (List.append (List.append lb_154_5 lb_154_6) (List.append lb_154_7 (List.append lb_154_8 lb_154_9))))
private def lb_155_0 : List Nat := [67,99,105,48,91,69,71,67,66,72,71,73,48,91,99,74,49,59,55,91,55,91,48,94,69,66,99,122,106,49,59,55,91,55,91,69,66,66,73,69,66,71,72,99,122,106,49,59,55,91,69,66,67,73,69,66,71,72,69,66]
private def lb_155_1 : List Nat := [71,72,69,71,67,66,99,74,49,59,55,91,55,104,48,94,55,91,69,66,99,122,106,49,59,55,91,55,104,55,91,69,66,66,73,69,66,69,73,99,122,106,49,59,55,104,55,91,69,66,67,73,69,66,69,73,69,66,69,73]
private def lf_155 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,115,48,41,42,108,45,107,82,124] : List Nat) (List.append lb_155_0 lb_155_1)
private def lb_156_0 : List Nat := [68,99,73,48,91,99,106,69,66,69,65,66,69,68,66,72,65,73,48,91,99,74,48,94,48,81,36,116,36,80,99,122,106,48,81,36,116,36,80,69,66,66,73,65,72,69,66,99,122,106,48,81,36,80,68,73,69,66,65,72]
private def lb_156_1 : List Nat := [65,72,99,74,48,94,48,81,36,116,99,107,39,82,69,66,69,65,72,68,65,73,69,66,99,74,65,73,69,66,99,107,49,91,39,82,69,66,69,65,68,74,99,107,59,37,39,82,69,66,69,65,69,74,68,66,99,74,48,94]
private def lb_156_2 : List Nat := [48,81,36,116,37,36,36,80,99,122,106,48,81,36,116,37,36,36,80,69,66,66,73,69,73,69,66,99,122,106,48,81,37,36,36,80,68,73,69,66,69,73,69,73]
private def lf_156 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,115,50,43,51,51,45,107,82,124] : List Nat) (List.append lb_156_0 (List.append lb_156_1 lb_156_2))
private def lf_157 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,107,53,41,42,58,41,81,55,45,106,94,48,42,58,124] : List Nat) ([106,61,105,58,91,58,91,73,66,72,65,71,72,66,69] : List Nat)
private def lf_158 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,41,72,125,45,98,121,45,114,90,50,73,95,124] : List Nat) ([122,106,61,38,72,71,65,72,65,72] : List Nat)
private def lf_159 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,114,119,41,42,58,41,81,55,45,106,94,46,56,66,48,72,123,57,80,83,124] : List Nat) ([110,59,71,61,48,61,48,59,71,58,91,58,91,73,77,72,70,72,65,72,71,73,66] : List Nat)
private def lf_160 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,119,41,42,58,41,81,55,45,106,94,48,42,58,57,85,71,124] : List Nat) ([90,74,61,38,61,105,58,91,58,91,73,66,72,65,72,71,99,77,99,35,37,108,49,58,49,58,78,73,69,66,69,66,78,72,66,69] : List Nat)
private def lf_161 : LTree := LTree.leaf ([78,36,43,100,36,74,78,38,107,53,41,42,58,41,81,55,45,106,94,46,48,95,52,90,66,124] : List Nat) ([122,106,48,93,57,116,61,105,57,116,58,91,58,91,73,66,72,70,72,65,72,71,72,71] : List Nat)
private def lf_162 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,72,125,45,98,121,45,114,68,47,115,62,52,90,66,124] : List Nat) ([122,106,58,94,61,38,58,94,48,93,58,91,58,91,72,70,72,70,72,65,72,71,72,65] : List Nat)
private def lf_163 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,115,50,41,72,125,45,98,121,45,114,68,48,41,100,48,88,66,57,80,83,64,83,120,124] : List Nat) ([110,61,47,80,104,61,47,61,47,61,47,61,105,61,105,73,72,79,69,73,66,73,66,77,72] : List Nat)
private def lf_164 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,115,50,41,72,125,45,98,121,45,114,68,48,41,100,48,88,66,57,80,83,124] : List Nat) ([77,48,93,61,38,61,105,48,93,58,91,58,91,99,35,37,112,73,66,78,73,72,65,72,71,99,33,37,112,36,44,63,45,83,51,54,123,39,64,73,63] : List Nat)
private def lb_165_0 : List Nat := [90,74,48,93,61,38,61,105,48,93,58,91,58,91,99,35,37,113,98,78,73,66,99,77,48,93,61,38,61,105,48,93,58,91,58,91,83,114,83,114,73,66,99,112,86,115,49,58,49,58,87,37,87,37,77,73,69,66,69,66]
private def lb_165_1 : List Nat := [81,69,72,65,72,71,80,72,72,65,72,71,99,33,37,113,36,44,63,45,83,51,54,123,39,64,88,43]
private def lf_165 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,115,50,41,72,125,45,98,121,45,114,68,48,41,100,48,88,66,57,85,71,124] : List Nat) (List.append lb_165_0 lb_165_1)
private def lf_166 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,72,125,45,98,121,45,114,90,48,72,123,57,85,71,124] : List Nat) ([90,74,52,80,61,38,61,105,52,80,58,91,58,91,73,66,70,69,72,65,72,71,99,77,61,47,99,35,37,108,61,47,61,47,61,47,61,105,61,105,73,72,78,73,73,66,73,66,78,72] : List Nat)
private def lb_167_0 : List Nat := [90,74,99,106,61,104,58,91,58,91,73,66,72,65,71,72,66,73,57,116,61,104,57,114,57,116,58,91,58,91,73,66,72,75,72,65,72,71,99,122,106,48,93,57,116,61,104,57,114,57,116,58,91,58,91,73,66,72,75,72]
private def lb_167_1 : List Nat := [65,72,71,72,65,72,65]
private def lf_167 : LTree := LTree.leaf ([78,36,43,100,36,82,54,38,107,53,41,42,59,41,88,116,45,106,94,48,57,90,55,46,63,124] : List Nat) (List.append lb_167_0 lb_167_1)
private def lf_168 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,114,120,41,42,59,41,88,116,45,106,94,48,57,90,55,41,75,59,117,108,124] : List Nat) ([90,74,61,37,61,104,58,91,58,91,73,66,72,65,72,71,99,111,59,82,61,37,61,104,62,93,59,82,58,91,58,91,73,66,72,75,72,65,72,71,72,78,72,78] : List Nat)
private def lf_169 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,115,50,41,80,97,45,98,121,45,114,93,48,80,95,55,41,75,59,117,108,124] : List Nat) ([122,106,52,80,61,37,61,104,52,80,58,91,58,91,73,66,70,73,72,65,72,71,70,73] : List Nat)
private def lb_170_0 : List Nat := [73,99,67,99,74,58,94,58,94,58,91,99,106,72,71,65,72,72,71,72,67,72,67,72,65,72,71,99,122,106,58,94,58,94,58,91,48,93,72,67,72,67,72,65,72,71,72,71,72,71,74,58,94,58,94,99,75,61,48,55]
private def lb_170_1 : List Nat := [59,61,48,55,91,55,91,73,72,99,122,107,61,48,55,59,55,91,55,91,73,72,66,69,73,66,71,66,73,69,99,122,107,61,48,55,59,55,91,73,72,67,69,73,66,71,66,73,69,73,66,71,66,73,69,99,74,72,71,65]
private def lb_170_2 : List Nat := [72,99,75,61,48,62,49,61,48,55,91,55,59,73,72,71,69,99,122,107,61,48,62,49,55,59,73,72,71,69,73,66,71,66,73,74,73,66,71,66,73,74,58,91,72,67,72,67,72,65,72,71,99,74,72,67,72,67,72,65]
private def lb_170_3 : List Nat := [72,71,99,90,75,61,48,62,48,61,48,55,91,55,91,55,91,55,59,73,72,99,122,107,61,48,62,48,55,91,55,91,55,91,55,59,73,72,66,69,73,66,71,66,73,74,99,122,107,61,48,62,48,55,91,55,91,55,59,73]
private def lb_170_4 : List Nat := [72,67,69,73,66,71,66,73,74,73,66,71,66,73,74,99,90,75,61,48,62,49,61,48,55,91,55,91,55,59,73,72,99,122,107,61,48,62,49,55,91,55,91,55,59,73,72,66,69,73,66,71,66,73,74,99,122,107,61,48]
private def lb_170_5 : List Nat := [62,49,55,91,55,59,73,72,67,69,73,66,71,66,73,74,73,66,71,66,73,74,99,68,99,74,99,106,73,66,72,65,71,72,66,73,57,116,57,114,57,116,73,66,72,68,72,65,72,71,99,122,106,48,93,57,116,57,114,57]
private def lb_170_6 : List Nat := [116,73,66,72,68,72,65,72,71,72,65,72,65,33,37,88,36,44,63,45,83,51,55,41,87,99,67,36,80,37,36,67,90,74,99,35,37,106,61,38,61,105,99,35,37,107,58,91,58,91,73,66,99,35,37,109,72,65,72,71]
private def lb_170_7 : List Nat := [99,90,70,99,35,37,110,48,80,49,58,99,35,37,111,49,58,49,58,70,35,37,114,99,35,37,115,99,67,99,107,49,58,49,58,69,66,69,66,72,71,37,36,67,75,49,58,99,35,37,116,49,58,49,58,69,66,69,66,99]
private def lb_170_8 : List Nat := [90,74,99,106,61,104,40,71,58,91,58,91,73,66,72,65,71,72,72,75,57,116,61,104,59,47,57,116,58,91,58,91,57,114,73,66,72,75,72,65,72,71,99,122,106,48,93,57,116,61,104,59,47,57,116,58,91,58,91,57]
private def lb_170_9 : List Nat := [114,73,66,72,75,72,65,72,71,72,75,72,75,72,65,72,71,99,67,37,36,37,36,36,80,67,90,75,99,35,37,116,48,80,49,58,99,90,74,58,94,61,37,58,94,58,91,99,122,106,61,37,72,71,65,72,72,71,58,91]
private def lb_170_10 : List Nat := [58,91,72,75,72,75,72,65,72,71,99,122,106,58,94,61,37,58,94,58,91,48,93,58,91,58,91,72,75,72,75,72,65,72,71,72,71,72,71,49,58,49,58,69,66,99,90,74,59,82,61,37,61,104,62,93,59,82,58,91]
private def lb_170_11 : List Nat := [58,91,99,35,37,117,73,66,72,75,72,65,72,71,99,106,73,66,72,75,72,65,72,71,72,78,72,78,69,66,69,66,99,78,68,48,99,90,74,59,82,61,37,61,104,62,93,59,82,58,91,58,91,99,35,37,117,73,66,72]
private def lb_170_12 : List Nat := [75,72,65,72,71,99,122,106,59,82,61,37,61,104,62,93,59,82,58,91,58,91,49,103,73,66,72,75,72,65,72,71,72,78,72,78,67,70,67,70,68,48,99,35,37,118,61,104,61,104,75,72,75,69,73,66,73,66,99,33]
private def lb_170_13 : List Nat := [37,118,36,44,63,45,83,51,55,72,75,64,76,59]
private def lf_170 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,50,45,98,121,45,115,54,124,65,69,65,72,66,67,66,68,66,69,66,70,67,69,67,72,68,69,68,72,69,70,69,71,70,72,71,72] : List Nat) (List.append (List.append (List.append lb_170_0 (List.append lb_170_1 lb_170_2)) (List.append (List.append lb_170_3 lb_170_4) (List.append lb_170_5 lb_170_6))) (List.append (List.append lb_170_7 (List.append lb_170_8 lb_170_9)) (List.append (List.append lb_170_10 lb_170_11) (List.append lb_170_12 lb_170_13))))
private def lf_171 : LTree := LTree.leaf ([77,36,43,100,36,82,53,38,107,53,41,42,58,41,80,115,43,89,87,48,42,58,55,38,91,124] : List Nat) ([90,69,64,60,64,114,64,114,77,45,82,57,114,46,58,46,60,46,49,46,47,46,47,72,74,68,65,68,66,99,122,109,45,82,46,58,46,60,46,47,46,47,72,74,68,65,68,66,68,74,68,74] : List Nat)
private def lb_172_0 : List Nat := [90,67,37,40,36,118,36,83,90,67,37,40,36,118,36,83,90,69,61,49,61,105,61,105,78,57,116,59,49,59,36,57,116,68,38,57,114,58,91,58,91,72,74,72,74,72,65,72,71,99,122,110,57,116,59,49,59,36,57,116]
private def lb_172_1 : List Nat := [58,91,58,91,72,74,72,74,72,65,72,71,75,74,75,74]
private def lf_172 : LTree := LTree.leaf ([76,36,43,100,36,82,53,36,114,52,38,115,50,45,98,123,48,42,58,54,122,101,124] : List Nat) (List.append lb_172_0 lb_172_1)
private def lf_173 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,41,65,62,43,105,120,48,42,58,54,123,39,124] : List Nat) ([108,43,48,37,36,42,69,36,116,37,49,36,58,67,73,67,66,65,66,65,72] : List Nat)
private def lb_174_0 : List Nat := [90,75,61,49,62,104,61,37,61,104,62,70,61,49,61,104,61,104,64,59,73,66,99,122,107,62,104,61,37,61,104,62,70,61,104,61,104,64,59,73,66,73,66,73,66,73,76,66,73,73,66,73,66,73,76,99,122,107,61,49]
private def lb_174_1 : List Nat := [62,104,61,37,61,104,62,70,61,49,61,104,61,104,64,59,73,66,70,74,73,66,73,66,73,76]
private def lf_174 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,118,41,42,60,41,97,87,46,64,38,48,49,68,52,90,37,57,73,76,124] : List Nat) (List.append lb_174_0 lb_174_1)
private def lb_175_0 : List Nat := [90,67,40,50,37,36,37,47,37,36,37,36,90,67,40,50,37,36,37,47,37,36,37,36,76,61,104,61,104,99,90,75,61,49,99,107,61,104,61,104,73,76,73,66,73,66,76,73,79,74,61,37,61,104,61,49,61,49,61,104]
private def lb_175_1 : List Nat := [61,104,64,59,73,66,73,76,73,66,73,66,74,66,99,122,107,61,49,53,36,61,37,61,104,61,49,61,49,61,104,61,104,64,59,73,66,73,76,73,66,73,66,74,66,73,66,73,66,99,35,37,123]
private def lf_175 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,118,41,42,108,48,41,96,48,57,90,54,122,102,124] : List Nat) (List.append lb_175_0 lb_175_1)
private def lb_176_0 : List Nat := [73,99,35,37,56,99,67,99,35,37,76,74,61,105,99,90,74,61,105,99,68,40,48,39,70,39,93,90,68,40,48,39,70,39,93,90,69,61,47,61,36,61,36,77,58,94,58,94,58,47,64,47,58,91,57,114,57,114,72,67]
private def lb_176_1 : List Nat := [72,67,72,65,72,71,99,122,109,58,94,58,94,58,47,57,114,57,114,72,67,72,67,72,65,72,71,74,67,74,67,73,66,72,67,72,65,73,66,71,66,71,72,99,106,73,66,71,66,71,72,99,90,74,61,105,73,66,99,107]
private def lb_176_2 : List Nat := [73,71,67,66,71,73,65,67,73,66,71,66,73,66,99,74,73,66,99,35,37,82,73,66,71,66,71,72,99,90,74,61,105,42,69,73,66,99,33,37,82,36,44,63,45,83,51,54,123,64,73,66,71,66,71,72,73,66,71,66]
private def lb_176_3 : List Nat := [71,72,99,68,99,35,37,86,35,37,90,99,69,99,35,37,104,99,35,37,105,67,36,80,37,36,67,90,74,99,35,37,106,61,38,61,105,99,35,37,107,58,91,58,91,73,66,99,35,37,109,72,65,72,71,99,90,70,99,35]
private def lb_176_4 : List Nat := [37,110,48,80,49,58,99,35,37,111,49,58,49,58,70,35,37,114,99,35,37,115,99,74,99,67,37,37,40,58,67,68,99,35,37,120,61,104,61,104,77,64,60,64,58,36,116,99,122,109,64,60,64,58,64,114,64,114,74,66]
private def lb_176_5 : List Nat := [66,65,65,72,64,114,64,114,65,73,74,66,99,122,109,64,60,64,58,36,116,46,48,64,114,64,114,65,73,74,66,65,66,65,72,65,66,65,72,99,67,37,39,37,36,67,90,70,61,37,58,91,58,91,77,99,109,61,104,61]
private def lb_176_6 : List Nat := [104,73,65,73,66,72,74,65,73,71,74,61,37,61,104,61,49,64,60,61,104,61,104,73,66,73,65,73,66,73,66,74,66,99,122,109,51,91,61,37,61,104,61,49,64,60,61,104,61,104,73,66,73,65,73,66,73,66,74,66]
private def lb_176_7 : List Nat := [99,75,99,35,37,121,73,66,65,66,71,72,72,65,99,75,99,35,37,121,57,116,72,74,72,65,72,71,65,66,65,72,99,67,99,74,49,59,55,91,99,90,68,40,48,40,59,39,93,90,68,40,48,40,59,39,93,90,69,64]
private def lb_176_8 : List Nat := [60,64,48,64,48,77,43,49,58,91,42,71,43,48,42,60,42,59,42,59,67,71,67,71,67,66,99,122,109,43,49,42,71,43,48,42,59,42,59,67,71,67,71,67,66,67,74,67,74,69,66,72,67,72,65,69,66,75,64,59]
private def lb_176_9 : List Nat := [99,74,67,70,55,91,67,70,99,122,107,64,115,55,91,64,60,74,66,72,67,72,65,74,66,71,66,71,72,55,91,75,72,99,122,107,64,59,55,91,64,59,55,115,55,91,74,72,72,74,72,65,74,66,71,66,71,72,72,65]
private def lb_176_10 : List Nat := [72,71,71,66,55,91,64,59,99,74,68,37,55,91,99,33,37,79,36,44,63,45,83,51,59,81,41,75,66,72,67,72,65,75,66,71,66,55,91,74,72,99,108,37,49,37,49,67,73,67,66,67,66,71,74,99,107,74,72,67]
private def lb_176_11 : List Nat := [73,67,66,71,66,71,72,99,35,37,122,71,66,71,72,99,68,99,74,99,90,67,37,37,36,115,36,83,90,67,37,37,36,115,36,83,35,37,120,48,81,36,116,72,68,69,66,72,71,74,99,75,64,60,64,58,36,116,99,122]
private def lb_176_12 : List Nat := [107,64,60,64,58,74,66,66,65,65,72,65,73,74,66,99,122,107,64,60,64,58,36,116,46,48,65,73,74,66,65,66,65,72,65,66,65,72,99,75,64,60,64,58,36,116,37,49,36,116,74,71,99,33,37,122,36,44,63,45]
private def lb_176_13 : List Nat := [83,51,54,123,64,99,122,107,64,58,36,116,37,49,74,71,68,66,65,66,65,72,65,66,65,72,36,116,99,75,64,60,64,48,99,122,107,64,60,64,48,37,47,72,68,74,66,72,71,65,66,65,72,37,47,36,116,99,122,107]
private def lb_176_14 : List Nat := [64,48,40,58,37,47,36,116,74,66,66,73,65,66,65,72,74,66,99,33,37,102,36,44,63,45,83,51,57,64,112,65,66,65,72,57,114,99,90,75,64,59,64,59,99,122,107,64,59,64,59,37,47,37,47,36,116,72,74,74]
private def lb_176_15 : List Nat := [66,72,71,65,66,65,72,37,47,37,47,36,116,99,122,107,64,59,40,50,37,47,36,116,74,66,66,73,65,66,65,72,74,66,99,122,107,64,59,45,80,37,47,37,47,68,73,74,66,65,66,65,72,65,66,65,72,72,65,72]
private def lb_176_16 : List Nat := [71,65,66,99,70,99,74,61,37,99,107,73,65,70,66,72,70,65,73,73,66,73,66,65,66,61,37,61,104,99,74,61,104,73,66,99,107,73,71,72,70,70,66,71,73,73,66,73,66,71,66,74,99,75,99,107,73,65,73,66]
private def lb_176_17 : List Nat := [72,74,65,73,71,74,61,37,61,104,61,49,64,60,73,66,73,65,73,66,73,66,74,66,99,122,107,51,91,61,37,61,104,61,49,64,60,73,66,73,65,73,66,73,66,74,66,61,37,61,104,99,75,64,60,99,107,73,71,72]
private def lb_176_18 : List Nat := [74,73,66,71,73,65,74,61,37,61,104,61,49,73,66,73,71,73,66,73,66,74,66,99,122,107,64,60,52,69,61,37,61,104,61,49,73,66,73,71,73,66,73,66,74,66,73,66,99,35,37,125,73,66,73,66,99,76,51,103]
private def lb_176_19 : List Nat := [51,103,51,103,51,103,70,72,99,75,62,82,62,70,61,37,61,104,62,81,62,82,64,93,73,66,73,76,73,66,73,66,99,122,107,62,82,62,70,61,37,61,104,62,81,62,82,64,93,73,66,73,76,73,66,73,66,69,73,99]
private def lb_176_20 : List Nat := [122,107,62,82,62,70,61,37,61,104,62,81,62,82,64,93,73,66,73,76,73,66,73,66,70,74,72,65,72,71,99,109,71,59,48,80,49,58,71,59,49,91,69,66,76,73,72,65,72,71,69,73]
private def lf_176 : LTree := LTree.leaf ([74,36,43,100,36,82,76,38,115,50,45,99,58,52,96,55,124] : List Nat) (List.append (List.append (List.append (List.append lb_176_0 lb_176_1) (List.append lb_176_2 (List.append lb_176_3 lb_176_4))) (List.append (List.append lb_176_5 lb_176_6) (List.append lb_176_7 (List.append lb_176_8 lb_176_9)))) (List.append (List.append (List.append lb_176_10 lb_176_11) (List.append lb_176_12 (List.append lb_176_13 lb_176_14))) (List.append (List.append lb_176_15 (List.append lb_176_16 lb_176_17)) (List.append lb_176_18 (List.append lb_176_19 lb_176_20)))))
private def lf_177 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,40,115,111,41,65,87,48,57,90,52,98,99,124] : List Nat) ([75,39,81,39,69,40,58,66,74,66,68,66,67,66,71,99,76,67,70,67,59,68,37,68,37,67,70,67,59,75,66,99,109,55,114,70,73,71,68,65,67,65,74,75,66,75,66,73,71] : List Nat)
private def lf_178 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,40,115,111,41,66,52,52,89,100,55,46,63,124] : List Nat) ([74,99,35,38,37,61,103,55,103,99,108,58,93,55,104,55,94,72,66,66,74,66,73,73,65,73,71,71,73] : List Nat)
private def lb_179_0 : List Nat := [73,99,33,37,57,36,44,63,45,83,52,52,103,116,99,33,37,59,36,44,63,47,100,56,52,103,116,99,74,68,37,61,103,99,107,64,116,58,91,74,66,72,65,74,66,71,72,75,66,73,65,75,66,99,107,64,115,58,91,55]
private def lb_179_1 : List Nat := [115,74,66,72,65,74,66,66,74,74,71,66,71,99,35,38,38]
private def lf_179 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,114,115,40,115,111,41,66,103,52,103,116,124] : List Nat) (List.append lb_179_0 lb_179_1)
private def lf_180 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,57,41,73,55,45,115,54,52,98,99,124] : List Nat) ([107,64,116,64,49,74,66,72,65,74,66,71,72,71,65] : List Nat)
private def lf_181 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,57,41,73,61,43,113,89,45,115,54,52,98,99,124] : List Nat) ([122,107,64,116,55,115,64,49,64,49,74,66,72,65,74,66,71,72,66,74] : List Nat)
private def lf_182 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,41,42,57,41,73,61,43,113,94,46,56,46,48,57,90,52,98,99,66,108,96,124] : List Nat) ([122,110,65,47,65,47,64,58,65,49,65,47,64,47,64,58,64,47,64,47,74,71,74,71,74,66,74,71,74,73] : List Nat)
private def lf_183 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,115,41,42,57,41,73,61,43,113,94,46,56,46,48,97,38,52,98,99,60,40,80,124] : List Nat) ([122,110,65,47,65,47,64,58,65,71,65,47,64,47,64,58,64,47,64,47,65,49,74,71,74,71,74,66,74,71,74,75] : List Nat)
private def lb_184_0 : List Nat := [90,75,64,116,99,78,65,47,65,47,64,58,65,49,65,47,64,47,99,122,110,65,47,64,58,65,49,64,47,64,47,74,71,74,71,74,71,74,73,64,58,64,47,64,47,99,35,38,42,74,71,74,71,74,66,74,71,99,33,38]
private def lb_184_1 : List Nat := [42,36,44,63,45,83,51,54,123,39,64,73,63,74,73,64,49,64,49,55,115,55,115,74,66,72,65,74,66,71,72,99,90,78,65,47,65,47,64,58,65,71,65,47,64,47,99,122,110,65,47,64,58,65,71,64,47,64,47,65]
private def lb_184_2 : List Nat := [49,74,71,74,71,74,71,74,75,64,58,64,47,64,47,99,35,38,43,65,49,74,71,74,71,74,66,74,71,99,33,38,43,36,44,63,45,83,51,54,123,39,64,73,79,74,75]
private def lf_184 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,41,42,57,41,73,61,43,113,94,46,56,46,52,89,100,55,46,63,124] : List Nat) (List.append lb_184_0 (List.append lb_184_1 lb_184_2))
private def lb_185_0 : List Nat := [76,42,71,57,115,42,71,99,107,64,115,55,115,55,115,74,66,72,65,74,66,66,74,66,74,42,69,67,73,67,73,67,66,99,75,64,115,55,115,99,109,71,48,71,48,71,48,71,70,70,81,71,48,70,81,76,67,76,67,74]
private def lb_185_1 : List Nat := [66,74,71,76,67,55,115,74,66,72,65,74,66,66,74,99,122,109,71,48,71,48,71,48,71,93,70,81,71,48,70,81,71,70,76,67,76,67,74,66,74,71,74,75,99,107,64,115,55,115,40,82,55,115,74,66,72,65,74,66]
private def lb_185_2 : List Nat := [66,74,72,76]
private def lf_185 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,57,41,73,87,52,89,100,55,41,73,124] : List Nat) (List.append lb_185_0 (List.append lb_185_1 lb_185_2))
private def lf_186 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,57,41,73,36,43,58,87,46,41,86,52,98,100,59,110,47,124] : List Nat) ([122,107,55,103,55,115,55,114,55,91,74,66,74,65,71,72,71,73,71,65] : List Nat)
private def lf_187 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,57,41,73,55,43,89,91,52,89,100,55,53,125,124] : List Nat) ([90,75,55,103,55,115,64,60,55,114,55,103,55,91,74,66,74,65,99,35,38,46,71,72,71,73,71,65] : List Nat)
private def lf_188 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,57,41,73,59,43,113,96,48,65,62,52,98,100,124] : List Nat) ([90,75,55,103,55,103,64,60,55,114,55,103,55,91,55,115,74,66,74,65,99,122,107,55,103,55,103,55,114,55,91,55,115,74,66,74,65,71,72,71,73,71,73,71,72,71,73,71,73] : List Nat)
private def lf_189 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,114,115,41,42,57,41,73,59,43,113,89,46,40,102,52,89,100,55,49,100,124] : List Nat) ([78,70,81,70,70,71,48,70,81,70,70,71,48,70,70,76,66,99,111,55,114,37,49,69,73,71,68,65,67,72,76,76,66,76,66] : List Nat)
private def lb_190_0 : List Nat := [90,77,64,60,37,36,37,69,37,49,37,38,37,47,36,116,37,36,37,69,36,58,66,36,74,71,65,72,99,122,109,37,36,37,69,37,49,37,47,36,116,37,36,37,69,36,58,66,36,74,71,65,72,65,73,74,75,65,73,74]
private def lb_190_1 : List Nat := [75]
private def lf_190 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,114,115,41,42,57,41,73,59,43,113,96,46,56,46,48,80,49,48,104,99,52,98,100,60,39,116,124] : List Nat) (List.append lb_190_0 lb_190_1)
private def lb_191_0 : List Nat := [90,77,64,60,37,36,37,69,37,49,37,38,36,58,36,116,37,36,37,69,66,69,66,69,36,58,36,58,74,71,65,72,99,122,109,37,36,37,69,37,49,36,58,36,116,37,36,37,69,66,69,66,69,36,58,36,58,74,71,65]
private def lb_191_1 : List Nat := [72,65,73,74,75,65,73,74,75]
private def lf_191 : LTree := LTree.leaf ([84,36,43,100,36,82,76,38,114,115,41,42,57,41,73,41,43,89,66,46,40,102,46,64,43,48,96,82,48,120,42,52,98,100,60,55,38,62,52,83,124] : List Nat) (List.append lb_191_0 lb_191_1)
private def lf_192 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,115,39,87,90,41,65,62,43,89,66,46,40,102,46,64,40,52,89,100,55,49,100,66,116,67,124] : List Nat) ([112,36,59,55,114,37,49,69,73,71,68,65,67,65,67] : List Nat)
private def lf_193 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,114,115,39,87,90,41,65,62,41,120,67,43,113,96,46,56,46,48,112,70,52,98,100,60,47,65,62,48,114,124] : List Nat) ([122,112,37,60,36,59,37,49,36,59,36,59,69,73,71,68,65,67,71,75] : List Nat)
private def lf_194 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,114,115,39,87,90,41,65,62,43,89,66,46,40,102,46,64,46,52,89,100,55,49,76,62,48,114,124] : List Nat) ([122,112,37,60,55,114,37,49,36,59,69,73,71,68,65,67,71,75] : List Nat)
private def lb_195_0 : List Nat := [80,48,91,99,90,75,55,103,64,59,64,60,55,114,55,103,55,91,55,115,55,103,56,48,56,48,74,66,74,65,99,122,107,55,103,64,59,55,114,55,91,55,115,55,103,56,48,56,48,74,66,74,65,71,72,71,73,71,66,71]
private def lb_195_1 : List Nat := [72,71,73,71,66,48,91,48,91,48,91,99,90,75,55,103,55,91,64,60,55,114,55,103,55,91,55,115,55,91,56,48,55,103,74,66,74,65,99,122,107,55,103,55,91,55,114,55,91,55,115,55,91,56,48,55,103,74,66,74]
private def lb_195_2 : List Nat := [65,71,72,71,73,71,72,71,72,71,73,71,72,48,91,71,48,70,70,69,73,69,73,76,66,76,66,99,90,75,55,103,99,122,107,55,103,64,60,55,114,55,103,55,91,55,115,56,48,74,66,74,65,97,81,78,76,66,74,65]
private def lb_195_3 : List Nat := [71,72,71,73,97,71,68,72,73,69,80,64,60,55,114,55,103,55,91,55,115,55,103,56,48,56,48,99,122,107,55,103,64,60,55,114,55,103,55,91,55,115,56,48,74,66,74,65,97,70,78,76,66,74,65,71,72,71,73,74]
private def lb_195_4 : List Nat := [66,74,65,99,122,107,55,103,97,67,65,74,66,76,78,80,55,114,55,91,55,115,55,103,56,48,56,48,97,67,65,74,66,76,78,80,74,66,74,65,71,72,71,73,97,71,68,72,73,69,80,71,72,71,73,97,71,68,72,73]
private def lb_195_5 : List Nat := [69,80]
private def lf_195 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,115,41,42,57,41,73,59,43,113,96,46,56,46,48,97,38,52,98,100,62,48,114,124] : List Nat) (List.append (List.append lb_195_0 (List.append lb_195_1 lb_195_2)) (List.append lb_195_3 (List.append lb_195_4 lb_195_5)))
private def lh_196_0 : List Nat := [80,36,43,100,36,82,76,38,114,115,41,42,57,41,73,59,43,113,96,46,56,46,52,89,100,55,49,100,124,65,67,65,69,65,72,65,73,65,74,65,76,66,67,66,68,66,69,66,70,66,74,66,76,67,68,67,69,67,70,67]
private def lh_196_1 : List Nat := [72,67,73,67,76,68,69,68,70,68,71,68,72,68,73,68,75,68,76,69,70,69,71,69,72,69,73,69,74,69,75,69,77,70,72,70,73,70,76,71,72,71,73,71,76,72,76,73,74,73,75,74,76,75,76,76,77]
private def lb_196_0 : List Nat := [78,70,81,70,70,71,48,99,70,48,91,48,91,48,91,71,48,70,70,70,90,75,55,103,56,48,64,60,55,114,55,103,55,91,55,115,55,103,56,48,99,35,38,50,98,80,74,66,74,65,99,75,74,66,74,65,71,72,71,73]
private def lb_196_1 : List Nat := [99,35,38,51,71,72,71,73,99,33,38,50,36,44,63,45,83,51,54,123,39,64,72,118,72,63,91,70,81,70,70,71,48,70,70,76,66,99,90,75,55,103,99,35,38,52,64,60,55,114,55,103,55,91,55,115,55,103,56,48]
private def lb_196_2 : List Nat := [56,48,74,66,74,65,99,75,74,66,74,65,71,72,71,73,99,35,38,53,71,72,71,73,99,35,38,54,76,66,76,66,99,35,38,55]
private def lf_196 : LTree := LTree.leaf (List.append lh_196_0 lh_196_1) (List.append lb_196_0 (List.append lb_196_1 lb_196_2))
private def lf_197 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,115,41,42,57,41,73,59,43,113,96,48,80,48,48,97,38,52,98,100,59,121,55,124] : List Nat) ([90,77,64,60,37,36,37,69,37,49,37,38,37,47,36,116,37,36,36,58,65,114,74,71,65,72,99,122,109,37,36,37,69,37,49,37,47,36,116,37,36,36,58,65,114,74,71,65,72,65,73,74,75,65,73,74,75] : List Nat)
private def lb_198_0 : List Nat := [90,77,64,60,37,36,37,69,37,49,37,38,36,58,36,116,37,36,66,58,66,58,36,58,36,58,74,71,65,72,99,122,109,37,36,37,69,37,49,36,58,36,116,37,36,66,58,66,58,36,58,36,58,74,71,65,72,65,73,74]
private def lb_198_1 : List Nat := [75,65,73,74,75]
private def lf_198 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,114,115,41,42,57,41,73,40,43,89,66,46,41,39,48,87,110,48,112,70,52,98,100,60,47,65,62,52,83,124] : List Nat) (List.append lb_198_0 lb_198_1)
private def lf_199 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,39,64,86,41,65,62,46,40,125,52,89,100,55,49,72,124] : List Nat) ([122,107,64,116,55,103,55,103,55,91,74,66,66,72,74,66,71,73,71,72] : List Nat)
private def lf_200 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,57,41,73,36,46,40,125,52,89,100,55,49,72,124] : List Nat) ([122,107,64,116,55,103,42,69,55,91,74,66,67,72,74,66,71,73,71,72] : List Nat)
private def lf_201 : LTree := LTree.leaf ([78,36,43,100,36,82,56,38,107,53,38,122,111,41,65,62,46,41,36,52,89,100,55,49,46,124] : List Nat) ([109,58,93,55,104,39,71,55,94,72,66,66,73,66,67] : List Nat)
private def lf_202 : LTree := LTree.leaf ([80,36,43,100,36,82,56,38,107,53,38,122,111,41,65,62,41,97,91,48,88,66,52,98,100,57,80,110,60,36,79,124] : List Nat) ([109,58,93,55,104,40,70,55,94,40,104,72,66,66,73,71,75] : List Nat)
private def lf_203 : LTree := LTree.leaf ([79,36,43,100,36,82,56,38,107,53,38,122,111,41,65,62,46,41,39,52,89,100,55,49,46,59,117,108,124] : List Nat) ([109,58,93,55,104,40,70,55,94,39,71,72,66,66,73,71,75] : List Nat)
private def lb_204_0 : List Nat := [77,99,90,75,64,115,55,103,55,115,64,59,55,114,55,103,55,91,74,66,74,65,99,122,107,64,115,55,103,55,115,55,114,55,91,74,66,74,65,74,66,71,73,71,65,74,66,71,73,71,65,57,115,58,93,43,58,42,69,42]
private def lb_204_1 : List Nat := [69,72,66,99,110,65,48,37,49,64,115,74,71,74,66,74,71,74,73,67,66,72,73,99,110,74,59,74,59,74,59,74,81,73,93,74,59,64,115,73,93,77,67,77,67,74,66,74,71,74,73]
private def lf_204 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,57,41,73,87,48,72,123,52,98,100,57,85,71,124] : List Nat) (List.append lb_204_0 lb_204_1)
private def lh_205_0 : List Nat := [77,36,43,100,36,82,76,38,114,115,41,42,57,41,73,87,52,89,100,55,53,125,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,67,68,67,69,67,70,67,72,67,73,68,72,68,73,69,72,69,73,70,72,70,73,71]
private def lh_205_1 : List Nat := [72,71,73,73,74,73,75]
private def lb_205_0 : List Nat := [74,99,68,55,104,99,35,38,47,55,94,90,76,39,81,39,69,99,35,38,48,40,58,40,59,66,74,66,68,66,67,99,90,69,62,47,61,69,61,58,99,35,38,49,62,47,61,103,61,103,61,36,35,38,56,99,70,70,81,70]
private def lb_205_1 : List Nat := [81,70,70,71,48,70,70,70,90,75,55,103,56,48,64,60,55,114,55,103,55,91,55,115,55,103,99,35,38,57,98,79,74,66,74,65,99,75,74,66,74,65,71,72,71,73,99,35,38,58,71,72,71,73,99,33,38,57,36,44]
private def lb_205_2 : List Nat := [63,45,83,51,54,123,39,64,73,78,55,103,99,75,64,116,55,103,64,60,55,103,55,91,74,66,99,35,38,59,99,35,38,60,74,66,71,73,71,72,61,103,99,90,75,64,115,55,103,99,35,38,61,64,59,55,114,55,103,55]
private def lb_205_3 : List Nat := [91,74,66,74,65,99,75,74,66,74,65,74,66,71,73,99,35,38,62,74,66,71,73,99,35,38,63,73,65,73,71,71,73,99,35,38,64]
private def lf_205 : LTree := LTree.leaf (List.append lh_205_0 lh_205_1) (List.append (List.append lb_205_0 lb_205_1) (List.append lb_205_2 lb_205_3))
private def lb_206_0 : List Nat := [73,99,33,37,66,36,44,63,45,83,52,52,99,77,98,69,99,74,68,37,99,90,68,39,72,99,35,38,40,40,71,40,61,68,90,69,42,71,57,115,42,71,99,35,38,41,42,69,42,58,42,58,69,35,38,44,98,69,75,66]
private def lb_206_1 : List Nat := [73,65,75,66,99,35,38,45,98,69,99,74,71,48,99,90,68,39,72,99,33,38,40,36,44,63,45,83,51,54,123,79,40,82,40,82,40,61,68,90,69,42,72,57,115,42,72,99,33,38,41,36,44,63,45,83,51,54,123,66]
private def lb_206_2 : List Nat := [67,105,51,42,69,42,58,42,58,69,33,38,44,36,44,63,45,83,51,54,123,66,66,105,100,98,69,61,103,76,66,73,65,76,66,99,33,38,45,36,44,63,45,83,51,54,123,66,98,69,74,71,99,35,38,65,98,69]
private def lf_206 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,57,41,74,74,52,103,116,124,65,67,65,72,66,67,66,68,66,69,66,70,67,68,67,69,67,70,67,72,67,73,68,72,69,72,70,72,71,72] : List Nat) (List.append lb_206_0 (List.append lb_206_1 lb_206_2))
private def lb_207_0 : List Nat := [74,99,67,99,105,37,49,55,114,71,68,65,67,71,74,65,74,75,55,115,99,105,37,49,36,59,55,114,71,68,65,67,71,74,65,67,64,60,55,114,55,103,74,66,74,65,99,90,73,37,49,99,33,37,60,36,44,63,47,100]
private def lb_207_1 : List Nat := [56,52,99,63,36,59,36,59,71,68,65,67,71,74,99,33,38,46,36,44,63,47,100,55,54,123,40,63,56,100,71,72,71,65,99,122,105,37,49,37,60,55,114,36,59,71,68,65,67,71,74,71,75,61,36,99,73,99,90,67]
private def lb_207_2 : List Nat := [37,47,36,114,36,80,90,67,37,47,36,114,36,80,33,37,68,36,44,63,45,83,52,52,99,63,74,65,99,107,64,49,57,114,74,66,72,71,65,72,66,65,71,68,73,65,73,71,99,73,99,33,37,69,36,44,63,45,83,52]
private def lb_207_3 : List Nat := [52,99,77,55,114,74,65,99,108,64,48,57,114,37,47,74,66,72,71,66,74,66,65,65,74]
private def lf_207 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,114,115,41,42,78,43,90,78,52,103,116,124] : List Nat) (List.append (List.append lb_207_0 lb_207_1) (List.append lb_207_2 lb_207_3))
private def lf_208 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,57,43,89,64,45,107,82,52,103,116,124] : List Nat) ([67,36,115,99,33,37,58,36,44,63,45,83,52,52,99,77,33,37,61,36,44,63,45,83,52,52,99,88] : List Nat)
private def lb_209_0 : List Nat := [90,77,55,103,56,36,64,60,55,114,55,103,55,115,55,91,55,103,56,48,55,48,66,37,74,66,74,65,99,122,109,55,103,56,36,55,114,55,115,55,91,55,103,56,48,55,48,66,37,74,66,74,65,71,72,71,73,74,75,71]
private def lb_209_1 : List Nat := [72,71,73,74,75]
private def lf_209 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,114,115,41,42,57,41,88,91,43,98,63,46,56,46,48,80,49,48,104,99,52,98,100,60,39,116,124] : List Nat) (List.append lb_209_0 lb_209_1)
private def lb_210_0 : List Nat := [90,77,55,103,56,36,64,60,55,114,55,103,55,48,55,91,55,103,56,48,66,70,66,70,55,48,56,114,74,66,74,65,99,122,109,55,103,56,36,55,114,55,48,55,91,55,103,56,48,66,70,66,70,55,48,56,114,74,66,74]
private def lb_210_1 : List Nat := [65,71,72,71,73,74,75,71,72,71,73,74,75]
private def lf_210 : LTree := LTree.leaf ([84,36,43,100,36,82,76,38,114,115,41,42,57,41,88,91,43,98,43,46,40,102,46,64,43,48,96,82,48,120,42,52,98,100,60,55,38,62,52,83,124] : List Nat) (List.append lb_210_0 lb_210_1)
private def lf_211 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,115,39,87,90,41,65,64,43,89,64,46,40,102,46,64,40,52,89,100,55,49,100,66,116,67,124] : List Nat) ([112,55,49,37,49,55,114,69,73,71,68,65,67,71,68] : List Nat)
private def lf_212 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,114,115,39,87,90,41,65,64,43,89,64,44,55,71,46,56,46,48,112,70,52,98,100,60,47,65,62,48,114,124] : List Nat) ([122,112,37,59,37,49,55,114,37,49,56,103,69,73,71,68,65,67,65,75] : List Nat)
private def lf_213 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,114,115,39,87,90,41,65,64,43,89,64,46,40,102,46,64,46,52,89,100,55,49,76,62,48,114,124] : List Nat) ([122,112,56,36,37,49,55,114,55,49,69,73,71,68,65,67,65,75] : List Nat)
private def lh_214_0 : List Nat := [80,36,43,100,36,82,76,38,114,115,41,42,57,41,88,91,43,98,63,46,56,46,52,89,100,55,49,100,124,65,67,65,69,65,72,65,73,65,74,65,76,66,67,66,68,66,69,66,70,66,74,66,76,67,68,67,69,67,70,67]
private def lh_214_1 : List Nat := [72,67,73,67,75,67,76,68,69,68,70,68,71,68,72,68,73,68,76,69,70,69,71,69,72,69,73,69,74,69,75,69,77,70,72,70,73,70,76,71,72,71,73,71,76,72,76,73,74,73,75,74,76,75,76,76,77]
private def lb_214_0 : List Nat := [78,70,81,70,70,71,48,99,70,48,91,48,91,48,91,70,70,71,48,70,90,75,64,60,37,36,37,69,37,49,37,38,36,116,37,47,37,36,37,69,99,35,38,69,98,80,74,71,65,72,99,75,74,71,65,72,65,73,99,35]
private def lb_214_1 : List Nat := [38,70,65,73,99,33,38,69,36,44,63,45,83,51,54,123,39,64,72,118,72,63,91,70,81,70,70,70,70,71,48,76,66,99,90,75,64,60,37,36,99,35,38,71,37,91,37,38,37,91,37,47,37,36,37,69,37,69,74,71]
private def lb_214_2 : List Nat := [65,72,99,75,74,71,65,72,65,73,99,35,38,72,65,73,99,35,38,73,76,66,76,66,99,33,38,55,36,44,63,45,83,51,54,123,91,59,114,75]
private def lf_214 : LTree := LTree.leaf (List.append lh_214_0 lh_214_1) (List.append lb_214_0 (List.append lb_214_1 lb_214_2))
private def lb_215_0 : List Nat := [90,77,55,103,56,36,64,60,55,114,55,103,55,115,55,91,55,103,55,48,65,115,74,66,74,65,99,122,109,55,103,56,36,55,114,55,115,55,91,55,103,55,48,65,115,74,66,74,65,71,72,71,73,74,75,71,72,71,73,74]
private def lb_215_1 : List Nat := [75]
private def lf_215 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,115,41,42,57,41,88,91,43,98,63,48,80,48,48,97,38,52,98,100,59,121,55,124] : List Nat) (List.append lb_215_0 lb_215_1)
private def lb_216_0 : List Nat := [90,77,55,103,56,36,64,60,55,114,55,103,55,48,55,91,55,103,66,59,66,59,55,48,56,103,74,66,74,65,99,122,109,55,103,56,36,55,114,55,48,55,91,55,103,66,59,66,59,55,48,56,103,74,66,74,65,71,72,71]
private def lb_216_1 : List Nat := [73,74,75,71,72,71,73,74,75]
private def lf_216 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,114,115,41,42,57,41,88,91,43,98,42,46,41,39,48,87,110,48,112,70,52,98,100,60,47,65,62,52,83,124] : List Nat) (List.append lb_216_0 lb_216_1)
private def lb_217_0 : List Nat := [73,99,35,38,68,98,69,37,49,71,68,65,67,99,67,37,36,99,33,38,37,36,44,63,47,100,55,54,123,79,36,115,90,76,39,81,39,69,99,33,38,48,36,44,63,45,83,51,54,123,91,60,121,125,40,59,40,58,66,74]
private def lb_217_1 : List Nat := [66,68,66,67,99,90,69,62,47,61,69,61,58,99,33,38,49,36,44,63,45,83,51,54,123,91,59,117,108,62,47,61,103,61,36,61,103,35,38,74,99,70,70,81,70,81,70,70,70,70,71,48,70,90,75,64,60,37,36,37]
private def lb_217_2 : List Nat := [69,37,49,37,38,36,116,37,47,37,36,99,35,38,75,98,79,74,71,65,72,99,75,74,71,65,72,65,73,99,35,38,76,65,73,99,33,38,75,36,44,63,45,83,51,54,123,39,64,73,78,98,69]
private def lf_217 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,57,43,89,64,52,89,100,124,65,72,65,74,66,67,66,68,66,69,66,70,66,74,67,68,67,72,68,69,68,70,68,71,68,72,68,73,69,72,70,72,71,72] : List Nat) (List.append lb_217_0 (List.append lb_217_1 lb_217_2))
private def lb_218_0 : List Nat := [75,64,60,64,49,36,116,99,122,107,64,49,36,116,74,66,72,71,65,72,37,38,99,122,107,64,49,36,116,37,38,74,66,66,72,65,72,65,72,74,66,99,122,107,64,49,36,116,45,80,68,72,74,66,65,72,65,72,65,72]
private def lb_218_1 : List Nat := [65,72]
private def lf_218 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,83,43,98,61,48,42,58,52,103,116,124] : List Nat) (List.append lb_218_0 lb_218_1)
private def lf_219 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,40,123,82,43,89,64,45,115,54,52,98,99,124] : List Nat) ([107,64,49,64,116,74,66,72,71,65,72,65,71] : List Nat)
private def lf_220 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,59,41,88,91,43,98,57,45,115,54,52,98,99,124] : List Nat) ([122,107,64,49,37,47,64,116,64,116,74,66,72,71,65,72,66,74] : List Nat)
private def lf_221 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,41,42,59,41,88,91,43,98,61,46,56,46,48,57,90,52,98,99,66,108,96,124] : List Nat) ([122,110,65,47,65,47,64,58,65,49,65,47,64,58,64,58,64,114,64,114,74,66,74,65,74,65,74,66,74,73] : List Nat)
private def lb_222_0 : List Nat := [78,65,47,65,47,64,58,65,49,65,47,64,58,99,122,110,64,58,65,49,65,47,64,114,64,114,74,66,74,65,74,65,74,73,64,58,64,114,64,114,99,35,38,81,74,66,74,65,74,65,74,66,99,33,38,81,36,44,63,45]
private def lb_222_1 : List Nat := [83,51,54,123,39,64,73,63,74,73]
private def lf_222 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,41,42,59,41,88,91,43,98,61,46,56,46,48,57,90,52,98,99,124] : List Nat) (List.append lb_222_0 lb_222_1)
private def lf_223 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,115,41,42,59,41,88,91,43,98,61,46,56,46,48,97,38,52,98,99,60,40,80,124] : List Nat) ([122,110,65,47,65,47,64,58,65,71,65,47,64,58,64,58,64,114,64,114,65,49,74,66,74,65,74,65,74,66,74,75] : List Nat)
private def lb_224_0 : List Nat := [90,75,64,49,99,35,38,82,64,116,64,116,37,47,37,47,74,66,72,71,65,72,99,90,78,65,47,65,47,64,58,65,71,65,47,64,58,99,122,110,64,58,65,71,65,47,64,114,64,114,65,49,74,66,74,65,74,65,74,75]
private def lb_224_1 : List Nat := [64,58,64,114,64,114,99,35,38,83,65,49,74,66,74,65,74,65,74,66,99,33,38,83,36,44,63,45,83,51,54,123,39,64,73,79,74,75]
private def lf_224 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,41,42,59,41,88,91,43,98,61,46,56,46,52,89,100,55,46,63,124] : List Nat) (List.append lb_224_0 lb_224_1)
private def lf_225 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,39,64,86,43,89,64,45,114,94,52,89,100,55,49,72,124] : List Nat) ([122,107,64,49,37,36,37,38,36,116,74,66,66,72,65,72,65,73] : List Nat)
private def lf_226 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,83,43,98,38,45,114,94,52,89,100,55,49,72,124] : List Nat) ([122,107,64,49,37,36,45,80,36,116,68,72,74,66,65,72,65,73] : List Nat)
private def lb_227_0 : List Nat := [76,45,82,58,93,99,107,64,48,37,47,37,47,74,66,72,71,66,74,66,74,45,82,45,80,68,73,68,73,68,66,99,75,64,48,37,47,99,109,70,81,70,70,70,70,71,70,70,70,70,70,70,81,76,72,76,68,74,65,74]
private def lb_227_1 : List Nat := [66,76,68,37,47,74,66,72,71,66,74,99,122,109,70,81,70,70,70,70,71,93,70,70,70,70,70,81,71,70,76,72,76,68,74,65,74,66,74,75,99,107,64,48,37,47,40,82,37,47,74,66,72,71,66,74,72,76]
private def lf_227 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,83,43,98,63,52,89,100,55,41,73,124] : List Nat) (List.append lb_227_0 lb_227_1)
private def lb_228_0 : List Nat := [73,55,114,99,33,37,69,36,44,63,47,100,56,52,99,104,99,35,38,87,74,65,99,33,38,87,36,44,63,45,83,51,54,123,91,65,74,99,76,57,115,58,93,46,69,99,90,75,64,59,64,48,37,47,37,36,37,49,37,38]
private def lb_228_1 : List Nat := [36,116,74,71,74,66,99,122,107,64,48,37,47,37,36,37,49,36,116,74,71,74,66,65,71,65,73,65,71,65,73,45,80,46,58,72,66,99,110,55,114,65,48,64,48,74,65,74,65,74,66,74,73,68,66,99,110,70,81,70]
private def lb_228_2 : List Nat := [70,70,70,71,70,70,70,70,70,64,48,70,81,76,72,76,68,74,65,74,66,74,73,72,73]
private def lf_228 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,83,43,98,63,52,89,100,57,77,100,124] : List Nat) (List.append lb_228_0 (List.append lb_228_1 lb_228_2))
private def lb_229_0 : List Nat := [74,99,35,38,77,99,73,99,35,38,78,99,90,67,36,114,99,35,38,79,37,58,37,47,67,90,69,45,82,58,93,99,35,38,80,45,82,45,80,46,47,46,47,69,35,38,84,74,65,99,90,67,36,114,99,33,38,79,36,44]
private def lb_229_1 : List Nat := [63,45,83,51,54,123,79,37,69,37,47,37,47,67,90,69,45,83,58,93,99,33,38,80,36,44,63,45,83,51,54,123,66,67,105,51,45,83,45,80,46,47,46,47,69,33,38,84,36,44,63,45,83,51,54,123,66,66,105,100]
private def lb_229_2 : List Nat := [71,68,99,75,64,60,64,49,37,36,37,38,36,116,99,35,38,85,74,66,99,35,38,86,65,72,65,73,98,69,61,36,73,65,73,71,99,35,38,88,98,69]
private def lf_229 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,83,43,99,50,52,103,116,124,65,72,66,67,66,68,66,69,66,70,67,68,67,72,68,69,68,70,68,71,68,72,68,73,69,72,70,72,71,72] : List Nat) (List.append lb_229_0 (List.append lb_229_1 lb_229_2))
private def lb_230_0 : List Nat := [76,68,37,55,91,55,91,67,70,99,107,71,48,55,91,55,91,76,66,72,65,76,66,71,72,71,72,55,103,55,91,75,66,99,122,107,71,48,55,91,55,91,58,91,76,66,72,65,76,66,71,72,71,72,99,122,108,68,37,55]
private def lb_230_1 : List Nat := [91,55,91,42,69,55,103,75,66,67,73,75,66,71,72,71,72,75,66,71,72,71,72]
private def lf_230 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,58,41,81,57,48,49,119,52,98,99,124] : List Nat) (List.append lb_230_0 lb_230_1)
private def lf_231 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,58,41,81,53,45,114,68,52,89,100,55,41,74,124] : List Nat) ([77,64,59,64,48,64,115,64,59,64,115,64,115,74,66,99,110,64,115,69,72,74,66,74,66,72,77,74,66,74,66] : List Nat)
private def lf_232 : LTree := LTree.leaf ([80,36,43,100,36,82,58,38,107,53,38,122,111,41,72,125,45,114,68,46,56,70,52,89,100,55,41,74,60,36,79,124] : List Nat) ([111,61,104,40,61,39,94,55,105,40,61,40,94,73,66,66,74,66,74] : List Nat)
private def lf_233 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,39,79,119,41,72,125,43,98,61,46,48,73,48,65,62,52,98,99,57,81,74,124] : List Nat) ([111,36,59,56,36,69,72,71,68,65,67,65,67] : List Nat)
private def lf_234 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,114,115,39,79,119,41,72,125,41,112,97,45,114,68,46,56,74,52,89,100,55,41,74,62,63,95,64,83,120,124] : List Nat) ([122,111,37,71,36,59,36,59,36,59,69,72,71,68,65,67,71,76] : List Nat)
private def lf_235 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,115,39,79,119,41,72,125,43,98,61,46,48,73,48,97,38,52,98,99,57,81,49,64,83,120,124] : List Nat) ([122,111,37,71,56,36,36,59,69,72,71,68,65,67,71,76] : List Nat)
private def lf_236 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,39,79,119,41,72,125,45,114,68,46,56,68,52,89,100,55,41,74,64,83,120,124] : List Nat) ([111,49,80,64,115,69,72,74,66,74,66,65,67] : List Nat)
private def lf_237 : LTree := LTree.leaf ([81,36,43,100,36,82,59,38,107,53,38,122,93,41,42,58,41,81,57,46,48,73,52,89,100,55,41,74,60,40,54,124] : List Nat) ([79,99,112,61,104,40,61,40,94,56,59,40,61,40,94,73,66,66,74,67,66,56,36,69,72,71,80,73,80,99,112,61,104,40,61,44,36,56,59,40,61,40,94,40,94,73,66,66,74,71,79] : List Nat)
private def lf_238 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,114,115,39,79,119,41,72,125,45,114,68,46,56,73,52,89,100,55,41,74,60,40,54,124] : List Nat) ([111,37,60,64,115,49,80,69,72,74,66,74,66,71,75] : List Nat)
private def lf_239 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,41,42,58,41,80,121,45,114,68,46,56,72,52,89,100,55,41,74,64,83,120,124] : List Nat) ([90,68,40,61,40,94,55,105,40,61,40,94,39,94,33,38,55,36,44,63,45,83,52,52,107,59,71,48,44] : List Nat)
private def lf_240 : LTree := LTree.leaf ([81,36,43,100,36,82,59,38,107,53,38,122,111,41,72,125,45,114,68,46,56,69,48,88,66,52,98,99,57,80,112,64,83,120,124] : List Nat) ([112,61,104,40,61,40,94,55,105,40,61,40,94,40,81,73,66,66,74,66,67] : List Nat)
private def lh_241_0 : List Nat := [79,36,43,100,36,82,76,38,114,115,41,42,58,41,81,57,46,48,73,52,89,100,55,41,74,124,65,67,65,69,65,72,65,73,65,74,66,67,66,68,66,69,66,70,66,74,67,68,67,69,67,70,67,72,67,73,67,74,68,69]
private def lh_241_1 : List Nat := [68,72,68,73,68,74,69,70,69,71,69,72,69,73,69,75,69,76,70,72,70,73,70,74,71,72,71,73,71,74,73,74,74,75,74,76]
private def lb_241_0 : List Nat := [77,64,59,64,48,64,115,99,90,75,99,90,68,40,61,39,94,55,105,40,61,40,94,70,48,91,48,91,48,91,64,115,64,48,70,90,76,55,91,55,115,67,71,56,36,55,103,55,91,55,91,55,115,56,37,99,33,38,50,36]
private def lb_241_1 : List Nat := [44,63,45,83,52,52,107,59,68,113,69,74,87,67,98,80,75,66,75,65,99,76,75,66,75,65,71,73,71,72,99,33,38,51,36,44,63,45,83,52,52,107,59,68,113,69,73,112,110,71,73,71,72,99,33,38,50,36,44,63]
private def lb_241_2 : List Nat := [45,83,52,52,107,59,68,113,71,72,63,91,55,91,55,115,58,91,55,91,55,115,99,35,38,93,72,65,72,71,71,72,66,74,64,59,64,115,64,115,74,66,99,90,75,99,90,76,55,91,99,35,38,94,67,71,56,36,55,103]
private def lb_241_3 : List Nat := [55,91,55,91,55,115,55,115,75,66,75,65,99,76,75,66,75,65,71,73,71,72,99,35,38,95,71,73,71,72,99,35,38,96,55,91,99,35,38,97,58,91,55,91,55,115,99,35,38,98,72,65,72,71,71,72,99,35,38,99]
private def lb_241_4 : List Nat := [74,66,74,66,99,90,75,99,35,38,100,55,91,40,94,58,91,55,91,55,115,55,115,99,90,76,68,37,55,91,99,35,38,101,67,70,56,36,55,103,55,91,55,91,55,115,55,115,75,66,75,65,99,108,75,66,75,65,75,66]
private def lb_241_5 : List Nat := [71,72,97,67,65,75,66,74,77,75,66,71,72,99,108,75,66,75,65,97,70,77,74,66,75,65,75,66,71,72,72,65,72,71,71,72,72,77]
private def lf_241 : LTree := LTree.leaf (List.append lh_241_0 lh_241_1) (List.append (List.append lb_241_0 (List.append lb_241_1 lb_241_2)) (List.append lb_241_3 (List.append lb_241_4 lb_241_5)))
private def lf_242 : LTree := LTree.leaf ([79,36,43,100,36,82,57,38,107,53,38,122,111,41,72,125,45,114,95,52,89,100,55,41,74,59,117,108,124] : List Nat) ([110,61,104,55,93,40,61,55,105,55,93,73,66,66,72,66,74] : List Nat)
private def lb_243_0 : List Nat := [67,36,114,99,33,38,38,36,44,63,47,100,56,52,106,112,99,68,39,72,99,35,38,40,40,71,40,61,68,90,69,42,71,57,115,42,71,99,35,38,41,42,69,42,58,42,58,69,35,38,44,74,61,105,99,35,38,90,61,103]
private def lb_243_1 : List Nat := [73,67,73,65,73,71,99,90,69,58,48,57,115,58,93,99,35,38,91,59,47,58,91,58,91,35,38,102,99,75,99,90,68,55,93,40,61,55,105,55,93,70,64,59,64,59,64,48,64,115,64,48,70,90,76,55,91,55,115,67]
private def lb_243_2 : List Nat := [71,56,36,55,103,55,91,55,91,56,37,99,33,38,57,36,44,63,45,83,52,52,107,59,66,88,120,98,79,75,66,75,65,99,76,75,66,75,65,71,73,71,72,99,33,38,58,36,44,63,45,83,52,52,107,59,66,88,120,73]
private def lb_243_3 : List Nat := [114,116,71,73,71,72,99,33,38,57,36,44,63,45,83,52,52,107,59,66,89,82,55,91,55,115,58,91,55,91,99,35,38,103,72,65,72,71,71,72,66,74]
private def lf_243 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,58,45,115,54,52,98,99,124,65,72,65,73,66,67,66,68,66,69,66,70,67,72,67,73,68,72,68,73,69,72,69,73,70,72,70,73,71,72,71,73,73,74] : List Nat) (List.append (List.append lb_243_0 lb_243_1) (List.append lb_243_2 lb_243_3))
private def lh_244_0 : List Nat := [80,36,43,100,36,82,76,38,114,115,41,42,58,41,80,121,43,113,94,46,56,46,52,89,100,55,41,75,124,65,67,65,69,65,72,65,73,65,74,65,75,66,67,66,68,66,69,66,70,66,74,66,75,67,68,67,69,67,70,67]
private def lh_244_1 : List Nat := [72,67,73,67,74,68,69,68,70,68,71,68,72,68,73,68,74,68,76,69,70,69,71,69,72,69,73,69,75,69,76,69,77,70,72,70,73,70,74,71,72,71,73,71,74,73,74,74,75,74,76,74,77]
private def lb_244_0 : List Nat := [78,64,59,64,48,64,115,99,70,48,91,48,91,48,91,64,115,64,48,70,90,76,55,91,55,115,67,71,56,36,55,103,55,91,56,37,55,91,55,115,99,33,38,50,36,44,63,45,83,52,52,107,59,64,72,116,74,87,67,98]
private def lb_244_1 : List Nat := [80,75,66,75,65,99,76,75,66,75,65,71,73,71,72,99,33,38,51,36,44,63,45,83,52,52,107,59,64,72,116,73,112,110,71,73,71,72,99,33,38,50,36,44,63,45,83,52,52,107,59,64,72,118,72,63,91,64,59,64]
private def lb_244_2 : List Nat := [48,64,115,64,48,74,66,99,90,76,55,91,99,33,38,52,36,44,63,45,83,52,52,107,59,64,72,116,67,71,56,36,55,103,55,91,56,37,55,91,55,115,55,115,75,66,75,65,99,76,75,66,75,65,71,73,71,72,99,33]
private def lb_244_3 : List Nat := [38,53,36,44,63,45,83,52,52,107,59,64,72,116,73,114,116,71,73,71,72,99,33,38,54,36,44,63,45,83,52,52,107,59,64,72,116,74,87,67,74,66,74,66,99,33,38,55,36,44,63,45,83,52,52,107,59,64,72,116]
private def lf_244 : LTree := LTree.leaf (List.append lh_244_0 lh_244_1) (List.append (List.append lb_244_0 lb_244_1) (List.append lb_244_2 lb_244_3))
private def lb_245_0 : List Nat := [90,68,55,93,55,104,99,35,38,82,61,103,61,103,40,61,40,61,80,67,71,67,60,36,114,99,122,112,67,60,37,38,68,38,68,38,37,47,37,47,75,66,73,71,65,72,65,73,37,38,36,116,68,38,68,38,37,47,37,47]
private def lb_245_1 : List Nat := [99,122,112,67,60,36,114,37,38,36,116,68,38,68,38,37,47,37,47,75,66,66,73,65,72,65,73,75,66,99,122,112,67,60,36,114,45,80,37,38,68,38,68,38,37,47,37,47,68,73,75,66,65,72,65,73,65,72,65,73]
private def lf_245 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,41,42,59,41,88,93,45,114,69,46,64,40,52,89,100,55,46,63,124] : List Nat) (List.append lb_245_0 lb_245_1)
private def lb_246_0 : List Nat := [76,61,37,61,104,46,58,99,74,40,83,40,80,40,69,39,81,66,75,73,65,66,76,99,77,64,59,64,48,64,115,64,115,64,59,64,48,64,48,74,66,99,110,56,36,69,72,73,76,65,76,65,75,74,66,74,66,72,71,66]
private def lb_246_1 : List Nat := [71,45,80,46,69,73,66,99,109,68,48,56,36,75,65,75,65,75,66,75,72,68,66,73,72,99,109,70,81,70,70,70,70,71,59,70,70,70,70,70,81,76,73,76,68,75,65,75,66,75,72]
private def lf_246 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,84,45,114,94,52,89,100,55,41,100,124] : List Nat) (List.append lb_246_0 lb_246_1)
private def lb_247_0 : List Nat := [75,99,67,36,114,99,33,38,37,36,44,63,47,100,56,52,106,112,37,37,68,55,93,99,33,38,47,36,44,63,45,83,52,52,107,59,55,105,90,74,39,81,39,69,99,33,38,48,36,44,63,45,83,52,52,107,59,65,80,75]
private def lb_247_1 : List Nat := [40,69,40,70,66,75,66,68,66,67,99,90,69,59,47,58,58,58,47,99,33,38,49,36,44,63,45,83,52,52,107,59,64,76,59,59,47,58,91,58,91,57,114,35,38,105,99,70,64,59,64,59,64,48,64,115,64,48,70,90]
private def lb_247_2 : List Nat := [76,55,91,55,115,67,71,56,36,55,103,55,91,56,37,55,91,99,33,38,57,36,44,63,45,83,52,52,107,59,64,72,116,98,79,75,66,75,65,99,76,75,66,75,65,71,73,71,72,99,33,38,58,36,44,63,45,83,52,52]
private def lb_247_3 : List Nat := [107,59,64,72,116,73,114,116,71,73,71,72,99,33,38,57,36,44,63,45,83,52,52,107,59,64,73,78,36,114,99,67,36,114,37,36,37,37,67,69,59,47,58,93,58,58,58,59,58,91,58,91,69,35,38,106,72,65,72,71]
private def lb_247_4 : List Nat := [65,72,99,35,38,107]
private def lf_247 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,84,45,115,54,52,98,99,124,65,72,65,73,66,67,66,68,66,69,66,70,67,72,67,73,68,72,68,73,69,72,69,73,70,72,70,73,71,72,71,73,73,74] : List Nat) (List.append (List.append lb_247_0 lb_247_1) (List.append lb_247_2 (List.append lb_247_3 lb_247_4)))
private def lf_248 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,110,45,122,39,48,49,119,52,98,99,59,102,75,124] : List Nat) ([108,64,60,64,49,64,116,64,60,74,66,69,72,74,66,74,66,75,72] : List Nat)
private def lb_249_0 : List Nat := [76,65,47,64,49,64,116,65,47,99,90,67,37,36,37,36,37,58,37,36,37,36,90,67,37,36,37,36,37,58,37,36,37,36,90,69,51,104,51,104,51,104,51,104,58,91,58,91,79,65,48,65,48,64,49,64,116,65,48,67]
private def lb_249_1 : List Nat := [71,65,49,64,116,64,116,74,66,74,76,74,66,74,66,99,122,111,65,48,65,48,64,49,64,116,65,48,64,116,64,116,74,66,74,76,74,66,74,66,74,73,74,73,74,66,74,75,74,66,74,66,73,72]
private def lf_249 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,110,45,122,63,48,65,62,52,98,99,59,102,75,124] : List Nat) (List.append lb_249_0 lb_249_1)
private def lf_250 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,110,45,122,63,52,89,100,55,46,63,124] : List Nat) ([75,64,49,64,116,74,66,74,66,74,66,99,35,38,109,99,35,38,110] : List Nat)
private def lf_251 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,110,45,122,39,48,72,123,52,98,99,57,73,48,124] : List Nat) ([108,64,59,64,48,64,115,65,70,64,59,74,66,69,73,74,66,74,66,72,75] : List Nat)
private def lb_252_0 : List Nat := [74,67,59,68,37,99,35,38,111,75,66,75,66,75,66,99,75,64,48,64,115,99,33,38,109,36,44,63,45,83,52,52,106,98,74,66,74,66,74,66,66,74,99,35,38,112,99,75,64,48,64,115,99,33,38,110,36,44,63,45]
private def lb_252_1 : List Nat := [83,52,52,106,98,74,66,74,66,74,66,99,33,38,112,36,44,63,45,83,52,52,106,99,63,56,100,66,74]
private def lf_252 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,115,41,42,110,45,122,115,52,98,99,124] : List Nat) (List.append lb_252_0 lb_252_1)
private def lf_253 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,57,41,73,85,48,57,41,48,72,123,52,98,99,62,44,112,124] : List Nat) ([122,108,68,47,68,47,67,69,68,49,68,47,67,58,67,69,75,71,75,71,75,66,75,71,75,72] : List Nat)
private def lb_254_0 : List Nat := [90,67,36,114,37,36,99,76,68,47,68,47,67,69,68,49,68,47,67,58,67,69,99,122,108,68,47,67,69,68,49,75,71,75,71,75,71,75,72,99,35,38,114,75,71,75,71,75,66,75,71,75,72,99,33,38,114,36,44,63]
private def lb_254_1 : List Nat := [45,83,51,54,123,39,67,105,51,37,58,37,58,78,64,116,55,103,64,60,99,122,110,64,116,55,91,56,37,56,37,74,66,72,65,74,66,71,72,71,73,55,103,55,91,56,37,56,37,74,66,99,122,110,64,116,55,103,55,103]
private def lb_254_2 : List Nat := [55,91,56,37,56,37,74,66,66,72,74,66,71,72,71,73,99,122,110,64,116,55,103,42,69,55,91,56,37,56,37,74,66,67,72,74,66,71,72,71,73,74,66,71,72,71,73]
private def lf_254 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,115,41,42,57,45,114,93,48,64,103,52,89,100,55,46,63,124] : List Nat) (List.append lb_254_0 (List.append lb_254_1 lb_254_2))
private def lb_255_0 : List Nat := [76,58,93,55,93,55,104,99,90,67,36,114,37,36,37,58,37,47,90,67,36,114,37,36,37,58,37,47,90,69,57,115,58,93,59,58,59,59,70,80,58,93,58,91,58,91,79,64,59,65,49,64,48,64,115,65,48,64,59,64]
private def lb_255_1 : List Nat := [60,99,122,111,64,48,64,115,65,48,64,59,64,115,64,115,74,66,74,65,74,66,74,66,74,73,64,48,64,115,64,115,74,66,74,65,74,66,74,66,99,122,111,64,59,65,49,64,48,64,115,65,48,64,59,64,60,64,48,64]
private def lb_255_2 : List Nat := [115,64,115,74,66,74,65,74,66,74,66,74,73,74,73,72,66,72,65,66,73]
private def lf_255 : LTree := LTree.leaf ([77,36,43,100,36,82,55,38,107,53,38,122,111,45,114,93,52,89,100,55,41,73,124] : List Nat) (List.append lb_255_0 (List.append lb_255_1 lb_255_2))
private def lf_256 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,41,42,60,41,97,89,46,40,103,48,57,90,52,98,99,55,72,49,59,102,75,124] : List Nat) ([122,111,64,48,64,115,64,115,64,115,74,66,74,66,74,66,66,74,74,73] : List Nat)
private def lb_257_0 : List Nat := [76,64,59,64,48,64,115,65,48,64,59,99,90,67,37,47,37,36,37,58,37,47,37,36,90,67,37,47,37,36,37,58,37,47,37,36,90,69,70,82,57,115,58,93,70,82,58,91,58,91,79,64,59,65,49,64,48,64,115,65]
private def lb_257_1 : List Nat := [48,64,59,99,35,38,117,64,115,64,115,74,66,74,75,74,66,74,66,99,122,111,64,59,65,49,64,48,64,115,65,48,64,59,49,70,64,115,64,115,74,66,74,75,74,66,74,66,74,73,74,73,74,66,99,109,49,80,69,72]
private def lb_257_2 : List Nat := [74,66,74,66,74,73,74,66,74,66,74,73]
private def lf_257 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,114,115,41,42,110,46,41,36,52,89,100,55,41,73,124] : List Nat) (List.append lb_257_0 (List.append lb_257_1 lb_257_2))
private def lb_258_0 : List Nat := [79,67,70,99,122,107,70,81,70,81,80,91,80,91,80,80,80,80,76,72,79,65,79,71,79,72,66,74,67,59,68,37,68,48,67,70,99,90,75,70,81,70,81,59,61,99,33,38,117,36,44,63,47,100,56,52,106,98,64,73]
private def lb_258_1 : List Nat := [37,80,81,80,81,76,72,79,66,79,66,99,122,108,67,70,67,59,68,37,68,48,67,70,80,59,68,37,68,37,75,66,69,75,75,66,75,66,72,73,66,74,70,81,68,48,68,37,68,37,75,66,76,72,75,66,75,66,75,72]
private def lb_258_2 : List Nat := [99,111,75,66,76,72,75,66,75,66,75,72]
private def lf_258 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,114,115,41,42,60,41,97,89,48,57,41,48,88,66,52,98,99,57,77,100,124] : List Nat) (List.append lb_258_0 (List.append lb_258_1 lb_258_2))
private def lb_259_0 : List Nat := [73,99,33,37,73,36,44,63,47,100,56,52,103,116,99,35,38,104,99,35,38,108,99,35,38,113,99,74,99,70,61,59,61,37,61,104,61,58,62,47,61,103,70,35,38,115,99,67,36,114,37,36,36,115,67,70,62,47,61,104]
private def lb_259_1 : List Nat := [61,69,61,70,61,36,61,103,61,103,70,33,38,106,36,44,63,47,100,56,52,106,98,64,73,37,99,33,38,111,36,44,63,47,100,55,54,123,53,99,35,38,116,73,65,73,71,99,35,38,118,99,90,67,36,114,37,36,39,106]
private def lb_259_2 : List Nat := [40,82,36,114,90,67,36,114,37,36,39,106,40,82,36,114,70,64,59,61,104,64,59,61,103,61,103,35,38,119]
private def lf_259 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,114,115,41,42,110,52,89,100,124,65,72,66,67,66,68,66,69,66,70,67,72,68,72,69,72,70,72,71,72] : List Nat) (List.append lb_259_0 (List.append lb_259_1 lb_259_2))
private def lh_260_0 : List Nat := [80,36,43,100,36,82,76,38,114,116,41,42,56,41,73,58,43,113,96,46,56,46,52,89,100,57,73,75,124,65,67,65,69,65,72,65,73,65,74,65,76,66,67,66,68,66,69,66,70,66,73,66,76,67,68,67,69,67,70,67]
private def lh_260_1 : List Nat := [72,67,74,67,76,68,69,68,70,68,71,68,72,68,74,68,75,68,76,69,70,69,71,69,72,69,73,69,74,69,75,69,77,70,72,70,74,70,76,71,72,71,74,71,76,72,76,73,74,73,76,74,75,75,76,76,77]
private def lb_260_0 : List Nat := [78,70,81,70,70,71,48,99,70,48,91,48,91,48,91,71,48,70,70,70,90,75,55,114,56,48,61,49,55,114,55,103,55,91,55,104,55,114,56,48,99,33,38,50,36,44,63,45,83,51,57,50,43,64,72,116,74,87,67,98]
private def lb_260_1 : List Nat := [80,73,66,73,65,99,75,73,66,73,65,71,72,71,74,99,33,38,51,36,44,63,45,83,51,57,50,43,64,72,116,73,112,110,71,72,71,74,99,33,38,50,36,44,63,45,83,51,57,50,43,64,72,118,72,63,91,70,81,70]
private def lb_260_2 : List Nat := [70,71,48,70,70,76,66,99,90,75,55,114,99,33,38,52,36,44,63,45,83,51,57,50,43,64,72,116,61,49,55,114,55,103,55,91,55,104,55,114,56,48,56,48,73,66,73,65,99,75,73,66,73,65,71,72,71,74,99,33]
private def lb_260_3 : List Nat := [38,53,36,44,63,45,83,51,57,50,43,64,72,116,73,114,116,71,72,71,74,99,33,38,54,36,44,63,45,83,51,57,50,43,64,72,116,74,87,67,76,66,76,66,99,33,38,55,36,44,63,45,83,51,57,50,43,64,72,116]
private def lf_260 : LTree := LTree.leaf (List.append lh_260_0 lh_260_1) (List.append (List.append lb_260_0 lb_260_1) (List.append lb_260_2 lb_260_3))
private def lb_261_0 : List Nat := [74,99,33,37,62,36,44,63,45,83,53,52,90,106,98,69,55,103,71,68,65,67,99,68,55,115,99,33,38,47,36,44,63,45,83,51,57,50,43,55,94,90,76,39,81,39,69,99,33,38,48,36,44,63,45,83,51,57,50,43]
private def lb_261_1 : List Nat := [65,80,75,40,47,40,48,66,73,66,68,66,67,99,90,69,65,47,64,80,64,69,99,33,38,49,36,44,63,45,83,51,57,50,43,64,76,59,65,47,64,114,64,114,64,47,35,38,121,99,70,70,81,70,81,70,70,71,48,70]
private def lb_261_2 : List Nat := [70,70,90,75,55,114,56,48,61,49,55,114,55,103,55,91,55,104,55,114,99,33,38,57,36,44,63,45,83,51,57,50,43,64,72,116,98,79,73,66,73,65,99,75,73,66,73,65,71,72,71,74,99,33,38,58,36,44,63,45]
private def lb_261_3 : List Nat := [83,51,57,50,43,64,72,116,73,114,116,71,72,71,74,99,33,38,57,36,44,63,45,83,51,57,50,43,64,73,78,98,69]
private def lf_261 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,116,41,42,56,41,73,58,52,89,100,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,73,67,68,67,69,67,70,67,72,67,74,68,72,69,72,70,72,71,72] : List Nat) (List.append (List.append lb_261_0 lb_261_1) (List.append lb_261_2 lb_261_3))
private def lb_262_0 : List Nat := [73,99,35,38,122,99,74,99,33,37,63,36,44,63,47,100,57,52,90,106,99,90,68,39,72,99,33,38,40,36,44,63,45,83,51,57,50,57,40,71,40,50,68,90,69,42,71,57,116,42,71,99,33,38,41,36,44,63,45,83]
private def lb_262_1 : List Nat := [51,57,50,43,65,80,75,42,69,42,58,42,58,69,33,38,44,36,44,63,45,83,51,57,50,43,64,73,37,99,90,68,39,72,99,33,38,40,36,44,63,45,83,51,57,50,83,40,82,40,82,40,50,68,90,69,42,72,57,116]
private def lb_262_2 : List Nat := [42,72,99,33,38,41,36,44,63,45,83,51,57,50,70,67,105,51,42,69,42,58,42,58,69,33,38,44,36,44,63,45,83,51,57,50,70,66,105,100,73,71,65,67,99,75,61,105,55,114,61,49,55,114,55,91,73,66,99,33]
private def lb_262_3 : List Nat := [38,59,36,44,63,47,100,55,57,50,43,65,80,75,99,33,38,60,36,44,63,47,100,55,57,50,43,65,80,75,73,66,71,72,71,74,98,69,64,114,99,74,99,33,37,64,36,44,63,45,83,53,52,90,91,98,69,55,103,71]
private def lb_262_4 : List Nat := [76,72,76,99,90,75,61,104,55,114,99,33,38,61,36,44,63,45,83,51,57,50,44,63,56,100,61,48,55,114,55,103,55,91,73,66,73,65,99,75,73,66,73,65,73,66,71,74,99,33,38,62,36,44,63,45,83,51,57,50]
private def lb_262_5 : List Nat := [44,62,49,61,73,66,71,74,99,33,38,63,36,44,63,45,83,51,57,50,44,62,52,83,98,69,74,65,74,71,99,74,37,38,99,33,37,65,36,44,63,47,100,57,52,90,91,99,33,38,45,36,44,63,45,83,51,57,50,43]
private def lb_262_6 : List Nat := [99,33,38,45,36,44,63,45,83,51,57,50,96,73,71,71,73,99,33,38,64,36,44,63,47,100,55,57,50,44,63,56,100,98,69]
private def lf_262 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,116,41,42,56,41,74,74,52,103,116,124,65,67,65,72,66,67,66,68,66,69,66,70,67,68,67,69,67,70,67,72,67,74,68,72,69,72,70,72,71,72] : List Nat) (List.append (List.append lb_262_0 (List.append lb_262_1 lb_262_2)) (List.append (List.append lb_262_3 lb_262_4) (List.append lb_262_5 lb_262_6)))
private def lf_263 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,48,41,42,56,45,114,91,52,89,100,124] : List Nat) ([73,48,93,69,72,99,107,48,93,55,91,69,72,67,74,73,66,71,72,99,107,43,47,37,47,36,116,36,58,67,74,67,66,65,71,65,72,71,72] : List Nat)
private def lb_264_0 : List Nat := [74,99,33,37,57,36,44,63,45,83,53,52,96,55,42,71,99,35,38,125,67,72,67,66,66,71,99,73,48,93,55,115,69,72,99,108,48,93,55,115,55,91,69,72,67,74,73,66,73,74,99,108,43,47,37,47,37,47,36,58]
private def lb_264_1 : List Nat := [36,116,67,74,67,66,65,71,67,74,99,107,71,48,71,48,58,91,70,81,70,115,58,47,76,67,76,67,72,65,69,71,69,73]
private def lf_264 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,48,41,42,56,45,115,54,52,103,116,124] : List Nat) (List.append lb_264_0 lb_264_1)
private def lf_265 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,49,41,42,56,41,73,85,48,42,58,52,99,36,124] : List Nat) ([107,51,104,55,91,51,104,70,72,72,67,72,65,73,66] : List Nat)
private def lb_266_0 : List Nat := [74,99,33,37,59,36,44,63,45,83,53,52,96,55,61,47,99,33,38,125,36,44,63,47,100,55,55,38,91,99,70,61,104,55,91,61,49,55,91,75,42,71,99,107,37,38,37,38,67,74,67,66,71,73,72,73,99,107,61,104]
private def lb_266_1 : List Nat := [55,91,73,66,67,74,73,66,71,72,42,71,43,48,99,33,39,36,36,44,63,47,100,55,55,46,63,42,70,67,72,67,74,67,66,67,72,99,122,107,42,71,52,103,42,71,43,48,51,91,42,70,67,72,67,74,67,66,67,72]
private def lb_266_2 : List Nat := [73,71,99,73,67,70,99,35,39,37,75,72,99,107,61,104,55,91,58,91,70,81,73,66,72,67,72,65,73,66,99,107,55,104,55,91,58,91,61,38,73,66,73,68,72,65,73,66,71,72,73,71,99,73,99,107,64,70,64,48]
private def lb_266_3 : List Nat := [64,115,64,115,64,81,74,66,72,67,74,66,74,66,74,73,99,107,64,70,64,48,64,115,64,115,64,104,74,66,72,67,74,66,74,66,74,73,99,107,64,70,64,48,64,115,64,115,65,81,64,115,74,66,72,67,74,66,74,66]
private def lb_266_4 : List Nat := [74,73,99,107,64,70,64,48,64,115,64,115,65,81,64,115,74,66,72,67,74,66,74,66,74,73,99,107,64,70,64,48,64,115,64,115,58,59,64,48,74,66,72,67,74,66,74,66,74,73,71,72,66,71]
private def lf_266 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,49,41,42,56,45,115,54,52,103,116,124] : List Nat) (List.append (List.append lb_266_0 lb_266_1) (List.append lb_266_2 (List.append lb_266_3 lb_266_4)))
private def lf_267 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,57,90,45,114,91,52,89,100,55,46,63,124] : List Nat) ([90,75,61,104,55,91,55,91,73,66,99,108,55,94,55,94,73,71,67,66,67,72,67,72,73,66,71,72,71,72] : List Nat)
private def lb_268_0 : List Nat := [75,61,104,55,91,55,91,99,73,99,122,107,55,91,55,91,55,103,71,72,71,72,71,72,67,70,99,122,107,55,91,55,91,55,103,73,66,71,72,71,72,66,71,75,66,71,72,71,72,99,35,39,39,99,107,73,66,72,67,72]
private def lb_268_1 : List Nat := [65,73,66,73,66,99,73,68,37,99,122,107,61,104,55,91,55,91,55,91,73,66,66,74,73,66,71,72,71,72,75,66,99,122,107,61,104,55,91,55,91,40,48,73,66,66,73,73,66,71,72,71,72,75,66,71,72,71,72,99]
private def lb_268_2 : List Nat := [73,99,122,107,55,91,55,91,55,103,73,66,73,65,71,72,71,72,71,72,99,122,107,61,104,55,91,55,91,73,66,67,74,73,66,71,72,71,72,99,122,107,61,104,55,91,55,91,55,103,73,66,73,65,73,66,71,72,71,72]
private def lb_268_3 : List Nat := [99,122,107,61,104,55,91,55,91,42,69,73,66,67,73,73,66,71,72,71,72,99,122,107,55,104,55,91,55,91,42,69,73,66,73,68,73,66,71,72,71,72,71,72,71,72,73,66,71,72,71,72]
private def lf_268 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,57,90,45,114,91,52,89,100,124] : List Nat) (List.append (List.append lb_268_0 lb_268_1) (List.append lb_268_2 lb_268_3))
private def lf_269 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,118,41,42,56,41,73,85,48,72,123,52,98,98,59,97,113,124] : List Nat) ([108,37,38,37,38,58,49,67,74,67,66,71,73,71,75] : List Nat)
private def lf_270 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,57,90,41,81,57,48,72,123,52,98,98,59,97,113,124] : List Nat) ([76,61,104,55,91,73,66,67,74,73,66,71,72,99,77,77,70,77,70,77,70,77,93,77,70,77,93,78,67,78,67,67,66,67,72,99,110,74,59,74,59,74,59,74,81,74,59,74,81,77,67,77,67,67,66,67,72,67,77] : List Nat)
private def lb_271_0 : List Nat := [75,61,104,55,91,99,90,75,61,104,55,91,61,49,55,91,73,66,99,108,37,38,58,49,37,38,67,74,67,66,71,73,99,108,61,104,55,91,73,66,67,74,73,66,71,72,73,66,71,72,99,108,68,47,68,69,67,69,68,47]
private def lb_271_1 : List Nat := [67,58,67,69,75,71,75,71,75,71,75,73,61,49,55,91,73,66,99,75,73,66,66,74,73,66,71,72,99,35,39,41,99,75,73,66,67,74,73,66,71,72,99,35,39,42,73,66,71,72,99,75,73,66,99,33,39,41,36,44]
private def lb_271_2 : List Nat := [63,45,83,51,54,123,40,63,56,100,99,33,39,42,36,44,63,45,83,51,54,123,40,63,56,100,73,66,71,72]
private def lf_271 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,57,90,45,115,54,52,98,98,124] : List Nat) (List.append lb_271_0 (List.append lb_271_1 lb_271_2))
private def lf_272 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,57,90,45,114,93,52,89,100,57,70,39,124] : List Nat) ([73,67,71,75,72,99,108,61,104,55,91,73,66,67,74,73,66,71,72,73,74,99,108,43,49,37,47,36,116,36,58,36,58,67,74,67,66,65,72,65,67,71,72,66,67] : List Nat)
private def lf_273 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,57,90,43,58,114,50,81,66,52,99,36,124] : List Nat) ([105,67,71,67,59,75,72,66,71,75,66,71,72,71,65] : List Nat)
private def lf_274 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,57,90,43,105,99,45,82,89,50,81,66,52,99,36,124] : List Nat) ([122,105,67,71,55,115,67,59,67,59,75,72,66,71,75,66,71,72,71,74] : List Nat)
private def lf_275 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,115,50,41,57,90,43,105,99,45,114,69,46,64,38,50,81,66,52,99,36,66,108,96,124] : List Nat) ([122,110,64,70,64,70,64,48,64,115,64,71,64,70,64,115,64,48,64,48,74,66,74,67,74,66,74,66,74,67] : List Nat)
private def lf_276 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,115,50,41,57,90,43,105,99,45,114,69,46,64,45,50,81,66,52,98,104,57,66,68,124] : List Nat) ([122,110,64,70,64,70,64,48,64,115,65,49,64,70,64,115,64,48,64,48,64,71,74,66,74,67,74,66,74,66,74,73] : List Nat)
private def lb_277_0 : List Nat := [90,73,67,71,99,78,64,70,64,70,64,48,64,115,64,71,64,70,64,115,99,122,110,64,70,64,115,64,71,64,48,64,48,74,66,74,67,74,66,74,66,74,67,64,48,64,48,99,35,39,47,74,66,74,67,74,66,74,66,99]
private def lb_277_1 : List Nat := [33,39,47,36,44,63,45,83,51,54,123,39,64,73,63,74,67,67,59,67,59,55,115,55,115,75,72,66,71,75,66,71,72,99,90,78,64,70,64,70,64,48,64,115,65,49,64,70,64,115,99,122,110,64,70,64,115,65,49,64]
private def lb_277_2 : List Nat := [48,64,48,64,71,74,66,74,67,74,66,74,66,74,73,64,48,64,48,99,35,39,48,64,71,74,66,74,67,74,66,74,66,99,33,39,48,36,44,63,45,83,51,54,123,39,64,73,79,74,73]
private def lf_277 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,115,50,41,57,90,43,105,99,45,114,69,46,64,66,52,89,100,57,70,39,124] : List Nat) (List.append lb_277_0 (List.append lb_277_1 lb_277_2))
private def lb_278_0 : List Nat := [73,67,70,40,70,75,72,99,109,61,104,55,91,62,59,73,66,67,74,73,66,71,72,72,75,99,109,43,49,37,47,36,116,37,60,36,58,36,58,67,74,67,66,65,72,72,75,71,72,99,108,74,59,74,59,73,93,74,59,42]
private def lb_278_1 : List Nat := [69,43,47,77,67,77,67,67,66,77,72,74,73]
private def lf_278 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,41,57,90,45,114,94,52,89,100,57,65,75,124] : List Nat) (List.append lb_278_0 lb_278_1)
private def lf_279 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,41,57,90,45,90,61,46,41,37,52,89,100,57,77,100,124] : List Nat) ([122,105,64,58,55,115,39,91,64,116,74,71,74,69,74,71,71,72,71,74] : List Nat)
private def lf_280 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,115,50,41,57,90,45,114,67,46,48,98,48,80,48,52,89,100,55,41,73,124] : List Nat) ([90,75,61,104,55,91,55,115,55,91,55,115,62,70,62,70,73,66,99,112,55,94,43,70,55,94,43,70,59,60,59,60,73,71,67,66,67,72,72,69,73,66,71,72,73,74] : List Nat)
private def lf_281 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,114,122,41,42,56,41,73,40,45,114,67,46,48,98,48,80,48,52,89,100,57,73,51,60,51,112,124] : List Nat) ([112,55,94,43,70,86,36,55,94,43,70,59,60,59,60,81,71,67,66,67,72,72,69] : List Nat)
private def lf_282 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,115,50,41,57,90,41,112,122,46,40,101,48,64,104,48,88,66,52,99,37,60,44,51,124] : List Nat) ([90,75,61,104,55,91,55,115,42,69,55,91,55,115,62,70,62,70,73,66,99,33,39,53,36,44,63,45,83,51,54,123,39,64,72,117,72,63,91,73,66,71,72,73,74] : List Nat)
private def lf_283 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,41,57,90,43,58,114,46,41,63,52,89,100,57,77,100,124] : List Nat) ([122,105,64,114,64,49,40,80,64,114,74,76,74,76,74,71,71,72,71,65] : List Nat)
private def lb_284_0 : List Nat := [90,69,58,93,99,122,105,64,114,55,115,40,80,64,114,64,49,64,49,74,76,74,76,74,71,71,72,71,74,58,91,57,114,57,114,79,64,70,64,70,64,48,64,115,99,122,105,64,114,55,61,40,80,64,114,64,49,64,49,55]
private def lb_284_1 : List Nat := [115,74,76,74,76,74,71,71,72,71,69,64,115,64,115,64,48,64,48,74,66,74,71,74,66,74,66,99,90,73,64,114,99,122,111,64,70,64,70,64,48,64,115,64,71,64,115,64,115,64,48,64,48,74,66,74,71,74,66,74]
private def lb_284_2 : List Nat := [66,76,67,40,80,64,114,64,49,64,49,55,115,55,115,74,76,74,76,74,71,71,72,99,122,111,64,70,64,70,64,48,64,115,71,70,64,115,64,115,64,48,64,48,64,71,74,66,74,71,74,66,74,66,74,73,99,122,105,64]
private def lb_284_3 : List Nat := [114,56,83,40,80,64,114,64,49,64,49,55,115,55,61,74,76,74,76,74,71,71,72,74,79]
private def lf_284 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,115,50,41,57,90,43,113,71,45,114,67,50,89,38,52,99,37,124] : List Nat) (List.append (List.append lb_284_0 lb_284_1) (List.append lb_284_2 lb_284_3))
private def lb_285_0 : List Nat := [90,69,58,93,64,48,58,93,99,122,105,64,58,56,50,39,91,64,116,55,115,74,71,74,69,74,71,71,72,71,76,58,91,77,48,91,64,70,48,91,48,91,48,91,64,115,49,80,69,72,99,78,64,70,64,70,64,48,64,115]
private def lb_285_1 : List Nat := [65,115,65,116,64,115,64,115,99,90,78,64,70,64,48,64,115,64,115,64,115,74,66,74,66,74,66,66,74,99,112,74,70,74,70,74,60,74,71,74,70,74,38,74,93,74,60,77,66,77,74,77,66,77,66,69,76,74,66,74]
private def lb_285_2 : List Nat := [77,74,66,74,66,99,122,110,64,70,64,70,64,48,64,115,65,115,65,116,64,115,64,115,49,70,74,66,74,77,74,66,74,66,69,76,99,110,74,66,74,77,74,66,74,66,70,76,69,72,74,66,99,78,64,70,64,70,64,48]
private def lb_285_3 : List Nat := [64,115,99,122,110,64,70,64,70,64,48,64,115,70,81,64,115,64,115,74,66,77,74,74,66,74,66,79,76,74,77,70,81,64,115,64,115,99,122,110,64,70,64,70,64,48,64,115,70,81,64,115,64,115,74,66,77,74,74,66]
private def lb_285_4 : List Nat := [74,66,70,76,74,66,99,122,110,64,70,64,48,64,115,40,82,64,115,64,115,40,82,74,66,74,66,74,66,66,74,74,77,74,66,74,66,99,122,110,64,70,64,70,64,48,64,115,50,36,70,81,64,115,64,115,50,36,74,66]
private def lb_285_5 : List Nat := [69,74,74,66,74,66,74,77,74,77]
private def lf_285 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,57,90,45,114,67,48,72,123,52,99,37,62,44,112,124] : List Nat) (List.append (List.append lb_285_0 (List.append lb_285_1 lb_285_2)) (List.append lb_285_3 (List.append lb_285_4 lb_285_5)))
private def lh_286_0 : List Nat := [77,36,43,100,36,82,76,38,115,50,41,57,90,45,114,67,52,89,100,57,77,100,124,65,67,65,72,65,74,66,67,66,68,66,69,66,70,66,74,67,68,67,69,67,70,67,72,67,74,68,72,68,74,69,72,70,72,70,74,71]
private def lh_286_1 : List Nat := [72,71,74,73,74,74,75]
private def lb_286_0 : List Nat := [76,64,70,64,48,64,115,99,90,69,58,93,64,48,58,93,99,35,39,51,58,91,90,70,48,91,64,70,48,91,48,91,48,91,64,115,49,80,90,70,48,91,64,70,48,91,48,91,48,91,64,115,49,80,75,61,104,99,107,55]
private def lb_286_1 : List Nat := [91,55,115,62,70,62,70,73,66,71,72,73,74,99,35,39,52,55,91,55,115,62,70,62,70,73,66,99,75,73,66,99,35,39,53,73,66,71,72,73,74,99,35,39,54,73,66,71,72,73,74,99,90,68,55,115,99,35,39,55]
private def lb_286_2 : List Nat := [40,59,40,48,55,104,68,35,39,56,64,115,74,66,72,67,74,66,74,66,99,35,39,57]
private def lf_286 : LTree := LTree.leaf (List.append lh_286_0 lh_286_1) (List.append lb_286_0 (List.append lb_286_1 lb_286_2))
private def lf_287 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,119,41,42,56,41,73,85,48,65,62,52,98,99,57,73,48,124] : List Nat) ([109,55,94,43,70,55,94,73,71,67,66,67,72,73,74] : List Nat)
private def lf_288 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,41,57,90,45,114,94,52,89,100,55,41,73,124] : List Nat) ([90,75,61,104,55,91,55,115,55,91,73,66,99,35,39,59,73,66,71,72,73,74] : List Nat)
private def lb_289_0 : List Nat := [77,55,94,43,70,99,122,107,61,104,55,91,55,115,55,91,73,66,72,65,73,66,71,72,73,74,55,94,99,122,107,61,104,55,91,55,115,77,69,40,48,55,91,73,66,78,65,73,66,71,72,73,74,67,66,67,72,99,122,108]
private def lb_289_1 : List Nat := [76,115,76,93,77,70,77,81,59,47,76,115,77,70,59,48,78,66,72,67,78,66,78,66,72,77]
private def lf_289 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,119,41,42,56,41,73,85,48,65,62,52,99,37,59,110,47,124] : List Nat) (List.append lb_289_0 lb_289_1)
private def lf_290 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,57,90,41,88,90,45,114,94,52,89,100,57,73,48,124] : List Nat) ([122,107,55,91,55,115,55,103,55,91,73,66,73,65,71,72,71,72,73,74] : List Nat)
private def lf_291 : LTree := LTree.leaf ([79,36,43,100,36,82,57,38,107,53,41,42,56,41,73,36,45,114,94,52,89,100,55,64,77,59,110,47,124] : List Nat) ([122,107,61,104,55,91,55,115,55,103,55,91,73,66,73,65,73,66,71,72,73,74] : List Nat)
private def lf_292 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,115,50,41,57,90,41,88,69,45,114,94,52,89,100,55,64,77,59,110,47,124] : List Nat) ([122,107,61,104,55,91,55,115,42,69,55,91,73,66,67,73,73,66,71,72,73,74] : List Nat)
private def lf_293 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,115,50,41,57,90,41,88,96,45,114,94,52,89,100,55,64,77,59,110,47,124] : List Nat) ([122,107,55,104,55,91,55,115,42,69,55,91,73,66,73,68,73,66,71,72,73,74] : List Nat)
private def lf_294 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,115,50,41,57,90,41,88,118,48,64,104,52,89,100,55,64,77,59,110,47,124] : List Nat) ([90,75,61,104,55,91,55,104,42,69,55,91,73,66,99,111,55,94,37,38,73,80,55,94,43,47,77,71,67,66,67,72,71,73,73,66,71,72,73,74] : List Nat)
private def lb_295_0 : List Nat := [74,99,33,37,66,36,44,63,45,83,53,52,90,106,61,47,99,35,39,40,99,35,39,43,99,75,61,104,55,91,99,35,39,44,99,90,68,40,70,99,35,39,45,40,59,40,48,68,90,69,58,93,58,93,99,35,39,46,67,58]
private def lb_295_1 : List Nat := [58,91,57,114,57,114,69,35,39,49,73,66,72,67,72,65,73,66,99,35,39,50,73,71,99,76,61,104,55,91,99,33,39,44,36,44,63,45,83,51,54,123,79,99,90,68,40,81,99,33,39,45,36,44,63,45,83,51,54,123]
private def lb_295_2 : List Nat := [79,40,59,40,48,40,82,68,90,69,58,93,58,93,99,33,39,46,36,44,63,45,83,51,54,123,66,67,105,51,70,69,58,91,58,91,57,114,57,114,69,33,39,49,36,44,63,45,83,51,54,123,66,66,105,100,58,91,73,66]
private def lb_295_3 : List Nat := [72,67,72,65,73,66,99,33,39,50,36,44,63,45,83,51,54,123,66,73,71,99,35,39,58,99,75,61,104,55,91,55,115,99,107,55,91,73,66,71,72,73,74,99,35,39,60,55,91,73,66,99,35,39,61,99,73,99,35,39]
private def lb_295_4 : List Nat := [62,55,115,99,35,39,63,99,35,39,64,99,35,39,65,71,72,99,35,39,66,73,66,71,72,73,74]
private def lf_295 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,57,90,45,115,54,52,103,116,124,65,67,65,72,66,67,66,68,66,69,66,70,67,68,67,69,67,70,67,72,67,74,68,72,69,72,70,72,71,72] : List Nat) (List.append (List.append lb_295_0 lb_295_1) (List.append lb_295_2 (List.append lb_295_3 lb_295_4)))
private def lh_296_0 : List Nat := [80,36,43,100,36,82,76,38,114,116,41,42,56,41,88,90,43,98,63,46,56,46,52,89,100,57,73,75,124,65,67,65,69,65,72,65,73,65,74,65,76,66,67,66,68,66,69,66,70,66,73,66,76,67,68,67,69,67,70,67]
private def lh_296_1 : List Nat := [72,67,74,67,75,67,76,68,69,68,70,68,71,68,72,68,74,68,76,69,70,69,71,69,72,69,73,69,74,69,75,69,77,70,72,70,74,70,76,71,72,71,74,71,76,72,76,73,74,73,76,74,75,75,76,76,77]
private def lb_296_0 : List Nat := [78,70,81,70,70,71,48,99,70,48,91,48,91,48,91,70,70,71,48,70,90,75,61,49,37,47,37,69,37,49,37,38,36,116,37,36,37,47,37,69,99,33,38,69,36,44,63,45,83,51,57,50,43,64,72,116,74,87,67,98]
private def lb_296_1 : List Nat := [80,73,71,65,72,99,75,73,71,65,72,65,74,99,33,38,70,36,44,63,45,83,51,57,50,43,64,72,116,73,112,110,65,74,99,33,38,69,36,44,63,45,83,51,57,50,43,64,72,118,72,63,91,70,81,70,70,70,70,71]
private def lb_296_2 : List Nat := [48,76,66,99,90,75,61,49,37,47,99,33,38,71,36,44,63,45,83,51,57,50,43,64,72,116,37,49,37,91,37,91,37,36,37,47,37,69,37,69,73,71,65,72,99,75,73,71,65,72,65,74,99,33,38,72,36,44,63,45]
private def lb_296_3 : List Nat := [83,51,57,50,43,64,72,116,73,114,116,65,74,99,33,38,73,36,44,63,45,83,51,57,50,43,64,72,116,74,87,67,76,66,76,66,99,33,38,55,36,44,63,45,83,51,57,50,96,59,114,75]
private def lf_296 : LTree := LTree.leaf (List.append lh_296_0 lh_296_1) (List.append (List.append lb_296_0 lb_296_1) (List.append lb_296_2 lb_296_3))
private def lb_297_0 : List Nat := [74,99,33,38,68,36,44,63,45,83,51,57,50,57,98,69,37,38,71,68,65,67,99,67,37,47,99,33,38,37,36,44,63,47,100,55,57,50,83,36,115,90,76,39,81,39,69,99,33,38,48,36,44,63,45,83,51,57,50,96]
private def lb_297_1 : List Nat := [60,121,125,40,48,40,47,66,73,66,68,66,67,99,90,69,65,47,64,80,64,69,99,33,38,49,36,44,63,45,83,51,57,50,96,59,117,108,65,47,64,114,64,47,64,114,35,39,68,99,70,70,81,70,81,70,70,70,70,71]
private def lb_297_2 : List Nat := [48,70,90,75,61,49,37,47,37,69,37,49,37,38,36,116,37,36,37,47,99,33,38,75,36,44,63,45,83,51,57,50,43,64,72,116,98,79,73,71,65,72,99,75,73,71,65,72,65,74,99,33,38,76,36,44,63,45,83,51]
private def lb_297_3 : List Nat := [57,50,43,64,72,116,73,114,116,65,74,99,33,38,75,36,44,63,45,83,51,57,50,43,64,73,78,98,69]
private def lf_297 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,116,41,42,56,43,81,93,52,89,100,124,65,72,65,73,66,67,66,68,66,69,66,70,66,73,67,68,67,72,68,69,68,70,68,71,68,72,68,74,69,72,70,72,71,72] : List Nat) (List.append (List.append lb_297_0 lb_297_1) (List.append lb_297_2 lb_297_3))
private def lb_298_0 : List Nat := [73,99,35,39,69,99,74,99,33,38,78,36,44,63,45,83,51,57,50,57,99,90,67,36,114,99,33,38,79,36,44,63,45,83,51,57,50,57,37,58,37,36,67,90,69,45,82,58,94,99,33,38,80,36,44,63,45,83,51,57]
private def lb_298_1 : List Nat := [50,43,65,80,75,45,82,45,80,46,47,46,47,69,33,38,84,36,44,63,45,83,51,57,50,43,64,73,37,73,65,99,90,67,36,114,99,33,38,79,36,44,63,45,83,51,57,50,83,37,69,37,36,37,36,67,90,69,45,83]
private def lb_298_2 : List Nat := [58,94,99,33,38,80,36,44,63,45,83,51,57,50,70,67,105,51,45,83,45,80,46,47,46,47,69,33,38,84,36,44,63,45,83,51,57,50,70,66,105,100,71,68,99,75,61,49,61,38,37,47,37,49,36,116,99,33,38,85]
private def lb_298_3 : List Nat := [36,44,63,45,83,51,57,50,43,65,80,75,73,66,99,33,38,86,36,44,63,45,83,51,57,50,43,65,80,75,65,72,65,74,98,69,64,47,74,65,74,71,99,33,38,88,36,44,63,45,83,51,57,50,43,98,69]
private def lf_298 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,116,41,42,82,43,99,50,52,103,116,124,65,72,66,67,66,68,66,69,66,70,67,68,67,72,68,69,68,70,68,71,68,72,68,74,69,72,70,72,71,72] : List Nat) (List.append (List.append lb_298_0 lb_298_1) (List.append lb_298_2 lb_298_3))
private def lf_299 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,73,54,43,81,118,48,49,119,52,98,99,124] : List Nat) ([107,55,91,55,91,46,59,55,58,72,69,68,74,68,66,71,65,71,72] : List Nat)
private def lf_300 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,43,50,115,43,98,61,48,49,119,52,98,99,124] : List Nat) ([107,48,93,36,116,68,74,73,66,65,72] : List Nat)
private def lf_301 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,43,58,86,43,98,61,48,42,58,52,99,36,124] : List Nat) ([107,51,104,51,104,36,116,72,68,73,66,72,71] : List Nat)
private def lb_302_0 : List Nat := [73,99,67,36,115,75,55,91,55,104,99,122,107,55,91,55,104,55,103,71,72,71,72,71,65,99,122,107,55,91,73,66,73,65,71,72,71,65,55,103,73,66,73,65,99,122,107,55,91,55,104,55,103,73,66,73,65,71,72,71]
private def lb_302_1 : List Nat := [72,71,65,71,72,71,72,71,65,99,74,61,37,61,47,39,81,99,107,55,104,46,59,72,70,72,65,66,73,73,65,99,35,39,73,99,107,64,104,64,48,64,115,64,48,64,81,74,66,72,68,74,66,74,66,74,73,66,68,99]
private def lb_302_2 : List Nat := [67,37,36,37,36,40,47,67,90,70,61,49,61,37,37,36,36,116,61,104,61,104,77,99,109,36,115,55,103,46,47,46,47,68,74,68,66,65,73,72,73,45,82,99,122,109,61,37,37,36,61,104,61,104,68,74,73,66,65,72]
private def lb_302_3 : List Nat := [46,58,45,82,99,122,109,64,49,45,82,46,47,46,47,68,72,68,66,68,72,66,65,46,58,46,47,46,47,68,72,68,74,68,66,68,72,99,122,109,52,103,45,82,46,58,45,82,52,69,46,58,46,47,46,47,68,72,68,74]
private def lb_302_4 : List Nat := [68,66,68,72,99,90,74,61,105,40,47,99,33,39,71,36,44,63,47,100,55,54,123,53,39,69,73,67,73,65,99,107,55,91,55,91,46,61,56,47,72,76,68,74,68,66,71,72,71,65,99,108,58,48,64,48,64,115,64,48]
private def lb_302_5 : List Nat := [64,81,64,115,74,66,72,68,74,66,74,66,74,73,66,65,99,90,74,61,38,61,47,99,33,39,72,36,44,63,47,100,55,54,123,53,39,81,99,107,61,37,36,116,65,74,73,66,65,72,73,65,99,107,61,37,36,116,68,74]
private def lb_302_6 : List Nat := [73,66,65,72,99,108,65,70,64,48,64,115,64,48,64,81,64,48,74,66,72,68,74,66,74,66,74,73,66,65,65,72]
private def lf_302 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,50,43,58,86,45,115,54,52,103,116,124] : List Nat) (List.append (List.append lb_302_0 (List.append lb_302_1 lb_302_2)) (List.append (List.append lb_302_3 lb_302_4) (List.append lb_302_5 lb_302_6)))
private def lb_303_0 : List Nat := [90,69,58,93,58,58,58,47,99,109,64,70,64,48,64,115,64,81,64,48,64,115,74,66,72,67,74,66,74,66,57,115,57,114,58,91,77,64,70,64,48,64,115,99,90,75,99,122,107,46,81,39,94,40,48,55,104,46,81,40]
private def lb_303_1 : List Nat := [94,71,72,66,74,66,74,37,47,37,47,99,122,107,37,47,37,47,37,47,37,47,73,71,65,72,73,74,37,38,37,36,37,47,37,47,73,71,65,72,99,122,107,37,47,37,47,37,38,37,36,37,47,37,47,73,71,65,72,65]
private def lb_303_2 : List Nat := [72,73,74,65,72,73,74,64,81,64,48,64,115,74,66,72,67,74,66,74,66,99,79,48,91,64,70,48,91,48,91,48,91,64,48,49,80,49,80,69,72,99,90,75,99,122,107,40,95,40,94,40,48,55,104,46,81,40,94,39]
private def lb_303_3 : List Nat := [94,71,72,66,74,71,80,37,47,37,116,99,122,107,37,47,37,116,37,47,37,47,37,47,61,36,73,71,65,72,65,80,37,103,37,36,37,47,37,47,37,47,61,36,73,71,65,72,99,122,107,37,47,37,116,37,103,37,36,37]
private def lb_303_4 : List Nat := [47,37,47,37,47,61,36,73,71,65,72,65,72,65,80,65,72,65,80,69,72,69,72,99,78,64,70,64,70,64,48,64,115,99,122,110,64,70,64,70,64,48,64,115,64,81,64,48,64,48,64,115,74,66,79,74,74,66,74,66]
private def lb_303_5 : List Nat := [80,77,74,79,64,81,64,48,64,48,64,115,99,122,110,64,70,64,70,64,48,64,115,64,81,64,48,64,48,64,115,74,66,79,74,74,66,74,66,70,77,74,66,99,122,110,64,70,64,48,64,115,40,94,64,48,64,48,64,115]
private def lb_303_6 : List Nat := [40,94,74,66,74,66,74,66,66,74,74,79,74,66,74,66,99,122,110,64,70,64,70,64,48,64,115,50,58,64,81,64,48,64,48,64,115,50,58,74,66,69,74,74,66,74,66,74,79,74,79]
private def lf_303 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,57,91,43,81,93,45,114,68,52,89,100,57,85,71,124] : List Nat) (List.append (List.append lb_303_0 (List.append lb_303_1 lb_303_2)) (List.append (List.append lb_303_3 lb_303_4) (List.append lb_303_5 lb_303_6)))
private def lf_304 : LTree := LTree.leaf ([78,36,43,100,36,82,54,38,107,53,41,42,56,41,80,119,43,98,61,48,72,123,52,99,38,124] : List Nat) ([122,107,55,94,46,81,40,48,55,104,55,94,71,72,68,72,66,74] : List Nat)
private def lb_305_0 : List Nat := [67,36,115,99,75,99,107,55,94,55,104,40,48,71,72,68,72,66,73,36,116,37,36,99,122,107,36,116,73,71,65,72,65,71,37,38,73,71,65,72,99,122,107,36,116,37,36,37,38,73,71,65,72,65,72,65,71,65,72,65]
private def lb_305_1 : List Nat := [71,74,99,33,37,61,36,44,63,45,83,53,52,90,117,99,75,99,107,55,94,55,94,40,48,55,104,71,72,68,72,68,72,36,116,36,116,99,122,107,36,116,36,116,73,71,65,72,65,72,37,38,37,36,73,71,65,72,99,122]
private def lb_305_2 : List Nat := [107,36,116,36,116,37,38,37,36,73,71,65,72,65,72,65,72,65,72,65,72,99,75,61,50,37,36,99,90,75,61,50,37,36,36,116,37,36,73,71,65,72,99,109,37,36,37,36,73,71,65,72,65,72,65,72,99,109,67,80]
private def lb_305_3 : List Nat := [67,69,68,47,68,47,68,36,67,69,68,36,68,67,75,65,75,65,75,73,36,116,37,36,73,71,65,72,99,75,73,71,65,72,65,72,99,90,76,55,91,56,36,61,50,55,91,55,48,55,48,56,58,73,66,73,65,99,122,108]
private def lb_305_4 : List Nat := [55,91,56,36,55,48,55,48,56,58,73,66,73,65,71,72,71,72,73,75,71,72,71,72,73,75,65,72,99,90,76,55,91,56,36,61,50,55,91,55,104,55,48,73,66,73,65,99,122,108,55,91,56,36,55,104,55,48,73,66]
private def lb_305_5 : List Nat := [73,65,71,72,71,72,73,75,71,72,71,72,73,75,40,48,40,47,73,71,66,68,66,67,99,35,39,75,99,90,75,99,35,39,76,36,116,37,47,99,122,107,36,116,37,47,36,116,73,71,65,72,73,74,37,38,37,36,36,116]
private def lb_305_6 : List Nat := [73,71,65,72,99,122,107,36,116,37,47,37,38,37,36,36,116,73,71,65,72,65,72,73,74,65,72,73,74]
private def lf_305 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,57,115,43,98,61,52,89,100,124] : List Nat) (List.append (List.append lb_305_0 (List.append lb_305_1 lb_305_2)) (List.append (List.append lb_305_3 lb_305_4) (List.append lb_305_5 lb_305_6)))
private def lf_306 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,118,41,42,82,43,98,38,45,114,90,52,89,100,59,97,113,124] : List Nat) ([108,36,115,46,58,74,58,77,65,68,66,68,72,71,68] : List Nat)
private def lb_307_0 : List Nat := [75,99,75,36,116,99,90,67,36,115,36,117,37,48,37,39,90,67,36,115,36,117,37,48,37,39,90,69,57,115,58,58,57,115,68,37,57,114,58,91,58,91,78,64,81,64,81,64,48,64,48,64,82,64,81,64,48,99,122,110]
private def lb_307_1 : List Nat := [64,48,64,82,64,81,64,115,64,115,74,66,74,65,74,66,74,66,74,68,64,115,64,115,74,66,74,65,74,66,74,66,99,122,110,64,81,64,81,64,48,64,48,64,82,64,81,64,48,64,115,64,115,74,66,74,65,74,66,74]
private def lb_307_2 : List Nat := [66,74,68,74,68,73,66,68,72,71,72,61,38,36,116,99,90,75,61,38,36,116,99,108,36,115,73,65,68,66,68,72,65,75,73,66,65,72,99,107,72,68,73,66,72,71,65,72,99,75,73,66,99,35,39,78,65,72,65,72]
private def lb_307_3 : List Nat := [73,66,99,90,75,61,38,36,116,45,80,99,33,39,78,36,44,63,45,83,51,54,123,40,63,56,100,73,66,65,72,65,72,65,72,65,72]
private def lf_307 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,43,81,93,45,114,90,52,89,100,124] : List Nat) (List.append (List.append lb_307_0 lb_307_1) (List.append lb_307_2 lb_307_3))
private def lf_308 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,114,118,41,42,82,43,98,61,48,72,123,52,98,98,59,97,113,124] : List Nat) ([108,36,115,55,103,58,60,68,74,68,66,65,73,65,75] : List Nat)
private def lf_309 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,43,81,93,43,105,122,48,72,123,52,98,98,59,97,113,124] : List Nat) ([76,61,37,37,36,68,74,73,66,65,72,99,77,76,93,76,93,77,93,76,93,76,93,77,93,78,75,78,68,68,66,68,72,99,110,73,81,73,81,74,81,73,81,73,81,74,81,77,76,77,68,68,66,68,72,68,77] : List Nat)
private def lb_310_0 : List Nat := [75,61,37,36,116,99,90,74,61,38,61,47,40,47,39,81,99,108,55,104,46,60,39,82,72,75,72,65,66,73,73,65,99,108,67,71,61,37,36,116,72,68,73,66,72,71,72,68,99,108,65,70,64,48,64,115,64,81,64,81]
private def lb_310_1 : List Nat := [64,48,74,66,72,68,74,66,74,66,74,73,66,68,99,90,74,61,38,61,47,99,108,36,115,36,115,73,65,68,66,68,72,68,72,39,81,66,75,73,65,66,75,99,76,36,115,99,109,65,70,64,48,64,115,65,70,64,81,64]
private def lb_310_2 : List Nat := [48,64,81,74,66,72,68,74,66,74,66,74,66,36,115,73,65,68,66,68,72,99,122,109,65,70,64,48,64,115,65,81,64,81,64,48,64,81,65,70,74,66,72,68,74,66,74,66,72,76,99,108,36,115,46,81,36,115,73,65]
private def lb_310_3 : List Nat := [68,66,68,72,73,74,73,66,65,72,99,90,74,61,38,61,47,40,69,39,81,40,47,99,109,55,104,46,60,40,71,39,82,72,75,72,65,68,75,73,65,99,109,67,70,61,37,36,116,59,48,72,68,73,66,72,71,72,75,99]
private def lb_310_4 : List Nat := [109,65,70,64,48,64,115,65,70,64,81,64,48,64,81,74,66,72,68,74,66,74,66,72,75,73,75]
private def lf_310 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,43,81,93,45,115,54,52,98,99,124] : List Nat) (List.append (List.append lb_310_0 lb_310_1) (List.append lb_310_2 (List.append lb_310_3 lb_310_4)))
private def lf_311 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,49,41,42,59,43,81,93,45,115,54,52,98,100,57,70,39,124] : List Nat) ([107,61,105,37,36,36,116,61,104,73,67,73,66,72,71,65,71] : List Nat)
private def lb_312_0 : List Nat := [78,55,91,55,91,55,48,55,103,55,104,76,72,76,68,71,72,71,72,99,79,83,93,83,93,83,93,43,47,83,93,83,48,42,69,42,58,80,67,80,67,67,66,97,80,77,76,68,71,72,99,112,80,81,80,81,80,81,43,47]
private def lb_312_1 : List Nat := [80,81,80,37,42,69,42,58,79,67,79,67,67,66,97,79,78,76,68,71,72,67,79]
private def lf_312 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,115,50,41,80,97,41,97,62,43,98,61,48,88,66,52,98,100,64,72,62,124] : List Nat) (List.append lb_312_0 lb_312_1)
private def lf_313 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,114,119,41,42,82,43,98,39,45,114,94,52,89,100,55,49,72,59,117,108,124] : List Nat) ([109,36,115,55,103,77,69,46,58,78,65,68,66,68,72,65,73] : List Nat)
private def lf_314 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,115,50,43,81,93,43,113,94,48,64,104,52,89,100,55,49,72,59,117,108,124] : List Nat) ([110,70,70,70,70,46,58,70,70,70,70,45,80,46,58,76,72,76,68,68,66,76,72,77,73] : List Nat)
private def lb_315_0 : List Nat := [73,99,35,39,77,99,35,39,79,99,75,61,49,61,37,37,36,99,90,75,61,49,61,37,37,36,36,116,99,108,36,115,58,60,55,103,68,74,68,66,65,73,73,66,99,108,61,37,37,36,68,74,73,66,65,72,65,72,99,108]
private def lb_315_1 : List Nat := [68,69,67,69,68,47,68,47,68,36,67,69,68,72,75,65,75,65,75,73,36,116,99,75,73,66,66,74,65,72,99,35,39,80,73,66,99,75,68,74,73,66,65,72,99,35,39,81,65,72,99,75,99,33,39,80,36,44,63,45]
private def lb_315_2 : List Nat := [83,51,54,123,40,63,56,100,73,66,99,33,39,81,36,44,63,45,83,51,54,123,40,63,56,100,65,72,99,35,39,82,99,67,36,115,99,90,74,61,105,40,47,61,103,39,69,99,35,39,83,73,67,73,65,99,33,39,83,36]
private def lb_315_3 : List Nat := [44,63,45,83,51,54,123,91,99,109,58,48,64,48,64,115,64,115,64,81,64,48,64,115,74,66,72,68,74,66,74,66,72,71,66,71,40,47,37,36,77,55,91,55,91,99,90,75,61,105,37,36,36,116,36,58,36,58,99,122]
private def lb_315_4 : List Nat := [107,61,105,37,36,36,116,36,58,61,104,73,67,73,66,72,71,65,67,61,104,73,67,73,66,99,122,107,37,36,36,116,36,58,45,80,61,104,73,67,73,66,65,72,65,67,65,72,65,67,70,70,55,48,55,103,55,104,55,91]
private def lb_315_5 : List Nat := [76,72,76,68,99,77,76,72,76,68,71,72,71,72,99,35,39,84,71,72,71,72,99,77,76,72,76,68,99,33,39,84,36,44,63,45,83,51,54,123,39,64,80,71,71,72,71,72,99,33,39,82,36,44,63,45,83,51,54,123]
private def lb_315_6 : List Nat := [79,65,72,99,75,99,75,36,116,55,104,99,76,45,82,57,114,46,58,46,60,46,49,72,75,68,65,68,66,68,75,99,109,70,81,70,70,70,70,71,93,70,70,70,70,70,81,76,68,76,68,73,65,73,66,76,72,73,66,68]
private def lb_315_7 : List Nat := [72,66,73,61,37,36,116,37,36,99,75,72,68,73,66,72,71,99,109,70,70,70,70,70,81,70,70,45,80,46,58,76,72,76,68,68,66,76,72,74,73,99,75,73,66,99,35,39,85,65,72,66,73,73,66,99,90,75,61,37]
private def lb_315_8 : List Nat := [36,116,37,36,45,80,99,33,39,85,36,44,63,45,83,51,54,123,39,66,93,63,73,66,65,72,99,35,39,86,65,72,99,75,70,73,73,66,99,33,39,86,36,44,63,45,83,51,54,123,39,66,93,63,65,72]
private def lf_315 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,43,81,93,45,115,54,52,103,116,124] : List Nat) (List.append (List.append (List.append lb_315_0 lb_315_1) (List.append lb_315_2 lb_315_3)) (List.append (List.append lb_315_4 lb_315_5) (List.append lb_315_6 (List.append lb_315_7 lb_315_8))))
private def lb_316_0 : List Nat := [68,99,74,99,33,37,70,36,44,63,45,83,53,52,96,55,45,82,99,73,48,93,99,35,39,71,99,35,39,72,65,72,68,72,68,66,66,65,99,73,48,93,37,47,99,108,55,91,55,115,46,59,55,58,55,91,72,69,68,74]
private def lb_316_1 : List Nat := [68,66,71,65,68,74,99,108,48,93,37,47,36,116,68,74,73,66,73,74,99,107,70,81,70,70,57,114,70,70,70,70,58,58,76,72,76,68,69,65,72,71,69,73,99,35,39,74,35,39,87]
private def lf_316 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,50,43,81,118,52,89,100,124] : List Nat) (List.append lb_316_0 lb_316_1)
private def lh_317_0 : List Nat := [79,36,43,100,36,82,76,38,114,116,41,42,58,41,81,56,46,48,73,52,89,100,55,56,105,124,65,67,65,69,65,72,65,73,65,74,66,67,66,68,66,69,66,70,66,73,67,68,67,69,67,70,67,72,67,73,67,74,68,69]
private def lh_317_1 : List Nat := [68,72,68,73,68,74,69,70,69,71,69,72,69,74,69,75,69,76,70,72,70,73,70,74,71,72,71,73,71,74,73,74,73,75,73,76]
private def lb_317_0 : List Nat := [77,61,48,61,37,61,104,99,90,75,99,90,68,40,50,39,94,55,116,40,50,40,94,70,48,91,48,91,48,91,61,104,61,37,70,90,76,55,91,55,104,67,71,56,36,55,114,55,91,55,91,55,104,56,37,99,33,38,50,36]
private def lb_317_1 : List Nat := [44,63,45,83,53,52,107,58,68,113,69,74,87,67,98,80,75,66,75,65,99,76,75,66,75,65,71,74,71,72,99,33,38,51,36,44,63,45,83,53,52,107,58,68,113,69,73,112,110,71,74,71,72,99,33,38,50,36,44,63]
private def lb_317_2 : List Nat := [45,83,53,52,107,58,68,113,71,72,63,91,55,91,55,104,58,91,55,91,55,104,99,33,38,93,36,44,63,45,83,51,57,50,43,64,73,37,72,65,72,71,71,72,66,73,61,48,61,104,61,104,73,66,99,90,75,99,90,76]
private def lb_317_3 : List Nat := [55,91,99,33,38,94,36,44,63,45,83,51,57,50,43,64,73,37,67,71,56,36,55,114,55,91,55,91,55,104,55,104,75,66,75,65,99,76,75,66,75,65,71,74,71,72,99,33,38,95,36,44,63,45,83,51,57,50,43,64]
private def lb_317_4 : List Nat := [72,116,74,87,67,71,74,71,72,99,33,38,96,36,44,63,45,83,51,57,50,43,64,72,116,55,91,99,33,38,97,36,44,63,45,83,51,57,50,43,64,73,37,58,91,55,91,55,104,99,33,38,98,36,44,63,45,83,51,57]
private def lb_317_5 : List Nat := [50,43,64,72,116,72,65,72,71,71,72,99,33,38,99,36,44,63,45,83,51,57,50,43,64,72,116,73,66,73,66,99,90,75,99,33,38,100,36,44,63,45,83,51,57,50,43,64,73,37,55,91,40,94,58,91,55,91,55,104]
private def lb_317_6 : List Nat := [55,104,99,90,76,68,37,55,91,99,33,38,101,36,44,63,45,83,51,57,50,43,64,72,116,67,70,56,36,55,114,55,91,55,91,55,104,55,104,75,66,75,65,99,108,75,66,75,65,75,66,71,72,97,67,65,75,66,73,77]
private def lb_317_7 : List Nat := [75,66,71,72,99,108,75,66,75,65,97,70,77,73,66,75,65,75,66,71,72,72,65,72,71,71,72,72,77]
private def lf_317 : LTree := LTree.leaf (List.append lh_317_0 lh_317_1) (List.append (List.append (List.append lb_317_0 lb_317_1) (List.append lb_317_2 lb_317_3)) (List.append (List.append lb_317_4 lb_317_5) (List.append lb_317_6 lb_317_7)))
private def lb_318_0 : List Nat := [67,36,114,99,33,38,38,36,44,63,47,100,57,52,106,85,99,68,39,72,99,33,38,40,36,44,63,45,83,51,57,50,57,40,71,40,50,68,90,69,42,71,57,116,42,71,99,33,38,41,36,44,63,45,83,51,57,50,43,65]
private def lb_318_1 : List Nat := [80,75,42,69,42,58,42,58,69,33,38,44,36,44,63,45,83,51,57,50,43,64,73,37,73,64,116,99,33,38,90,36,44,63,45,83,51,57,50,43,64,114,74,67,74,65,74,71,99,90,69,58,49,57,116,58,94,99,33,38]
private def lb_318_2 : List Nat := [91,36,44,63,45,83,51,57,50,43,65,80,75,59,47,58,91,58,91,35,39,89,99,75,99,90,68,55,93,40,50,55,116,55,93,70,61,48,61,48,61,37,61,104,61,37,70,90,76,55,91,55,104,67,71,56,36,55,114,55]
private def lb_318_3 : List Nat := [91,55,91,56,37,99,33,38,57,36,44,63,45,83,53,52,107,58,66,88,120,98,79,75,66,75,65,99,76,75,66,75,65,71,74,71,72,99,33,38,58,36,44,63,45,83,53,52,107,58,66,88,120,73,114,116,71,74,71,72]
private def lb_318_4 : List Nat := [99,33,38,57,36,44,63,45,83,53,52,107,58,66,89,82,55,91,55,104,58,91,55,91,99,33,38,103,36,44,63,45,83,51,57,50,43,64,76,59,72,65,72,71,71,72,66,73]
private def lf_318 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,116,41,42,58,45,107,82,52,99,36,124,65,72,65,74,66,67,66,68,66,69,66,70,67,72,67,74,68,72,68,74,69,72,69,74,70,72,70,74,71,72,71,74,73,74] : List Nat) (List.append (List.append lb_318_0 lb_318_1) (List.append lb_318_2 (List.append lb_318_3 lb_318_4)))
private def lh_319_0 : List Nat := [80,36,43,100,36,82,76,38,114,116,41,42,58,41,80,121,43,113,93,46,56,46,52,89,100,55,64,76,124,65,67,65,69,65,72,65,73,65,74,65,75,66,67,66,68,66,69,66,70,66,73,66,75,67,68,67,69,67,70,67]
private def lh_319_1 : List Nat := [72,67,73,67,74,68,69,68,70,68,71,68,72,68,73,68,74,68,76,69,70,69,71,69,72,69,74,69,75,69,76,69,77,70,72,70,73,70,74,71,72,71,73,71,74,73,74,73,75,73,76,73,77]
private def lb_319_0 : List Nat := [78,61,48,61,37,61,104,99,70,48,91,48,91,48,91,61,104,61,37,70,90,76,55,91,55,104,67,71,56,36,55,114,55,91,56,37,55,91,55,104,99,33,38,50,36,44,63,45,83,53,52,107,58,64,72,116,74,87,67,98]
private def lb_319_1 : List Nat := [80,75,66,75,65,99,76,75,66,75,65,71,74,71,72,99,33,38,51,36,44,63,45,83,53,52,107,58,64,72,116,73,112,110,71,74,71,72,99,33,38,50,36,44,63,45,83,53,52,107,58,64,72,118,72,63,91,61,48,61]
private def lb_319_2 : List Nat := [37,61,104,61,37,73,66,99,90,76,55,91,99,33,38,52,36,44,63,45,83,53,52,107,58,64,72,116,67,71,56,36,55,114,55,91,56,37,55,91,55,104,55,104,75,66,75,65,99,76,75,66,75,65,71,74,71,72,99,33]
private def lb_319_3 : List Nat := [38,53,36,44,63,45,83,53,52,107,58,64,72,116,73,114,116,71,74,71,72,99,33,38,54,36,44,63,45,83,53,52,107,58,64,72,116,74,87,67,73,66,73,66,99,33,38,55,36,44,63,45,83,53,52,107,58,64,72,116]
private def lf_319 : LTree := LTree.leaf (List.append lh_319_0 lh_319_1) (List.append (List.append lb_319_0 lb_319_1) (List.append lb_319_2 lb_319_3))
private def lb_320_0 : List Nat := [75,99,67,36,114,99,33,38,37,36,44,63,47,100,57,52,106,85,37,48,68,55,93,99,33,38,47,36,44,63,45,83,53,52,107,58,55,116,90,73,39,81,39,69,99,33,38,48,36,44,63,45,83,53,52,107,58,65,80,75]
private def lb_320_1 : List Nat := [40,69,40,70,66,75,66,68,66,67,99,90,69,59,47,58,58,58,47,99,33,38,49,36,44,63,45,83,53,52,107,58,64,76,59,59,47,58,91,58,91,57,114,35,39,91,99,70,61,48,61,48,61,37,61,104,61,37,70,90]
private def lb_320_2 : List Nat := [76,55,91,55,104,67,71,56,36,55,114,55,91,56,37,55,91,99,33,38,57,36,44,63,45,83,53,52,107,58,64,72,116,98,79,75,66,75,65,99,76,75,66,75,65,71,74,71,72,99,33,38,58,36,44,63,45,83,53,52]
private def lb_320_3 : List Nat := [107,58,64,72,116,73,114,116,71,74,71,72,99,33,38,57,36,44,63,45,83,53,52,107,58,64,73,78,36,114,99,67,36,114,37,47,37,48,67,69,59,47,58,94,58,58,58,60,58,91,58,91,69,33,38,106,36,44,63,45]
private def lb_320_4 : List Nat := [83,51,57,50,43,64,73,37,72,65,72,71,65,72,99,33,38,107,36,44,63,45,83,51,57,50,43]
private def lf_320 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,114,116,41,42,84,45,107,82,52,99,36,124,65,72,65,74,66,67,66,68,66,69,66,70,67,72,67,74,68,72,68,74,69,72,69,74,70,72,70,74,71,72,71,74,73,74] : List Nat) (List.append (List.append lb_320_0 lb_320_1) (List.append lb_320_2 (List.append lb_320_3 lb_320_4)))
private def lb_321_0 : List Nat := [74,99,33,37,73,36,44,63,47,100,57,52,96,55,99,35,39,90,99,35,39,93,99,33,38,113,36,44,63,45,83,51,57,50,57,99,73,99,70,64,70,64,48,64,115,64,69,65,47,64,114,70,33,38,115,36,44,63,45,83]
private def lb_321_1 : List Nat := [51,57,50,43,65,80,75,99,67,36,114,37,47,36,115,67,70,65,47,64,115,64,80,64,81,64,47,64,114,64,114,70,33,38,106,36,44,63,47,100,57,52,106,71,64,73,37,99,33,38,111,36,44,63,47,100,55,57,50,57]
private def lb_321_2 : List Nat := [99,33,38,116,36,44,63,45,83,51,57,50,43,74,65,74,71,99,33,38,118,36,44,63,45,83,51,57,50,43,99,90,67,36,114,37,36,39,106,40,82,36,114,90,67,36,114,37,36,39,106,40,82,36,114,70,61,48,64,115]
private def lb_321_3 : List Nat := [61,48,64,114,64,114,33,38,119,36,44,63,45,83,51,57,50,43,64,73,37]
private def lf_321 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,114,116,41,42,109,52,89,100,124,65,72,66,67,66,68,66,69,66,70,67,72,68,72,69,72,70,72,71,72] : List Nat) (List.append (List.append lb_321_0 lb_321_1) (List.append lb_321_2 lb_321_3))
private def lh_322_0 : List Nat := [77,36,43,100,36,82,76,38,115,50,41,65,62,45,106,96,52,89,100,55,53,125,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,73,67,68,67,69,67,70,67,72,67,73,68,72,68,73,69,72,70,72,70,73,71]
private def lh_322_1 : List Nat := [72,71,73,73,74,73,75]
private def lb_322_0 : List Nat := [76,61,59,61,37,61,104,99,90,69,58,94,61,37,58,94,99,33,39,51,36,44,63,45,83,51,57,50,43,58,91,90,70,48,91,61,59,48,91,48,91,48,91,61,104,49,91,90,70,48,91,61,59,48,91,48,91,48,91,61]
private def lb_322_1 : List Nat := [104,49,91,75,64,115,99,107,55,91,55,104,65,81,65,81,74,66,71,72,74,73,99,33,39,52,36,44,63,45,83,51,57,50,43,64,73,37,55,91,55,104,65,81,65,81,74,66,99,75,74,66,99,33,39,53,36,44,63,45]
private def lb_322_2 : List Nat := [83,51,57,50,43,64,72,116,74,87,67,74,66,71,72,74,73,99,33,39,54,36,44,63,45,83,51,57,50,43,64,72,116,74,66,71,72,74,73,99,90,68,55,104,99,33,39,55,36,44,63,45,83,51,57,50,43,40,59,40]
private def lb_322_3 : List Nat := [48,55,115,68,33,39,56,36,44,63,45,83,51,57,50,43,64,76,59,61,104,73,66,72,67,73,66,73,66,99,33,39,57,36,44,63,45,83,51,57,50,43,65,80,75]
private def lf_322 : LTree := LTree.leaf (List.append lh_322_0 lh_322_1) (List.append (List.append lb_322_0 lb_322_1) (List.append lb_322_2 lb_322_3))
private def lb_323_0 : List Nat := [73,99,33,37,66,36,44,63,45,83,52,52,99,77,64,58,99,33,39,40,36,44,63,45,83,51,57,50,57,99,33,39,43,36,44,63,45,83,51,57,50,57,99,75,64,115,55,91,99,33,39,44,36,44,63,45,83,51,57,50]
private def lb_323_1 : List Nat := [57,99,90,68,40,70,99,33,39,45,36,44,63,45,83,51,57,50,57,40,59,40,48,68,90,69,58,94,58,94,99,33,39,46,36,44,63,45,83,51,57,50,43,65,80,75,67,58,58,91,57,114,57,114,69,33,39,49,36,44]
private def lb_323_2 : List Nat := [63,45,83,51,57,50,43,64,73,37,74,66,72,67,72,65,74,66,99,33,39,50,36,44,63,45,83,51,57,50,43,74,71,99,76,64,115,55,91,99,33,39,44,36,44,63,45,83,51,57,50,83,99,90,68,40,81,99,33,39]
private def lb_323_3 : List Nat := [45,36,44,63,45,83,51,57,50,83,40,59,40,48,40,82,68,90,69,58,94,58,94,99,33,39,46,36,44,63,45,83,51,57,50,70,67,105,51,70,69,58,91,58,91,57,114,57,114,69,33,39,49,36,44,63,45,83,51,57]
private def lb_323_4 : List Nat := [50,70,66,105,100,58,91,74,66,72,67,72,65,74,66,99,33,39,50,36,44,63,45,83,51,57,50,70,74,71,99,35,39,95,99,75,64,115,55,91,55,104,99,107,55,91,74,66,71,72,74,73,99,33,39,60,36,44,63,45]
private def lb_323_5 : List Nat := [83,51,57,50,43,55,91,74,66,99,33,39,61,36,44,63,45,83,51,57,50,43,65,80,75,99,74,99,33,39,62,36,44,63,45,83,51,57,50,43,65,80,75,55,104,99,33,39,63,36,44,63,45,83,51,57,50,43,64,76]
private def lb_323_6 : List Nat := [59,99,33,39,64,36,44,63,45,83,51,57,50,43,64,76,59,99,33,39,65,36,44,63,45,83,51,57,50,43,64,76,59,71,72,99,33,39,66,36,44,63,45,83,51,57,50,43,64,76,59,74,66,71,72,74,73]
private def lf_323 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,65,62,45,107,82,52,103,116,124,65,67,65,72,66,67,66,68,66,69,66,70,67,68,67,69,67,70,67,72,67,73,68,72,69,72,70,72,71,72] : List Nat) (List.append (List.append lb_323_0 (List.append lb_323_1 lb_323_2)) (List.append (List.append lb_323_3 lb_323_4) (List.append lb_323_5 lb_323_6)))
private def lb_324_0 : List Nat := [75,61,105,55,91,99,90,68,39,70,40,70,40,59,40,48,90,68,39,70,40,70,40,59,40,48,90,69,43,49,58,91,42,71,43,47,42,60,42,58,42,58,78,61,103,61,103,61,47,62,58,62,60,99,122,110,61,103,61,47]
private def lb_324_1 : List Nat := [62,58,61,36,61,36,73,71,73,71,73,71,73,75,61,47,61,38,61,36,61,36,73,71,73,71,73,66,73,71,99,122,110,61,103,61,103,61,47,62,58,62,60,61,47,61,38,61,36,61,36,73,71,73,71,73,66,73,71,73]
private def lb_324_2 : List Nat := [75,73,75,73,66,72,67,72,65,73,66,71,72]
private def lf_324 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,41,57,90,45,106,120,52,89,100,57,70,39,124] : List Nat) (List.append lb_324_0 (List.append lb_324_1 lb_324_2))
private def lb_325_0 : List Nat := [67,99,33,39,38,36,44,63,47,100,55,55,38,91,99,33,39,36,36,44,63,47,100,55,55,38,91,74,99,33,37,63,36,44,63,47,100,57,52,90,106,61,47,99,33,39,43,36,44,63,47,100,55,54,123,53,99,35,39,97]
private def lb_325_1 : List Nat := [73,71,99,33,39,97,36,44,63,45,83,51,54,123,79,73,71,66,67,99,76,64,70,64,48,64,115,58,47,99,90,75,61,105,55,91,61,94,55,117,61,105,73,66,71,74,99,122,107,61,105,55,91,61,105,73,66,71,74,73]
private def lb_325_2 : List Nat := [66,71,72,71,72,73,66,71,72,71,72,64,115,74,66,72,67,74,66,74,66,99,33,39,57,36,44,63,47,100,55,54,123,39,65,80,75]
private def lf_325 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,50,41,58,52,48,49,119,52,103,116,124] : List Nat) (List.append lb_325_0 (List.append lb_325_1 lb_325_2))
private def lb_326_0 : List Nat := [77,99,75,55,91,55,91,99,33,39,76,36,44,63,45,83,51,59,74,71,58,98,59,55,91,55,91,74,58,99,109,55,115,55,104,45,81,45,81,56,37,71,78,66,74,66,73,77,66,71,65,71,72,71,72,37,47,37,36,67]
private def lb_326_1 : List Nat := [58,36,116,36,116,99,122,109,37,47,37,36,67,58,36,116,36,116,75,71,65,72,65,72,99,109,75,71,67,66,65,72,65,72,75,71,99,109,75,71,67,66,65,72,65,72,99,122,109,37,47,37,36,67,58,36,116,36,116,46]
private def lb_326_2 : List Nat := [47,75,71,68,66,65,72,65,72,65,72,65,72]
private def lf_326 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,72,125,43,98,38,45,106,120,52,89,100,55,38,91,124] : List Nat) (List.append lb_326_0 (List.append lb_326_1 lb_326_2))
private def lf_327 : LTree := LTree.leaf ([82,36,43,100,36,82,76,38,115,50,41,72,125,41,120,70,43,121,64,46,63,108,48,49,119,52,98,72,54,123,40,62,75,87,124] : List Nat) ([122,108,56,37,55,91,55,91,55,91,55,91,67,59,55,104,55,104,75,66,75,68,75,66,71,72,71,72] : List Nat)
private def lh_328_0 : List Nat := [77,36,43,100,36,82,76,38,115,50,41,72,125,45,106,120,52,89,100,52,106,69,124,65,67,65,72,65,73,65,75,66,67,66,68,66,69,66,70,66,73,66,75,67,68,67,69,67,70,67,72,67,73,67,74,68,72,68,73,68]
private def lh_328_1 : List Nat := [75,69,72,69,75,70,72,70,73,70,75,71,72,71,73,71,75]
private def lb_328_0 : List Nat := [68,55,115,55,104,40,70,56,37,68,90,69,58,95,64,48,58,95,99,122,107,61,47,64,116,61,36,61,36,73,71,74,69,73,71,71,72,71,72,58,91,57,114,57,114,69,90,76,68,37,55,91,55,91,99,122,108,55,91,55]
private def lb_328_1 : List Nat := [91,55,91,55,91,67,59,67,59,55,104,55,104,75,66,71,72,71,72,55,91,55,91,99,90,76,68,37,55,91,55,91,67,59,67,59,55,104,55,104,75,66,99,113,55,94,55,94,42,58,42,58,43,59,43,59,75,71,67,66]
private def lb_328_2 : List Nat := [67,72,67,72,75,66,71,72,71,72,67,59,67,59,55,104,55,104,75,66,99,75,70,70,70,70,55,104,55,104,76,66,99,122,108,68,37,55,91,55,91,55,91,55,91,67,59,67,59,55,104,55,104,75,66,66,75,75,66,71]
private def lb_328_3 : List Nat := [72,71,72,76,66,71,72,71,72,99,75,99,35,39,100,98,77,55,104,55,104,99,122,108,68,37,55,91,55,91,55,91,55,91,67,59,67,59,55,104,55,104,75,66,75,65,75,66,71,72,71,72,99,122,108,68,37,55,91,55]
private def lb_328_4 : List Nat := [91,55,91,55,91,67,59,67,59,55,104,55,104,75,66,67,75,75,66,71,72,71,72,99,33,39,100,36,44,63,45,83,51,54,123,39,75,96,112,74,87,67,71,72,71,72,75,66,71,72,71,72]
private def lf_328 : LTree := LTree.leaf (List.append lh_328_0 lh_328_1) (List.append (List.append lb_328_0 lb_328_1) (List.append lb_328_2 (List.append lb_328_3 lb_328_4)))
private def lf_329 : LTree := LTree.leaf ([78,36,43,100,36,82,56,38,107,53,41,42,58,41,81,56,48,49,119,52,98,98,59,97,113,124] : List Nat) ([109,70,80,55,115,55,104,42,69,42,69,76,71,66,74,66,73] : List Nat)
private def lf_330 : LTree := LTree.leaf ([84,36,43,100,36,82,76,38,114,119,39,72,58,41,72,125,44,39,106,45,106,101,46,87,43,48,120,42,52,98,98,59,97,113,62,48,88,67,50,71,124] : List Nat) ([113,63,60,61,104,62,93,39,107,61,104,61,37,61,37,40,49,61,49,73,66,73,66,73,66,66,74,66,73] : List Nat)
private def lf_331 : LTree := LTree.leaf ([83,36,43,100,36,82,76,38,114,119,39,72,58,41,72,125,44,39,106,45,106,101,46,87,43,52,89,100,54,123,39,59,105,112,64,100,63,124] : List Nat) ([90,78,56,60,74,82,74,82,42,58,42,58,44,59,75,71,67,66,67,77,99,35,39,103] : List Nat)
private def lf_332 : LTree := LTree.leaf ([79,36,43,100,36,82,56,38,107,53,39,72,58,41,72,125,45,106,120,50,89,38,52,98,98,59,105,85,124] : List Nat) ([122,108,55,91,55,91,55,91,55,91,75,66,71,72,71,72] : List Nat)
private def lf_333 : LTree := LTree.leaf ([80,36,43,100,36,82,56,38,107,53,39,72,58,41,72,125,41,105,60,48,49,119,52,98,98,59,105,85,62,60,55,124] : List Nat) ([122,108,68,38,55,91,55,91,68,37,55,91,55,91,75,66,75,65,75,66,71,72,71,72] : List Nat)
private def lb_334_0 : List Nat := [90,76,56,36,55,91,55,91,67,60,68,37,55,91,55,91,55,48,99,122,108,55,91,55,91,68,37,55,91,55,91,55,48,75,65,65,78,65,75,71,72,71,72,75,65,99,122,108,56,36,55,91,55,91,68,37,55,91,55,91]
private def lb_334_1 : List Nat := [67,78,75,65,67,66,71,72,71,72,99,122,108,56,36,55,91,55,91,67,60,68,37,55,91,55,91,55,48,68,75,75,65,68,66,71,72,71,72,71,72,71,72]
private def lf_334 : LTree := LTree.leaf ([79,36,43,100,36,82,56,38,107,53,41,42,58,41,80,125,45,106,120,52,89,100,54,123,40,59,117,108,124] : List Nat) (List.append lb_334_0 lb_334_1)
private def lb_335_0 : List Nat := [76,68,37,55,91,55,91,76,104,99,122,108,68,37,75,66,66,75,75,66,71,72,71,72,55,91,55,91,75,66,99,122,108,68,37,55,91,55,91,55,91,55,91,75,66,66,75,75,66,71,72,71,72,99,122,108,68,37,55,91]
private def lb_335_1 : List Nat := [55,91,43,106,55,91,55,91,75,66,67,75,75,66,71,72,71,72,75,66,71,72,71,72]
private def lf_335 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,114,119,41,42,58,41,80,98,45,106,120,52,89,100,54,123,40,59,117,108,124] : List Nat) (List.append lb_335_0 lb_335_1)
private def lf_336 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,114,119,41,42,58,41,80,125,45,106,120,52,89,100,54,123,40,59,117,108,124] : List Nat) ([90,76,56,37,55,91,55,91,67,60,67,60,55,91,55,91,55,48,75,66,75,68,99,122,108,56,37,55,91,55,91,67,60,55,91,55,91,75,66,75,68,75,66,71,72,71,72,75,66,71,72,71,72] : List Nat)
private def lh_337_0 : List Nat := [77,36,43,100,36,82,76,38,115,50,41,72,125,45,106,120,52,89,100,55,38,91,124,65,67,65,72,65,73,66,67,66,68,66,69,66,70,66,73,67,68,67,69,67,70,67,72,67,73,67,74,68,72,68,73,69,72,70,72,70]
private def lh_337_1 : List Nat := [73,71,72,71,73]
private def lb_337_0 : List Nat := [75,99,90,68,55,115,55,104,42,69,42,69,35,39,99,55,91,55,91,99,90,75,55,91,55,91,55,91,55,91,99,76,99,108,55,91,55,91,67,60,55,91,55,91,75,68,65,71,75,66,71,72,71,72,55,91,55,91,67,60]
private def lb_337_1 : List Nat := [55,91,55,91,71,77,75,68,99,122,108,42,70,55,91,55,91,67,60,55,91,55,91,71,77,75,68,75,66,71,72,71,72,75,66,71,72,71,72,71,72,71,72,99,35,39,101,55,91,55,91,99,75,99,35,39,102,99,76,68]
private def lb_337_2 : List Nat := [38,55,91,55,91,99,33,39,59,36,44,63,45,83,51,61,98,81,65,80,75,55,91,55,91,75,66,99,68,55,115,55,104,99,109,36,115,42,91,55,114,76,71,67,66,65,74,71,68,68,90,69,99,109,36,116,55,103,57,115]
private def lb_337_3 : List Nat := [57,115,76,71,72,69,67,66,65,73,59,47,64,115,59,47,58,91,58,91,58,47,58,47,57,114,57,114,69,90,77,43,47,43,47,70,69,42,58,42,58,99,35,39,104,98,81,76,71,67,66,99,33,39,104,36,44,63,45,83]
private def lb_337_4 : List Nat := [51,54,123,39,64,72,116,78,65,96,99,90,78,74,94,56,60,74,94,42,58,42,58,99,33,39,103,36,44,63,45,83,51,54,123,64,66,88,120,73,112,110,98,81,75,71,67,66,99,33,39,103,36,44,63,45,83,51,54,123]
private def lb_337_5 : List Nat := [64,66,88,120,80,87,65,67,77,75,66,71,72,71,72,67,66,71,72,71,72,99,75,99,76,68,38,55,91,55,91,99,35,39,105,68,37,55,91,55,91,75,66,75,65,99,35,39,106,75,66,71,72,71,72,99,33,39,102,36]
private def lb_337_6 : List Nat := [44,63,45,83,51,54,123,41,65,80,75,99,35,39,107,71,72,71,72,99,75,99,76,68,37,55,91,55,91,99,33,39,105,36,44,63,45,83,51,54,123,39,66,93,63,68,38,55,91,55,91,75,66,75,65,99,33,39,106,36]
private def lb_337_7 : List Nat := [44,63,45,83,51,54,123,39,66,89,41,75,66,71,72,71,72,99,35,39,108,99,35,39,109,71,72,71,72,99,75,99,33,39,102,36,44,63,45,83,51,54,123,40,67,105,51,99,33,39,108,36,44,63,45,83,51,54,123,39]
private def lb_337_8 : List Nat := [66,93,63,67,66,71,72,71,72,99,68,55,115,55,104,67,69,99,33,39,99,36,44,63,45,83,51,54,123,64,65,80,75,75,99,33,39,107,36,44,63,45,83,51,54,123,39,68,117,39,99,33,39,109,36,44,63,45,83,51]
private def lb_337_9 : List Nat := [54,123,39,68,117,39,68,66,71,72,71,72,71,72,71,72]
private def lf_337 : LTree := LTree.leaf (List.append lh_337_0 lh_337_1) (List.append (List.append (List.append lb_337_0 lb_337_1) (List.append lb_337_2 (List.append lb_337_3 lb_337_4))) (List.append (List.append lb_337_5 lb_337_6) (List.append lb_337_7 (List.append lb_337_8 lb_337_9))))
private def lf_338 : LTree := LTree.leaf ([80,36,43,100,36,82,54,38,107,53,41,42,59,41,88,91,43,98,60,48,49,71,48,88,66,52,98,99,66,108,96,124] : List Nat) ([122,110,65,71,64,47,64,58,65,69,64,47,64,58,64,49,64,114,64,114,74,66,74,65,74,65,74,66,74,75] : List Nat)
private def lb_339_0 : List Nat := [90,74,61,36,61,36,99,90,67,37,36,36,117,40,58,37,39,90,67,37,36,36,117,40,58,37,39,90,68,68,48,55,104,58,91,58,91,78,64,94,64,49,37,36,64,49,37,39,64,116,64,116,65,73,74,66,99,122,110,64]
private def lb_339_1 : List Nat := [49,37,36,64,49,64,116,64,116,65,73,74,66,65,72,65,72,65,72,65,72,40,70,99,108,59,48,68,48,55,104,72,69,72,65,66,73,73,65,73,75,66,75,99,108,64,93,64,48,64,115,64,48,65,70,64,115,74,66,72]
private def lb_339_2 : List Nat := [75,74,66,74,66,74,73]
private def lf_339 : LTree := LTree.leaf ([76,36,43,100,36,82,54,38,107,53,41,42,109,45,122,63,52,89,100,55,46,63,124] : List Nat) (List.append lb_339_0 (List.append lb_339_1 lb_339_2))
private def lf_340 : LTree := LTree.leaf ([77,36,43,100,36,82,54,38,107,53,41,42,85,45,106,120,48,57,90,52,98,99,57,77,100,124] : List Nat) ([108,52,81,51,104,36,116,37,36,52,70,65,73,70,65,72,71,65,72] : List Nat)
private def lf_341 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,72,125,43,98,38,45,106,120,52,89,100,55,42,38,124] : List Nat) ([122,108,55,91,55,91,67,71,56,36,67,70,75,72,75,65,68,66,71,72,71,72] : List Nat)
private def lf_342 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,50,45,90,60,45,122,39,48,49,119,52,98,99,57,77,100,124] : List Nat) ([107,61,104,55,91,73,66,69,74,73,66,73,66,71,72] : List Nat)
private def lf_343 : LTree := LTree.leaf ([81,36,43,100,36,82,76,38,115,50,41,88,69,45,106,95,46,40,104,48,49,68,48,88,66,52,98,99,57,73,77,124] : List Nat) ([112,68,48,62,49,61,37,61,104,68,48,61,104,61,104,68,71,73,66,75,74,73,66,73,66,75,72] : List Nat)
private def lb_344_0 : List Nat := [69,99,33,39,82,36,44,64,47,91,83,54,123,53,61,37,61,104,99,107,51,104,51,104,51,104,51,104,70,72,69,74,73,66,73,66,99,90,74,61,105,99,33,39,39,36,44,116,40,125,100,54,123,53,61,47,39,91,73,71]
private def lb_344_1 : List Nat := [73,69,73,71,99,35,39,115,99,108,64,93,64,48,64,115,64,48,65,70,64,115,74,66,72,69,74,66,74,66,74,66,75,99,35,39,112,61,37,61,104,99,90,67,37,36,37,36,39,105,40,71,37,36,37,36,90,67,37,36]
private def lb_344_2 : List Nat := [37,36,39,105,40,71,37,36,37,36,90,70,48,91,48,91,48,91,48,91,58,91,58,91,90,76,68,48,62,49,61,37,61,104,68,48,99,90,76,68,48,61,37,61,104,68,48,61,104,61,104,73,66,75,74,73,66,73,66,99]
private def lb_344_3 : List Nat := [35,39,116,61,104,61,104,68,71,73,66,75,74,73,66,73,66,99,108,73,66,75,74,73,66,73,66,75,72,75,72,99,76,67,71,99,108,55,95,73,71,72,75,73,66,65,75,75,72,61,37,61,104,68,48,61,49,73,66,73]
private def lb_344_4 : List Nat := [71,73,66,73,66,99,122,108,67,71,49,58,61,37,61,104,68,48,61,49,73,66,73,71,73,66,73,66,75,72,75,72,73,66,99,77,99,33,37,125,36,44,63,47,100,60,59,74,41,99,76,61,49,99,108,74,70,73,77,73]
private def lb_344_5 : List Nat := [66,73,66,78,75,75,72,61,37,61,104,68,49,61,49,61,49,67,70,73,66,73,77,73,66,73,66,99,122,108,61,49,50,36,61,37,61,104,68,49,61,49,61,49,67,70,73,66,73,77,73,66,73,66,75,72,75,72,73,66]
private def lb_344_6 : List Nat := [73,66,69,72,73,66,73,66,99,67,40,71,99,109,48,91,61,59,64,58,48,91,61,104,74,71,74,71,74,66,74,71,69,72,37,36,37,36,67,70,68,47,67,70,68,47,99,122,108,67,70,68,71,61,37,61,104,67,70,74]
private def lb_344_7 : List Nat := [81,61,104,61,104,73,66,77,73,73,66,73,66,74,73,75,72,58,91,58,91,90,77,48,91,99,33,37,123,36,44,63,47,100,60,59,74,41,66,103,120,64,48,64,115,48,91,99,90,76,67,70,62,49,61,37,61,104,68,70]
private def lb_344_8 : List Nat := [67,70,99,122,108,67,70,61,37,61,104,67,70,61,104,61,104,73,66,75,74,73,66,73,66,70,75,61,104,61,104,62,81,73,66,75,74,73,66,73,66,99,122,108,67,70,62,49,61,37,61,104,68,70,67,70,50,36,61,104]
private def lb_344_9 : List Nat := [61,104,62,81,73,66,75,74,73,66,73,66,73,74,73,74,64,115,64,115,49,91,74,66,99,106,74,81,74,60,40,72,74,60,74,60,62,80,77,66,77,66,77,66,66,77,73,75,74,66,74,66,69,72]
private def lf_344 : LTree := LTree.leaf ([76,36,43,100,36,82,76,38,115,50,45,106,95,48,49,119,52,98,99,124,65,72,65,73,66,67,66,68,66,69,66,70,66,73,67,72,67,73,68,72,68,73,69,72,70,72,70,73,71,72,71,73,73,74] : List Nat) (List.append (List.append (List.append lb_344_0 lb_344_1) (List.append lb_344_2 (List.append lb_344_3 lb_344_4))) (List.append (List.append lb_344_5 lb_344_6) (List.append lb_344_7 (List.append lb_344_8 lb_344_9))))
private def lf_345 : LTree := LTree.leaf ([77,36,43,100,36,82,76,38,115,48,41,42,109,48,49,68,48,65,62,52,98,99,57,77,100,124] : List Nat) ([108,67,81,64,48,64,115,64,115,64,93,74,66,70,73,74,66,74,66,72,71] : List Nat)
private def lf_346 : LTree := LTree.leaf ([80,36,43,100,36,82,76,38,115,50,41,88,69,45,106,96,48,49,68,48,64,105,52,89,100,55,41,73,60,36,79,124] : List Nat) ([111,67,70,65,49,64,48,64,115,67,70,64,115,64,115,74,66,76,73,74,66,74,66,76,72] : List Nat)
private def lb_347_0 : List Nat := [90,75,70,81,64,48,64,115,99,122,108,68,47,64,48,64,115,68,47,64,115,64,115,74,66,75,73,74,66,74,66,74,73,70,81,64,115,64,115,74,66,99,90,76,67,70,64,48,64,115,68,49,67,70,64,115,64,115,74,66]
private def lb_347_1 : List Nat := [70,73,74,66,74,66,99,111,59,104,61,104,61,104,58,81,70,74,73,66,73,66,72,76,74,66,74,66,99,90,76,67,70,64,48,64,115,99,35,39,119,67,70,64,115,64,115,74,66,79,73,74,66,74,66,70,75]
private def lf_347 : LTree := LTree.leaf ([79,36,43,100,36,82,76,38,115,50,41,88,69,45,106,120,48,57,41,52,89,100,55,41,73,124] : List Nat) (List.append lb_347_0 lb_347_1)
private def lf_348 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,41,88,117,48,49,68,48,65,62,52,98,99,57,80,108,124] : List Nat) ([108,64,116,64,116,64,48,64,115,67,70,74,66,74,67,74,66,74,66,70,72] : List Nat)
private def lf_349 : LTree := LTree.leaf ([78,36,43,100,36,82,76,38,115,50,43,113,93,48,49,68,48,65,62,52,98,99,57,80,108,124] : List Nat) ([108,67,70,64,49,64,48,64,115,64,49,74,66,74,68,74,66,74,66,70,72] : List Nat)
private def lh_350_0 : List Nat := [77,36,43,100,36,82,76,38,115,50,45,106,120,48,57,41,52,89,100,55,46,63,124,65,70,65,72,65,73,66,67,66,68,66,69,66,70,66,73,67,70,67,72,67,73,68,70,68,72,68,73,69,70,69,72,70,71,70,72,70]
private def lh_350_1 : List Nat := [73,71,72,71,73,73,74]
private def lb_350_0 : List Nat := [74,99,33,37,72,36,44,63,47,100,57,52,90,106,67,70,67,70,99,90,67,99,35,39,118,37,36,39,105,40,71,37,47,37,47,67,35,39,120,75,72,99,75,64,116,64,48,64,115,99,76,64,116,64,116,64,48,64,115,68]
private def lb_350_1 : List Nat := [47,99,122,108,64,116,64,116,64,48,64,115,68,47,74,66,74,67,74,66,74,66,74,66,74,67,74,66,74,66,74,73,99,122,108,64,116,64,116,64,48,64,115,68,47,74,66,74,67,74,66,74,66,74,73,99,109,51,104,55]
private def lb_350_2 : List Nat := [91,55,91,52,81,51,93,70,71,71,73,72,65,70,71,71,72,99,35,39,121,74,66,74,67,74,66,74,66,99,33,39,121,36,44,63,45,83,51,54,123,41,65,80,75,99,75,99,33,39,113,36,44,63,45,83,51,54,123,40]
private def lb_350_3 : List Nat := [64,48,64,115,99,76,68,47,64,49,64,48,64,115,64,49,99,122,108,68,47,64,49,64,48,64,115,64,49,74,66,74,68,74,66,74,66,74,66,74,68,74,66,74,66,74,73,99,122,108,68,47,64,49,64,48,64,115,64,49]
private def lb_350_4 : List Nat := [74,66,74,68,74,66,74,66,74,73,64,49,99,35,39,122,74,66,74,68,74,66,74,66,99,33,39,122,36,44,63,45,83,51,54,123,41,65,80,75,99,90,67,37,47,37,36,39,105,39,94,37,47,37,47,37,36,90,67,37]
private def lb_350_5 : List Nat := [47,37,36,39,105,39,94,37,47,37,47,37,36,90,77,52,81,61,37,61,104,99,90,75,74,69,64,48,64,115,74,69,99,33,39,119,36,44,63,45,83,51,54,123,40,66,104,83,64,115,64,115,74,66,77,73,74,66,74,66]
private def lb_350_6 : List Nat := [99,33,39,119,36,44,63,45,83,51,54,123,40,66,105,100,52,81,61,104,61,104,73,66,70,73,73,66,73,66,99,90,75,49,70,64,48,64,115,99,33,39,116,36,44,63,45,83,51,54,123,40,66,104,73,49,70,49,94,64]
private def lb_350_7 : List Nat := [115,64,115,74,66,69,74,74,66,74,66,69,77,99,90,67,99,33,39,118,36,44,63,45,83,51,54,123,40,37,36,39,105,40,71,37,47,37,47,37,47,67,33,39,120,36,44,63,45,83,51,54,123,40,66,108,96]
private def lf_350 : LTree := LTree.leaf (List.append lh_350_0 lh_350_1) (List.append (List.append (List.append lb_350_0 lb_350_1) (List.append lb_350_2 lb_350_3)) (List.append (List.append lb_350_4 lb_350_5) (List.append lb_350_6 lb_350_7)))
private def lb_351_0 : List Nat := [73,99,33,37,73,36,44,63,45,83,52,52,103,116,99,35,39,98,99,33,39,88,36,44,63,47,100,55,55,38,91,99,67,37,47,37,36,99,33,39,98,36,44,63,47,100,55,57,54,96,67,35,39,110,99,75,99,67,40,69]
private def lb_351_1 : List Nat := [36,117,37,37,67,70,99,122,106,61,49,39,81,61,105,61,105,73,65,66,65,65,72,73,68,57,114,59,47,57,115,57,114,58,91,58,91,70,90,68,36,116,99,78,65,71,64,47,64,58,65,69,64,47,64,58,99,122,110,64]
private def lb_351_2 : List Nat := [58,65,69,64,47,64,114,64,114,74,66,74,65,74,65,74,75,64,49,64,114,64,114,99,35,39,111,74,66,74,65,74,65,74,66,74,75,99,33,39,111,36,44,63,45,83,51,54,123,39,64,73,63,61,104,61,104,55,115,55]
private def lb_351_3 : List Nat := [115,80,67,71,36,116,36,116,99,122,112,67,71,67,69,68,36,68,36,37,47,37,47,75,66,66,65,65,72,65,72,67,69,68,36,68,36,37,47,37,47,65,73,75,66,99,122,112,67,71,36,116,36,116,46,48,67,69,68,36]
private def lb_351_4 : List Nat := [68,36,37,47,37,47,65,73,75,66,65,72,65,72,65,72,65,72,99,35,39,112,99,74,99,33,37,71,36,44,63,47,100,57,52,90,106,67,71,67,71,75,72,75,66,99,35,39,113,66,75,66,65,99,76,36,116,99,90,67]
private def lb_351_5 : List Nat := [36,118,36,117,37,50,37,40,90,67,36,118,36,117,37,50,37,40,90,69,57,116,59,49,59,58,57,116,68,38,57,114,58,91,58,91,79,62,70,62,70,61,37,61,104,62,71,62,70,99,122,111,61,37,61,104,62,71,62,70]
private def lb_351_6 : List Nat := [61,104,61,104,73,66,73,65,73,66,73,66,73,76,61,37,61,37,61,104,61,104,73,66,73,65,73,66,73,66,99,122,111,62,70,62,70,61,37,61,104,62,71,62,70,61,37,61,37,61,104,61,104,73,66,73,65,73,66,73]
private def lb_351_7 : List Nat := [66,73,76,73,76,73,66,71,72,71,72,72,65,71,72,99,67,99,90,74,61,105,99,33,39,37,36,44,63,45,83,51,57,50,57,61,105,42,70,73,67,67,66,99,107,51,104,55,91,55,91,51,104,52,48,70,72,69,74,69]
private def lb_351_8 : List Nat := [74,72,71,66,71,99,33,39,97,36,44,63,47,100,55,57,50,57,75,99,76,55,91,55,91,67,71,56,36,67,70,55,91,75,72,75,65,99,122,108,55,91,55,91,56,36,67,70,75,72,75,65,67,66,71,72,71,72,99,35]
private def lb_351_9 : List Nat := [39,114,71,72,71,72,55,91,55,91,99,76,67,71,55,91,55,91,99,122,108,67,71,67,70,75,72,66,71,75,66,71,72,71,72,67,70,75,72,71,73,99,122,108,67,71,55,91,55,91,42,59,67,70,75,72,71,73,75,66]
private def lb_351_10 : List Nat := [71,72,71,72,75,66,71,72,71,72,99,33,39,43,36,44,63,45,83,51,59,74,59,58,91,99,109,61,104,43,47,42,69,55,105,73,66,71,72,71,72,99,90,76,67,70,55,91,55,91,67,70,56,37,99,122,108,67,70,55]
private def lb_351_11 : List Nat := [91,55,91,67,70,56,37,55,91,75,72,72,75,72,65,75,66,71,72,55,91,75,72,99,122,108,67,70,55,91,55,91,40,50,55,91,75,72,66,73,75,66,71,72,71,72,99,122,108,67,70,55,91,55,91,56,37,42,69,75]
private def lb_351_12 : List Nat := [72,67,73,75,66,71,72,71,72,75,66,71,72,71,72,72,65,72,71,71,72,99,68,99,90,74,61,38,61,38,99,33,39,73,36,44,63,45,83,51,57,50,57,45,80,99,107,51,104,51,104,36,116,36,116,51,93,65,74,72]
private def lb_351_13 : List Nat := [65,72,71,68,66,99,107,51,104,51,104,37,47,36,116,52,48,69,74,72,65,69,74,66,65,99,33,39,79,36,44,63,45,83,51,57,50,57,75,99,76,67,71,36,116,36,116,99,122,108,67,71,67,69,75,66,66,65,65,72]
private def lb_351_14 : List Nat := [65,72,67,69,65,73,75,66,99,122,108,67,71,36,116,36,116,46,48,67,69,65,73,75,66,65,72,65,72,65,72,65,72,99,76,67,71,36,116,36,116,37,60,67,69,36,116,75,71,99,33,39,114,36,44,63,45,83,51,54]
private def lb_351_15 : List Nat := [123,40,63,56,100,99,122,108,36,116,36,116,37,60,67,69,75,71,68,66,65,72,65,72,65,72,65,72,36,116,36,116,99,33,39,87,36,44,63,45,83,51,59,74,59,57,114,99,90,76,67,70,67,70,37,58,36,116,37,58]
private def lb_351_16 : List Nat := [99,122,108,67,70,67,70,37,58,36,116,37,58,36,116,72,75,75,66,72,71,65,72,36,116,99,122,108,67,70,37,58,36,116,40,50,36,116,75,66,66,73,65,72,65,72,75,66,99,122,108,67,70,37,58,36,116,37,58,45]
private def lb_351_17 : List Nat := [80,68,73,75,66,65,72,65,72,65,72,65,72,72,65,72,71,65,72,99,35,39,117,99,70,99,74,67,70,99,107,64,116,37,47,36,117,74,67,74,66,74,66,72,71,73,70,65,72,99,107,70,81,64,48,36,117,72,70,74]
private def lb_351_18 : List Nat := [66,74,66,72,71,61,37,61,104,99,74,67,70,75,72,73,70,99,107,55,115,55,91,64,49,74,66,74,68,74,66,74,66,72,65,71,72,99,33,39,115,36,44,63,47,100,55,57,50,68,35,39,123]
private def lf_351 : LTree := LTree.leaf ([75,36,43,100,36,82,76,38,115,50,45,106,120,52,89,100,124,65,72,66,67,66,68,66,69,66,70,67,72,68,72,69,72,70,72,71,72] : List Nat) (List.append (List.append (List.append (List.append lb_351_0 lb_351_1) (List.append lb_351_2 lb_351_3)) (List.append (List.append lb_351_4 lb_351_5) (List.append lb_351_6 (List.append lb_351_7 lb_351_8)))) (List.append (List.append (List.append lb_351_9 lb_351_10) (List.append lb_351_11 (List.append lb_351_12 lb_351_13))) (List.append (List.append lb_351_14 lb_351_15) (List.append lb_351_16 (List.append lb_351_17 lb_351_18)))))
private def lb_352_0 : List Nat := [72,99,72,99,67,99,67,69,99,73,99,105,69,66,69,65,71,66,48,93,99,122,105,48,93,69,66,71,66,69,66,69,65,99,122,105,48,93,69,66,69,65,69,66,71,66,69,66,71,66,99,73,48,93,55,91,48,93,69,72]
private def lb_352_1 : List Nat := [99,122,105,48,93,55,91,69,72,66,70,69,66,71,66,99,122,105,48,93,69,72,67,70,69,66,71,66,69,66,71,66,99,35,36,125,73,49,59,99,74,43,49,99,33,36,125,36,44,63,45,83,51,58,98,59,99,122,105,49]
private def lb_352_2 : List Nat := [59,48,82,69,66,69,68,72,65,69,66,71,66,99,122,105,49,59,48,94,69,66,72,67,72,65,69,66,71,66,99,122,105,49,59,48,82,49,59,69,66,69,75,72,65,69,66,71,66,67,70,67,66,99,122,106,43,49,48,91]
private def lb_352_3 : List Nat := [69,71,67,70,67,66,67,66,67,66,99,105,69,66,71,66,69,66,99,73,69,66,99,35,37,36,69,66,71,66,99,90,73,49,59,42,70,69,66,99,33,37,36,36,44,63,45,83,51,54,123,64,69,66,71,66,69,66,71,66]
private def lb_352_4 : List Nat := [98,69,67,35,37,46,99,73,99,35,37,56,99,35,37,67,99,35,37,70,99,35,37,73,99,67,99,35,37,76,35,37,85,99,68,99,35,37,86,35,37,103,99,69,99,35,37,104,99,35,37,105,99,73,99,67,74,61,48,55]
private def lb_352_5 : List Nat := [91,61,48,55,91,73,72,99,122,106,61,48,55,91,55,91,73,72,66,69,73,66,71,66,71,72,99,122,106,61,48,55,91,73,72,67,69,73,66,71,66,71,72,73,66,71,66,71,72,99,67,37,36,67,68,49,59,49,59,76]
private def lb_352_6 : List Nat := [61,48,61,48,37,36,36,116,61,105,61,105,99,122,108,61,48,37,36,36,116,61,105,61,105,73,66,66,69,65,72,65,72,73,66,99,122,108,61,48,37,36,61,105,61,105,68,69,73,66,65,72,65,72,65,72,65,72,99,106]
private def lb_352_7 : List Nat := [49,59,69,66,69,66,66,73,72,65,72,71,35,37,119,99,35,38,36,98,69,99,72,99,67,99,35,38,39,98,69,35,38,66,99,68,99,35,38,67,98,69,35,38,89,99,35,38,120,98,69,99,72,99,67,99,33,38,39,36]
private def lb_352_8 : List Nat := [44,63,45,83,51,57,54,96,98,69,35,38,123,67,66,99,67,99,35,39,36,99,35,39,38,35,39,67,98,69,99,72,99,68,99,33,38,67,36,44,63,45,83,51,57,54,96,98,69,35,39,70,68,66,99,35,39,88,98,69]
private def lb_352_9 : List Nat := [99,72,99,35,39,94,99,67,99,33,39,36,36,44,63,45,83,51,57,54,96,99,33,39,38,36,44,63,45,83,51,57,54,96,35,39,96,99,33,39,88,36,44,63,45,83,51,57,54,96,99,35,39,125,98,69]
private def lf_352 : LTree := LTree.leaf ([73,36,43,100,36,82,76,38,115,50,124,66,67,66,68,66,69,66,70] : List Nat) (List.append (List.append (List.append lb_352_0 lb_352_1) (List.append lb_352_2 (List.append lb_352_3 lb_352_4))) (List.append (List.append lb_352_5 lb_352_6) (List.append lb_352_7 (List.append lb_352_8 lb_352_9))))
private def lf_353 : LTree := LTree.leaf ([72,36,43,100,36,82,76,41,49,55,124] : List Nat) ([66,99,67,99,67,35,36,48,67,35,36,123,98,69,35,40,36] : List Nat)
private def dagTree : LTree := (LTree.node 177 (LTree.node 88 (LTree.node 44 (LTree.node 22 (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_0 lf_1) (LTree.node 1 lf_2 (LTree.node 1 lf_3 lf_4))) (LTree.node 3 (LTree.node 1 lf_5 (LTree.node 1 lf_6 lf_7)) (LTree.node 1 lf_8 (LTree.node 1 lf_9 lf_10)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_11 lf_12) (LTree.node 1 lf_13 (LTree.node 1 lf_14 lf_15))) (LTree.node 3 (LTree.node 1 lf_16 (LTree.node 1 lf_17 lf_18)) (LTree.node 1 lf_19 (LTree.node 1 lf_20 lf_21))))) (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_22 lf_23) (LTree.node 1 lf_24 (LTree.node 1 lf_25 lf_26))) (LTree.node 3 (LTree.node 1 lf_27 (LTree.node 1 lf_28 lf_29)) (LTree.node 1 lf_30 (LTree.node 1 lf_31 lf_32)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_33 lf_34) (LTree.node 1 lf_35 (LTree.node 1 lf_36 lf_37))) (LTree.node 3 (LTree.node 1 lf_38 (LTree.node 1 lf_39 lf_40)) (LTree.node 1 lf_41 (LTree.node 1 lf_42 lf_43)))))) (LTree.node 22 (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_44 lf_45) (LTree.node 1 lf_46 (LTree.node 1 lf_47 lf_48))) (LTree.node 3 (LTree.node 1 lf_49 (LTree.node 1 lf_50 lf_51)) (LTree.node 1 lf_52 (LTree.node 1 lf_53 lf_54)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_55 lf_56) (LTree.node 1 lf_57 (LTree.node 1 lf_58 lf_59))) (LTree.node 3 (LTree.node 1 lf_60 (LTree.node 1 lf_61 lf_62)) (LTree.node 1 lf_63 (LTree.node 1 lf_64 lf_65))))) (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_66 lf_67) (LTree.node 1 lf_68 (LTree.node 1 lf_69 lf_70))) (LTree.node 3 (LTree.node 1 lf_71 (LTree.node 1 lf_72 lf_73)) (LTree.node 1 lf_74 (LTree.node 1 lf_75 lf_76)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_77 lf_78) (LTree.node 1 lf_79 (LTree.node 1 lf_80 lf_81))) (LTree.node 3 (LTree.node 1 lf_82 (LTree.node 1 lf_83 lf_84)) (LTree.node 1 lf_85 (LTree.node 1 lf_86 lf_87))))))) (LTree.node 44 (LTree.node 22 (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_88 lf_89) (LTree.node 1 lf_90 (LTree.node 1 lf_91 lf_92))) (LTree.node 3 (LTree.node 1 lf_93 (LTree.node 1 lf_94 lf_95)) (LTree.node 1 lf_96 (LTree.node 1 lf_97 lf_98)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_99 lf_100) (LTree.node 1 lf_101 (LTree.node 1 lf_102 lf_103))) (LTree.node 3 (LTree.node 1 lf_104 (LTree.node 1 lf_105 lf_106)) (LTree.node 1 lf_107 (LTree.node 1 lf_108 lf_109))))) (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_110 lf_111) (LTree.node 1 lf_112 (LTree.node 1 lf_113 lf_114))) (LTree.node 3 (LTree.node 1 lf_115 (LTree.node 1 lf_116 lf_117)) (LTree.node 1 lf_118 (LTree.node 1 lf_119 lf_120)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_121 lf_122) (LTree.node 1 lf_123 (LTree.node 1 lf_124 lf_125))) (LTree.node 3 (LTree.node 1 lf_126 (LTree.node 1 lf_127 lf_128)) (LTree.node 1 lf_129 (LTree.node 1 lf_130 lf_131)))))) (LTree.node 22 (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_132 lf_133) (LTree.node 1 lf_134 (LTree.node 1 lf_135 lf_136))) (LTree.node 3 (LTree.node 1 lf_137 (LTree.node 1 lf_138 lf_139)) (LTree.node 1 lf_140 (LTree.node 1 lf_141 lf_142)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_143 lf_144) (LTree.node 1 lf_145 (LTree.node 1 lf_146 lf_147))) (LTree.node 3 (LTree.node 1 lf_148 (LTree.node 1 lf_149 lf_150)) (LTree.node 1 lf_151 (LTree.node 1 lf_152 lf_153))))) (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_154 lf_155) (LTree.node 1 lf_156 (LTree.node 1 lf_157 lf_158))) (LTree.node 3 (LTree.node 1 lf_159 (LTree.node 1 lf_160 lf_161)) (LTree.node 1 lf_162 (LTree.node 1 lf_163 lf_164)))) (LTree.node 6 (LTree.node 3 (LTree.node 1 lf_165 (LTree.node 1 lf_166 lf_167)) (LTree.node 1 lf_168 (LTree.node 1 lf_169 lf_170))) (LTree.node 3 (LTree.node 1 lf_171 (LTree.node 1 lf_172 lf_173)) (LTree.node 1 lf_174 (LTree.node 1 lf_175 lf_176)))))))) (LTree.node 88 (LTree.node 44 (LTree.node 22 (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_177 lf_178) (LTree.node 1 lf_179 (LTree.node 1 lf_180 lf_181))) (LTree.node 3 (LTree.node 1 lf_182 (LTree.node 1 lf_183 lf_184)) (LTree.node 1 lf_185 (LTree.node 1 lf_186 lf_187)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_188 lf_189) (LTree.node 1 lf_190 (LTree.node 1 lf_191 lf_192))) (LTree.node 3 (LTree.node 1 lf_193 (LTree.node 1 lf_194 lf_195)) (LTree.node 1 lf_196 (LTree.node 1 lf_197 lf_198))))) (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_199 lf_200) (LTree.node 1 lf_201 (LTree.node 1 lf_202 lf_203))) (LTree.node 3 (LTree.node 1 lf_204 (LTree.node 1 lf_205 lf_206)) (LTree.node 1 lf_207 (LTree.node 1 lf_208 lf_209)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_210 lf_211) (LTree.node 1 lf_212 (LTree.node 1 lf_213 lf_214))) (LTree.node 3 (LTree.node 1 lf_215 (LTree.node 1 lf_216 lf_217)) (LTree.node 1 lf_218 (LTree.node 1 lf_219 lf_220)))))) (LTree.node 22 (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_221 lf_222) (LTree.node 1 lf_223 (LTree.node 1 lf_224 lf_225))) (LTree.node 3 (LTree.node 1 lf_226 (LTree.node 1 lf_227 lf_228)) (LTree.node 1 lf_229 (LTree.node 1 lf_230 lf_231)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_232 lf_233) (LTree.node 1 lf_234 (LTree.node 1 lf_235 lf_236))) (LTree.node 3 (LTree.node 1 lf_237 (LTree.node 1 lf_238 lf_239)) (LTree.node 1 lf_240 (LTree.node 1 lf_241 lf_242))))) (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_243 lf_244) (LTree.node 1 lf_245 (LTree.node 1 lf_246 lf_247))) (LTree.node 3 (LTree.node 1 lf_248 (LTree.node 1 lf_249 lf_250)) (LTree.node 1 lf_251 (LTree.node 1 lf_252 lf_253)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_254 lf_255) (LTree.node 1 lf_256 (LTree.node 1 lf_257 lf_258))) (LTree.node 3 (LTree.node 1 lf_259 (LTree.node 1 lf_260 lf_261)) (LTree.node 1 lf_262 (LTree.node 1 lf_263 lf_264))))))) (LTree.node 44 (LTree.node 22 (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_265 lf_266) (LTree.node 1 lf_267 (LTree.node 1 lf_268 lf_269))) (LTree.node 3 (LTree.node 1 lf_270 (LTree.node 1 lf_271 lf_272)) (LTree.node 1 lf_273 (LTree.node 1 lf_274 lf_275)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_276 lf_277) (LTree.node 1 lf_278 (LTree.node 1 lf_279 lf_280))) (LTree.node 3 (LTree.node 1 lf_281 (LTree.node 1 lf_282 lf_283)) (LTree.node 1 lf_284 (LTree.node 1 lf_285 lf_286))))) (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_287 lf_288) (LTree.node 1 lf_289 (LTree.node 1 lf_290 lf_291))) (LTree.node 3 (LTree.node 1 lf_292 (LTree.node 1 lf_293 lf_294)) (LTree.node 1 lf_295 (LTree.node 1 lf_296 lf_297)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_298 lf_299) (LTree.node 1 lf_300 (LTree.node 1 lf_301 lf_302))) (LTree.node 3 (LTree.node 1 lf_303 (LTree.node 1 lf_304 lf_305)) (LTree.node 1 lf_306 (LTree.node 1 lf_307 lf_308)))))) (LTree.node 22 (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_309 lf_310) (LTree.node 1 lf_311 (LTree.node 1 lf_312 lf_313))) (LTree.node 3 (LTree.node 1 lf_314 (LTree.node 1 lf_315 lf_316)) (LTree.node 1 lf_317 (LTree.node 1 lf_318 lf_319)))) (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_320 lf_321) (LTree.node 1 lf_322 (LTree.node 1 lf_323 lf_324))) (LTree.node 3 (LTree.node 1 lf_325 (LTree.node 1 lf_326 lf_327)) (LTree.node 1 lf_328 (LTree.node 1 lf_329 lf_330))))) (LTree.node 11 (LTree.node 5 (LTree.node 2 (LTree.node 1 lf_331 lf_332) (LTree.node 1 lf_333 (LTree.node 1 lf_334 lf_335))) (LTree.node 3 (LTree.node 1 lf_336 (LTree.node 1 lf_337 lf_338)) (LTree.node 1 lf_339 (LTree.node 1 lf_340 lf_341)))) (LTree.node 6 (LTree.node 3 (LTree.node 1 lf_342 (LTree.node 1 lf_343 lf_344)) (LTree.node 1 lf_345 (LTree.node 1 lf_346 lf_347))) (LTree.node 3 (LTree.node 1 lf_348 (LTree.node 1 lf_349 lf_350)) (LTree.node 1 lf_351 (LTree.node 1 lf_352 lf_353)))))))))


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
private theorem chk_22 : verifyRange dagTree 330 15 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem chk_23 : verifyRange dagTree 345 9 = true := rfl
private theorem chk_all : verifyRange dagTree 0 354 = true := by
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
  have h22 : verifyRange dagTree 0 345 = true := verifyRange_append dagTree 330 15 0 h21 chk_22
  have h23 : verifyRange dagTree 0 354 = true := verifyRange_append dagTree 345 9 0 h22 chk_23
  exact h23


private theorem root_hdr_eq : parseHdr (dagTree.getHdr 353) =
    (7,
     [[1, 3, 6], [0, 6], [6], [0], [], [], [0, 1, 2]],
     [[], [], [], [], [], [], []]) := by
  rfl

end LeafProof

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro n G _ hdeg D hD hdom a b c d2 d3 ha hb hc hd2 hd3 hd2a hd2b hd3a hd3b hd32 hab hbc hca hcd2 had3
  by_contra hNoC
  have hNoC' : ¬ DagSoundness.HasPow2Cycle G := by
    rintro ⟨k, v, γ, hk, hcyc, hlen⟩
    exact hNoC ⟨k, v, γ, hk, hcyc, hlen⟩
  have hroot := DagSoundness.verifyRange_sound hdeg hD hdom hNoC' dagTree 354 chk_all 353 (by omega)
  rw [root_hdr_eq] at hroot
  dsimp only at hroot
  have hab_ne : a ≠ b := G.ne_of_adj hab
  obtain ⟨d4, d5, h4D, h5D, h4a, h4b, h42, h43, h5a, h5b, h52, h53, h54⟩ :=
    DagSoundness.exists_two_rem hD ha hb hd2 hd3 hab_ne hd2a hd2b hd3a hd3b hd32
  let φ : Nat → Fin n := fun
    | 0 => a | 1 => b | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5 | 6 => c | _ => a
  have hφD : ∀ i, i < 6 → φ i ∈ D := by
    intro i hi
    match i, hi with
    | 0, _ => exact ha | 1, _ => exact hb | 2, _ => exact hd2
    | 3, _ => exact hd3 | 4, _ => exact h4D | 5, _ => exact h5D
  have hinj : ∀ i j, i < 7 → j < 7 → i ≠ j → φ i ≠ φ j := by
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
    | 1, _, 0, _ => exact hab_ne.symm
    | 1, _, 1, _ => exact absurd rfl hij
    | 1, _, 2, _ => exact hd2b.symm
    | 1, _, 3, _ => exact hd3b.symm
    | 1, _, 4, _ => exact h4b.symm
    | 1, _, 5, _ => exact h5b.symm
    | 1, _, 6, _ => exact hD_ne _ _ hb hc
    | 2, _, 0, _ => exact hd2a
    | 2, _, 1, _ => exact hd2b
    | 2, _, 2, _ => exact absurd rfl hij
    | 2, _, 3, _ => exact hd32.symm
    | 2, _, 4, _ => exact h42.symm
    | 2, _, 5, _ => exact h52.symm
    | 2, _, 6, _ => exact hD_ne _ _ hd2 hc
    | 3, _, 0, _ => exact hd3a
    | 3, _, 1, _ => exact hd3b
    | 3, _, 2, _ => exact hd32
    | 3, _, 3, _ => exact absurd rfl hij
    | 3, _, 4, _ => exact h43.symm
    | 3, _, 5, _ => exact h53.symm
    | 3, _, 6, _ => exact hD_ne _ _ hd3 hc
    | 4, _, 0, _ => exact h4a
    | 4, _, 1, _ => exact h4b
    | 4, _, 2, _ => exact h42
    | 4, _, 3, _ => exact h43
    | 4, _, 4, _ => exact absurd rfl hij
    | 4, _, 5, _ => exact h54.symm
    | 4, _, 6, _ => exact hD_ne _ _ h4D hc
    | 5, _, 0, _ => exact h5a
    | 5, _, 1, _ => exact h5b
    | 5, _, 2, _ => exact h52
    | 5, _, 3, _ => exact h53
    | 5, _, 4, _ => exact h54
    | 5, _, 5, _ => exact absurd rfl hij
    | 5, _, 6, _ => exact hD_ne _ _ h5D hc
    | 6, _, 0, _ => exact (hD_ne _ _ ha hc).symm
    | 6, _, 1, _ => exact (hD_ne _ _ hb hc).symm
    | 6, _, 2, _ => exact (hD_ne _ _ hd2 hc).symm
    | 6, _, 3, _ => exact (hD_ne _ _ hd3 hc).symm
    | 6, _, 4, _ => exact (hD_ne _ _ h4D hc).symm
    | 6, _, 5, _ => exact (hD_ne _ _ h5D hc).symm
    | 6, _, 6, _ => exact absurd rfl hij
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
    have hi : i < 7 := by
      by_contra hge
      have : DagSoundness.getRow [[1, 3, 6], [0, 6], [6], [0], [], [], [0, 1, 2]] i = [] :=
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
              exact hcd2.symm
    | 3, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl
              exact had3.symm
    | 4, _ => simp [DagSoundness.getRow] at hj_mem
    | 5, _ => simp [DagSoundness.getRow] at hj_mem
    | 6, _ => simp only [DagSoundness.getRow, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
              rcases hj_mem with rfl | rfl | rfl
              · exact hca
              · exact hbc.symm
              · exact hcd2
  · intro i j hij _
    have hi : i < 7 := by
      by_contra hge
      have : DagSoundness.getRow [[], [], [], [], [], [], []] i = [] :=
        DagSoundness.getRow_ge _ i (by simp; omega)
      simp [DagSoundness.isAdj, this, DagSoundness.memNat] at hij
    match i, hi with
    | 0, _ => simp [DagSoundness.isAdj, DagSoundness.getRow, DagSoundness.memNat] at hij
    | 1, _ => simp [DagSoundness.isAdj, DagSoundness.getRow, DagSoundness.memNat] at hij
    | 2, _ => simp [DagSoundness.isAdj, DagSoundness.getRow, DagSoundness.memNat] at hij
    | 3, _ => simp [DagSoundness.isAdj, DagSoundness.getRow, DagSoundness.memNat] at hij
    | 4, _ => simp [DagSoundness.isAdj, DagSoundness.getRow, DagSoundness.memNat] at hij
    | 5, _ => simp [DagSoundness.isAdj, DagSoundness.getRow, DagSoundness.memNat] at hij
    | 6, _ => simp [DagSoundness.isAdj, DagSoundness.getRow, DagSoundness.memNat] at hij
