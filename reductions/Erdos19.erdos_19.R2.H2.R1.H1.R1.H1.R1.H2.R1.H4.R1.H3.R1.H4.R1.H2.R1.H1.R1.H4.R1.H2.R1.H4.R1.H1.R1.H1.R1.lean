import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-! Proof of H1 for K = 7, pd <= 9: every phi-minimal assignment has residual degree at most 6. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace R7B2Decide

private def c2 (n : Nat) : Nat := n * (n - 1) / 2
private def b2n (b : Bool) : Nat := if b then 1 else 0

private structure V4 where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  deriving DecidableEq

private def V4.get (v : V4) : Nat → Nat
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | _ => v.x3

private structure B4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving DecidableEq

private def B4.get (b : B4) : Nat → Bool
  | 0 => b.b0 | 1 => b.b1 | 2 => b.b2 | _ => b.b3

private def B4.cnt (b : B4) : Nat :=
  b2n b.b0 + b2n b.b1 + b2n b.b2 + b2n b.b3

private def B4.ovCnt (a b : B4) : Nat :=
  b2n (a.b0 && b.b0) + b2n (a.b1 && b.b1) + b2n (a.b2 && b.b2) + b2n (a.b3 && b.b3)

private structure B5 where
  e0 : Bool
  e1 : Bool
  e2 : Bool
  e3 : Bool
  e4 : Bool
  deriving DecidableEq

private def B5.ofNat (m : Nat) : B5 :=
  ⟨m % 2 == 1, (m / 2) % 2 == 1, (m / 4) % 2 == 1, (m / 8) % 2 == 1, (m / 16) % 2 == 1⟩

private def B5.toNat (e : B5) : Nat :=
  b2n e.e0 + 2 * b2n e.e1 + 4 * b2n e.e2 + 8 * b2n e.e3 + 16 * b2n e.e4

private theorem B5.ofNat_toNat (e : B5) : B5.ofNat e.toNat = e := by
  cases e with | mk a0 a1 a2 a3 a4 =>
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl

private theorem B5.toNat_le (e : B5) : e.toNat ≤ 31 := by
  cases e with | mk a0 a1 a2 a3 a4 =>
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

private def degB5 (e : B5) : V4 :=
  ⟨b2n e.e0 + b2n e.e1 + b2n e.e2,
   b2n e.e0 + b2n e.e3 + b2n e.e4,
   b2n e.e1 + b2n e.e3,
   b2n e.e2 + b2n e.e4⟩

private def b4Forb (m : B4) : B5 :=
  ⟨m.b0 && m.b1, m.b0 && m.b2, m.b0 && m.b3, m.b1 && m.b2, m.b1 && m.b3⟩

private def B5.disj (a b : B5) : Bool :=
  !(a.e0 && b.e0) && !(a.e1 && b.e1) && !(a.e2 && b.e2) && !(a.e3 && b.e3) && !(a.e4 && b.e4)

private def anyUp : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | n + 1, lo, f => f lo || anyUp n (lo + 1) f

private def anyRange (lo hi : Nat) (f : Nat → Bool) : Bool :=
  if hi < lo then false else anyUp (hi + 1 - lo) lo f

private theorem anyUp_eq_true {n lo x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x < lo + n) (hf : f x = true) : anyUp n lo f = true := by
  induction n generalizing lo with
  | zero => omega
  | succ k ih =>
    unfold anyUp
    by_cases hx : x = lo
    · subst hx; simp [hf]
    · simp only [Bool.or_eq_true]; exact Or.inr (ih (by omega) (by omega))

private theorem anyRange_eq_true {lo hi x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hf : f x = true) : anyRange lo hi f = true := by
  unfold anyRange
  rw [if_neg (by omega)]
  exact anyUp_eq_true hlo (by omega) hf

private def anyBool (f : Bool → Bool) : Bool := f false || f true

private theorem anyBool_eq_true {b : Bool} {f : Bool → Bool} (hf : f b = true) : anyBool f = true := by
  unfold anyBool; cases b <;> simp [hf]

private def pop3 (m : Nat) : Nat :=
  b2n (m % 2 == 1) + b2n ((m / 2) % 2 == 1) + b2n ((m / 4) % 2 == 1)

private def bit3 (m c : Nat) : Bool :=
  match c with
  | 0 => m % 2 == 1
  | 1 => (m / 2) % 2 == 1
  | _ => (m / 4) % 2 == 1

private def sub3 (a b : Nat) : Bool :=
  (!bit3 a 0 || bit3 b 0) && (!bit3 a 1 || bit3 b 1) && (!bit3 a 2 || bit3 b 2)

private def cov3 (a b : Nat) : Bool :=
  (bit3 a 0 || bit3 b 0) && (bit3 a 1 || bit3 b 1) && (bit3 a 2 || bit3 b 2)

private def ov3 (a b : Nat) : Nat :=
  b2n (bit3 a 0 && bit3 b 0) + b2n (bit3 a 1 && bit3 b 1) + b2n (bit3 a 2 && bit3 b 2)

private def forcedA3 (um base csz2 : Nat) : Nat :=
  b2n (bit3 um 0 && !bit3 base 0 && !bit3 csz2 0) +
  b2n (bit3 um 1 && !bit3 base 1 && !bit3 csz2 1) +
  b2n (bit3 um 2 && !bit3 base 2 && !bit3 csz2 2)

private def mk3 (a0 a1 a2 : Bool) : Nat :=
  b2n a0 + 2 * b2n a1 + 4 * b2n a2

private theorem mk3_le (a0 a1 a2 : Bool) : mk3 a0 a1 a2 ≤ 7 := by
  cases a0 <;> cases a1 <;> cases a2 <;> decide

private def reqC (nw0 nw1 nw2 nw3 u0 u1 u2 u3 col : Nat) : Nat :=
  max (max (if nw0 > 0 && !bit3 u0 col then nw0 else 0) (if nw1 > 0 && !bit3 u1 col then nw1 else 0))
      (max (if nw2 > 0 && !bit3 u2 col then nw2 else 0) (if nw3 > 0 && !bit3 u3 col then nw3 else 0))

private def reqCovMin (t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3 : Nat) : Nat :=
  max (reqC nw0 nw1 nw2 nw3 u0 u1 u2 u3 0) t0 +
  max (reqC nw0 nw1 nw2 nw3 u0 u1 u2 u3 1) t1 +
  reqC nw0 nw1 nw2 nw3 u0 u1 u2 u3 2

private def reqMax (t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3 : Nat) : Nat :=
  max (max (reqC nw0 nw1 nw2 nw3 u0 u1 u2 u3 0) (max (reqC nw0 nw1 nw2 nw3 u0 u1 u2 u3 1) (reqC nw0 nw1 nw2 nw3 u0 u1 u2 u3 2)))
      (max t0 t1)

private def eRYsub (nw0 nw1 nw2 nw3 u0 u1 u2 u3 nY6 : Nat) : Nat :=
  (if u0 == 7 then min nY6 nw0 else 0) +
  (if u1 == 7 then min nY6 nw1 else 0) +
  (if u2 == 7 then min nY6 nw2 else 0) +
  (if u3 == 7 then min nY6 nw3 else 0)

private theorem reqCovMin_ge (t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3 : Nat) :
    t0 + t1 ≤ reqCovMin t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3 := by
  unfold reqCovMin
  have h0 : t0 ≤ max (reqC nw0 nw1 nw2 nw3 u0 u1 u2 u3 0) t0 := Nat.le_max_right _ _
  have h1 : t1 ≤ max (reqC nw0 nw1 nw2 nw3 u0 u1 u2 u3 1) t1 := Nat.le_max_right _ _
  omega

private theorem reqMax_ge (t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3 : Nat) :
    max t0 t1 ≤ reqMax t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3 := by
  unfold reqMax; exact Nat.le_max_right _ _

private theorem eRYsub_le (nw0 nw1 nw2 nw3 u0 u1 u2 u3 nY6 : Nat) :
    eRYsub nw0 nw1 nw2 nw3 u0 u1 u2 u3 nY6 ≤ nw0 + nw1 + nw2 + nw3 := by
  unfold eRYsub
  have h0 : (if u0 == 7 then min nY6 nw0 else 0) ≤ nw0 := by cases (u0 == 7) <;> simp [Nat.min_le_right]
  have h1 : (if u1 == 7 then min nY6 nw1 else 0) ≤ nw1 := by cases (u1 == 7) <;> simp [Nat.min_le_right]
  have h2 : (if u2 == 7 then min nY6 nw2 else 0) ≤ nw2 := by cases (u2 == 7) <;> simp [Nat.min_le_right]
  have h3 : (if u3 == 7 then min nY6 nw3 else 0) ≤ nw3 := by cases (u3 == 7) <;> simp [Nat.min_le_right]
  omega

private def checkNE (t0 t1 P eRYW pdBase ruBase exPd exRU covMin maxReq wFull exT csz2_2 : Nat)
    (nw0 nw1 nw2 nw3 u0 u1 u2 u3 nY6 eAY : Nat) : Bool :=
  if nY6 > min 5 (7 - maxReq) then false
  else if nY6 > 0 && 1 + wFull + (7 - nY6) < 6 then false
  else
    let maxRY6W := eRYsub nw0 nw1 nw2 nw3 u0 u1 u2 u3 nY6
    let eRY := 5 * nY6 - maxRY6W
    if eRY > nY6 * (7 - nY6) then false
    else if 2 * eRY + t0 + t1 + covMin + eRYW > 14 + P + 2 * eAY then false
    else
      let sp := pdBase + exPd + 2 * eRY + max (2 * eAY) (3 * nY6 - P)
      if sp > 84 then false
      else if ruBase + exRU + 2 * eRY + covMin > 100 then false
      else
        let mT := min 13 ((126 - sp) / 6)
        if mT < 3 + exT then false
        else
          let mR0 := mT - 3 - exT
          let mR := if csz2_2 == 0 then min mR0 8 else mR0
          if mR < 4 then false
          else !(c2 t0 + c2 t1 + eRY + 56 > 3 * mR + 2 * P + 3 * eAY + 21)

private def checkU (t0 t1 P eRYW pdBase ruBase : Nat) (ew : B5)
    (b0 b1 b2 b3 p0 p1 p2 p3 r0 r1 r2 r3 nw0 nw1 nw2 nw3 uh0 uh1 uh2 uh3 ma0 ma1 ma2 ma3 nY6 eAY : Nat) : Bool :=
  let mx0 := min 3 (uh0 - p0)
  let mx1 := min 3 (uh1 - p1)
  let mx2 := min 3 (uh2 - p2)
  let mx3 := min 3 (uh3 - p3)
  anyRange 0 7 fun u0 =>
    if !sub3 b0 u0 || pop3 u0 > mx0 then false
    else anyRange 0 7 fun u1 =>
      if !sub3 b1 u1 || pop3 u1 > mx1 || (ew.e0 && !cov3 u0 u1) then false
      else anyRange 0 7 fun u2 =>
        if !sub3 b2 u2 || pop3 u2 > mx2 || (ew.e1 && !cov3 u0 u2) || (ew.e3 && !cov3 u1 u2) then false
        else anyRange 0 7 fun u3 =>
          if !sub3 b3 u3 || pop3 u3 > mx3 || (ew.e2 && !cov3 u0 u3) || (ew.e4 && !cov3 u1 u3) then false
          else
            let uh20 := min 7 (min (4 + pop3 u0) ((11 - r0 + ma0) / 2))
            let uh21 := min 7 (min (4 + pop3 u1) ((11 - r1 + ma1) / 2))
            let uh22 := min 7 (min (4 + pop3 u2) ((11 - r2 + ma2) / 2))
            let uh23 := min 7 (min (4 + pop3 u3) ((11 - r3 + ma3) / 2))
            if (ew.e0 && uh20 + uh21 < 7 + ov3 u0 u1) ||
               (ew.e1 && uh20 + uh22 < 7 + ov3 u0 u2) ||
               (ew.e2 && uh20 + uh23 < 7 + ov3 u0 u3) ||
               (ew.e3 && uh21 + uh22 < 7 + ov3 u1 u2) ||
               (ew.e4 && uh21 + uh23 < 7 + ov3 u1 u3) then false
            else
              let covMin := reqCovMin t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3
              let maxReq := reqMax t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3
              let exRU := (pop3 u0 - pop3 b0) + (pop3 u1 - pop3 b1) + (pop3 u2 - pop3 b2) + (pop3 u3 - pop3 b3)
              if ruBase + exRU + covMin > 100 then false
              else
                let wFull := b2n (u0 == 7) + b2n (u1 == 7) + b2n (u2 == 7) + b2n (u3 == 7)
                anyRange 0 7 fun csz2 =>
                  let fA0 := forcedA3 u0 b0 csz2
                  let fA1 := forcedA3 u1 b1 csz2
                  let fA2 := forcedA3 u2 b2 csz2
                  let fA3 := forcedA3 u3 b3 csz2
                  let um0 := pop3 u0 + p0; let um1 := pop3 u1 + p1
                  let um2 := pop3 u2 + p2; let um3 := pop3 u3 + p3
                  let na0 := max (1 + p0 + fA0) (2 * um0 + r0 - 11)
                  let na1 := max (1 + p1 + fA1) (2 * um1 + r1 - 11)
                  let na2 := max (p2 + fA2) (2 * um2 + r2 - 11)
                  let na3 := max (p3 + fA3) (2 * um3 + r3 - 11)
                  if na0 > ma0 || um0 > uh20 || na1 > ma1 || um1 > uh21 ||
                     na2 > ma2 || um2 > uh22 || na3 > ma3 || um3 > uh23 then false
                  else
                    let exPd := (na0 - (1 + p0)) + (na1 - (1 + p1)) + (na2 - p2) + (na3 - p3)
                    checkNE t0 t1 P eRYW pdBase ruBase exPd exRU covMin maxReq wFull
                      (pop3 csz2) (b2n (bit3 csz2 2)) nw0 nw1 nw2 nw3 u0 u1 u2 u3 nY6 eAY

private def checkEW (t0 t1 ruLim maxNY6 _hbLim : Nat)
    (b0 b1 b2 b3 cap0 cap1 cap2 cap3 : Nat) (ew : B5) : Bool :=
  let eW := degB5 ew
  let e0 := eW.x0; let e1 := eW.x1; let e2 := eW.x2; let e3 := eW.x3
  let eSum := e0 + e1 + e2 + e3
  let popB := pop3 b0 + pop3 b1 + pop3 b2 + pop3 b3
  let c2B := c2 t0 + c2 t1
  anyRange 0 2 fun p0 =>
    if 1 + p0 > cap0 then false else
    let r0Min := max e0 (if p0 > 0 then 6 else 0)
    let r0Hi := min 7 (min (cap0 - 1 - p0) (e0 + 7 - p0))
    if r0Min > r0Hi then false else
    anyRange 0 2 fun p1 =>
      if 1 + p1 > cap1 then false else
      let r1Min := max e1 (if p1 > 0 then 6 else 0)
      let r1Hi := min 7 (min (cap1 - 1 - p1) (e1 + 7 - p1))
      if r1Min > r1Hi then false else
      anyRange 0 3 fun p2 =>
        if p2 > cap2 then false else
        let r2Min := max e2 (if p2 > 0 then 6 else 0)
        let r2Hi := min 7 (min (cap2 - p2) (e2 + 7 - p2))
        if r2Min > r2Hi then false else
        anyRange 0 3 fun p3 =>
          if p3 > cap3 then false else
          let r3Min := max e3 (if p3 > 0 then 6 else 0)
          let r3Hi := min 7 (min (cap3 - p3) (e3 + 7 - p3))
          if r3Min > r3Hi then false else
          let P := p0 + p1 + p2 + p3
          if ruLim < eSum + popB + P then false else
          let mn0 := r0Min - e0; let mn1 := r1Min - e1; let mn2 := r2Min - e2; let mn3 := r3Min - e3
          let mx0 := r0Hi - e0; let mx1 := r1Hi - e1; let mx2 := r2Hi - e2; let mx3 := r3Hi - e3
          let nwMin := mn0 + mn1 + mn2 + mn3
          let nwMax := mx0 + mx1 + mx2 + mx3
          let eRYW_ru := (ruLim - eSum - popB - P) / 2
          if eRYW_ru < nwMin then false else
          anyRange 0 maxNY6 fun nY6 =>
            let eLo := if nY6 > 0 then (nY6 + 1) / 2 else 0
            let eHi := min (c2 nY6) ((3 * nY6) / 2)
            anyRange eLo eHi fun eAY =>
              let need := c2B + 35 - 2 * P - 3 * eAY
              let mTmin := max 7 (3 + (need + 2) / 3)
              if mTmin > 13 then false else
              let spMax := min 84 (126 - 6 * mTmin)
              let extra := max (2 * eAY) (3 * nY6 - P)
              if 16 + extra + eSum + 2 + 2 * P > spMax then false else
              if 14 + P + 2 * eAY < 2 * (t0 + t1) then false else
              if 45 + eSum + popB + P + 10 * nY6 + t0 + t1 > 100 then false else
              if 16 + eSum + 2 + 2 * P + 10 * nY6 + extra > spMax then false else
              let pdMax := spMax - 16 - extra
              let hi := min nwMax (min eRYW_ru (min ((pdMax - eSum - 2 - 2 * P) / 2) (14 + P + 2 * eAY - 2 * (t0 + t1))))
              let lo := max nwMin (max (10 * nY6 + 2 * (t0 + t1) - 14 - P - 2 * eAY) (5 * nY6 - nY6 * (7 - nY6)))
              if lo > hi then false else
              anyRange (max mn0 (lo - mx1 - mx2 - mx3)) (min mx0 (hi - mn1 - mn2 - mn3)) fun nw0 =>
                let r0 := e0 + nw0
                let ma0 := min (9 - r0) (cap0 - r0)
                if 1 + p0 > ma0 then false else
                let uh0 := min 7 ((11 - r0 + ma0) / 2)
                if pop3 b0 + p0 > uh0 then false else
                let f0 := decide (3 + p0 ≤ uh0)
                let ep0 := 2 * (pop3 b0 + p0) + r0 - 11 - (1 + p0)
                anyRange (max mn1 (lo - nw0 - mx2 - mx3)) (min mx1 (hi - nw0 - mn2 - mn3)) fun nw1 =>
                  let r1 := e1 + nw1
                  let ma1 := min (9 - r1) (cap1 - r1)
                  if 1 + p1 > ma1 then false else
                  let uh1 := min 7 ((11 - r1 + ma1) / 2)
                  if pop3 b1 + p1 > uh1 || (ew.e0 && uh0 + uh1 < 7) then false else
                  let f1 := decide (3 + p1 ≤ uh1)
                  let ep1 := 2 * (pop3 b1 + p1) + r1 - 11 - (1 + p1)
                  anyRange (max mn2 (lo - nw0 - nw1 - mx3)) (min mx2 (hi - nw0 - nw1 - mn3)) fun nw2 =>
                    let r2 := e2 + nw2
                    let ma2 := min (9 - r2) (cap2 - r2)
                    if p2 > ma2 then false else
                    let uh2 := min 7 ((11 - r2 + ma2) / 2)
                    if pop3 b2 + p2 > uh2 || (ew.e1 && uh0 + uh2 < 7) || (ew.e3 && uh1 + uh2 < 7) then false else
                    let f2 := decide (3 + p2 ≤ uh2)
                    let ep2 := 2 * (pop3 b2 + p2) + r2 - 11 - p2
                    anyRange (max mn3 (lo - nw0 - nw1 - nw2)) (min mx3 (hi - nw0 - nw1 - nw2)) fun nw3 =>
                      let r3 := e3 + nw3
                      let ma3 := min (9 - r3) (cap3 - r3)
                      if p3 > ma3 then false else
                      let uh3 := min 7 ((11 - r3 + ma3) / 2)
                      if pop3 b3 + p3 > uh3 || (ew.e2 && uh0 + uh3 < 7) || (ew.e4 && uh1 + uh3 < 7) then false else
                      let f3 := decide (3 + p3 ≤ uh3)
                      let wFullHi := b2n f0 + b2n f1 + b2n f2 + b2n f3
                      if nY6 > 0 && 1 + wFullHi + (7 - nY6) < 6 then false else
                      let eRYW := nw0 + nw1 + nw2 + nw3
                      let maxSub := (if f0 then min nY6 nw0 else 0) + (if f1 then min nY6 nw1 else 0) +
                                    (if f2 then min nY6 nw2 else 0) + (if f3 then min nY6 nw3 else 0)
                      let eRY0 := 5 * nY6 - maxSub
                      if eRY0 > nY6 * (7 - nY6) then false else
                      if 2 * eRY0 + 2 * (t0 + t1) + eRYW > 14 + P + 2 * eAY then false else
                      let ep := ep0 + ep1 + ep2 + (2 * (pop3 b3 + p3) + r3 - 11 - p3)
                      let pd3 := (r0 + 1 + nw0 + 2 * p0) + (r1 + 1 + nw1 + 2 * p1) + (r2 + nw2 + 2 * p2) + (r3 + nw3 + 2 * p3)
                      let ru3 := (r0 + pop3 b0 + p0 + nw0) + (r1 + pop3 b1 + p1 + nw1) + (r2 + pop3 b2 + p2 + nw2) + (r3 + pop3 b3 + p3 + nw3)
                      let pdBase := 16 + pd3
                      let ruBase := 45 + ru3
                      if ruBase + 2 * eRY0 + t0 + t1 > 100 then false else
                      let sp0 := pdBase + ep + 2 * eRY0 + extra
                      if sp0 > 84 then false else
                      let mT := min 13 ((126 - sp0) / 6)
                      if mT < 7 || c2B + eRY0 + 56 > 3 * (mT - 3) + 2 * P + 3 * eAY + 21 then false else
                      checkU t0 t1 P eRYW pdBase ruBase ew
                        b0 b1 b2 b3 p0 p1 p2 p3 r0 r1 r2 r3 nw0 nw1 nw2 nw3
                        uh0 uh1 uh2 uh3 ma0 ma1 ma2 ma3 nY6 eAY

private def checkM0M1 (m0 m1 : B4) : Bool :=
  let t0 := 3 - m0.cnt
  let t1 := 3 - m1.cnt
  let forb0 := b4Forb m0
  let forb1 := b4Forb m1
  let b0 := mk3 true m1.b0 false
  let b1 := mk3 m0.b1 true false
  let b2 := mk3 m0.b2 m1.b2 true
  let b3 := mk3 m0.b3 m1.b3 true
  let td0 := b2n m0.b0 + b2n m1.b0
  let td1 := b2n m0.b1 + b2n m1.b1
  let td2 := 1 + b2n m0.b2 + b2n m1.b2
  let td3 := 1 + b2n m0.b3 + b2n m1.b3
  let cap0 := min 9 (11 - 2 * td0)
  let cap1 := min 9 (11 - 2 * td1)
  let cap2 := min 9 (11 - 2 * td2)
  let cap3 := min 9 (11 - 2 * td3)
  let ruLim := 55 - t0 - t1
  let maxNY6 := min 5 (7 - max t0 t1)
  let maxEAY := min (c2 maxNY6) ((3 * maxNY6) / 2)
  let hbLim := 14 + 2 * maxEAY - 2 * (t0 + t1)
  anyRange 0 31 fun ewm =>
    let ew := B5.ofNat ewm
    if !B5.disj ew forb0 || !B5.disj ew forb1 then false
    else checkEW t0 t1 ruLim maxNY6 hbLim b0 b1 b2 b3 cap0 cap1 cap2 cap3 ew

private def G1 : Prop := checkM0M1 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩ = false ∧ checkM0M1 ⟨false,false,false,false⟩ ⟨true,false,false,false⟩ = false ∧ checkM0M1 ⟨false,false,false,false⟩ ⟨false,false,true,false⟩ = false ∧ checkM0M1 ⟨false,false,false,false⟩ ⟨true,false,true,false⟩ = false
private def G2 : Prop := checkM0M1 ⟨false,false,false,false⟩ ⟨false,false,false,true⟩ = false ∧ checkM0M1 ⟨false,false,false,false⟩ ⟨true,false,false,true⟩ = false ∧ checkM0M1 ⟨false,true,false,false⟩ ⟨true,false,false,false⟩ = false ∧ checkM0M1 ⟨false,true,false,false⟩ ⟨false,false,true,false⟩ = false
private def G3 : Prop := checkM0M1 ⟨false,true,false,false⟩ ⟨true,false,true,false⟩ = false ∧ checkM0M1 ⟨false,true,false,false⟩ ⟨false,false,false,true⟩ = false ∧ checkM0M1 ⟨false,true,false,false⟩ ⟨true,false,false,true⟩ = false ∧ checkM0M1 ⟨false,false,true,false⟩ ⟨true,false,false,false⟩ = false ∧ checkM0M1 ⟨false,false,true,false⟩ ⟨false,false,true,false⟩ = false
private def G4 : Prop := checkM0M1 ⟨false,false,true,false⟩ ⟨true,false,true,false⟩ = false ∧ checkM0M1 ⟨false,false,true,false⟩ ⟨false,false,false,true⟩ = false ∧ checkM0M1 ⟨false,false,true,false⟩ ⟨true,false,false,true⟩ = false ∧ checkM0M1 ⟨false,true,true,false⟩ ⟨true,false,true,false⟩ = false ∧ checkM0M1 ⟨false,true,true,false⟩ ⟨true,false,false,true⟩ = false

private theorem checkM0M1_all_false (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4)
    (m0 m1 : B4)
    (hm0 : m0.b0 = false ∧ m0.b3 = false)
    (hm1 : m1.b1 = false ∧ !(m1.b2 && m1.b3) = true)
    (hov : m0.ovCnt m1 ≤ 1) (hord : m0.cnt ≤ m1.cnt) :
    checkM0M1 m0 m1 = false := by
  rcases hG1 with ⟨k_01, k_02, k_03, k_04⟩
  rcases hG2 with ⟨k_05, k_06, k_07, k_08⟩
  rcases hG3 with ⟨k_09, k_10, k_11, k_12, k_13⟩
  rcases hG4 with ⟨k_14, k_15, k_16, k_17, k_18⟩
  rcases m0 with ⟨a0, a1, a2, a3⟩
  rcases m1 with ⟨c0, c1, c2v, c3⟩
  simp only at hm0 hm1
  rcases hm0 with ⟨rfl, rfl⟩
  rcases hm1 with ⟨rfl, hc23⟩
  cases a1 <;> cases a2 <;> cases c0 <;> cases c2v <;> cases c3
  · exact k_01
  · exact k_05
  · exact k_03
  · simp at hc23
  · exact k_02
  · exact k_06
  · exact k_04
  · simp at hc23
  · simp [B4.cnt, b2n] at hord
  · exact k_15
  · exact k_13
  · simp at hc23
  · exact k_12
  · exact k_16
  · exact k_14
  · simp at hc23
  · simp [B4.cnt, b2n] at hord
  · exact k_10
  · exact k_08
  · simp at hc23
  · exact k_07
  · exact k_11
  · exact k_09
  · simp at hc23
  · simp [B4.cnt, b2n] at hord
  · simp [B4.cnt, b2n] at hord
  · simp [B4.cnt, b2n] at hord
  · simp at hc23
  · simp [B4.cnt, b2n] at hord
  · exact k_18
  · exact k_17
  · simp at hc23

private theorem if_false_eq {c : Prop} [Decidable c] {a : Bool} (hc : ¬ c) (ha : a = true) :
    (if c then false else a) = true := by
  rw [if_neg hc]; exact ha

private theorem checkNE_sound (t0 t1 P eRYW pdBase ruBase exPd exRU covMin maxReq wFull
    exT csz2_2 nw0 nw1 nw2 nw3 u0 u1 u2 u3 nY6 eAY eRY mT R0 : Nat)
    (hnY6_le : nY6 ≤ min 5 (7 - maxReq))
    (hnY6_deg : 0 < nY6 → 6 ≤ 1 + wFull + (7 - nY6))
    (heRY_lo : 5 * nY6 ≤ eRY + eRYsub nw0 nw1 nw2 nw3 u0 u1 u2 u3 nY6)
    (heRY_hi : eRY ≤ nY6 * (7 - nY6))
    (hhb : 2 * eRY + t0 + t1 + covMin + eRYW ≤ 14 + P + 2 * eAY)
    (hru : ruBase + exRU + covMin + 2 * eRY ≤ 100)
    (hsp : pdBase + exPd + 2 * eRY + max (2 * eAY) (3 * nY6 - P) + 6 * mT ≤ 126)
    (hmT_le : mT ≤ 13)
    (hR0_lo : 4 ≤ R0) (hR0_hi : R0 + 3 + exT ≤ mT)
    (hR0_bal : csz2_2 = 0 → R0 ≤ 8)
    (hc2 : c2 t0 + c2 t1 + eRY + 56 ≤ 3 * R0 + 2 * P + 3 * eAY + 21) :
    checkNE t0 t1 P eRYW pdBase ruBase exPd exRU covMin maxReq wFull exT csz2_2
      nw0 nw1 nw2 nw3 u0 u1 u2 u3 nY6 eAY = true := by
  unfold checkNE; dsimp only
  refine if_false_eq (by omega) ?_
  refine if_false_eq (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro hpos; have := hnY6_deg hpos; omega) ?_
  refine if_false_eq (by omega) ?_
  refine if_false_eq (by omega) ?_
  refine if_false_eq (by omega) ?_
  refine if_false_eq (by omega) ?_
  refine if_false_eq (by omega) ?_
  refine if_false_eq (by
    cases h : (csz2_2 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; have h0 : csz2_2 = 0 := by simpa using h
      have := hR0_bal h0; omega) ?_
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  cases h : (csz2_2 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; have h0 : csz2_2 = 0 := by simpa using h
    have := hR0_bal h0; omega

set_option maxHeartbeats 800000 in
private theorem checkU_sound (t0 t1 P eRYW pdBase ruBase : Nat) (ew : B5)
    (b0 b1 b2 b3 p0 p1 p2 p3 r0 r1 r2 r3 nw0 nw1 nw2 nw3 uh0 uh1 uh2 uh3 ma0 ma1 ma2 ma3 nY6 eAY u0 u1 u2 u3 csz2 : Nat)
    (hu0 : u0 ≤ 7 ∧ sub3 b0 u0 = true) (hu1 : u1 ≤ 7 ∧ sub3 b1 u1 = true)
    (hu2 : u2 ≤ 7 ∧ sub3 b2 u2 = true) (hu3 : u3 ≤ 7 ∧ sub3 b3 u3 = true)
    (hpop0 : pop3 u0 ≤ min 3 (uh0 - p0)) (hpop1 : pop3 u1 ≤ min 3 (uh1 - p1))
    (hpop2 : pop3 u2 ≤ min 3 (uh2 - p2)) (hpop3 : pop3 u3 ≤ min 3 (uh3 - p3))
    (hcsz2 : csz2 ≤ 7)
    (hna0 : max (1 + p0 + forcedA3 u0 b0 csz2) (2 * (pop3 u0 + p0) + r0 - 11) ≤ ma0)
    (hna1 : max (1 + p1 + forcedA3 u1 b1 csz2) (2 * (pop3 u1 + p1) + r1 - 11) ≤ ma1)
    (hna2 : max (p2 + forcedA3 u2 b2 csz2) (2 * (pop3 u2 + p2) + r2 - 11) ≤ ma2)
    (hna3 : max (p3 + forcedA3 u3 b3 csz2) (2 * (pop3 u3 + p3) + r3 - 11) ≤ ma3)
    (hum0 : pop3 u0 + p0 ≤ min 7 (min (4 + pop3 u0) ((11 - r0 + ma0) / 2)))
    (hum1 : pop3 u1 + p1 ≤ min 7 (min (4 + pop3 u1) ((11 - r1 + ma1) / 2)))
    (hum2 : pop3 u2 + p2 ≤ min 7 (min (4 + pop3 u2) ((11 - r2 + ma2) / 2)))
    (hum3 : pop3 u3 + p3 ≤ min 7 (min (4 + pop3 u3) ((11 - r3 + ma3) / 2)))
    (hew0 : ew.e0 = true → cov3 u0 u1 = true ∧ 7 + ov3 u0 u1 ≤ min 7 (min (4 + pop3 u0) ((11 - r0 + ma0) / 2)) + min 7 (min (4 + pop3 u1) ((11 - r1 + ma1) / 2)))
    (hew1 : ew.e1 = true → cov3 u0 u2 = true ∧ 7 + ov3 u0 u2 ≤ min 7 (min (4 + pop3 u0) ((11 - r0 + ma0) / 2)) + min 7 (min (4 + pop3 u2) ((11 - r2 + ma2) / 2)))
    (hew2 : ew.e2 = true → cov3 u0 u3 = true ∧ 7 + ov3 u0 u3 ≤ min 7 (min (4 + pop3 u0) ((11 - r0 + ma0) / 2)) + min 7 (min (4 + pop3 u3) ((11 - r3 + ma3) / 2)))
    (hew3 : ew.e3 = true → cov3 u1 u2 = true ∧ 7 + ov3 u1 u2 ≤ min 7 (min (4 + pop3 u1) ((11 - r1 + ma1) / 2)) + min 7 (min (4 + pop3 u2) ((11 - r2 + ma2) / 2)))
    (hew4 : ew.e4 = true → cov3 u1 u3 = true ∧ 7 + ov3 u1 u3 ≤ min 7 (min (4 + pop3 u1) ((11 - r1 + ma1) / 2)) + min 7 (min (4 + pop3 u3) ((11 - r3 + ma3) / 2)))
    (hru : ruBase + ((pop3 u0 - pop3 b0) + (pop3 u1 - pop3 b1) + (pop3 u2 - pop3 b2) + (pop3 u3 - pop3 b3)) + reqCovMin t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3 ≤ 100)
    (hne : checkNE t0 t1 P eRYW pdBase ruBase
      ((max (1 + p0 + forcedA3 u0 b0 csz2) (2 * (pop3 u0 + p0) + r0 - 11) - (1 + p0)) +
       (max (1 + p1 + forcedA3 u1 b1 csz2) (2 * (pop3 u1 + p1) + r1 - 11) - (1 + p1)) +
       (max (p2 + forcedA3 u2 b2 csz2) (2 * (pop3 u2 + p2) + r2 - 11) - p2) +
       (max (p3 + forcedA3 u3 b3 csz2) (2 * (pop3 u3 + p3) + r3 - 11) - p3))
      ((pop3 u0 - pop3 b0) + (pop3 u1 - pop3 b1) + (pop3 u2 - pop3 b2) + (pop3 u3 - pop3 b3))
      (reqCovMin t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3)
      (reqMax t0 t1 nw0 nw1 nw2 nw3 u0 u1 u2 u3)
      (b2n (u0 == 7) + b2n (u1 == 7) + b2n (u2 == 7) + b2n (u3 == 7))
      (pop3 csz2) (b2n (bit3 csz2 2)) nw0 nw1 nw2 nw3 u0 u1 u2 u3 nY6 eAY = true) :
    checkU t0 t1 P eRYW pdBase ruBase ew b0 b1 b2 b3 p0 p1 p2 p3 r0 r1 r2 r3 nw0 nw1 nw2 nw3 uh0 uh1 uh2 uh3 ma0 ma1 ma2 ma3 nY6 eAY = true := by
  unfold checkU; dsimp only
  refine anyRange_eq_true (x := u0) (Nat.zero_le _) hu0.1 ?_
  refine if_false_eq (by simp only [hu0.2, Bool.not_true, Bool.false_or, decide_eq_true_eq, not_lt]; exact hpop0) ?_
  refine anyRange_eq_true (x := u1) (Nat.zero_le _) hu1.1 ?_
  refine if_false_eq (by
    simp only [hu1.2, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true', not_or, not_and]
    exact ⟨by omega, fun he => by simp [(hew0 he).1]⟩) ?_
  refine anyRange_eq_true (x := u2) (Nat.zero_le _) hu2.1 ?_
  refine if_false_eq (by
    simp only [hu2.2, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true', not_or, not_and]
    exact ⟨⟨by omega, fun he => by simp [(hew1 he).1]⟩, fun he => by simp [(hew3 he).1]⟩) ?_
  refine anyRange_eq_true (x := u3) (Nat.zero_le _) hu3.1 ?_
  refine if_false_eq (by
    simp only [hu3.2, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true', not_or, not_and]
    exact ⟨⟨by omega, fun he => by simp [(hew2 he).1]⟩, fun he => by simp [(hew4 he).1]⟩) ?_
  refine if_false_eq (by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]
    exact ⟨⟨⟨⟨fun he => by have := (hew0 he).2; omega, fun he => by have := (hew1 he).2; omega⟩,
      fun he => by have := (hew2 he).2; omega⟩, fun he => by have := (hew3 he).2; omega⟩,
      fun he => by have := (hew4 he).2; omega⟩) ?_
  refine if_false_eq (by omega) ?_
  refine anyRange_eq_true (x := csz2) (Nat.zero_le _) hcsz2 ?_
  refine if_false_eq (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩) ?_
  exact hne

private theorem r7_ba1_le (r p c : Nat) (h : r + 1 + p ≤ c) : 1 + p ≤ c := by omega
private theorem r7_rlo_le (e p r : Nat) (h1 : e ≤ r) (h2 : p > 0 → 6 ≤ r) : max e (if p > 0 then 6 else 0) ≤ r := by
  by_cases hp : p > 0 <;> simp [hp] <;> omega
private theorem r7_rhi1_le (e p r c : Nat) (h1 : r ≤ 7) (h2 : r + 1 + p ≤ c) (h3 : r - e + p ≤ 7) :
    r ≤ min 7 (min (c - 1 - p) (e + 7 - p)) := by omega
private theorem r7_rhi0_le (e p r c : Nat) (h1 : r ≤ 7) (h2 : r + p ≤ c) (h3 : r - e + p ≤ 7) :
    r ≤ min 7 (min (c - p) (e + 7 - p)) := by omega
private theorem r7_add2_le (a b c : Nat) (h : a + b ≤ c) : a ≤ c := by omega
private theorem r7_nw_bounds (e rMin rHi r : Nat) (he : e ≤ r) (h1 : rMin ≤ r) (h2 : r ≤ rHi) :
    rMin - e ≤ r - e ∧ r - e ≤ rHi - e ∧ e + (r - e) = r := by omega
private theorem r7_sum4_split (a b c d mn0 mn1 mn2 mn3 mx0 mx1 mx2 mx3 lo hi : Nat)
    (h0 : mn0 ≤ a ∧ a ≤ mx0) (h1 : mn1 ≤ b ∧ b ≤ mx1) (h2 : mn2 ≤ c ∧ c ≤ mx2) (h3 : mn3 ≤ d ∧ d ≤ mx3)
    (hs : lo ≤ a + b + c + d ∧ a + b + c + d ≤ hi) :
    (max mn0 (lo - mx1 - mx2 - mx3) ≤ a ∧ a ≤ min mx0 (hi - mn1 - mn2 - mn3)) ∧
    (max mn1 (lo - a - mx2 - mx3) ≤ b ∧ b ≤ min mx1 (hi - a - mn2 - mn3)) ∧
    (max mn2 (lo - a - b - mx3) ≤ c ∧ c ≤ min mx2 (hi - a - b - mn3)) ∧
    (max mn3 (lo - a - b - c) ≤ d ∧ d ≤ min mx3 (hi - a - b - c)) := by omega
private theorem r7_ru_to_eRYW (e0 e1 e2 e3 nw0 nw1 nw2 nw3 b0 b1 b2 b3 p0 p1 p2 p3 ruLim : Nat)
    (h : ((e0 + nw0) + b0 + p0 + nw0) + ((e1 + nw1) + b1 + p1 + nw1) +
         ((e2 + nw2) + b2 + p2 + nw2) + ((e3 + nw3) + b3 + p3 + nw3) ≤ ruLim) :
    (e0 + e1 + e2 + e3) + (b0 + b1 + b2 + b3) + (p0 + p1 + p2 + p3) ≤ ruLim ∧
    nw0 + nw1 + nw2 + nw3 ≤ (ruLim - (e0 + e1 + e2 + e3) - (b0 + b1 + b2 + b3) - (p0 + p1 + p2 + p3)) / 2 := by omega
private theorem r7_ny6_bounds2 (t0 t1 P eSum popB eRYW maxSub ep eRY nY6 eAY mT extra : Nat)
    (hsub : maxSub ≤ eRYW)
    (hru : 45 + (eSum + popB + P + 2 * eRYW) + 2 * eRY + (t0 + t1) ≤ 100)
    (hsp : 16 + (2 * eRYW + eSum + 2 + 2 * P) + ep + 2 * eRY + extra + 6 * mT ≤ 126)
    (hmT7 : 7 ≤ mT) (hmT13 : mT ≤ 13)
    (hc2 : c2 t0 + c2 t1 + eRY + 56 ≤ 3 * (mT - 3) + 2 * P + 3 * eAY + 21)
    (heRY_lo : 5 * nY6 ≤ eRY + maxSub) (heRY_hi : eRY ≤ nY6 * (7 - nY6))
    (hhb : 2 * eRY + 2 * (t0 + t1) + eRYW ≤ 14 + P + 2 * eAY) :
    let need := c2 t0 + c2 t1 + 35 - 2 * P - 3 * eAY
    let mTmin := max 7 (3 + (need + 2) / 3)
    let spMax := min 84 (126 - 6 * mTmin)
    mTmin ≤ 13 ∧ 16 + extra + eSum + 2 + 2 * P ≤ spMax ∧ 2 * (t0 + t1) ≤ 14 + P + 2 * eAY ∧
    45 + eSum + popB + P + 10 * nY6 + t0 + t1 ≤ 100 ∧
    16 + eSum + 2 + 2 * P + 10 * nY6 + extra ≤ spMax ∧
    eRYW ≤ (spMax - 16 - extra - eSum - 2 - 2 * P) / 2 ∧
    eRYW ≤ 14 + P + 2 * eAY - 2 * (t0 + t1) ∧
    10 * nY6 + 2 * (t0 + t1) - 14 - P - 2 * eAY ≤ eRYW ∧
    5 * nY6 - nY6 * (7 - nY6) ≤ eRYW ∧
    5 * nY6 - maxSub ≤ nY6 * (7 - nY6) ∧
    2 * (5 * nY6 - maxSub) + 2 * (t0 + t1) + eRYW ≤ 14 + P + 2 * eAY ∧
    45 + (eSum + popB + P + 2 * eRYW) + 2 * (5 * nY6 - maxSub) + t0 + t1 ≤ 100 ∧
    16 + (2 * eRYW + eSum + 2 + 2 * P) + ep + 2 * (5 * nY6 - maxSub) + extra ≤ 84 ∧
    7 ≤ min 13 ((126 - (16 + (2 * eRYW + eSum + 2 + 2 * P) + ep + 2 * (5 * nY6 - maxSub) + extra)) / 6) ∧
    c2 t0 + c2 t1 + (5 * nY6 - maxSub) + 56 ≤
      3 * (min 13 ((126 - (16 + (2 * eRYW + eSum + 2 + 2 * P) + ep + 2 * (5 * nY6 - maxSub) + extra)) / 6) - 3) + 2 * P + 3 * eAY + 21 := by
  have hmT_ge : max 7 (3 + (c2 t0 + c2 t1 + 35 - 2 * P - 3 * eAY + 2) / 3) ≤ mT := by omega
  have hsp_le : 16 + (2 * eRYW + eSum + 2 + 2 * P) + ep + 2 * (5 * nY6 - maxSub) + extra + 6 * mT ≤ 126 := by omega
  have hmT_le2 : mT ≤ min 13 ((126 - (16 + (2 * eRYW + eSum + 2 + 2 * P) + ep + 2 * (5 * nY6 - maxSub) + extra)) / 6) := by omega
  omega

private theorem r7_pd3_eq (e0 e1 e2 e3 nw0 nw1 nw2 nw3 p0 p1 p2 p3 : Nat) :
    ((e0 + nw0) + 1 + nw0 + 2 * p0) + ((e1 + nw1) + 1 + nw1 + 2 * p1) +
    ((e2 + nw2) + nw2 + 2 * p2) + ((e3 + nw3) + nw3 + 2 * p3) =
    2 * (nw0 + nw1 + nw2 + nw3) + (e0 + e1 + e2 + e3) + 2 + 2 * (p0 + p1 + p2 + p3) := by omega

private theorem r7_ru3_eq (e0 e1 e2 e3 nw0 nw1 nw2 nw3 b0 b1 b2 b3 p0 p1 p2 p3 : Nat) :
    ((e0 + nw0) + b0 + p0 + nw0) + ((e1 + nw1) + b1 + p1 + nw1) +
    ((e2 + nw2) + b2 + p2 + nw2) + ((e3 + nw3) + b3 + p3 + nw3) =
    (e0 + e1 + e2 + e3) + (b0 + b1 + b2 + b3) + (p0 + p1 + p2 + p3) + 2 * (nw0 + nw1 + nw2 + nw3) := by omega

private theorem r7_hc2_mT (lhs R0 exT mT a b c : Nat) (h1 : R0 + 3 + exT ≤ mT) (h2 : lhs ≤ 3 * R0 + a + b + c) : lhs ≤ 3 * (mT - 3) + a + b + c := by omega

private theorem r7_u7_le_f (u p uh : Nat) (h : pop3 u + p ≤ uh) :
    b2n (u == 7) ≤ b2n (decide (3 + p ≤ uh)) ∧
    ∀ a : Nat, (if u == 7 then a else 0) ≤ (if decide (3 + p ≤ uh) then a else 0) := by
  by_cases hu : u = 7
  · subst hu; have hp3 : pop3 7 = 3 := by decide
    rw [hp3] at h
    have hf : decide (3 + p ≤ uh) = true := decide_eq_true h
    simp [hf, b2n]
  · have hne : (u == 7) = false := beq_false_of_ne hu
    simp [hne, b2n]

private theorem r7_maxSub_le (f0 f1 f2 f3 : Bool) (nY6 nw0 nw1 nw2 nw3 : Nat) :
    (if f0 then min nY6 nw0 else 0) + (if f1 then min nY6 nw1 else 0) +
    (if f2 then min nY6 nw2 else 0) + (if f3 then min nY6 nw3 else 0) ≤ nw0 + nw1 + nw2 + nw3 := by
  have h0 : (if f0 then min nY6 nw0 else 0) ≤ nw0 := by cases f0 <;> simp [Nat.min_le_right]
  have h1 : (if f1 then min nY6 nw1 else 0) ≤ nw1 := by cases f1 <;> simp [Nat.min_le_right]
  have h2 : (if f2 then min nY6 nw2 else 0) ≤ nw2 := by cases f2 <;> simp [Nat.min_le_right]
  have h3 : (if f3 then min nY6 nw3 else 0) ≤ nw3 := by cases f3 <;> simp [Nat.min_le_right]
  omega

private theorem r7_min3_le (x a b c : Nat) (h : x ≤ min a (min b c)) : x ≤ min a c := by omega

private theorem r7_not_or_dec {p q : Prop} [Decidable p] [Decidable q] (hp : ¬ p) (hq : ¬ q) : ¬ ((decide p || decide q) = true) := by simp [hp, hq]

private theorem r7_ep_le (pb pu p r base fA : Nat) (h : pb ≤ pu) :
    2 * (pb + p) + r - 11 - base ≤ max (base + fA) (2 * (pu + p) + r - 11) - base := by omega

private theorem checkEW_sound (t0 t1 ruLim maxNY6 hbLim : Nat)
    (b0 b1 b2 b3 cap0 cap1 cap2 cap3 : Nat) (ew : B5)
    (p0 p1 p2 p3 r0 r1 r2 r3 nY6 eAY eRY mT : Nat)
    (hp0 : p0 ≤ 2) (hp1 : p1 ≤ 2) (hp2 : p2 ≤ 3) (hp3 : p3 ≤ 3)
    (hr0_lo : (degB5 ew).x0 ≤ r0 ∧ (p0 > 0 → 6 ≤ r0))
    (hr1_lo : (degB5 ew).x1 ≤ r1 ∧ (p1 > 0 → 6 ≤ r1))
    (hr2_lo : (degB5 ew).x2 ≤ r2 ∧ (p2 > 0 → 6 ≤ r2))
    (hr3_lo : (degB5 ew).x3 ≤ r3 ∧ (p3 > 0 → 6 ≤ r3))
    (hr0_hi : r0 ≤ 7 ∧ r0 + 1 + p0 ≤ cap0 ∧ r0 - (degB5 ew).x0 + p0 ≤ 7)
    (hr1_hi : r1 ≤ 7 ∧ r1 + 1 + p1 ≤ cap1 ∧ r1 - (degB5 ew).x1 + p1 ≤ 7)
    (hr2_hi : r2 ≤ 7 ∧ r2 + p2 ≤ cap2 ∧ r2 - (degB5 ew).x2 + p2 ≤ 7)
    (hr3_hi : r3 ≤ 7 ∧ r3 + p3 ≤ cap3 ∧ r3 - (degB5 ew).x3 + p3 ≤ 7)
    (hma0 : 1 + p0 ≤ min (9 - r0) (cap0 - r0))
    (hma1 : 1 + p1 ≤ min (9 - r1) (cap1 - r1))
    (hma2 : p2 ≤ min (9 - r2) (cap2 - r2))
    (hma3 : p3 ≤ min (9 - r3) (cap3 - r3))
    (huh0 : pop3 b0 + p0 ≤ min 7 ((11 - r0 + min (9 - r0) (cap0 - r0)) / 2))
    (huh1 : pop3 b1 + p1 ≤ min 7 ((11 - r1 + min (9 - r1) (cap1 - r1)) / 2))
    (huh2 : pop3 b2 + p2 ≤ min 7 ((11 - r2 + min (9 - r2) (cap2 - r2)) / 2))
    (huh3 : pop3 b3 + p3 ≤ min 7 ((11 - r3 + min (9 - r3) (cap3 - r3)) / 2))
    (he0 : ew.e0 = true → 7 ≤ min 7 ((11 - r0 + min (9 - r0) (cap0 - r0)) / 2) + min 7 ((11 - r1 + min (9 - r1) (cap1 - r1)) / 2))
    (he1 : ew.e1 = true → 7 ≤ min 7 ((11 - r0 + min (9 - r0) (cap0 - r0)) / 2) + min 7 ((11 - r2 + min (9 - r2) (cap2 - r2)) / 2))
    (he2 : ew.e2 = true → 7 ≤ min 7 ((11 - r0 + min (9 - r0) (cap0 - r0)) / 2) + min 7 ((11 - r3 + min (9 - r3) (cap3 - r3)) / 2))
    (he3 : ew.e3 = true → 7 ≤ min 7 ((11 - r1 + min (9 - r1) (cap1 - r1)) / 2) + min 7 ((11 - r2 + min (9 - r2) (cap2 - r2)) / 2))
    (he4 : ew.e4 = true → 7 ≤ min 7 ((11 - r1 + min (9 - r1) (cap1 - r1)) / 2) + min 7 ((11 - r3 + min (9 - r3) (cap3 - r3)) / 2))
    (hru3 : (r0 + pop3 b0 + p0 + (r0 - (degB5 ew).x0)) + (r1 + pop3 b1 + p1 + (r1 - (degB5 ew).x1)) +
      (r2 + pop3 b2 + p2 + (r2 - (degB5 ew).x2)) + (r3 + pop3 b3 + p3 + (r3 - (degB5 ew).x3)) ≤ ruLim)
    (hru_full : 45 + ((r0 + pop3 b0 + p0 + (r0 - (degB5 ew).x0)) + (r1 + pop3 b1 + p1 + (r1 - (degB5 ew).x1)) +
      (r2 + pop3 b2 + p2 + (r2 - (degB5 ew).x2)) + (r3 + pop3 b3 + p3 + (r3 - (degB5 ew).x3))) + 2 * eRY + (t0 + t1) ≤ 100)
    (hnY6 : nY6 ≤ maxNY6)
    (hnY6_deg : 0 < nY6 → 6 ≤ 1 + (b2n (decide (3 + p0 ≤ min 7 ((11 - r0 + min (9 - r0) (cap0 - r0)) / 2))) +
      b2n (decide (3 + p1 ≤ min 7 ((11 - r1 + min (9 - r1) (cap1 - r1)) / 2))) +
      b2n (decide (3 + p2 ≤ min 7 ((11 - r2 + min (9 - r2) (cap2 - r2)) / 2))) +
      b2n (decide (3 + p3 ≤ min 7 ((11 - r3 + min (9 - r3) (cap3 - r3)) / 2)))) + (7 - nY6))
    (heAY_lo : 0 < nY6 → (nY6 + 1) / 2 ≤ eAY)
    (heAY_hi : eAY ≤ min (c2 nY6) ((3 * nY6) / 2))
    (heRY_lo : 5 * nY6 ≤ eRY + ((if decide (3 + p0 ≤ min 7 ((11 - r0 + min (9 - r0) (cap0 - r0)) / 2)) then min nY6 (r0 - (degB5 ew).x0) else 0) +
      (if decide (3 + p1 ≤ min 7 ((11 - r1 + min (9 - r1) (cap1 - r1)) / 2)) then min nY6 (r1 - (degB5 ew).x1) else 0) +
      (if decide (3 + p2 ≤ min 7 ((11 - r2 + min (9 - r2) (cap2 - r2)) / 2)) then min nY6 (r2 - (degB5 ew).x2) else 0) +
      (if decide (3 + p3 ≤ min 7 ((11 - r3 + min (9 - r3) (cap3 - r3)) / 2)) then min nY6 (r3 - (degB5 ew).x3) else 0)))
    (heRY_hi : eRY ≤ nY6 * (7 - nY6))
    (hhb : 2 * eRY + 2 * (t0 + t1) + ((r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3)) ≤ 14 + (p0 + p1 + p2 + p3) + 2 * eAY)
    (hsp : 16 + ((r0 + 1 + (r0 - (degB5 ew).x0) + 2 * p0) + (r1 + 1 + (r1 - (degB5 ew).x1) + 2 * p1) +
      (r2 + (r2 - (degB5 ew).x2) + 2 * p2) + (r3 + (r3 - (degB5 ew).x3) + 2 * p3)) +
      ((2 * (pop3 b0 + p0) + r0 - 11 - (1 + p0)) + (2 * (pop3 b1 + p1) + r1 - 11 - (1 + p1)) +
       (2 * (pop3 b2 + p2) + r2 - 11 - p2) + (2 * (pop3 b3 + p3) + r3 - 11 - p3)) +
      2 * eRY + max (2 * eAY) (3 * nY6 - (p0 + p1 + p2 + p3)) + 6 * mT ≤ 126)
    (hmT7 : 7 ≤ mT) (hmT13 : mT ≤ 13)
    (hc2 : c2 t0 + c2 t1 + eRY + 56 ≤ 3 * (mT - 3) + 2 * (p0 + p1 + p2 + p3) + 3 * eAY + 21)
    (hu : checkU t0 t1 (p0 + p1 + p2 + p3)
      ((r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3))
      (16 + ((r0 + 1 + (r0 - (degB5 ew).x0) + 2 * p0) + (r1 + 1 + (r1 - (degB5 ew).x1) + 2 * p1) +
        (r2 + (r2 - (degB5 ew).x2) + 2 * p2) + (r3 + (r3 - (degB5 ew).x3) + 2 * p3)))
      (45 + ((r0 + pop3 b0 + p0 + (r0 - (degB5 ew).x0)) + (r1 + pop3 b1 + p1 + (r1 - (degB5 ew).x1)) +
        (r2 + pop3 b2 + p2 + (r2 - (degB5 ew).x2)) + (r3 + pop3 b3 + p3 + (r3 - (degB5 ew).x3))))
      ew b0 b1 b2 b3 p0 p1 p2 p3 r0 r1 r2 r3
      (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3)
      (min 7 ((11 - r0 + min (9 - r0) (cap0 - r0)) / 2)) (min 7 ((11 - r1 + min (9 - r1) (cap1 - r1)) / 2))
      (min 7 ((11 - r2 + min (9 - r2) (cap2 - r2)) / 2)) (min 7 ((11 - r3 + min (9 - r3) (cap3 - r3)) / 2))
      (min (9 - r0) (cap0 - r0)) (min (9 - r1) (cap1 - r1)) (min (9 - r2) (cap2 - r2)) (min (9 - r3) (cap3 - r3))
      nY6 eAY = true) :
    checkEW t0 t1 ruLim maxNY6 hbLim b0 b1 b2 b3 cap0 cap1 cap2 cap3 ew = true := by
  have hrl0 := r7_rlo_le _ p0 r0 hr0_lo.1 hr0_lo.2
  have hrl1 := r7_rlo_le _ p1 r1 hr1_lo.1 hr1_lo.2
  have hrl2 := r7_rlo_le _ p2 r2 hr2_lo.1 hr2_lo.2
  have hrl3 := r7_rlo_le _ p3 r3 hr3_lo.1 hr3_lo.2
  have hrh0 := r7_rhi1_le _ p0 r0 cap0 hr0_hi.1 hr0_hi.2.1 hr0_hi.2.2
  have hrh1 := r7_rhi1_le _ p1 r1 cap1 hr1_hi.1 hr1_hi.2.1 hr1_hi.2.2
  have hrh2 := r7_rhi0_le _ p2 r2 cap2 hr2_hi.1 hr2_hi.2.1 hr2_hi.2.2
  have hrh3 := r7_rhi0_le _ p3 r3 cap3 hr3_hi.1 hr3_hi.2.1 hr3_hi.2.2
  have hnw0 := r7_nw_bounds _ _ _ r0 hr0_lo.1 hrl0 hrh0
  have hnw1 := r7_nw_bounds _ _ _ r1 hr1_lo.1 hrl1 hrh1
  have hnw2 := r7_nw_bounds _ _ _ r2 hr2_lo.1 hrl2 hrh2
  have hnw3 := r7_nw_bounds _ _ _ r3 hr3_lo.1 hrl3 hrh3
  have hru_e := r7_ru_to_eRYW _ _ _ _ (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3)
    (pop3 b0) (pop3 b1) (pop3 b2) (pop3 b3) p0 p1 p2 p3 ruLim (by rw [hnw0.2.2, hnw1.2.2, hnw2.2.2, hnw3.2.2]; exact hru3)
  have hpd_eq := r7_pd3_eq (degB5 ew).x0 (degB5 ew).x1 (degB5 ew).x2 (degB5 ew).x3
    (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3) p0 p1 p2 p3
  rw [hnw0.2.2, hnw1.2.2, hnw2.2.2, hnw3.2.2] at hpd_eq
  have hru_eq := r7_ru3_eq (degB5 ew).x0 (degB5 ew).x1 (degB5 ew).x2 (degB5 ew).x3
    (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3)
    (pop3 b0) (pop3 b1) (pop3 b2) (pop3 b3) p0 p1 p2 p3
  rw [hnw0.2.2, hnw1.2.2, hnw2.2.2, hnw3.2.2] at hru_eq
  have hms_le := r7_maxSub_le
    (decide (3 + p0 ≤ min 7 ((11 - r0 + min (9 - r0) (cap0 - r0)) / 2)))
    (decide (3 + p1 ≤ min 7 ((11 - r1 + min (9 - r1) (cap1 - r1)) / 2)))
    (decide (3 + p2 ≤ min 7 ((11 - r2 + min (9 - r2) (cap2 - r2)) / 2)))
    (decide (3 + p3 ≤ min 7 ((11 - r3 + min (9 - r3) (cap3 - r3)) / 2)))
    nY6 (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3)
  have hny := r7_ny6_bounds2 t0 t1 (p0 + p1 + p2 + p3)
    ((degB5 ew).x0 + (degB5 ew).x1 + (degB5 ew).x2 + (degB5 ew).x3)
    (pop3 b0 + pop3 b1 + pop3 b2 + pop3 b3)
    ((r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3))
    _ _ eRY nY6 eAY mT (max (2 * eAY) (3 * nY6 - (p0 + p1 + p2 + p3)))
    hms_le (by rw [← hru_eq]; exact hru_full) (by rw [← hpd_eq]; exact hsp) hmT7 hmT13 hc2 heRY_lo heRY_hi hhb
  have hnwMin_le : (max (degB5 ew).x0 (if p0 > 0 then 6 else 0) - (degB5 ew).x0) +
      (max (degB5 ew).x1 (if p1 > 0 then 6 else 0) - (degB5 ew).x1) +
      (max (degB5 ew).x2 (if p2 > 0 then 6 else 0) - (degB5 ew).x2) +
      (max (degB5 ew).x3 (if p3 > 0 then 6 else 0) - (degB5 ew).x3) ≤
      (r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnw0.1 hnw1.1) hnw2.1) hnw3.1
  have hnwMax_ge : (r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3) ≤
      (min 7 (min (cap0 - 1 - p0) ((degB5 ew).x0 + 7 - p0)) - (degB5 ew).x0) +
      (min 7 (min (cap1 - 1 - p1) ((degB5 ew).x1 + 7 - p1)) - (degB5 ew).x1) +
      (min 7 (min (cap2 - p2) ((degB5 ew).x2 + 7 - p2)) - (degB5 ew).x2) +
      (min 7 (min (cap3 - p3) ((degB5 ew).x3 + 7 - p3)) - (degB5 ew).x3) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnw0.2.1 hnw1.2.1) hnw2.2.1) hnw3.2.1
  have hlo_le : max ((max (degB5 ew).x0 (if p0 > 0 then 6 else 0) - (degB5 ew).x0) +
      (max (degB5 ew).x1 (if p1 > 0 then 6 else 0) - (degB5 ew).x1) +
      (max (degB5 ew).x2 (if p2 > 0 then 6 else 0) - (degB5 ew).x2) +
      (max (degB5 ew).x3 (if p3 > 0 then 6 else 0) - (degB5 ew).x3))
      (max (10 * nY6 + 2 * (t0 + t1) - 14 - (p0 + p1 + p2 + p3) - 2 * eAY) (5 * nY6 - nY6 * (7 - nY6))) ≤
      (r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3) :=
    Nat.max_le.mpr ⟨hnwMin_le, Nat.max_le.mpr ⟨hny.2.2.2.2.2.2.2.1, hny.2.2.2.2.2.2.2.2.1⟩⟩
  have hhi_ge : (r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3) ≤
      min ((min 7 (min (cap0 - 1 - p0) ((degB5 ew).x0 + 7 - p0)) - (degB5 ew).x0) +
        (min 7 (min (cap1 - 1 - p1) ((degB5 ew).x1 + 7 - p1)) - (degB5 ew).x1) +
        (min 7 (min (cap2 - p2) ((degB5 ew).x2 + 7 - p2)) - (degB5 ew).x2) +
        (min 7 (min (cap3 - p3) ((degB5 ew).x3 + 7 - p3)) - (degB5 ew).x3))
      (min ((ruLim - ((degB5 ew).x0 + (degB5 ew).x1 + (degB5 ew).x2 + (degB5 ew).x3) -
          (pop3 b0 + pop3 b1 + pop3 b2 + pop3 b3) - (p0 + p1 + p2 + p3)) / 2)
        (min ((min 84 (126 - 6 * max 7 (3 + (c2 t0 + c2 t1 + 35 - 2 * (p0 + p1 + p2 + p3) - 3 * eAY + 2) / 3)) -
            16 - max (2 * eAY) (3 * nY6 - (p0 + p1 + p2 + p3)) -
            ((degB5 ew).x0 + (degB5 ew).x1 + (degB5 ew).x2 + (degB5 ew).x3) - 2 - 2 * (p0 + p1 + p2 + p3)) / 2)
          (14 + (p0 + p1 + p2 + p3) + 2 * eAY - 2 * (t0 + t1)))) :=
    Nat.le_min.mpr ⟨hnwMax_ge, Nat.le_min.mpr ⟨hru_e.2, Nat.le_min.mpr ⟨hny.2.2.2.2.2.1, hny.2.2.2.2.2.2.1⟩⟩⟩
  have hsp4 := r7_sum4_split (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3)
    _ _ _ _ _ _ _ _ _ _ ⟨hnw0.1, hnw0.2.1⟩ ⟨hnw1.1, hnw1.2.1⟩ ⟨hnw2.1, hnw2.2.1⟩ ⟨hnw3.1, hnw3.2.1⟩ ⟨hlo_le, hhi_ge⟩
  unfold checkEW; dsimp only
  refine anyRange_eq_true (x := p0) (Nat.zero_le _) hp0 ?_
  refine if_false_eq (Nat.not_lt.mpr (r7_ba1_le r0 p0 cap0 hr0_hi.2.1)) ?_
  refine if_false_eq (Nat.not_lt.mpr (Nat.le_trans hrl0 hrh0)) ?_
  refine anyRange_eq_true (x := p1) (Nat.zero_le _) hp1 ?_
  refine if_false_eq (Nat.not_lt.mpr (r7_ba1_le r1 p1 cap1 hr1_hi.2.1)) ?_
  refine if_false_eq (Nat.not_lt.mpr (Nat.le_trans hrl1 hrh1)) ?_
  refine anyRange_eq_true (x := p2) (Nat.zero_le _) hp2 ?_
  refine if_false_eq (Nat.not_lt.mpr (r7_add2_le p2 r2 cap2 (by rw [Nat.add_comm]; exact hr2_hi.2.1))) ?_
  refine if_false_eq (Nat.not_lt.mpr (Nat.le_trans hrl2 hrh2)) ?_
  refine anyRange_eq_true (x := p3) (Nat.zero_le _) hp3 ?_
  refine if_false_eq (Nat.not_lt.mpr (r7_add2_le p3 r3 cap3 (by rw [Nat.add_comm]; exact hr3_hi.2.1))) ?_
  refine if_false_eq (Nat.not_lt.mpr (Nat.le_trans hrl3 hrh3)) ?_
  refine if_false_eq (Nat.not_lt.mpr hru_e.1) ?_
  refine if_false_eq (Nat.not_lt.mpr (Nat.le_trans hnwMin_le hru_e.2)) ?_
  refine anyRange_eq_true (x := nY6) (Nat.zero_le _) hnY6 ?_
  refine anyRange_eq_true (x := eAY) (by by_cases h : nY6 > 0 <;> simp [h]; exact heAY_lo h) heAY_hi ?_
  refine if_false_eq (Nat.not_lt.mpr hny.1) ?_
  refine if_false_eq (Nat.not_lt.mpr hny.2.1) ?_
  refine if_false_eq (Nat.not_lt.mpr hny.2.2.1) ?_
  refine if_false_eq (Nat.not_lt.mpr hny.2.2.2.1) ?_
  refine if_false_eq (Nat.not_lt.mpr hny.2.2.2.2.1) ?_
  refine if_false_eq (Nat.not_lt.mpr (Nat.le_trans hlo_le hhi_ge)) ?_
  refine anyRange_eq_true (x := r0 - (degB5 ew).x0) hsp4.1.1 hsp4.1.2 ?_
  rw [hnw0.2.2]
  refine if_false_eq (Nat.not_lt.mpr hma0) ?_
  refine if_false_eq (Nat.not_lt.mpr huh0) ?_
  refine anyRange_eq_true (x := r1 - (degB5 ew).x1) hsp4.2.1.1 hsp4.2.1.2 ?_
  rw [hnw1.2.2]
  refine if_false_eq (Nat.not_lt.mpr hma1) ?_
  refine if_false_eq (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]; exact ⟨Nat.not_lt.mpr huh1, fun h => Nat.not_lt.mpr (he0 h)⟩) ?_
  refine anyRange_eq_true (x := r2 - (degB5 ew).x2) hsp4.2.2.1.1 hsp4.2.2.1.2 ?_
  rw [hnw2.2.2]
  refine if_false_eq (Nat.not_lt.mpr hma2) ?_
  refine if_false_eq (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]; exact ⟨⟨Nat.not_lt.mpr huh2, fun h => Nat.not_lt.mpr (he1 h)⟩, fun h => Nat.not_lt.mpr (he3 h)⟩) ?_
  refine anyRange_eq_true (x := r3 - (degB5 ew).x3) hsp4.2.2.2.1 hsp4.2.2.2.2 ?_
  rw [hnw3.2.2]
  refine if_false_eq (Nat.not_lt.mpr hma3) ?_
  refine if_false_eq (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]; exact ⟨⟨Nat.not_lt.mpr huh3, fun h => Nat.not_lt.mpr (he2 h)⟩, fun h => Nat.not_lt.mpr (he4 h)⟩) ?_
  refine if_false_eq (by simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]; intro hpos; exact Nat.not_lt.mpr (hnY6_deg hpos)) ?_
  refine if_false_eq (Nat.not_lt.mpr hny.2.2.2.2.2.2.2.2.2.1) ?_
  refine if_false_eq (Nat.not_lt.mpr hny.2.2.2.2.2.2.2.2.2.2.1) ?_
  refine if_false_eq (Nat.not_lt.mpr (by rw [hru_eq]; exact hny.2.2.2.2.2.2.2.2.2.2.2.1)) ?_
  refine if_false_eq (Nat.not_lt.mpr (by rw [hpd_eq]; exact hny.2.2.2.2.2.2.2.2.2.2.2.2.1)) ?_
  refine if_false_eq (by
    rw [hpd_eq]
    exact r7_not_or_dec (Nat.not_lt.mpr hny.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (Nat.not_lt.mpr hny.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) ?_
  exact hu

private theorem r7_mx_le (u p a b : Nat) (h3 : u ≤ 3) (h1 : u + p ≤ min 7 (min a b)) : u ≤ min 3 (min 7 b - p) := by omega
private theorem r7_uh_le (u1 u2 p a b : Nat) (h : u1 ≤ u2) (h1 : u2 + p ≤ min 7 (min a b)) : u1 + p ≤ min 7 b := by omega
private theorem r7_ew_uh (ov a1 b1 a2 b2 : Nat) (h : 7 + ov ≤ min 7 (min a1 b1) + min 7 (min a2 b2)) : 7 ≤ min 7 b1 + min 7 b2 := by omega
private theorem r7_sp_ne_aux (r0 r1 r2 r3 p0 p1 p2 p3 nw0 nw1 nw2 nw3 a0 a1 a2 a3 eRY eAY nY6 mT : Nat)
    (h0 : 1 + p0 ≤ a0) (h1 : 1 + p1 ≤ a1) (h2 : p2 ≤ a2) (h3 : p3 ≤ a3)
    (hsp : 16 + (r0 + a0) + (r1 + a1) + (r2 + a2) + (r3 + a3) + (nw0 + nw1 + nw2 + nw3) +
      2 * eRY + max ((p0 + p1 + p2 + p3) + 2 * eAY) (3 * nY6) + 6 * mT ≤ 126) :
    (16 + ((r0 + 1 + nw0 + 2 * p0) + (r1 + 1 + nw1 + 2 * p1) + (r2 + nw2 + 2 * p2) + (r3 + nw3 + 2 * p3))) +
      ((a0 - (1 + p0)) + (a1 - (1 + p1)) + (a2 - p2) + (a3 - p3)) +
      2 * eRY + max (2 * eAY) (3 * nY6 - (p0 + p1 + p2 + p3)) + 6 * mT ≤ 126 := by omega
private theorem r7_ny6_le5_aux (nY6 eRY nw0 nw1 nw2 nw3 r0 r1 r2 r3 u0 u1 u2 u3 p0 p1 p2 p3 cov : Nat)
    (h1 : 5 * nY6 ≤ eRY + (nw0 + nw1 + nw2 + nw3)) (h2 : nw0 ≤ r0) (h3 : nw1 ≤ r1) (h4 : nw2 ≤ r2) (h5 : nw3 ≤ r3)
    (hru : 45 + (r0 + u0 + p0) + (r1 + u1 + p1) + (r2 + u2 + p2) + (r3 + u3 + p3) + (nw0 + nw1 + nw2 + nw3) + 2 * eRY + cov ≤ 100) :
    nY6 ≤ 5 := by omega
private theorem r7_ru_u_aux (r0 r1 r2 r3 p0 p1 p2 p3 nw0 nw1 nw2 nw3 b0 b1 b2 b3 u0 u1 u2 u3 eRY cov : Nat)
    (hb0 : b0 ≤ u0) (hb1 : b1 ≤ u1) (hb2 : b2 ≤ u2) (hb3 : b3 ≤ u3)
    (hru : 45 + (r0 + u0 + p0) + (r1 + u1 + p1) + (r2 + u2 + p2) + (r3 + u3 + p3) + (nw0 + nw1 + nw2 + nw3) + 2 * eRY + cov ≤ 100) :
    (45 + ((r0 + b0 + p0 + nw0) + (r1 + b1 + p1 + nw1) + (r2 + b2 + p2 + nw2) + (r3 + b3 + p3 + nw3))) +
      ((u0 - b0) + (u1 - b1) + (u2 - b2) + (u3 - b3)) + cov + 2 * eRY ≤ 100 := by omega

private theorem r7_hhb_coarse (eRY t0 t1 cov nw P eAY : Nat) (h1 : t0 + t1 ≤ cov)
    (h2 : 2 * eRY + t0 + t1 + cov + nw ≤ 14 + P + 2 * eAY) :
    2 * eRY + 2 * (t0 + t1) + nw ≤ 14 + P + 2 * eAY := by omega
private theorem r7_pd3_of (pd3 eRY mx mT : Nat) (h1 : 16 + pd3 + 2 * eRY + mx + 6 * mT ≤ 126) (h2 : 7 ≤ mT) :
    pd3 ≤ 68 := by omega
private theorem r7_ru3_of (ru3 ex cov eRY t0 t1 : Nat) (h1 : t0 + t1 ≤ cov)
    (h2 : (45 + ru3) + ex + cov + 2 * eRY ≤ 100) : ru3 ≤ 55 - t0 - t1 := by omega
private theorem r7_hb3_of (eRY t0 t1 cov nw P eAY mAY : Nat) (h1 : t0 + t1 ≤ cov) (h2 : eAY ≤ mAY)
    (h3 : 2 * eRY + t0 + t1 + cov + nw ≤ 14 + P + 2 * eAY) :
    nw ≤ 14 + 2 * mAY - 2 * (t0 + t1) + P := by omega

private theorem checkM0M1_sound (m0 m1 : B4) (ew : B5)
    (p0 p1 p2 p3 r0 r1 r2 r3 u0 u1 u2 u3 csz2 nY6 eAY eRY mT R0 : Nat)
    (hdisj0 : B5.disj ew (b4Forb m0) = true) (hdisj1 : B5.disj ew (b4Forb m1) = true)
    (_hm0_0 : m0.b0 = false) (_hm1_1 : m1.b1 = false)
    (hp0 : p0 ≤ 2) (hp1 : p1 ≤ 2) (hp2 : p2 ≤ 3) (hp3 : p3 ≤ 3)
    (hr0_lo : (degB5 ew).x0 ≤ r0 ∧ (p0 > 0 → 6 ≤ r0))
    (hr1_lo : (degB5 ew).x1 ≤ r1 ∧ (p1 > 0 → 6 ≤ r1))
    (hr2_lo : (degB5 ew).x2 ≤ r2 ∧ (p2 > 0 → 6 ≤ r2))
    (hr3_lo : (degB5 ew).x3 ≤ r3 ∧ (p3 > 0 → 6 ≤ r3))
    (hr0_hi : r0 ≤ 7 ∧ r0 + 1 + p0 ≤ min 9 (11 - 2 * (b2n m0.b0 + b2n m1.b0)) ∧ r0 - (degB5 ew).x0 + p0 ≤ 7)
    (hr1_hi : r1 ≤ 7 ∧ r1 + 1 + p1 ≤ min 9 (11 - 2 * (b2n m0.b1 + b2n m1.b1)) ∧ r1 - (degB5 ew).x1 + p1 ≤ 7)
    (hr2_hi : r2 ≤ 7 ∧ r2 + p2 ≤ min 9 (11 - 2 * (1 + b2n m0.b2 + b2n m1.b2)) ∧ r2 - (degB5 ew).x2 + p2 ≤ 7)
    (hr3_hi : r3 ≤ 7 ∧ r3 + p3 ≤ min 9 (11 - 2 * (1 + b2n m0.b3 + b2n m1.b3)) ∧ r3 - (degB5 ew).x3 + p3 ≤ 7)
    (hu0 : u0 ≤ 7 ∧ sub3 (mk3 true m1.b0 false) u0 = true)
    (hu1 : u1 ≤ 7 ∧ sub3 (mk3 m0.b1 true false) u1 = true)
    (hu2 : u2 ≤ 7 ∧ sub3 (mk3 m0.b2 m1.b2 true) u2 = true)
    (hu3 : u3 ≤ 7 ∧ sub3 (mk3 m0.b3 m1.b3 true) u3 = true)
    (hcsz2 : csz2 ≤ 7)
    (hna0 : max (1 + p0 + forcedA3 u0 (mk3 true m1.b0 false) csz2) (2 * (pop3 u0 + p0) + r0 - 11) ≤
      min (9 - r0) (min 9 (11 - 2 * (b2n m0.b0 + b2n m1.b0)) - r0))
    (hna1 : max (1 + p1 + forcedA3 u1 (mk3 m0.b1 true false) csz2) (2 * (pop3 u1 + p1) + r1 - 11) ≤
      min (9 - r1) (min 9 (11 - 2 * (b2n m0.b1 + b2n m1.b1)) - r1))
    (hna2 : max (p2 + forcedA3 u2 (mk3 m0.b2 m1.b2 true) csz2) (2 * (pop3 u2 + p2) + r2 - 11) ≤
      min (9 - r2) (min 9 (11 - 2 * (1 + b2n m0.b2 + b2n m1.b2)) - r2))
    (hna3 : max (p3 + forcedA3 u3 (mk3 m0.b3 m1.b3 true) csz2) (2 * (pop3 u3 + p3) + r3 - 11) ≤
      min (9 - r3) (min 9 (11 - 2 * (1 + b2n m0.b3 + b2n m1.b3)) - r3))
    (hum0_hi : pop3 u0 + p0 ≤ min 7 (min (4 + pop3 u0) ((11 - r0 + min (9 - r0) (min 9 (11 - 2 * (b2n m0.b0 + b2n m1.b0)) - r0)) / 2)))
    (hum1_hi : pop3 u1 + p1 ≤ min 7 (min (4 + pop3 u1) ((11 - r1 + min (9 - r1) (min 9 (11 - 2 * (b2n m0.b1 + b2n m1.b1)) - r1)) / 2)))
    (hum2_hi : pop3 u2 + p2 ≤ min 7 (min (4 + pop3 u2) ((11 - r2 + min (9 - r2) (min 9 (11 - 2 * (1 + b2n m0.b2 + b2n m1.b2)) - r2)) / 2)))
    (hum3_hi : pop3 u3 + p3 ≤ min 7 (min (4 + pop3 u3) ((11 - r3 + min (9 - r3) (min 9 (11 - 2 * (1 + b2n m0.b3 + b2n m1.b3)) - r3)) / 2)))
    (hew0 : ew.e0 = true → cov3 u0 u1 = true ∧
      7 + ov3 u0 u1 ≤
        min 7 (min (4 + pop3 u0) ((11 - r0 + min (9 - r0) (min 9 (11 - 2 * (b2n m0.b0 + b2n m1.b0)) - r0)) / 2)) +
        min 7 (min (4 + pop3 u1) ((11 - r1 + min (9 - r1) (min 9 (11 - 2 * (b2n m0.b1 + b2n m1.b1)) - r1)) / 2)))
    (hew1 : ew.e1 = true → cov3 u0 u2 = true ∧
      7 + ov3 u0 u2 ≤
        min 7 (min (4 + pop3 u0) ((11 - r0 + min (9 - r0) (min 9 (11 - 2 * (b2n m0.b0 + b2n m1.b0)) - r0)) / 2)) +
        min 7 (min (4 + pop3 u2) ((11 - r2 + min (9 - r2) (min 9 (11 - 2 * (1 + b2n m0.b2 + b2n m1.b2)) - r2)) / 2)))
    (hew2 : ew.e2 = true → cov3 u0 u3 = true ∧
      7 + ov3 u0 u3 ≤
        min 7 (min (4 + pop3 u0) ((11 - r0 + min (9 - r0) (min 9 (11 - 2 * (b2n m0.b0 + b2n m1.b0)) - r0)) / 2)) +
        min 7 (min (4 + pop3 u3) ((11 - r3 + min (9 - r3) (min 9 (11 - 2 * (1 + b2n m0.b3 + b2n m1.b3)) - r3)) / 2)))
    (hew3 : ew.e3 = true → cov3 u1 u2 = true ∧
      7 + ov3 u1 u2 ≤
        min 7 (min (4 + pop3 u1) ((11 - r1 + min (9 - r1) (min 9 (11 - 2 * (b2n m0.b1 + b2n m1.b1)) - r1)) / 2)) +
        min 7 (min (4 + pop3 u2) ((11 - r2 + min (9 - r2) (min 9 (11 - 2 * (1 + b2n m0.b2 + b2n m1.b2)) - r2)) / 2)))
    (hew4 : ew.e4 = true → cov3 u1 u3 = true ∧
      7 + ov3 u1 u3 ≤
        min 7 (min (4 + pop3 u1) ((11 - r1 + min (9 - r1) (min 9 (11 - 2 * (b2n m0.b1 + b2n m1.b1)) - r1)) / 2)) +
        min 7 (min (4 + pop3 u3) ((11 - r3 + min (9 - r3) (min 9 (11 - 2 * (1 + b2n m0.b3 + b2n m1.b3)) - r3)) / 2)))
    (hnY6_hi : nY6 ≤ 7 - reqMax (3 - m0.cnt) (3 - m1.cnt)
      (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3) u0 u1 u2 u3)
    (hnY6_deg : nY6 > 0 → 6 ≤ 1 + (b2n (u0 == 7) + b2n (u1 == 7) + b2n (u2 == 7) + b2n (u3 == 7)) + (7 - nY6))
    (heRY_lo : 5 * nY6 ≤ eRY + eRYsub (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3) u0 u1 u2 u3 nY6)
    (heRY_hi : eRY ≤ nY6 * (7 - nY6))
    (heAY_lo : nY6 > 0 → (nY6 + 1) / 2 ≤ eAY)
    (heAY_hi : eAY ≤ min (c2 nY6) ((3 * nY6) / 2))
    (hhb : 2 * eRY + (3 - m0.cnt) + (3 - m1.cnt) +
      reqCovMin (3 - m0.cnt) (3 - m1.cnt) (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3) u0 u1 u2 u3 +
      ((r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3)) ≤
      14 + (p0 + p1 + p2 + p3) + 2 * eAY)
    (hsp_le : 16 +
      (r0 + max (1 + p0 + forcedA3 u0 (mk3 true m1.b0 false) csz2) (2 * (pop3 u0 + p0) + r0 - 11)) +
      (r1 + max (1 + p1 + forcedA3 u1 (mk3 m0.b1 true false) csz2) (2 * (pop3 u1 + p1) + r1 - 11)) +
      (r2 + max (p2 + forcedA3 u2 (mk3 m0.b2 m1.b2 true) csz2) (2 * (pop3 u2 + p2) + r2 - 11)) +
      (r3 + max (p3 + forcedA3 u3 (mk3 m0.b3 m1.b3 true) csz2) (2 * (pop3 u3 + p3) + r3 - 11)) +
      ((r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3)) +
      2 * eRY + max ((p0 + p1 + p2 + p3) + 2 * eAY) (3 * nY6) + 6 * mT ≤ 126)
    (hmT_le : mT ≤ 13)
    (hru_le : 45 + (r0 + pop3 u0 + p0) + (r1 + pop3 u1 + p1) + (r2 + pop3 u2 + p2) + (r3 + pop3 u3 + p3) +
      ((r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3)) +
      2 * eRY +
      reqCovMin (3 - m0.cnt) (3 - m1.cnt) (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3) u0 u1 u2 u3 ≤ 100)
    (hR0_lo : 4 ≤ R0) (hR0_hi : R0 + 3 + pop3 csz2 ≤ mT)
    (hR0_bal : bit3 csz2 2 = false → R0 ≤ 8)
    (hc2 : c2 (3 - m0.cnt) + c2 (3 - m1.cnt) + eRY + 56 ≤ 3 * R0 + 2 * (p0 + p1 + p2 + p3) + 3 * eAY + 21) :
    checkM0M1 m0 m1 = true := by
  have hle_b2n : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
  have hpop_le : ∀ a b, sub3 a b = true → pop3 a ≤ pop3 b := by
    intro a b hsub
    unfold sub3 at hsub; unfold pop3
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub
    have g0 : b2n (bit3 a 0) ≤ b2n (bit3 b 0) := by cases hsub.1.1 with | inl h => simp [h, b2n] | inr h => rw [h]; exact hle_b2n _
    have g1 : b2n (bit3 a 1) ≤ b2n (bit3 b 1) := by cases hsub.1.2 with | inl h => simp [h, b2n] | inr h => rw [h]; exact hle_b2n _
    have g2 : b2n (bit3 a 2) ≤ b2n (bit3 b 2) := by cases hsub.2 with | inl h => simp [h, b2n] | inr h => rw [h]; exact hle_b2n _
    exact Nat.add_le_add (Nat.add_le_add g0 g1) g2
  have hpop0 := hpop_le _ _ hu0.2; have hpop1 := hpop_le _ _ hu1.2
  have hpop2 := hpop_le _ _ hu2.2; have hpop3 := hpop_le _ _ hu3.2
  have hpop3_le3 : ∀ u, pop3 u ≤ 3 := fun u => by unfold pop3; exact Nat.add_le_add (Nat.add_le_add (hle_b2n _) (hle_b2n _)) (hle_b2n _)
  have hery_le := eRYsub_le (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3) u0 u1 u2 u3 nY6
  have hrcm_ge := reqCovMin_ge (3 - m0.cnt) (3 - m1.cnt) (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3) u0 u1 u2 u3
  have hrmx_ge := reqMax_ge (3 - m0.cnt) (3 - m1.cnt) (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3) u0 u1 u2 u3
  have hnY6_le5 : nY6 ≤ 5 :=
    r7_ny6_le5_aux nY6 eRY _ _ _ _ r0 r1 r2 r3 _ _ _ _ p0 p1 p2 p3 _
      (Nat.le_trans heRY_lo (Nat.add_le_add_left hery_le eRY))
      (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _) hru_le
  have heAY_mono : ∀ a b, a ≤ b → min (c2 a) ((3 * a) / 2) ≤ min (c2 b) ((3 * b) / 2) := by
    intro a b hab
    have h1 : c2 a ≤ c2 b := by unfold c2; exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))
    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) h1,
      Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_div_right (Nat.mul_le_mul_left 3 hab))⟩
  have hmT_ge7 : 7 ≤ mT := Nat.le_trans (Nat.add_le_add_right hR0_lo 3) (Nat.le_trans (Nat.le_add_right _ _) hR0_hi)
  have hna0_ge : 1 + p0 ≤ max (1 + p0 + forcedA3 u0 (mk3 true m1.b0 false) csz2) (2 * (pop3 u0 + p0) + r0 - 11) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
  have hna1_ge : 1 + p1 ≤ max (1 + p1 + forcedA3 u1 (mk3 m0.b1 true false) csz2) (2 * (pop3 u1 + p1) + r1 - 11) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
  have hna2_ge : p2 ≤ max (p2 + forcedA3 u2 (mk3 m0.b2 m1.b2 true) csz2) (2 * (pop3 u2 + p2) + r2 - 11) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
  have hna3_ge : p3 ≤ max (p3 + forcedA3 u3 (mk3 m0.b3 m1.b3 true) csz2) (2 * (pop3 u3 + p3) + r3 - 11) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
  have h_sp_ne := r7_sp_ne_aux r0 r1 r2 r3 p0 p1 p2 p3 _ _ _ _ _ _ _ _ eRY eAY nY6 mT hna0_ge hna1_ge hna2_ge hna3_ge hsp_le
  have h_sp_base :
      (16 + ((r0 + 1 + (r0 - (degB5 ew).x0) + 2 * p0) + (r1 + 1 + (r1 - (degB5 ew).x1) + 2 * p1) +
        (r2 + (r2 - (degB5 ew).x2) + 2 * p2) + (r3 + (r3 - (degB5 ew).x3) + 2 * p3))) +
      2 * eRY + max (2 * eAY) (3 * nY6 - (p0 + p1 + p2 + p3)) + 6 * mT ≤ 126 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) _) h_sp_ne
  have h_ru_u := r7_ru_u_aux r0 r1 r2 r3 p0 p1 p2 p3 _ _ _ _ _ _ _ _ _ _ _ _ eRY _ hpop0 hpop1 hpop2 hpop3 hru_le
  have hne := checkNE_sound (3 - m0.cnt) (3 - m1.cnt) (p0 + p1 + p2 + p3)
    ((r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3))
    (16 + ((r0 + 1 + (r0 - (degB5 ew).x0) + 2 * p0) + (r1 + 1 + (r1 - (degB5 ew).x1) + 2 * p1) +
      (r2 + (r2 - (degB5 ew).x2) + 2 * p2) + (r3 + (r3 - (degB5 ew).x3) + 2 * p3)))
    (45 + ((r0 + pop3 (mk3 true m1.b0 false) + p0 + (r0 - (degB5 ew).x0)) +
      (r1 + pop3 (mk3 m0.b1 true false) + p1 + (r1 - (degB5 ew).x1)) +
      (r2 + pop3 (mk3 m0.b2 m1.b2 true) + p2 + (r2 - (degB5 ew).x2)) +
      (r3 + pop3 (mk3 m0.b3 m1.b3 true) + p3 + (r3 - (degB5 ew).x3))))
    _ _ _ _ _ (pop3 csz2) (b2n (bit3 csz2 2))
    (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3)
    u0 u1 u2 u3 nY6 eAY eRY mT R0
    (Nat.le_min.mpr ⟨hnY6_le5, hnY6_hi⟩) hnY6_deg heRY_lo heRY_hi
    hhb h_ru_u h_sp_ne hmT_le hR0_lo hR0_hi
    (fun h0 => hR0_bal (by cases hc : bit3 csz2 2 with | false => rfl | true => simp [hc, b2n] at h0)) hc2
  have hu := checkU_sound (3 - m0.cnt) (3 - m1.cnt) (p0 + p1 + p2 + p3)
    ((r0 - (degB5 ew).x0) + (r1 - (degB5 ew).x1) + (r2 - (degB5 ew).x2) + (r3 - (degB5 ew).x3))
    _ _ ew _ _ _ _ p0 p1 p2 p3 r0 r1 r2 r3 _ _ _ _ _ _ _ _ _ _ _ _ nY6 eAY u0 u1 u2 u3 csz2
    hu0 hu1 hu2 hu3
    (r7_mx_le _ p0 _ _ (hpop3_le3 u0) hum0_hi) (r7_mx_le _ p1 _ _ (hpop3_le3 u1) hum1_hi)
    (r7_mx_le _ p2 _ _ (hpop3_le3 u2) hum2_hi) (r7_mx_le _ p3 _ _ (hpop3_le3 u3) hum3_hi)
    hcsz2 hna0 hna1 hna2 hna3 hum0_hi hum1_hi hum2_hi hum3_hi hew0 hew1 hew2 hew3 hew4
    (Nat.le_trans (Nat.le_add_right _ (2 * eRY)) h_ru_u) hne
  have hny_m : nY6 ≤ min 5 (7 - max (3 - m0.cnt) (3 - m1.cnt)) :=
    Nat.le_min.mpr ⟨hnY6_le5, Nat.le_trans hnY6_hi (Nat.sub_le_sub_left hrmx_ge 7)⟩
  have hc2_mT := r7_hc2_mT (c2 (3 - m0.cnt) + c2 (3 - m1.cnt) + eRY + 56) R0 (pop3 csz2) mT (2 * (p0 + p1 + p2 + p3)) (3 * eAY) 21 hR0_hi hc2
  have huf0 := r7_u7_le_f u0 p0 (min 7 ((11 - r0 + min (9 - r0) (min 9 (11 - 2 * (b2n m0.b0 + b2n m1.b0)) - r0)) / 2))
    (r7_min3_le _ _ _ _ hum0_hi)
  have huf1 := r7_u7_le_f u1 p1 (min 7 ((11 - r1 + min (9 - r1) (min 9 (11 - 2 * (b2n m0.b1 + b2n m1.b1)) - r1)) / 2))
    (r7_min3_le _ _ _ _ hum1_hi)
  have huf2 := r7_u7_le_f u2 p2 (min 7 ((11 - r2 + min (9 - r2) (min 9 (11 - 2 * (1 + b2n m0.b2 + b2n m1.b2)) - r2)) / 2))
    (r7_min3_le _ _ _ _ hum2_hi)
  have huf3 := r7_u7_le_f u3 p3 (min 7 ((11 - r3 + min (9 - r3) (min 9 (11 - 2 * (1 + b2n m0.b3 + b2n m1.b3)) - r3)) / 2))
    (r7_min3_le _ _ _ _ hum3_hi)
  have hwf_le : b2n (u0 == 7) + b2n (u1 == 7) + b2n (u2 == 7) + b2n (u3 == 7) ≤ _ :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add huf0.1 huf1.1) huf2.1) huf3.1
  have hery_sub_le : eRYsub (r0 - (degB5 ew).x0) (r1 - (degB5 ew).x1) (r2 - (degB5 ew).x2) (r3 - (degB5 ew).x3) u0 u1 u2 u3 nY6 ≤ _ :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (huf0.2 _) (huf1.2 _)) (huf2.2 _)) (huf3.2 _)
  have hep_le :
      (2 * (pop3 (mk3 true m1.b0 false) + p0) + r0 - 11 - (1 + p0)) +
      (2 * (pop3 (mk3 m0.b1 true false) + p1) + r1 - 11 - (1 + p1)) +
      (2 * (pop3 (mk3 m0.b2 m1.b2 true) + p2) + r2 - 11 - p2) +
      (2 * (pop3 (mk3 m0.b3 m1.b3 true) + p3) + r3 - 11 - p3) ≤
      (max (1 + p0 + forcedA3 u0 (mk3 true m1.b0 false) csz2) (2 * (pop3 u0 + p0) + r0 - 11) - (1 + p0)) +
      (max (1 + p1 + forcedA3 u1 (mk3 m0.b1 true false) csz2) (2 * (pop3 u1 + p1) + r1 - 11) - (1 + p1)) +
      (max (p2 + forcedA3 u2 (mk3 m0.b2 m1.b2 true) csz2) (2 * (pop3 u2 + p2) + r2 - 11) - p2) +
      (max (p3 + forcedA3 u3 (mk3 m0.b3 m1.b3 true) csz2) (2 * (pop3 u3 + p3) + r3 - 11) - p3) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (r7_ep_le _ _ _ _ _ _ hpop0) (r7_ep_le _ _ _ _ _ _ hpop1)) (r7_ep_le _ _ _ _ _ _ hpop2)) (r7_ep_le _ _ _ _ _ _ hpop3)
  have h_ru_full : 45 + ((r0 + pop3 (mk3 true m1.b0 false) + p0 + (r0 - (degB5 ew).x0)) +
      (r1 + pop3 (mk3 m0.b1 true false) + p1 + (r1 - (degB5 ew).x1)) +
      (r2 + pop3 (mk3 m0.b2 m1.b2 true) + p2 + (r2 - (degB5 ew).x2)) +
      (r3 + pop3 (mk3 m0.b3 m1.b3 true) + p3 + (r3 - (degB5 ew).x3))) + 2 * eRY + (3 - m0.cnt + (3 - m1.cnt)) ≤ 100 := by
    have h1 : 45 + ((r0 + pop3 (mk3 true m1.b0 false) + p0 + (r0 - (degB5 ew).x0)) +
      (r1 + pop3 (mk3 m0.b1 true false) + p1 + (r1 - (degB5 ew).x1)) +
      (r2 + pop3 (mk3 m0.b2 m1.b2 true) + p2 + (r2 - (degB5 ew).x2)) +
      (r3 + pop3 (mk3 m0.b3 m1.b3 true) + p3 + (r3 - (degB5 ew).x3))) +
      (3 - m0.cnt + (3 - m1.cnt)) + 2 * eRY ≤ 100 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.le_add_right _ _) hrcm_ge) (2 * eRY)) h_ru_u
    rw [Nat.add_right_comm]; exact h1
  have h_sp_ep : 16 + ((r0 + 1 + (r0 - (degB5 ew).x0) + 2 * p0) + (r1 + 1 + (r1 - (degB5 ew).x1) + 2 * p1) +
      (r2 + (r2 - (degB5 ew).x2) + 2 * p2) + (r3 + (r3 - (degB5 ew).x3) + 2 * p3)) +
      ((2 * (pop3 (mk3 true m1.b0 false) + p0) + r0 - 11 - (1 + p0)) +
       (2 * (pop3 (mk3 m0.b1 true false) + p1) + r1 - 11 - (1 + p1)) +
       (2 * (pop3 (mk3 m0.b2 m1.b2 true) + p2) + r2 - 11 - p2) +
       (2 * (pop3 (mk3 m0.b3 m1.b3 true) + p3) + r3 - 11 - p3)) +
      2 * eRY + max (2 * eAY) (3 * nY6 - (p0 + p1 + p2 + p3)) + 6 * mT ≤ 126 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hep_le _) _) _) _) h_sp_ne
  unfold checkM0M1
  refine anyRange_eq_true (x := ew.toNat) (Nat.zero_le _) ew.toNat_le ?_
  dsimp only
  rw [B5.ofNat_toNat]
  refine if_false_eq (by rw [hdisj0, hdisj1]; decide) ?_
  exact checkEW_sound (3 - m0.cnt) (3 - m1.cnt) (55 - (3 - m0.cnt) - (3 - m1.cnt))
    (min 5 (7 - max (3 - m0.cnt) (3 - m1.cnt)))
    (14 + 2 * min (c2 (min 5 (7 - max (3 - m0.cnt) (3 - m1.cnt)))) ((3 * min 5 (7 - max (3 - m0.cnt) (3 - m1.cnt))) / 2) -
      2 * ((3 - m0.cnt) + (3 - m1.cnt)))
    (mk3 true m1.b0 false) (mk3 m0.b1 true false) (mk3 m0.b2 m1.b2 true) (mk3 m0.b3 m1.b3 true)
    (min 9 (11 - 2 * (b2n m0.b0 + b2n m1.b0))) (min 9 (11 - 2 * (b2n m0.b1 + b2n m1.b1)))
    (min 9 (11 - 2 * (1 + b2n m0.b2 + b2n m1.b2))) (min 9 (11 - 2 * (1 + b2n m0.b3 + b2n m1.b3)))
    ew p0 p1 p2 p3 r0 r1 r2 r3 nY6 eAY eRY mT hp0 hp1 hp2 hp3 hr0_lo hr1_lo hr2_lo hr3_lo hr0_hi hr1_hi hr2_hi hr3_hi
    (Nat.le_trans hna0_ge hna0) (Nat.le_trans hna1_ge hna1)
    (Nat.le_trans hna2_ge hna2) (Nat.le_trans hna3_ge hna3)
    (r7_uh_le _ _ p0 _ _ hpop0 hum0_hi) (r7_uh_le _ _ p1 _ _ hpop1 hum1_hi)
    (r7_uh_le _ _ p2 _ _ hpop2 hum2_hi) (r7_uh_le _ _ p3 _ _ hpop3 hum3_hi)
    (fun h => r7_ew_uh _ _ _ _ _ (hew0 h).2)
    (fun h => r7_ew_uh _ _ _ _ _ (hew1 h).2)
    (fun h => r7_ew_uh _ _ _ _ _ (hew2 h).2)
    (fun h => r7_ew_uh _ _ _ _ _ (hew3 h).2)
    (fun h => r7_ew_uh _ _ _ _ _ (hew4 h).2)
    (r7_ru3_of _ _ _ eRY (3 - m0.cnt) (3 - m1.cnt) hrcm_ge h_ru_u)
    h_ru_full
    hny_m (fun hp => Nat.le_trans (hnY6_deg hp) (Nat.add_le_add_right (Nat.add_le_add_left hwf_le 1) (7 - nY6)))
    heAY_lo heAY_hi
    (Nat.le_trans heRY_lo (Nat.add_le_add_left hery_sub_le eRY)) heRY_hi
    (r7_hhb_coarse eRY (3 - m0.cnt) (3 - m1.cnt) _ _ _ eAY hrcm_ge hhb)
    h_sp_ep hmT_ge7 hmT_le hc2_mT hu

end R7B2Decide

namespace E19H4Absorb7Pd9H1_H1
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 R7B2Decide
open scoped Classical

private lemma R_card_add_used_le {M : S} {c : Paint M 7}
    (hpos : ∀ i : I, 1 ≤ csz c i) {A : Assign} (x : V) :
    ((Triples M).attach.filter fun b => c b ∉ used c A x).card + (used c A x).card ≤
      (Triples M).card := by
  let R := (Triples M).attach.filter fun b => c b ∉ used c A x
  let U := (Triples M).attach.filter fun b => c b ∈ used c A x
  have hdisj : Disjoint R U := disjoint_left.mpr fun b hb1 hb2 =>
    (mem_filter.mp hb1).2 (mem_filter.mp hb2).2
  have hun : R ∪ U = (Triples M).attach := by
    ext b; simp only [R, U, mem_union, mem_filter, mem_attach, true_and]; exact ⟨fun _ => trivial, fun _ => em' _⟩
  have hU : (used c A x).card ≤ U.card := by
    have hsum : U.card = ∑ i ∈ used c A x, csz c i := by
      simp only [U, csz, cblk, card_eq_sum_ones]
      exact (sum_group_colors (Triples M).attach (used c A x) c (fun _ => 1)).symm
    rw [hsum]
    calc (used c A x).card = ∑ _i ∈ used c A x, 1 := by simp
      _ ≤ ∑ i ∈ used c A x, csz c i := sum_le_sum fun i _ => hpos i
  have htot := card_union_of_disjoint hdisj
  rw [hun, card_attach] at htot
  dsimp only [R] at htot; omega

private lemma rdeg_le_seven {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (x : V) : rdeg M A x ≤ 7 := by
  by_contra! hgt
  have hrx8 : 8 ≤ rdeg M A x := by omega
  have hpdx : pd M x ≤ 9 := pd_le_nine hM x
  have hrux : rdeg M A x + (used c A x).card ≤ 10 := rdeg_add_used_le_ten hM hc hA x
  have hux_le2 : (used c A x).card ≤ 2 := by omega
  have hspx := residual_split hA x
  have hrx_le9 : rdeg M A x ≤ 9 := by omega
  let E := remaining M A
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  let Y := nb E x
  have hYcard : Y.card = rdeg M A x := nb_card hE2 x
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  let W := (univ : B) \ insert x Y
  have hWcard : W.card = 11 - Y.card := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (insert x Y))
    rw [card_univ, Fintype.card_fin, card_insert_of_notMem hxY] at h1
    change W.card + (Y.card + 1) = 12 at h1; omega
  have hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ := fun y hy =>
    no_add hA hmin (mem_nb.mp hy)
  have hFsub : ∀ y ∈ Y, (univ : Finset I) \ used c A x ⊆ used c A y := by
    intro y hy i hi
    have hiu := hfull y hy ▸ mem_univ i
    exact (mem_union.mp hiu).resolve_left (mem_sdiff.mp hi).2
  have hry_le5 : ∀ y ∈ Y, rdeg M A y ≤ 5 := by
    intro y hy
    have hcardF : ((univ : Finset I) \ used c A x).card = 7 - (used c A x).card := by
      have h := card_sdiff_add_card_eq_card (subset_univ (used c A x))
      rw [card_univ, Fintype.card_fin] at h; omega
    have hu : 7 - (used c A x).card ≤ (used c A y).card := hcardF ▸ card_le_card (hFsub y hy)
    have hruy := rdeg_add_used_le_ten hM hc hA y
    omega
  let AF := A.filter fun p => p.2 ∉ used c A x
  let AFY := AF.filter fun p => (p.1 ∩ Y).Nonempty
  let pz (w : V) := AFY.filter fun p => w ∈ p.1
  have hAFY_end : ∀ p ∈ AFY, ∃ y ∈ Y, ∃ w ∈ W, p.1 = {y, w} ∧ 7 ≤ rdeg M A w := by
    intro p hp
    obtain ⟨hpAF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hyP, hyY⟩ := mem_inter.mp hy
    obtain ⟨hpA, hcol⟩ := mem_filter.mp hpAF
    obtain ⟨w, hwy, heq⟩ := ends (pair2 (hA.1 p hpA).1) hyP
    have hp' : (({y, w} : B), p.2) ∈ A := by simpa [← heq] using hpA
    obtain ⟨_, hrw⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hcol
    have hwx : w ≠ x := fun h => hcol (h ▸ mem_union_right _ (mem_pc.mpr ⟨p, hpA, by simp [heq], rfl⟩))
    have hwY : w ∉ Y := fun h => by have := hry_le5 w h; omega
    have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simp [hwx, hwY]⟩
    exact ⟨y, hyY, w, hwW, heq, by omega⟩
  have hsum_AF : ∑ p ∈ AF, (p.1 ∩ Y).card ≤ 2 * W.card := by
    have h1 : ∑ p ∈ AF, (p.1 ∩ Y).card ≤ ∑ w ∈ W, (pz w).card := by
      calc ∑ p ∈ AF, (p.1 ∩ Y).card
          = ∑ p ∈ AFY, (p.1 ∩ Y).card := by
            rw [← sum_filter_add_sum_filter_not AF (fun p => (p.1 ∩ Y).Nonempty)]
            have h0 : ∑ p ∈ AF.filter (fun p => ¬ (p.1 ∩ Y).Nonempty), (p.1 ∩ Y).card = 0 :=
              sum_eq_zero fun p hp => by rw [not_nonempty_iff_eq_empty.mp (mem_filter.mp hp).2, card_empty]
            rw [h0, add_zero]
        _ ≤ ∑ p ∈ AFY, (p.1 ∩ W).card := by
            refine sum_le_sum fun p hp => ?_
            obtain ⟨y, hyY, w, hwW, heq, _⟩ := hAFY_end p hp
            have hwY : w ∉ Y := fun h => (mem_sdiff.mp hwW).2 (mem_insert_of_mem h)
            have h1 : (p.1 ∩ Y).card = 1 := by
              rw [heq]; have : ({y, w} : B) ∩ Y = {y} := by
                ext v; simp only [mem_inter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hv⟩; rfl; exact (hwY hv).elim
                · rintro rfl; exact ⟨Or.inl rfl, hyY⟩
              rw [this, card_singleton]
            have h2 : 1 ≤ (p.1 ∩ W).card :=
              card_pos.mpr ⟨w, mem_inter.mpr ⟨by simp [heq], hwW⟩⟩
            omega
        _ = ∑ w ∈ W, (pz w).card := sum_inter_incidence AFY Prod.fst W
    have h2 : ∑ w ∈ W, (pz w).card ≤ ∑ _w ∈ W, 2 := by
      refine sum_le_sum fun w hwW => ?_
      by_cases hne : (pz w).Nonempty
      · obtain ⟨p, hp⟩ := hne
        obtain ⟨hpAFY, hwp⟩ := mem_filter.mp hp
        obtain ⟨y, hyY, w', _, heq, hrw'⟩ := hAFY_end p hpAFY
        have hww' : w = w' := by
          rw [heq] at hwp
          rcases (show w = y ∨ w = w' by simpa using hwp) with rfl | rfl
          · exact ((mem_sdiff.mp hwW).2 (mem_insert_of_mem hyY)).elim
          · rfl
        have hsub : pz w ⊆ ai A w := fun q hq =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1, (mem_filter.mp hq).2⟩
        have hle_ac : (pz w).card ≤ ac A w := card_le_card hsub
        have hspw := residual_split hA w
        have hpdw := pd_le_nine hM w
        rw [← hww'] at hrw'
        omega
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
    exact h1.trans (h2.trans (by simp [mul_comm]))
  obtain ⟨_, hmass, hl⟩ := used_cover_stats hL hM x Y hfull
  let R := (Triples M).attach.filter fun b => c b ∉ used c A x
  have hR_le : R.card + (used c A x).card ≤ 13 :=
    (R_card_add_used_le hpos x).trans (large_count hL hM)
  have hlin (b : ↑(Triples M)) : 2 * (b.1 ∩ Y).card ≤ (b.1 ∩ Y).card.choose 2 + 3 := by
    have hb : (b.1 ∩ Y).card ≤ 9 := (card_le_card inter_subset_right).trans (by omega)
    interval_cases (b.1 ∩ Y).card <;> decide
  have htot := sum_le_sum (fun b (_ : b ∈ R) => hlin b)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at htot
  have hmul := Nat.mul_le_mul_right 2 hl
  rw [Nat.add_mul] at hmul
  have hch : Y.card.choose 2 = if Y.card = 8 then 28 else 36 := by
    have : Y.card = 8 ∨ Y.card = 9 := by omega
    rcases this with h | h <;> (rw [h]; decide)
  rw [hch] at hmass
  dsimp only [R] at htot hR_le
  dsimp only [AF] at hsum_AF
  rcases (show Y.card = 8 ∨ Y.card = 9 by omega) with hY8 | hY9
  · rw [hY8] at hmul hmass; simp only [↓reduceIte] at hmass; omega
  · rw [hY9] at hmul hmass; simp only [show (9 : Nat) ≠ 8 by decide, ↓reduceIte] at hmass; omega

private lemma no_rdeg7_used_le_two {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 7) (hux : (used c A x).card ≤ 2) : False := by
  let E := remaining M A
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  let Y := nb E x
  have hYcard : Y.card = 7 := (nb_card hE2 x).trans hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  let W := (univ : B) \ insert x Y
  have hWcard : W.card = 4 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (insert x Y))
    rw [card_univ, Fintype.card_fin, card_insert_of_notMem hxY, hYcard] at h1
    change W.card + 8 = 12 at h1; omega
  have hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ := fun y hy =>
    no_add hA hmin (mem_nb.mp hy)
  have hry_le5 : ∀ y ∈ Y, rdeg M A y ≤ 5 := by
    intro y hy
    have hsub : (univ : Finset I) \ used c A x ⊆ used c A y := fun i hi =>
      (mem_union.mp (hfull y hy ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
    have hcardF : ((univ : Finset I) \ used c A x).card = 7 - (used c A x).card := by
      have h := card_sdiff_add_card_eq_card (subset_univ (used c A x))
      rw [card_univ, Fintype.card_fin] at h; omega
    have hu : 7 - (used c A x).card ≤ (used c A y).card := hcardF ▸ card_le_card hsub
    have hruy := rdeg_add_used_le_ten hM hc hA y
    omega
  let AF := A.filter fun p => p.2 ∉ used c A x
  let AFY := AF.filter fun p => (p.1 ∩ Y).Nonempty
  let pz (w : V) := AFY.filter fun p => w ∈ p.1
  have hAFY_end : ∀ p ∈ AFY, ∃ y ∈ Y, ∃ w ∈ W, p.1 = {y, w} ∧ 6 ≤ rdeg M A w := by
    intro p hp
    obtain ⟨hpAF, ⟨y, hy⟩⟩ := mem_filter.mp hp
    obtain ⟨hyP, hyY⟩ := mem_inter.mp hy
    obtain ⟨hpA, hcol⟩ := mem_filter.mp hpAF
    obtain ⟨w, hwy, heq⟩ := ends (pair2 (hA.1 p hpA).1) hyP
    have hp' : (({y, w} : B), p.2) ∈ A := by simpa [← heq] using hpA
    obtain ⟨_, hrw⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hcol
    have hwx : w ≠ x := fun h => hcol (h ▸ mem_union_right _ (mem_pc.mpr ⟨p, hpA, by simp [heq], rfl⟩))
    have hwY : w ∉ Y := fun h => by have := hry_le5 w h; omega
    have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simp [hwx, hwY]⟩
    exact ⟨y, hyY, w, hwW, heq, by omega⟩
  have hAF_eq : ∑ p ∈ AF, (p.1 ∩ Y).card = ∑ w ∈ W, (pz w).card := by
    have h1 : ∑ p ∈ AF, (p.1 ∩ Y).card = ∑ p ∈ AFY, (p.1 ∩ W).card := by
      rw [← sum_filter_add_sum_filter_not AF (fun p => (p.1 ∩ Y).Nonempty)]
      have hzero : ∑ p ∈ AF.filter (fun p => ¬ (p.1 ∩ Y).Nonempty), (p.1 ∩ Y).card = 0 :=
        sum_eq_zero fun p hp => by rw [not_nonempty_iff_eq_empty.mp (mem_filter.mp hp).2, card_empty]
      rw [hzero, add_zero]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨y, hyY, w, hwW, heq, _⟩ := hAFY_end p hp
      have hwY : w ∉ Y := fun h => (mem_sdiff.mp hwW).2 (mem_insert_of_mem h)
      have hyW : y ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hyY)
      have hY1 : p.1 ∩ Y = {y} := by
        rw [heq]; ext v; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩; rfl; exact (hwY hv).elim
        · rintro rfl; exact ⟨Or.inl rfl, hyY⟩
      have hW1 : p.1 ∩ W = {w} := by
        rw [heq]; ext v; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩; exact (hyW hv).elim; rfl
        · rintro rfl; exact ⟨Or.inr rfl, hwW⟩
      rw [hY1, hW1, card_singleton, card_singleton]
    rw [h1]
    exact sum_inter_incidence AFY Prod.fst W
  let Z := W.filter fun w => (pz w).Nonempty
  have hZcard : Z.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
  have hZ_props : ∀ w ∈ Z, 6 ≤ rdeg M A w ∧ (pz w).card ≤ 3 ∧
      (pz w).card ≤ ac A w ∧ 3 ≤ (nb E w ∩ Y).card := by
    intro w hw
    obtain ⟨hwW, ⟨p, hp⟩⟩ := mem_filter.mp hw
    obtain ⟨hpAFY, hwp⟩ := mem_filter.mp hp
    obtain ⟨y, hyY, w', hw'W, heq, hrw'⟩ := hAFY_end p hpAFY
    have hww' : w = w' := by
      rw [heq] at hwp
      rcases (show w = y ∨ w = w' by simpa using hwp) with rfl | rfl
      · exact ((mem_sdiff.mp hwW).2 (mem_insert_of_mem hyY)).elim
      · rfl
    rw [← hww'] at hrw'
    have hle_ac : (pz w).card ≤ ac A w := card_le_card fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1, (mem_filter.mp hq).2⟩
    have hspw := residual_split hA w
    have hpdw := pd_le_nine hM w
    have hnb : (nb E w).card = rdeg M A w := nb_card hE2 w
    have hsub : nb E w ⊆ (nb E w ∩ Y) ∪ (W.erase w) := by
      intro v hv
      by_cases hvY : v ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · have hvx : v ≠ x := by
          rintro rfl
          have h1 : ({v, w} : B) ∈ E := by rw [Finset.pair_comm]; exact mem_nb.mp hv
          exact (mem_sdiff.mp hwW).2 (mem_insert_of_mem (mem_nb.mpr h1))
        have hvw : v ≠ w := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hv)).1).symm
        exact mem_union_right _ (mem_erase.mpr ⟨hvw, mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩⟩)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    have her : (W.erase w).card = 3 := by rw [card_erase_of_mem hwW, hWcard]
    omega
  let P := ∑ w ∈ W, (pz w).card
  have hP_eq : P = ∑ w ∈ Z, (pz w).card := by
    dsimp only [P, Z]
    rw [← sum_filter_add_sum_filter_not W (fun w => (pz w).Nonempty)]
    have h0 : ∑ w ∈ W.filter (fun w => ¬ (pz w).Nonempty), (pz w).card = 0 :=
      sum_eq_zero fun w hw => by rw [not_nonempty_iff_eq_empty.mp (mem_filter.mp hw).2, card_empty]
    omega
  have hP_le : P ≤ 3 * Z.card := by
    rw [hP_eq]
    calc ∑ w ∈ Z, (pz w).card ≤ ∑ _w ∈ Z, 3 := sum_le_sum fun w hw => (hZ_props w hw).2.1
      _ = 3 * Z.card := by simp [mul_comm]
  have hsum_pd : 14 + 9 * Z.card + 2 * P ≤ ∑ v : V, pd M v := by
    have hdisj1 : Disjoint ({x} : B) Y := by simp [hxY]
    have hdisj2 : Disjoint (insert x Y) W := disjoint_sdiff_self_right
    have hun : insert x Y ∪ W = univ := by
      ext v; simp only [W, mem_union, mem_sdiff, mem_univ, true_and, iff_true]; exact em _
    rw [← hun, sum_union hdisj2, sum_insert hxY]
    have hpdx : 7 ≤ pd M x := by have := residual_split hA x; omega
    have hWsum : 6 * Z.card + P ≤ ∑ w ∈ W, pd M w := by
      have hsub : Z ⊆ W := filter_subset _ _
      calc 6 * Z.card + P = ∑ w ∈ Z, (6 + (pz w).card) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, hP_eq]
        _ ≤ ∑ w ∈ Z, pd M w := sum_le_sum fun w hw => by
            have := hZ_props w hw; have := residual_split hA w; omega
        _ ≤ ∑ w ∈ W, pd M w := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have hYsum : 7 + 3 * Z.card + P ≤ ∑ y ∈ Y, pd M y := by
      have h1 : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + (∑ y ∈ Y, ac A y) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => (residual_split hA y).symm
      have hrY : 7 + 3 * Z.card ≤ ∑ y ∈ Y, rdeg M A y := by
        have hstep : ∀ y ∈ Y, 1 + (nb E y ∩ Z).card ≤ rdeg M A y := by
          intro y hy
          have hxnb : x ∈ nb E y := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hy)
          have hxnZ : x ∉ nb E y ∩ Z := fun h =>
            (mem_sdiff.mp (mem_filter.mp (mem_inter.mp h).2).1).2 (mem_insert_self x Y)
          have hsub : insert x (nb E y ∩ Z) ⊆ nb E y := insert_subset hxnb inter_subset_left
          have := card_le_card hsub
          rw [card_insert_of_notMem hxnZ, nb_card hE2 y] at this; change (nb E y ∩ Z).card + 1 ≤ rdeg M A y at this; omega
        have hcomm : ∑ y ∈ Y, (nb E y ∩ Z).card = ∑ w ∈ Z, (nb E w ∩ Y).card := by
          calc ∑ y ∈ Y, (nb E y ∩ Z).card
              = ∑ y ∈ Y, ∑ w ∈ Z, if ({y, w} : B) ∈ E then 1 else 0 :=
                sum_congr rfl fun y _ => by
                  rw [← sum_filter, card_eq_sum_ones]
                  congr 1; ext w; simp [mem_inter, mem_filter, mem_nb, and_comm]
            _ = ∑ w ∈ Z, ∑ y ∈ Y, if ({y, w} : B) ∈ E then 1 else 0 := sum_comm
            _ = ∑ w ∈ Z, (nb E w ∩ Y).card :=
                sum_congr rfl fun w _ => by
                  rw [← sum_filter, card_eq_sum_ones]
                  congr 1; ext y; simp [mem_inter, mem_filter, mem_nb, Finset.pair_comm, and_comm]
        calc 7 + 3 * Z.card = (∑ _y ∈ Y, 1) + ∑ _w ∈ Z, 3 := by simp [hYcard, mul_comm]
          _ ≤ (∑ _y ∈ Y, 1) + ∑ w ∈ Z, (nb E w ∩ Y).card :=
              Nat.add_le_add_left (sum_le_sum fun w hw => (hZ_props w hw).2.2.2) _
          _ = ∑ y ∈ Y, (1 + (nb E y ∩ Z).card) := by rw [sum_add_distrib, ← hcomm]
          _ ≤ ∑ y ∈ Y, rdeg M A y := sum_le_sum hstep
      have haY : P ≤ ∑ y ∈ Y, ac A y := by
        have hP2 : P = ∑ y ∈ Y, (AF.filter fun p => y ∈ p.1).card := by
          dsimp only [P]; rw [← hAF_eq]; exact sum_inter_incidence AF Prod.fst Y
        rw [hP2]
        exact sum_le_sum fun y _ => card_le_card fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
      omega
    omega
  have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
  let R := (Triples M).attach.filter fun b => c b ∉ used c A x
  have hR_le1 : R.card + (used c A x).card ≤ (Triples M).card := R_card_add_used_le hpos x
  have hR_le2 : (Triples M).card ≤ (large L).card := triples_card_le_large hM
  have hR_le3 : (Triples M).card ≤ 13 := large_count hL hM
  have h132 := sum_pd_add_6m_6q_le_132 hL hM
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  have hq : 1 ≤ (L.filter fun b => b.card = 4).card := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
  have hch7 : Y.card.choose 2 = 21 := by rw [hYcard]; decide
  dsimp only [R] at hmass hR_le1
  dsimp only [AF] at hAF_eq
  dsimp only [P] at hP_le hsum_pd
  rw [hch7, hYcard, hAF_eq] at hmass
  by_cases hZ0 : Z.card = 0 <;> omega

private lemma c2_eq_choose (n : Nat) : c2 n = n.choose 2 := by
  unfold c2; rw [Nat.choose_two_right]

private lemma pop3_mk3 (a0 a1 a2 : Bool) :
    pop3 (mk3 a0 a1 a2) = b2n a0 + b2n a1 + b2n a2 := by
  cases a0 <;> cases a1 <;> cases a2 <;> decide

private lemma bit3_mk3 (a0 a1 a2 : Bool) :
    bit3 (mk3 a0 a1 a2) 0 = a0 ∧ bit3 (mk3 a0 a1 a2) 1 = a1 ∧ bit3 (mk3 a0 a1 a2) 2 = a2 := by
  cases a0 <;> cases a1 <;> cases a2 <;> decide

private lemma r7_arith_hb (sPd sTd sRd sAc eRYc nwSum pSum eAYc c0c c1c c2c t0c t1c t2c pc0 pc1 pc2 t0m t1m rc : Nat)
    (h1 : sPd + 2 * sTd ≤ 77) (h2 : sPd = sRd + sAc) (h3 : sRd = 7 + nwSum + 2 * eRYc)
    (h4 : pSum + 2 * eAYc + pc0 + pc1 + pc2 = sAc)
    (h5 : sTd = 28 + c0c + c1c + c2c - sAc) (h6 : sAc ≤ 28 + c0c + c1c + c2c)
    (h7 : c0c = t0c + pc0) (h8 : c1c = t1c + pc1) (h9 : c2c = t2c + pc2)
    (h10 : t0m ≤ t0c) (h11 : t1m ≤ t1c) (h12 : rc ≤ c0c + c1c + c2c) :
    2 * eRYc + t0m + t1m + rc + nwSum ≤ 14 + pSum + 2 * eAYc := by omega

private lemma r7_arith_ru (sR sU rx ux sRdY sUY r0 r1 r2 r3 u0 u1 u2 u3 pu0 pu1 pu2 pu3 p0 p1 p2 p3 nwSum eRYc c0c c1c c2c rc : Nat)
    (h1 : sR + sU ≤ 100) (h2 : sR = rx + sRdY + (r0 + r1 + r2 + r3)) (h3 : sU = ux + sUY + (u0 + u1 + u2 + u3))
    (h4 : rx = 7) (h5 : ux = 3) (h6 : sRdY = 7 + nwSum + 2 * eRYc) (h7 : sUY = 28 + c0c + c1c + c2c)
    (h8 : pu0 + p0 ≤ u0) (h9 : pu1 + p1 ≤ u1) (h10 : pu2 + p2 ≤ u2) (h11 : pu3 + p3 ≤ u3) (h12 : rc ≤ c0c + c1c + c2c) :
    45 + (r0 + pu0 + p0) + (r1 + pu1 + p1) + (r2 + pu2 + p2) + (r3 + pu3 + p3) + nwSum + 2 * eRYc + rc ≤ 100 := by omega

private lemma r7_arith_c2 (b0c b1c sR sCh r0c psum eAYc eRYc c20 c21 : Nat)
    (h1 : (b0c + (b1c + sCh)) + (eAYc + eRYc) ≤ 21)
    (h2 : (7 - 3) * 7 ≤ sR + (psum + 2 * eAYc))
    (h3 : 2 * sR ≤ sCh + r0c * 3)
    (h4 : c20 ≤ b0c) (h5 : c21 ≤ b1c) :
    c20 + c21 + eRYc + 56 ≤ 3 * r0c + 2 * psum + 3 * eAYc + 21 := by omega

private lemma r7_arith_sub_le (a b c : Nat) (h : a ≤ c + b) : a - b ≤ c := by omega
private lemma r7_arith_le_sub_add (a b : Nat) : a ≤ (a - b) + b := by omega
private lemma r7_arith_le_of_eq (a b c : Nat) (h : a + b = c) : a ≤ c := by omega
private lemma r7_arith_le_of_eq5 (a b c d e : Nat) (h : a + b + c + d = e) : a ≤ e := by omega
private lemma r7_arith_p_le (r p a pdw b : Nat) (h1 : 6 ≤ r) (h2 : b + p ≤ a) (h3 : r + a = pdw) (h4 : pdw ≤ 9) :
    p ≤ 3 - b := by omega
private lemma r7_arith_ny_of (a b c d : Nat) (h1 : a + b = c) (h2 : b + d ≤ 7) : c - a + d ≤ 7 := by omega
private lemma r7_arith_hb_min (a b t0 t1 rc nw rhs : Nat) (h1 : a ≤ b) (h2 : 2 * b + t0 + t1 + rc + nw ≤ rhs) :
    2 * a + t0 + t1 + rc + nw ≤ rhs := by omega
private lemma r7_arith_ru_min (a b pre rc : Nat) (h1 : a ≤ b) (h2 : pre + 2 * b + rc ≤ 100) :
    pre + 2 * a + rc ≤ 100 := by omega
private lemma r7_arith_c2_min (a b pre rhs : Nat) (h1 : a ≤ b) (h2 : pre + b + 56 ≤ rhs) :
    pre + a + 56 ≤ rhs := by omega
private lemma r7_arith_sp_raw (sPd lL qL mTc pdx sPdY p0 p1 p2 p3 sRdY sAcY nwSum eRYc eRYm : Nat)
    (h1 : sPd + 6 * lL + 6 * qL ≤ 132) (h2 : 1 ≤ qL) (h3 : mTc ≤ lL)
    (h4 : sPd = pdx + sPdY + (p0 + p1 + p2 + p3)) (h5 : pdx = 9)
    (h6 : sPdY = sRdY + sAcY) (h7 : sRdY = 7 + nwSum + 2 * eRYc) (h8 : eRYm ≤ eRYc) :
    16 + p0 + p1 + p2 + p3 + nwSum + 2 * eRYm + sAcY + 6 * mTc ≤ 126 := by omega
private lemma r7_arith_sub_eq (a b c : Nat) (h : a + b = c) : c - a = b := by omega
private lemma r7_arith_add_sub_eq (a b c : Nat) (h : a + b = c) : b = c - a := by omega
private lemma r7_arith_ny6_hi (n c0 c1 c2 m0 m1 rq : Nat)
    (h0 : n + c0 ≤ 7) (h1 : n + c1 ≤ 7) (h2 : n + c2 ≤ 7)
    (hm0 : m0 ≤ c0) (hm1 : m1 ≤ c1)
    (hrq : rq ≤ max (max c0 (max c1 c2)) (max m0 m1)) :
    n ≤ 7 - rq := by omega
private lemma r7_arith_add4 (a b c d e f : Nat) : a + b + (c + (d + (e + f))) = a + b + (c + d + e + f) := by omega
private lemma r7_arith_ch_arg (w y c : Nat) (h1 : w + y = c) (h2 : 3 ≤ c) : 3 - w ≤ y := by omega
private lemma r7_arith_sum4_eq (a b c d : Nat) : a + (b + (c + d)) = a + b + c + d := by omega
private lemma r7_arith_add_comm_assoc (a b c : Nat) : a + b + c = a + c + b := by omega
private lemma r7_arith_td_eq (a b c d : Nat) (h : a = b + c + d) : a = b + c + d := h
private lemma r7_arith_sp2 (a b c : Nat) (h1 : a + b = c) (h2 : a = 4) : c = 4 + b := by omega
private lemma r7_arith_td23 (a b t : Nat) (h : a + b + 1 ≤ t) : 1 + a + b ≤ t := by omega

set_option maxHeartbeats 1200000 in
private lemma no_rdeg7_ac2_td1_core (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4)
    {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 7) (hpdx9 : pd M x = 9)
    (hux_card : (used c A x).card = 3)
    {T0 : ↑(Triples M)} (hT0_eq : ti (M := M) x = {T0})
    (v0 v1 v2 v3 : V) (c0 c1 : I) (b0 b1 : ↑(Triples M))
    (hv01 : v0 ≠ v1) (hv02 : v0 ≠ v2) (hv03 : v0 ≠ v3)
    (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv23 : v2 ≠ v3)
    (hv0x : v0 ≠ x) (hv1x : v1 ≠ x) (hv2x : v2 ≠ x) (hv3x : v3 ≠ x)
    (hWeq' : ((univ : B) \ insert x (nb (remaining M A) x)) = {v0, v1, v2, v3})
    (hT0' : T0.1 = {x, v2, v3})
    (hc01 : c0 ≠ c1) (hc02 : c0 ≠ c T0) (hc12 : c1 ≠ c T0)
    (hux' : used c A x = {c0, c1, c T0})
    (hqv0 : (({x, v0} : B), c0) ∈ A) (hqv1 : (({x, v1} : B), c1) ∈ A)
    (hb0c : c b0 = c0) (hb1c : c b1 = c1)
    (hv3_nb0 : v3 ∉ b0.1) (hord_b : (b0.1 ∩ ((univ : B) \ insert x (nb (remaining M A) x))).card ≤ (b1.1 ∩ ((univ : B) \ insert x (nb (remaining M A) x))).card) : False := by
  have hr7 : ∀ v : V, rdeg M A v ≤ 7 := fun v => rdeg_le_seven hL hM hc hpos hA hmin v
  let E := remaining M A
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  let Y := nb E x
  have hYcard : Y.card = 7 := (nb_card hE2 x).trans hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  let W := (univ : B) \ insert x Y
  have hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ := fun y hy => no_add hA hmin (mem_nb.mp hy)
  let i2 : I := c T0
  change W = {v0, v1, v2, v3} at hWeq'
  change (b0.1 ∩ W).card ≤ (b1.1 ∩ W).card at hord_b
  change c0 ≠ i2 at hc02; change c1 ≠ i2 at hc12; change used c A x = {c0, c1, i2} at hux'
  have hvW : v0 ∈ W ∧ v1 ∈ W ∧ v2 ∈ W ∧ v3 ∈ W := by simp [hWeq']
  have hv_notY : v0 ∉ Y ∧ v1 ∉ Y ∧ v2 ∉ Y ∧ v3 ∉ Y :=
    ⟨fun h => (mem_sdiff.mp hvW.1).2 (mem_insert_of_mem h),
     fun h => (mem_sdiff.mp hvW.2.1).2 (mem_insert_of_mem h),
     fun h => (mem_sdiff.mp hvW.2.2.1).2 (mem_insert_of_mem h),
     fun h => (mem_sdiff.mp hvW.2.2.2).2 (mem_insert_of_mem h)⟩
  have hdisj_b0 : Disjoint b0.1 {x, v0} := (hA.1 _ hqv0).2 b0 hb0c
  have hdisj_b1 : Disjoint b1.1 {x, v1} := (hA.1 _ hqv1).2 b1 hb1c
  have hxb0 : x ∉ b0.1 := fun h => disjoint_left.mp hdisj_b0 h (by simp)
  have hv0b0 : v0 ∉ b0.1 := fun h => disjoint_left.mp hdisj_b0 h (by simp)
  have hxb1 : x ∉ b1.1 := fun h => disjoint_left.mp hdisj_b1 h (by simp)
  have hv1b1 : v1 ∉ b1.1 := fun h => disjoint_left.mp hdisj_b1 h (by simp)
  have hb0_ne_b1 : b0.1 ≠ b1.1 := fun h => hc01 (hb0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hb1c))
  have hb0_ne_T0 : b0.1 ≠ T0.1 := fun h => hc02 (hb0c.symm.trans (congrArg c (Subtype.ext h)))
  have hb1_ne_T0 : b1.1 ≠ T0.1 := fun h => hc12 (hb1c.symm.trans (congrArg c (Subtype.ext h)))
  have hlin_b01 : (b0.1 ∩ b1.1).card ≤ 1 :=
    QuadFrame.linear hL b0.1 (QuadCore.subset hM (mem_filter.mp b0.2).1)
      b1.1 (QuadCore.subset hM (mem_filter.mp b1.2).1) hb0_ne_b1
  have hlin_b1T : (b1.1 ∩ T0.1).card ≤ 1 :=
    QuadFrame.linear hL b1.1 (QuadCore.subset hM (mem_filter.mp b1.2).1)
      T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1) hb1_ne_T0
  -- Define B4 masks m0, m1
  let m0 : B4 := ⟨decide (v0 ∈ b0.1), decide (v1 ∈ b0.1), decide (v2 ∈ b0.1), decide (v3 ∈ b0.1)⟩
  let m1 : B4 := ⟨decide (v0 ∈ b1.1), decide (v1 ∈ b1.1), decide (v2 ∈ b1.1), decide (v3 ∈ b1.1)⟩
  have hfilt_W (P : V → Prop) [DecidablePred P] :
      (W.filter P).card = (if P v0 then 1 else 0) + (if P v1 then 1 else 0) +
        (if P v2 then 1 else 0) + (if P v3 then 1 else 0) := by
    rw [card_eq_sum_ones, sum_filter, hWeq',
        sum_insert (by simp [hv01, hv02, hv03]),
        sum_insert (by simp [hv12, hv13]),
        sum_pair hv23]; omega
  have hm0_cnt : m0.cnt = (b0.1 ∩ W).card := by
    have : b0.1 ∩ W = W.filter (fun v => v ∈ b0.1) := by ext v; simp [and_comm]
    rw [this, hfilt_W]; simp only [m0, B4.cnt, b2n, decide_eq_true_eq]
  have hm1_cnt : m1.cnt = (b1.1 ∩ W).card := by
    have : b1.1 ∩ W = W.filter (fun v => v ∈ b1.1) := by ext v; simp [and_comm]
    rw [this, hfilt_W]; simp only [m1, B4.cnt, b2n, decide_eq_true_eq]
  have hm0_0 : m0.b0 = false := by simp [m0, hv0b0]
  have hm0_3 : m0.b3 = false := by simp [m0, hv3_nb0]
  have hm1_1 : m1.b1 = false := by simp [m1, hv1b1]
  have hm1_23 : !(m1.b2 && m1.b3) = true := by
    by_contra h
    have h2 : v2 ∈ b1.1 := by simp [m1] at h; exact h.1
    have h3 : v3 ∈ b1.1 := by simp [m1] at h; exact h.2
    have hsub : ({v2, v3} : B) ⊆ b1.1 ∩ T0.1 := by
      intro u hu; rcases (show u = v2 ∨ u = v3 by simpa using hu) with rfl | rfl <;> simp [hT0', h2, h3]
    have := card_le_card hsub
    rw [card_pair hv23] at this; omega
  have hov : m0.ovCnt m1 ≤ 1 := by
    have heq : m0.ovCnt m1 = ((b0.1 ∩ b1.1) ∩ W).card := by
      have : (b0.1 ∩ b1.1) ∩ W = W.filter (fun v => v ∈ b0.1 ∧ v ∈ b1.1) := by
        ext v; simp only [mem_inter, mem_filter]; exact ⟨fun ⟨⟨h0, h1⟩, hw⟩ => ⟨hw, h0, h1⟩, fun ⟨hw, h0, h1⟩ => ⟨⟨h0, h1⟩, hw⟩⟩
      rw [this, hfilt_W]; simp only [m0, m1, B4.ovCnt, b2n, Bool.and_eq_true, decide_eq_true_eq]
    rw [heq]; exact (card_le_card inter_subset_left).trans hlin_b01
  have hord : m0.cnt ≤ m1.cnt := by rw [hm0_cnt, hm1_cnt]; exact hord_b
  -- By checkM0M1_all_false, checkM0M1 m0 m1 = false!
  have hfalse : checkM0M1 m0 m1 = false := checkM0M1_all_false hG1 hG2 hG3 hG4 m0 m1 ⟨hm0_0, hm0_3⟩ ⟨hm1_1, hm1_23⟩ hov hord
  -- Now extract all witnesses to prove checkM0M1 m0 m1 = true!
  let ew : B5 := ⟨decide (({v0, v1} : B) ∈ E), decide (({v0, v2} : B) ∈ E),
                  decide (({v0, v3} : B) ∈ E), decide (({v1, v2} : B) ∈ E),
                  decide (({v1, v3} : B) ∈ E)⟩
  have hv23_notE : ({v2, v3} : B) ∉ E := fun h =>
    E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T0) hv23 (by simp [hT0']) (by simp [hT0']) (mem_sdiff.mp h).1
  have hdisj0 : B5.disj ew (b4Forb m0) = true := by
    have hff (a b : V) (hab : a ≠ b) :
        (decide (({a, b} : B) ∈ E) && (decide (a ∈ b0.1) && decide (b ∈ b0.1))) = false := by
      by_cases he : ({a, b} : B) ∈ E <;> by_cases ha : a ∈ b0.1 <;> by_cases hb : b ∈ b0.1 <;> simp [he, ha, hb]
      exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := b0) hab ha hb (mem_sdiff.mp he).1
    simp only [B5.disj, b4Forb, ew, m0, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨⟨hff v0 v1 hv01, hff v0 v2 hv02⟩, hff v0 v3 hv03⟩, hff v1 v2 hv12⟩, hff v1 v3 hv13⟩
  have hdisj1 : B5.disj ew (b4Forb m1) = true := by
    have hff (a b : V) (hab : a ≠ b) :
        (decide (({a, b} : B) ∈ E) && (decide (a ∈ b1.1) && decide (b ∈ b1.1))) = false := by
      by_cases he : ({a, b} : B) ∈ E <;> by_cases ha : a ∈ b1.1 <;> by_cases hb : b ∈ b1.1 <;> simp [he, ha, hb]
      exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := b1) hab ha hb (mem_sdiff.mp he).1
    simp only [B5.disj, b4Forb, ew, m1, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨⟨hff v0 v1 hv01, hff v0 v2 hv02⟩, hff v0 v3 hv03⟩, hff v1 v2 hv12⟩, hff v1 v3 hv13⟩
  -- Helper: W-degree of each w in W equals degB5 ew!
  have hdegW : (nb E v0 ∩ W).card = (degB5 ew).x0 ∧ (nb E v1 ∩ W).card = (degB5 ew).x1 ∧
      (nb E v2 ∩ W).card = (degB5 ew).x2 ∧ (nb E v3 ∩ W).card = (degB5 ew).x3 := by
    have hno_self : ∀ u : V, ({u, u} : B) ∉ E := fun u h => not_self_nb u (mem_nb.mpr (mem_sdiff.mp h).1)
    have hfilt (u : V) : nb E u ∩ W = W.filter (fun z => ({u, z} : B) ∈ E) := by
      ext z; simp [mem_inter, mem_filter, mem_nb, and_comm]
    rw [hfilt v0, hfilt v1, hfilt v2, hfilt v3, hfilt_W, hfilt_W, hfilt_W, hfilt_W]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [degB5, ew, b2n, hno_self v0, ↓reduceIte, zero_add, decide_eq_true_eq]
    · simp only [degB5, ew, b2n, hno_self v1, Finset.pair_comm v1 v0, ↓reduceIte, add_zero, decide_eq_true_eq]
    · simp only [degB5, ew, b2n, hno_self v2, hv23_notE, Finset.pair_comm v2 v0, Finset.pair_comm v2 v1, ↓reduceIte, add_zero, decide_eq_true_eq]
    · simp only [degB5, ew, b2n, hno_self v3, Finset.pair_comm v3 v2, hv23_notE, Finset.pair_comm v3 v0, Finset.pair_comm v3 v1, ↓reduceIte, add_zero, decide_eq_true_eq]
  have hnb_split (w : V) (hw : w ∈ W) : (nb E w ∩ W).card + (nb E w ∩ Y).card = rdeg M A w := by
    have hdisj : Disjoint (nb E w ∩ W) (nb E w ∩ Y) := disjoint_left.mpr fun u h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
    have hun : (nb E w ∩ W) ∪ (nb E w ∩ Y) = nb E w := by
      ext u; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hu
        by_cases huY : u ∈ Y
        · exact Or.inr ⟨hu, huY⟩
        · have hux : u ≠ x := by
            intro h; subst h
            exact (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hu)))
          exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [hux, huY]⟩⟩
    rw [← card_union_of_disjoint hdisj, hun, nb_card hE2 w]; rfl
  -- F0 A-edges
  let AF := A.filter fun p => p.2 ∉ used c A x
  let pzS (w : V) := AF.filter fun p => w ∈ p.1 ∧ (p.1 ∩ Y).Nonempty
  let p0v := (pzS v0).card; let p1v := (pzS v1).card
  let p2v := (pzS v2).card; let p3v := (pzS v3).card
  let r0v := rdeg M A v0; let r1v := rdeg M A v1
  let r2v := rdeg M A v2; let r3v := rdeg M A v3
  let u0v := mk3 (decide (c0 ∈ used c A v0)) (decide (c1 ∈ used c A v0)) (decide (i2 ∈ used c A v0))
  let u1v := mk3 (decide (c0 ∈ used c A v1)) (decide (c1 ∈ used c A v1)) (decide (i2 ∈ used c A v1))
  let u2v := mk3 (decide (c0 ∈ used c A v2)) (decide (c1 ∈ used c A v2)) (decide (i2 ∈ used c A v2))
  let u3v := mk3 (decide (c0 ∈ used c A v3)) (decide (c1 ∈ used c A v3)) (decide (i2 ∈ used c A v3))
  let csz2v := mk3 (decide (2 ≤ csz c c0)) (decide (2 ≤ csz c c1)) (decide (2 ≤ csz c i2))
  let AY := AF.filter fun p => p.1 ⊆ Y
  let eAY := AY.card
  let Y6 := Y.filter fun y => ∃ p ∈ AY, y ∈ p.1
  let nY6 := Y6.card
  let EY := E.filter fun e => e ⊆ Y
  let eRY := EY.card
  let R0S := (Triples M).attach.filter fun b => c b ∉ used c A x
  let R0 := R0S.card
  let mT := (Triples M).card
  -- Helper properties for pzS w
  have hpz_rdeg (w : V) (hw : w ∈ W) (hp : 0 < (pzS w).card) : 6 ≤ rdeg M A w := by
    obtain ⟨p, hpm⟩ := card_pos.mp hp
    obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hpm
    obtain ⟨hpA, hcol⟩ := mem_filter.mp hpAF
    obtain ⟨hyP, hyY⟩ := mem_inter.mp hy
    have hyw : y ≠ w := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (h ▸ hyY))
    have heq : p.1 = {y, w} := by
      obtain ⟨z, hzy, hz⟩ := ends (pair2 (hA.1 p hpA).1) hyP
      rw [hz] at hwp
      have hzw : w = z := (show w = y ∨ w = z by simpa using hwp).resolve_left hyw.symm
      rw [hz, hzw]
    have hp' : (({y, w} : B), p.2) ∈ A := by simpa [← heq] using hpA
    obtain ⟨_, hrw⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hcol
    omega
  have hpz_nbY (w : V) (hw : w ∈ W) : (nb E w ∩ Y).card + (pzS w).card ≤ 7 := by
    have hcard_p : (pzS w).card ≤ (Y \ (nb E w ∩ Y)).card := by
      let f : Entry → B := fun p => p.1
      have h1 : (pzS w).card ≤ ((Y \ (nb E w ∩ Y)).image fun y => ({w, y} : B)).card := by
        refine card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          obtain ⟨hpAF, hwp, ⟨y, hy⟩⟩ := mem_filter.mp hp
          obtain ⟨hpA, _⟩ := mem_filter.mp hpAF
          obtain ⟨hyP, hyY⟩ := mem_inter.mp hy
          have hyw : y ≠ w := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (h ▸ hyY))
          obtain ⟨z, hzw, heq⟩ := ends (pair2 (hA.1 p hpA).1) hwp
          have hzy : z = y := by
            rw [heq] at hyP
            exact (show y = w ∨ y = z by simpa using hyP).resolve_left hyw |>.symm
          have hnotE : y ∉ nb E w ∩ Y := fun h =>
            (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).2 (mem_image.mpr ⟨p, hpA, by rw [heq, hzy]⟩)
          exact mem_image.mpr ⟨y, mem_sdiff.mpr ⟨hyY, hnotE⟩, by rw [heq, hzy]⟩
        · intro p hp q hq heq
          by_contra hne
          exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1
            q (mem_filter.mp (mem_filter.mp hq).1).1 hne).1 heq
      exact h1.trans card_image_le
    have hsub : nb E w ∩ Y ⊆ Y := inter_subset_right
    have hsdiff := card_sdiff_add_card_eq_card hsub
    rw [hYcard] at hsdiff
    omega
  -- Properties of td, baseU, forcedA, used for each w in W
  have htd_w (w : V) (hw : w ∈ W) :
      b2n (decide (w ∈ b0.1)) + b2n (decide (w ∈ b1.1)) + (if w = v2 ∨ w = v3 then 1 else 0) ≤ td M w := by
    let S_w : Finset (↑(Triples M)) :=
      (if w ∈ b0.1 then {b0} else ∅) ∪ (if w ∈ b1.1 then {b1} else ∅) ∪
      (if w = v2 ∨ w = v3 then {T0} else ∅)
    have hsub : S_w ⊆ ti (M := M) w := by
      intro T hT
      simp only [S_w, mem_union] at hT
      rcases hT with (h | h) | h
      · split_ifs at h with hw0; · simp only [mem_singleton] at h; subst h; exact mem_filter.mpr ⟨mem_attach _ _, hw0⟩
        · simp at h
      · split_ifs at h with hw1; · simp only [mem_singleton] at h; subst h; exact mem_filter.mpr ⟨mem_attach _ _, hw1⟩
        · simp at h
      · split_ifs at h with hw23
        · simp only [mem_singleton] at h; subst h
          exact mem_filter.mpr ⟨mem_attach _ _, by rcases hw23 with rfl | rfl <;> simp [hT0']⟩
        · simp at h
    have hne01 : b0 ≠ b1 := fun h => hb0_ne_b1 (congrArg Subtype.val h)
    have hne0T : b0 ≠ T0 := fun h => hb0_ne_T0 (congrArg Subtype.val h)
    have hne1T : b1 ≠ T0 := fun h => hb1_ne_T0 (congrArg Subtype.val h)
    have hcard : S_w.card = b2n (decide (w ∈ b0.1)) + b2n (decide (w ∈ b1.1)) + (if w = v2 ∨ w = v3 then 1 else 0) := by
      dsimp only [S_w]
      have hd1 : Disjoint (if w ∈ b0.1 then ({b0} : Finset (↑(Triples M))) else ∅)
          (if w ∈ b1.1 then {b1} else ∅) := by split_ifs <;> simp [hne01]
      have hd2 : Disjoint ((if w ∈ b0.1 then ({b0} : Finset (↑(Triples M))) else ∅) ∪
          (if w ∈ b1.1 then {b1} else ∅)) (if w = v2 ∨ w = v3 then {T0} else ∅) := by
        split_ifs <;> simp [hne0T, hne1T, hne0T.symm, hne1T.symm]
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
      by_cases h0 : w ∈ b0.1 <;> by_cases h1 : w ∈ b1.1 <;> by_cases h2 : w = v2 ∨ w = v3 <;>
        simp [b2n, h0, h1, h2]
    rw [← ti_card w, ← hcard]; exact card_le_card hsub
  have hforced_ac (w : V) (hw : w ∈ W) (ba : Nat) (b_m : Nat) (u_m : Nat)
      (hba : ba = (if w = v0 ∨ w = v1 then 1 else 0))
      (hbm : b_m = mk3 (decide (w = v0 ∨ w ∈ b0.1)) (decide (w = v1 ∨ w ∈ b1.1)) (decide (w = v2 ∨ w = v3)))
      (hum : u_m = mk3 (decide (c0 ∈ used c A w)) (decide (c1 ∈ used c A w)) (decide (i2 ∈ used c A w))) :
      ba + (pzS w).card + forcedA3 u_m b_m csz2v ≤ ac A w ∧
      sub3 b_m u_m = true ∧ pop3 u_m + (pzS w).card ≤ (used c A w).card ∧
      (used c A w).card ≤ 4 + pop3 u_m := by
    -- First prove sub3 b_m u_m = true:
    have hsub_u : sub3 b_m u_m = true := by
      have hc0m : w = v0 ∨ w ∈ b0.1 → c0 ∈ used c A w := by
        rintro (rfl | h)
        · exact mem_union_right _ (mem_pc.mpr ⟨_, hqv0, by simp, rfl⟩)
        · exact mem_union_left _ (mem_tc.mpr ⟨b0, h, hb0c⟩)
      have hc1m : w = v1 ∨ w ∈ b1.1 → c1 ∈ used c A w := by
        rintro (rfl | h)
        · exact mem_union_right _ (mem_pc.mpr ⟨_, hqv1, by simp, rfl⟩)
        · exact mem_union_left _ (mem_tc.mpr ⟨b1, h, hb1c⟩)
      have hc2m : w = v2 ∨ w = v3 → i2 ∈ used c A w := by
        rintro (rfl | rfl) <;> exact mem_union_left _ (mem_tc.mpr ⟨T0, by simp [hT0'], rfl⟩)
      rw [hbm, hum]; unfold sub3
      rw [(bit3_mk3 _ _ _).1, (bit3_mk3 _ _ _).2.1, (bit3_mk3 _ _ _).2.2,
          (bit3_mk3 _ _ _).1, (bit3_mk3 _ _ _).2.1, (bit3_mk3 _ _ _).2.2]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      exact ⟨⟨by by_cases h : w = v0 ∨ w ∈ b0.1; exact Or.inr (hc0m h); exact Or.inl h,
              by by_cases h : w = v1 ∨ w ∈ b1.1; exact Or.inr (hc1m h); exact Or.inl h⟩,
             by by_cases h : w = v2 ∨ w = v3; exact Or.inr (hc2m h); exact Or.inl h⟩
    -- Colors in used(w) ∩ {c0,c1,i2} has card pop3 u_m, disjoint from pzS w colors (in F0)
    let U0 : Finset I := {c0, c1, i2}
    have hU0_inter : (used c A w ∩ U0).card = pop3 u_m := by
      rw [hum, pop3_mk3]
      have : used c A w ∩ U0 = U0.filter (fun col => col ∈ used c A w) := by ext col; simp [and_comm]
      rw [this, card_eq_sum_ones, sum_filter]
      dsimp only [U0]
      rw [sum_insert (by simp [hc01, hc02]), sum_pair hc12]
      simp only [b2n, decide_eq_true_eq]; omega
    have hpc_pz : (pzS w).card ≤ (used c A w \ U0).card := by
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        obtain ⟨hpAF, hwp, _⟩ := mem_filter.mp hp
        obtain ⟨hpA, hcol⟩ := mem_filter.mp hpAF
        exact mem_sdiff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, hpA, hwp, rfl⟩), by dsimp only [U0]; rw [← hux']; exact hcol⟩
      · intro p hp q hq heq
        by_contra hne
        exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1
          q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 heq)
          (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1
    have hu_split := card_sdiff_add_card_inter (used c A w) U0
    have hF0_card : (used c A w \ U0).card ≤ 4 := by
      have hsub : used c A w \ U0 ⊆ (univ : Finset I) \ U0 := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
      have h1 := card_sdiff_add_card_eq_card (subset_univ U0)
      rw [card_univ, Fintype.card_fin] at h1
      have hU0c : U0.card = 3 := by
        rw [card_insert_of_notMem (by simp [hc01, hc02]), card_insert_of_notMem (by simp [hc12]), card_singleton]
      exact (card_le_card hsub).trans (by omega)
    -- Now prove ba + pzS + forcedA3 <= ac A w by counting disjoint subsets of pc A w (which has card ac A w)!
    have hpc_card : (pc A w).card = ac A w := by
      unfold pc
      exact card_image_of_injOn fun a ha b hb he => by
        by_contra hn
        exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
          (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have hpc_ge : ba + (pzS w).card + forcedA3 u_m b_m csz2v ≤ (pc A w).card := by
      have hpc_sdiff : (pzS w).card ≤ (pc A w \ U0).card := by
        refine card_le_card_of_injOn Prod.snd ?_ ?_
        · intro p hp
          obtain ⟨hpAF, hwp, _⟩ := mem_filter.mp hp
          obtain ⟨hpA, hcol⟩ := mem_filter.mp hpAF
          exact mem_sdiff.mpr ⟨mem_pc.mpr ⟨p, hpA, hwp, rfl⟩, by dsimp only [U0]; rw [← hux']; exact hcol⟩
        · intro p hp q hq heq
          by_contra hne
          exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1
            q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 heq)
            (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1
      have hpc_inter : ba + forcedA3 u_m b_m csz2v ≤ (pc A w ∩ U0).card := by
        have hf0 : c0 ∈ used c A w → ¬(w = v0 ∨ w ∈ b0.1) → ¬(2 ≤ csz c c0) → c0 ∈ pc A w := by
          intro h1 h2 h3
          rcases mem_union.mp h1 with ht | hp
          · obtain ⟨T, hwT, hTc⟩ := mem_tc.mp ht
            have hTmem : T ∈ cblk c c0 := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
            have hb0m : b0 ∈ cblk c c0 := mem_filter.mpr ⟨mem_attach _ _, hb0c⟩
            have hcsz1 : (cblk c c0).card = 1 := by have := hpos c0; change 1 ≤ (cblk c c0).card at this; unfold csz at h3; omega
            obtain ⟨Z, hZeq⟩ := card_eq_one.mp hcsz1
            have hTeq : T = b0 := by
              have h1 := mem_singleton.mp (hZeq ▸ hTmem)
              have h2 := mem_singleton.mp (hZeq ▸ hb0m)
              exact h1.trans h2.symm
            exact (h2 (Or.inr (hTeq ▸ hwT))).elim
          · exact hp
        have hf1 : c1 ∈ used c A w → ¬(w = v1 ∨ w ∈ b1.1) → ¬(2 ≤ csz c c1) → c1 ∈ pc A w := by
          intro h1 h2 h3
          rcases mem_union.mp h1 with ht | hp
          · obtain ⟨T, hwT, hTc⟩ := mem_tc.mp ht
            have hTmem : T ∈ cblk c c1 := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
            have hb1m : b1 ∈ cblk c c1 := mem_filter.mpr ⟨mem_attach _ _, hb1c⟩
            have hcsz1 : (cblk c c1).card = 1 := by have := hpos c1; change 1 ≤ (cblk c c1).card at this; unfold csz at h3; omega
            obtain ⟨Z, hZeq⟩ := card_eq_one.mp hcsz1
            have hTeq : T = b1 := (mem_singleton.mp (hZeq ▸ hTmem)).trans (mem_singleton.mp (hZeq ▸ hb1m)).symm
            exact (h2 (Or.inr (hTeq ▸ hwT))).elim
          · exact hp
        have hf2 : i2 ∈ used c A w → ¬(w = v2 ∨ w = v3) → ¬(2 ≤ csz c i2) → i2 ∈ pc A w := by
          intro h1 h2 h3
          rcases mem_union.mp h1 with ht | hp
          · obtain ⟨T, hwT, hTc⟩ := mem_tc.mp ht
            have hTmem : T ∈ cblk c i2 := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
            have hT0m : T0 ∈ cblk c i2 := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
            have hcsz1 : (cblk c i2).card = 1 := by have := hpos i2; change 1 ≤ (cblk c i2).card at this; unfold csz at h3; omega
            obtain ⟨Z, hZeq⟩ := card_eq_one.mp hcsz1
            have hTeq : T = T0 := (mem_singleton.mp (hZeq ▸ hTmem)).trans (mem_singleton.mp (hZeq ▸ hT0m)).symm
            rw [hTeq, hT0'] at hwT
            rcases (show w = x ∨ w = v2 ∨ w = v3 by simpa using hwT) with rfl | h23
            · exact ((mem_sdiff.mp hw).2 (mem_insert_self w Y)).elim
            · exact (h2 h23).elim
          · exact hp
        have hpc0 : w = v0 → c0 ∈ pc A w := fun h => by subst h; exact mem_pc.mpr ⟨_, hqv0, by simp, rfl⟩
        have hpc1 : w = v1 → c1 ∈ pc A w := fun h => by subst h; exact mem_pc.mpr ⟨_, hqv1, by simp, rfl⟩
        have heq_int : (pc A w ∩ U0).card = b2n (decide (c0 ∈ pc A w)) + b2n (decide (c1 ∈ pc A w)) + b2n (decide (i2 ∈ pc A w)) := by
          have : pc A w ∩ U0 = U0.filter (fun col => col ∈ pc A w) := by ext col; simp [and_comm]
          rw [this, card_eq_sum_ones, sum_filter]
          dsimp only [U0]
          rw [sum_insert (by simp [hc01, hc02]), sum_pair hc12]
          simp only [b2n, decide_eq_true_eq]; omega
        rw [heq_int, hba, hum, hbm]; unfold forcedA3
        rw [(bit3_mk3 _ _ _).1, (bit3_mk3 _ _ _).2.1, (bit3_mk3 _ _ _).2.2,
            (bit3_mk3 _ _ _).1, (bit3_mk3 _ _ _).2.1, (bit3_mk3 _ _ _).2.2]
        have hcsz_bits := bit3_mk3 (decide (2 ≤ csz c c0)) (decide (2 ≤ csz c c1)) (decide (2 ≤ csz c i2))
        change bit3 csz2v 0 = _ ∧ bit3 csz2v 1 = _ ∧ bit3 csz2v 2 = _ at hcsz_bits
        rw [hcsz_bits.1, hcsz_bits.2.1, hcsz_bits.2.2]
        have ht0 : (if w = v0 then 1 else 0) +
            b2n (decide (c0 ∈ used c A w) && !decide (w = v0 ∨ w ∈ b0.1) && !decide (2 ≤ csz c c0)) ≤
            b2n (decide (c0 ∈ pc A w)) := by
          by_cases hw0 : w = v0
          · have h0 := hpc0 hw0; rw [hw0] at h0 ⊢; simp [h0, b2n]
          · rw [if_neg hw0, zero_add]
            by_cases hpc : c0 ∈ pc A w
            · cases (decide (c0 ∈ used c A w) && !decide (w = v0 ∨ w ∈ b0.1) && !decide (2 ≤ csz c c0)) <;> simp [hpc, b2n]
            · have hfalse : (decide (c0 ∈ used c A w) && !decide (w = v0 ∨ w ∈ b0.1) && !decide (2 ≤ csz c c0)) = false := by
                by_contra ht
                have ht' := Bool.eq_true_of_not_eq_false ht
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at ht'
                exact hpc (hf0 ht'.1.1 ht'.1.2 ht'.2)
              rw [hfalse]; simp [hpc, b2n]
        have ht1 : (if w = v1 then 1 else 0) +
            b2n (decide (c1 ∈ used c A w) && !decide (w = v1 ∨ w ∈ b1.1) && !decide (2 ≤ csz c c1)) ≤
            b2n (decide (c1 ∈ pc A w)) := by
          by_cases hw1 : w = v1
          · have h1 := hpc1 hw1; rw [hw1] at h1 ⊢; simp [h1, b2n]
          · rw [if_neg hw1, zero_add]
            by_cases hpc : c1 ∈ pc A w
            · cases (decide (c1 ∈ used c A w) && !decide (w = v1 ∨ w ∈ b1.1) && !decide (2 ≤ csz c c1)) <;> simp [hpc, b2n]
            · have hfalse : (decide (c1 ∈ used c A w) && !decide (w = v1 ∨ w ∈ b1.1) && !decide (2 ≤ csz c c1)) = false := by
                by_contra ht
                have ht' := Bool.eq_true_of_not_eq_false ht
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at ht'
                exact hpc (hf1 ht'.1.1 ht'.1.2 ht'.2)
              rw [hfalse]; simp [hpc, b2n]
        have ht2 : b2n (decide (i2 ∈ used c A w) && !decide (w = v2 ∨ w = v3) && !decide (2 ≤ csz c i2)) ≤
            b2n (decide (i2 ∈ pc A w)) := by
          by_cases hpc : i2 ∈ pc A w
          · cases (decide (i2 ∈ used c A w) && !decide (w = v2 ∨ w = v3) && !decide (2 ≤ csz c i2)) <;> simp [hpc, b2n]
          · have hfalse : (decide (i2 ∈ used c A w) && !decide (w = v2 ∨ w = v3) && !decide (2 ≤ csz c i2)) = false := by
              by_contra ht
              have ht' := Bool.eq_true_of_not_eq_false ht
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at ht'
              exact hpc (hf2 ht'.1.1 ht'.1.2 ht'.2)
            rw [hfalse]; simp [hpc, b2n]
        have hba_le : (if w = v0 ∨ w = v1 then 1 else 0) ≤ (if w = v0 then 1 else 0) + (if w = v1 then 1 else 0) := by
          by_cases hw0 : w = v0 <;> by_cases hw1 : w = v1 <;> simp [hw0, hw1]
        omega
      have hps := card_sdiff_add_card_inter (pc A w) U0
      omega
    rw [← hpc_card]
    exact ⟨hpc_ge, hsub_u, by omega, by omega⟩
  have hfW0 := hforced_ac v0 hvW.1 1 (mk3 true m1.b0 false) u0v (by simp) (by simp [m1, hv01, hv02, hv03]) rfl
  have hfW1 := hforced_ac v1 hvW.2.1 1 (mk3 m0.b1 true false) u1v (by simp) (by simp [m0, hv01.symm, hv12, hv13]) rfl
  have hfW2 := hforced_ac v2 hvW.2.2.1 0 (mk3 m0.b2 m1.b2 true) u2v (by simp [hv02.symm, hv12.symm]) (by simp [m0, m1, hv02.symm, hv12.symm]) rfl
  have hfW3 := hforced_ac v3 hvW.2.2.2 0 (mk3 m0.b3 m1.b3 true) u3v (by simp [hv03.symm, hv13.symm]) (by simp [m0, m1, hv03.symm, hv13.symm]) rfl
  -- Used-card and ac bounds on each w in W
  have hw_bounds (w : V) (hw : w ∈ W) (ba td_w : Nat) (b_m u_m : Nat)
      (htd : td_w ≤ td M w) (hfac : ba + (pzS w).card + forcedA3 u_m b_m csz2v ≤ ac A w)
      (hu_lo : pop3 u_m + (pzS w).card ≤ (used c A w).card)
      (hu_hi : (used c A w).card ≤ 4 + pop3 u_m) :
      let cap := min 9 (11 - 2 * td_w)
      let ma := min (9 - rdeg M A w) (cap - rdeg M A w)
      ac A w ≤ ma ∧
      rdeg M A w + ba + (pzS w).card ≤ cap ∧
      max (ba + (pzS w).card + forcedA3 u_m b_m csz2v) (2 * (pop3 u_m + (pzS w).card) + rdeg M A w - 11) ≤ ac A w ∧
      (used c A w).card ≤ min 7 (min (4 + pop3 u_m) ((11 - rdeg M A w + ma) / 2)) := by
    have hsp := residual_split hA w
    have hpd := pd_le_nine hM w
    have hdb := d_bound hM w
    have huc := used_card hc hA w
    have hle7 : (used c A w).card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
    refine ⟨by omega, by omega, by omega, by omega⟩
  -- Edge helper for R[W] edges
  have hedge_ok (a b : V) (ua ub : Nat)
      (hua : ua = mk3 (decide (c0 ∈ used c A a)) (decide (c1 ∈ used c A a)) (decide (i2 ∈ used c A a)))
      (hub : ub = mk3 (decide (c0 ∈ used c A b)) (decide (c1 ∈ used c A b)) (decide (i2 ∈ used c A b)))
      (hab : ({a, b} : B) ∈ E) :
      cov3 ua ub = true ∧ 7 + ov3 ua ub ≤ (used c A a).card + (used c A b).card := by
    have hun := no_add hA hmin hab
    have hcov : cov3 ua ub = true := by
      rw [hua, hub]; unfold cov3
      rw [(bit3_mk3 _ _ _).1, (bit3_mk3 _ _ _).2.1, (bit3_mk3 _ _ _).2.2,
          (bit3_mk3 _ _ _).1, (bit3_mk3 _ _ _).2.1, (bit3_mk3 _ _ _).2.2]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      have h0 := mem_union.mp (hun ▸ mem_univ c0)
      have h1 := mem_union.mp (hun ▸ mem_univ c1)
      have h2 := mem_union.mp (hun ▸ mem_univ i2)
      exact ⟨⟨h0, h1⟩, h2⟩
    have hov_le : ov3 ua ub ≤ (used c A a ∩ used c A b).card := by
      let U0 : Finset I := {c0, c1, i2}
      have hsub : (used c A a ∩ used c A b) ∩ U0 ⊆ used c A a ∩ used c A b := inter_subset_left
      have heq : ((used c A a ∩ used c A b) ∩ U0).card = ov3 ua ub := by
        rw [hua, hub]; unfold ov3
        rw [(bit3_mk3 _ _ _).1, (bit3_mk3 _ _ _).2.1, (bit3_mk3 _ _ _).2.2,
            (bit3_mk3 _ _ _).1, (bit3_mk3 _ _ _).2.1, (bit3_mk3 _ _ _).2.2]
        have : (used c A a ∩ used c A b) ∩ U0 = U0.filter (fun col => col ∈ used c A a ∧ col ∈ used c A b) := by
          ext col; simp only [mem_inter, mem_filter]
          exact ⟨fun ⟨⟨ha, hb⟩, hu⟩ => ⟨hu, ha, hb⟩, fun ⟨hu, ha, hb⟩ => ⟨⟨ha, hb⟩, hu⟩⟩
        rw [this, card_eq_sum_ones, sum_filter]
        dsimp only [U0]
        rw [sum_insert (by simp [hc01, hc02]), sum_pair hc12]
        simp only [b2n, Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [← heq]; exact card_le_card hsub
    have hcu := card_union_add_card_inter (used c A a) (used c A b)
    rw [hun, card_univ, Fintype.card_fin] at hcu
    exact ⟨hcov, by omega⟩
  -- Color coverage on Y (for c0, c1, i2)
  have hcovY_c (col : I) (w : V) (hw : w ∈ W) (hcol : col ∉ used c A w) :
      (nb E w ∩ Y).card ≤ (Y.filter fun y => col ∈ used c A y).card := by
    refine card_le_card fun y hy => ?_
    obtain ⟨hwy, hyY⟩ := mem_inter.mp hy
    have hun := no_add hA hmin (mem_nb.mp hwy)
    exact mem_filter.mpr ⟨hyY, (mem_union.mp (hun ▸ mem_univ col)).resolve_left hcol⟩
  have hb0Y_ge : 3 - m0.cnt ≤ (Y.filter fun y => c0 ∈ tc c y).card := by
    have hcard3 : 3 ≤ b0.1.card := (mem_filter.mp b0.2).2
    have hsub1 : b0.1 ∩ Y ⊆ Y.filter fun y => c0 ∈ tc c y := fun y hy =>
      mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_tc.mpr ⟨b0, (mem_inter.mp hy).1, hb0c⟩⟩
    have hun : (b0.1 ∩ W) ∪ (b0.1 ∩ Y) = b0.1 := by
      ext u; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hu
        by_cases huY : u ∈ Y
        · exact Or.inr ⟨hu, huY⟩
        · have hux : u ≠ x := fun h => hxb0 (h ▸ hu)
          exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [hux, huY]⟩⟩
    have hdisj : Disjoint (b0.1 ∩ W) (b0.1 ∩ Y) := disjoint_left.mpr fun u h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
    have hc := card_union_of_disjoint hdisj
    rw [hun, ← hm0_cnt] at hc
    have := card_le_card hsub1; omega
  have hb1Y_ge : 3 - m1.cnt ≤ (Y.filter fun y => c1 ∈ tc c y).card := by
    have hcard3 : 3 ≤ b1.1.card := (mem_filter.mp b1.2).2
    have hsub1 : b1.1 ∩ Y ⊆ Y.filter fun y => c1 ∈ tc c y := fun y hy =>
      mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_tc.mpr ⟨b1, (mem_inter.mp hy).1, hb1c⟩⟩
    have hun : (b1.1 ∩ W) ∪ (b1.1 ∩ Y) = b1.1 := by
      ext u; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hu
        by_cases huY : u ∈ Y
        · exact Or.inr ⟨hu, huY⟩
        · have hux : u ≠ x := fun h => hxb1 (h ▸ hu)
          exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [hux, huY]⟩⟩
    have hdisj : Disjoint (b1.1 ∩ W) (b1.1 ∩ Y) := disjoint_left.mpr fun u h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
    have hc := card_union_of_disjoint hdisj
    rw [hun, ← hm1_cnt] at hc
    have := card_le_card hsub1; omega
  -- Properties of Y6 and AY
  have hY6_prop : ∀ y ∈ Y6, rdeg M A y = 6 ∧ used c A y = (univ : Finset I) \ {c0, c1, i2} ∧ 3 ≤ ac A y ∧ ac A y ≤ 3 := by
    intro y hy
    obtain ⟨hyY, p, hpAY, hyp⟩ := mem_filter.mp hy
    obtain ⟨hpAF, hpY⟩ := mem_filter.mp hpAY
    obtain ⟨hpA, hcol⟩ := mem_filter.mp hpAF
    obtain ⟨z, hzy, heq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hzY : z ∈ Y := hpY (by simp [heq])
    have hp' : (({z, y} : B), p.2) ∈ A := by rw [Finset.pair_comm, ← heq]; exact hpA
    obtain ⟨_, hry6⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hzY) hp' hcol
    have hFsub : (univ : Finset I) \ {c0, c1, i2} ⊆ used c A y := by
      intro col hcol'; rw [← hux'] at hcol'
      exact (mem_union.mp (hfull y hyY ▸ mem_univ col)).resolve_left (mem_sdiff.mp hcol').2
    have hFcard : ((univ : Finset I) \ {c0, c1, i2}).card = 4 := by
      rw [← hux']; have h := card_sdiff_add_card_eq_card (subset_univ (used c A x))
      rw [card_univ, Fintype.card_fin, hux_card] at h; omega
    have hruy := rdeg_add_used_le_ten hM hc hA y
    have hucy := used_card hc hA y
    have hspy := residual_split hA y
    have hdy := d_bound hM y
    have hpdy := pd_le_nine hM y
    have hFle := card_le_card hFsub
    have hcard_le4 : (used c A y).card ≤ 4 := by omega
    have hu_eq : used c A y = (univ : Finset I) \ {c0, c1, i2} :=
      (eq_of_subset_of_card_le hFsub (by omega)).symm
    exact ⟨by omega, hu_eq, by omega, by omega⟩
  have hY6_disj_U0 : ∀ col ∈ ({c0, c1, i2} : Finset I), Disjoint Y6 (Y.filter fun y => col ∈ used c A y) := by
    intro col hcol
    refine disjoint_left.mpr fun y hy1 hy2 => ?_
    have hu := (hY6_prop y hy1).2.1
    have hmem := (mem_filter.mp hy2).2
    rw [hu] at hmem
    exact (mem_sdiff.mp hmem).2 hcol
  have hY6_indep : ∀ y ∈ Y6, ∀ z ∈ Y6, ({y, z} : B) ∉ E := by
    intro y hy z hz he
    have hun := no_add hA hmin he
    have huy := (hY6_prop y hy).2.1
    have huz := (hY6_prop z hz).2.1
    rw [huy, huz, union_idempotent] at hun
    have : c0 ∈ (univ : Finset I) \ {c0, c1, i2} := hun.symm ▸ mem_univ c0
    exact (mem_sdiff.mp this).2 (by simp)
  have hY6_Wfull : ∀ y ∈ Y6, ∀ w ∈ W, ({y, w} : B) ∈ E →
      c0 ∈ used c A w ∧ c1 ∈ used c A w ∧ i2 ∈ used c A w := by
    intro y hy w _ he
    have hun := no_add hA hmin he
    have huy := (hY6_prop y hy).2.1
    rw [huy] at hun
    refine ⟨?_, ?_, ?_⟩
    · exact (mem_union.mp (hun ▸ mem_univ c0)).resolve_left (fun h => (mem_sdiff.mp h).2 (by simp))
    · exact (mem_union.mp (hun ▸ mem_univ c1)).resolve_left (fun h => (mem_sdiff.mp h).2 (by simp))
    · exact (mem_union.mp (hun ▸ mem_univ i2)).resolve_left (fun h => (mem_sdiff.mp h).2 (by simp))
  have hmk3_7 : ∀ a b d : Bool, mk3 a b d = 7 ↔ a = true ∧ b = true ∧ d = true := by
    intro a b d; cases a <;> cases b <;> cases d <;> decide
  have hnY6_deg : nY6 > 0 → 6 ≤ 1 + (b2n (u0v == 7) + b2n (u1v == 7) + b2n (u2v == 7) + b2n (u3v == 7)) + (7 - nY6) := by
    intro hpos6
    obtain ⟨y, hy⟩ := card_pos.mp hpos6
    have hry := (hY6_prop y hy).1
    let Wf := W.filter fun w => c0 ∈ used c A w ∧ c1 ∈ used c A w ∧ i2 ∈ used c A w
    have hsub : nb E y ⊆ insert x (Wf ∪ (Y \ Y6)) := by
      intro v hv
      by_cases hvx : v = x
      · exact hvx ▸ mem_insert_self _ _
      · apply mem_insert_of_mem
        by_cases hvY : v ∈ Y
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hvY, fun hv6 => hY6_indep y hy v hv6 (mem_nb.mp hv)⟩)
        · have hvW' : v ∈ W := mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩
          exact mem_union_left _ (mem_filter.mpr ⟨hvW', hY6_Wfull y hy v hvW' (mem_nb.mp hv)⟩)
    have hcard := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
    rw [nb_card hE2 y] at hcard; change rdeg M A y ≤ _ at hcard; rw [hry] at hcard
    have hsdiff := card_sdiff_add_card_eq_card (filter_subset (fun y => ∃ p ∈ AY, y ∈ p.1) Y)
    rw [hYcard] at hsdiff
    change (Y \ Y6).card + nY6 = 7 at hsdiff
    have hWfc : Wf.card = b2n (u0v == 7) + b2n (u1v == 7) + b2n (u2v == 7) + b2n (u3v == 7) := by
      dsimp only [Wf]; rw [hfilt_W]
      have h0 := hmk3_7 (decide (c0 ∈ used c A v0)) (decide (c1 ∈ used c A v0)) (decide (i2 ∈ used c A v0))
      have h1 := hmk3_7 (decide (c0 ∈ used c A v1)) (decide (c1 ∈ used c A v1)) (decide (i2 ∈ used c A v1))
      have h2 := hmk3_7 (decide (c0 ∈ used c A v2)) (decide (c1 ∈ used c A v2)) (decide (i2 ∈ used c A v2))
      have h3 := hmk3_7 (decide (c0 ∈ used c A v3)) (decide (c1 ∈ used c A v3)) (decide (i2 ∈ used c A v3))
      have heq_if (u : Nat) (p : Prop) [Decidable p] (h : u = 7 ↔ p) :
          (if p then 1 else 0) = b2n (u == 7) := by
        by_cases hp : p <;> simp [b2n, hp, h.mpr, mt h.mp]
      rw [heq_if u0v _ (by simpa [u0v] using h0), heq_if u1v _ (by simpa [u1v] using h1),
          heq_if u2v _ (by simpa [u2v] using h2), heq_if u3v _ (by simpa [u3v] using h3)]
    omega
  -- Bounds on eRY and eAY
  have heRY_lo : 5 * nY6 ≤ eRY + eRYsub (r0v - (degB5 ew).x0) (r1v - (degB5 ew).x1) (r2v - (degB5 ew).x2) (r3v - (degB5 ew).x3) u0v u1v u2v u3v nY6 := by
    have hdeg_split : ∀ y ∈ Y6, 5 ≤ (nb E y ∩ (Y \ Y6)).card + (nb E y ∩ W).card := by
      intro y hy
      have hry := (hY6_prop y hy).1
      have hsub : nb E y ⊆ insert x ((nb E y ∩ (Y \ Y6)) ∪ (nb E y ∩ W)) := by
        intro v hv
        by_cases hvx : v = x
        · exact hvx ▸ mem_insert_self _ _
        · apply mem_insert_of_mem
          by_cases hvY : v ∈ Y
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hvY, fun hv6 => hY6_indep y hy v hv6 (mem_nb.mp hv)⟩⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩⟩)
      have hc := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
      rw [nb_card hE2 y] at hc; change rdeg M A y ≤ _ at hc; rw [hry] at hc; omega
    have hsum := sum_le_sum hdeg_split
    rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib] at hsum
    have hsumY : ∑ y ∈ Y6, (nb E y ∩ (Y \ Y6)).card ≤ eRY := by
      have h1 : ∑ y ∈ Y6, (nb E y ∩ (Y \ Y6)).card =
          (EY.filter fun e => (e ∩ Y6).Nonempty ∧ (e ∩ (Y \ Y6)).Nonempty).card := by
        calc ∑ y ∈ Y6, (nb E y ∩ (Y \ Y6)).card
            = ∑ y ∈ Y6, (EY.filter fun e => y ∈ e ∧ (e ∩ (Y \ Y6)).Nonempty).card := by
              refine sum_congr rfl fun y hy => ?_
              refine card_bij (fun z _ => ({y, z} : B)) ?_ ?_ ?_
              · intro z hz
                obtain ⟨hzy, hzS⟩ := mem_inter.mp hz
                have hyY := (mem_filter.mp hy).1
                have hzY := (mem_sdiff.mp hzS).1
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_nb.mp hzy, fun u hu => by
                  rcases (show u = y ∨ u = z by simpa using hu) with rfl | rfl <;> assumption⟩,
                  by simp, ⟨z, mem_inter.mpr ⟨by simp, hzS⟩⟩⟩
              · intro a ha b hb heq
                have hay : a ≠ y := fun h => (mem_sdiff.mp (mem_inter.mp ha).2).2 (h ▸ hy)
                have ham : a ∈ ({y, b} : B) := heq ▸ (by simp : a ∈ ({y, a} : B))
                exact (show a = y ∨ a = b by simpa using ham).resolve_left hay
              · intro e he
                obtain ⟨heEY, hye, ⟨z, hz⟩⟩ := mem_filter.mp he
                obtain ⟨hze, hzS⟩ := mem_inter.mp hz
                have hzy : z ≠ y := fun h => (mem_sdiff.mp hzS).2 (h ▸ hy)
                have heq : e = {y, z} := by
                  obtain ⟨u, huy, hu⟩ := ends (hE2 e (mem_filter.mp heEY).1) hye
                  rw [hu] at hze
                  have : z = u := (show z = y ∨ z = u by simpa using hze).resolve_left hzy
                  rw [hu, this]
                exact ⟨z, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ (mem_filter.mp heEY).1), hzS⟩, heq.symm⟩
          _ = ∑ e ∈ EY.filter (fun e => (e ∩ Y6).Nonempty ∧ (e ∩ (Y \ Y6)).Nonempty), (e ∩ Y6).card := by
              trans ∑ y ∈ Y6, ((EY.filter (fun e => (e ∩ Y6).Nonempty ∧ (e ∩ (Y \ Y6)).Nonempty)).filter fun e => y ∈ id e).card
              · refine sum_congr rfl fun y hy => ?_
                congr 1; ext e; simp only [mem_filter, id]
                constructor
                · rintro ⟨he, hye, h2⟩; exact ⟨⟨he, ⟨y, mem_inter.mpr ⟨hye, hy⟩⟩, h2⟩, hye⟩
                · rintro ⟨⟨he, _, h2⟩, hye⟩; exact ⟨he, hye, h2⟩
              · exact (sum_inter_incidence _ id Y6).symm
          _ = ∑ _e ∈ EY.filter (fun e => (e ∩ Y6).Nonempty ∧ (e ∩ (Y \ Y6)).Nonempty), 1 := by
              refine sum_congr rfl fun e he => ?_
              obtain ⟨heEY, ⟨y1, hy1⟩, ⟨z1, hz1⟩⟩ := mem_filter.mp he
              have hy1e := (mem_inter.mp hy1).1; have hy16 := (mem_inter.mp hy1).2
              have hz1e := (mem_inter.mp hz1).1; have hz1S := (mem_inter.mp hz1).2
              have hne : z1 ≠ y1 := fun h => (mem_sdiff.mp hz1S).2 (h ▸ hy16)
              have heq : e = {y1, z1} := by
                obtain ⟨u, hu1, hu⟩ := ends (hE2 e (mem_filter.mp heEY).1) hy1e
                rw [hu] at hz1e
                have : z1 = u := (show z1 = y1 ∨ z1 = u by simpa using hz1e).resolve_left hne
                rw [hu, this]
              have : e ∩ Y6 = {y1} := by
                rw [heq]; ext u; simp only [mem_inter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hu⟩; rfl; exact ((mem_sdiff.mp hz1S).2 hu).elim
                · rintro rfl; exact ⟨Or.inl rfl, hy16⟩
              rw [this, card_singleton]
          _ = _ := by simp
      rw [h1]; exact card_le_card (filter_subset _ _)
    have hsumW : ∑ y ∈ Y6, (nb E y ∩ W).card ≤
        eRYsub (r0v - (degB5 ew).x0) (r1v - (degB5 ew).x1) (r2v - (degB5 ew).x2) (r3v - (degB5 ew).x3) u0v u1v u2v u3v nY6 := by
      unfold eRYsub
      have hcomm : ∑ y ∈ Y6, (nb E y ∩ W).card = ∑ w ∈ W, (nb E w ∩ Y6).card := by
        calc ∑ y ∈ Y6, (nb E y ∩ W).card
            = ∑ y ∈ Y6, ∑ w ∈ W, if ({y, w} : B) ∈ E then 1 else 0 :=
              sum_congr rfl fun y _ => by
                rw [← sum_filter, card_eq_sum_ones]; congr 1; ext w; simp [mem_inter, mem_filter, mem_nb, and_comm]
          _ = ∑ w ∈ W, ∑ y ∈ Y6, if ({y, w} : B) ∈ E then 1 else 0 := sum_comm
          _ = ∑ w ∈ W, (nb E w ∩ Y6).card :=
              sum_congr rfl fun w _ => by
                rw [← sum_filter, card_eq_sum_ones]; congr 1; ext y; simp [mem_inter, mem_filter, mem_nb, Finset.pair_comm, and_comm]
      rw [hcomm, hWeq', sum_insert (by simp [hv01, hv02, hv03]), sum_insert (by simp [hv12, hv13]),
          sum_insert (by simp [hv23]), sum_singleton]
      have hbd (w : V) (hw : w ∈ W) (uw degW : Nat) (hdeg : (nb E w ∩ W).card = degW)
          (huw : uw = mk3 (decide (c0 ∈ used c A w)) (decide (c1 ∈ used c A w)) (decide (i2 ∈ used c A w))) :
          (nb E w ∩ Y6).card ≤ if uw == 7 then min nY6 (rdeg M A w - degW) else 0 := by
        by_cases hne : (nb E w ∩ Y6).Nonempty
        · obtain ⟨y, hy⟩ := hne
          have hfullw := hY6_Wfull y (mem_inter.mp hy).2 w hw (by rw [Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hy).1)
          have hu7 : (uw == 7) = true := by rw [huw, beq_iff_eq, hmk3_7]; simp [hfullw]
          rw [if_pos hu7]
          have h1 : (nb E w ∩ Y6).card ≤ nY6 := card_le_card inter_subset_right
          have h2 : (nb E w ∩ Y6).card ≤ (nb E w ∩ Y).card :=
            card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).1⟩
          have hsp := hnb_split w hw
          omega
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
      have h0 := hbd v0 hvW.1 u0v (degB5 ew).x0 hdegW.1 rfl
      have h1 := hbd v1 hvW.2.1 u1v (degB5 ew).x1 hdegW.2.1 rfl
      have h2 := hbd v2 hvW.2.2.1 u2v (degB5 ew).x2 hdegW.2.2.1 rfl
      have h3 := hbd v3 hvW.2.2.2 u3v (degB5 ew).x3 hdegW.2.2.2 rfl
      dsimp only [r0v, r1v, r2v, r3v]; omega
    omega
  have heRY_min_hi : 5 * nY6 -
      eRYsub (r0v - (degB5 ew).x0) (r1v - (degB5 ew).x1) (r2v - (degB5 ew).x2) (r3v - (degB5 ew).x3) u0v u1v u2v u3v nY6 ≤ nY6 * (7 - nY6) := by
    have hdeg_split : ∀ y ∈ Y6, 5 ≤ (nb E y ∩ (Y \ Y6)).card + (nb E y ∩ W).card := by
      intro y hy
      have hry := (hY6_prop y hy).1
      have hsub : nb E y ⊆ insert x ((nb E y ∩ (Y \ Y6)) ∪ (nb E y ∩ W)) := by
        intro v hv
        by_cases hvx : v = x
        · exact hvx ▸ mem_insert_self _ _
        · apply mem_insert_of_mem
          by_cases hvY : v ∈ Y
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hvY, fun hv6 => hY6_indep y hy v hv6 (mem_nb.mp hv)⟩⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩⟩)
      have hc := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
      rw [nb_card hE2 y] at hc; change rdeg M A y ≤ _ at hc; rw [hry] at hc; omega
    have hsum := sum_le_sum hdeg_split
    rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib] at hsum
    have h1 : ∑ y ∈ Y6, (nb E y ∩ (Y \ Y6)).card ≤ nY6 * (7 - nY6) := by
      have hsdiff := card_sdiff_add_card_eq_card (filter_subset (fun y => ∃ p ∈ AY, y ∈ p.1) Y)
      rw [hYcard] at hsdiff
      calc ∑ y ∈ Y6, (nb E y ∩ (Y \ Y6)).card
          ≤ ∑ _y ∈ Y6, (Y \ Y6).card := sum_le_sum fun y _ => card_le_card inter_subset_right
        _ = nY6 * (Y \ Y6).card := by rw [sum_const, smul_eq_mul]
        _ = nY6 * (7 - nY6) := by congr 1; dsimp only [Y6, nY6] at hsdiff ⊢; omega
    have hsumW : ∑ y ∈ Y6, (nb E y ∩ W).card ≤
        eRYsub (r0v - (degB5 ew).x0) (r1v - (degB5 ew).x1) (r2v - (degB5 ew).x2) (r3v - (degB5 ew).x3) u0v u1v u2v u3v nY6 := by
      unfold eRYsub
      have hcomm : ∑ y ∈ Y6, (nb E y ∩ W).card = ∑ w ∈ W, (nb E w ∩ Y6).card := by
        calc ∑ y ∈ Y6, (nb E y ∩ W).card
            = ∑ y ∈ Y6, ∑ w ∈ W, if ({y, w} : B) ∈ E then 1 else 0 :=
              sum_congr rfl fun y _ => by
                rw [← sum_filter, card_eq_sum_ones]; congr 1; ext w; simp [mem_inter, mem_filter, mem_nb, and_comm]
          _ = ∑ w ∈ W, ∑ y ∈ Y6, if ({y, w} : B) ∈ E then 1 else 0 := sum_comm
          _ = ∑ w ∈ W, (nb E w ∩ Y6).card :=
              sum_congr rfl fun w _ => by
                rw [← sum_filter, card_eq_sum_ones]; congr 1; ext y; simp [mem_inter, mem_filter, mem_nb, Finset.pair_comm, and_comm]
      rw [hcomm, hWeq', sum_insert (by simp [hv01, hv02, hv03]), sum_insert (by simp [hv12, hv13]),
          sum_insert (by simp [hv23]), sum_singleton]
      have hbd (w : V) (hw : w ∈ W) (uw degW : Nat) (hdeg : (nb E w ∩ W).card = degW)
          (huw : uw = mk3 (decide (c0 ∈ used c A w)) (decide (c1 ∈ used c A w)) (decide (i2 ∈ used c A w))) :
          (nb E w ∩ Y6).card ≤ if uw == 7 then min nY6 (rdeg M A w - degW) else 0 := by
        by_cases hne : (nb E w ∩ Y6).Nonempty
        · obtain ⟨y, hy⟩ := hne
          have hfullw := hY6_Wfull y (mem_inter.mp hy).2 w hw (by rw [Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hy).1)
          have hu7 : (uw == 7) = true := by rw [huw, beq_iff_eq, hmk3_7]; simp [hfullw]
          rw [if_pos hu7]
          have h1 : (nb E w ∩ Y6).card ≤ nY6 := card_le_card inter_subset_right
          have h2 : (nb E w ∩ Y6).card ≤ (nb E w ∩ Y).card :=
            card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).1⟩
          have hsp := hnb_split w hw
          omega
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
      have h0 := hbd v0 hvW.1 u0v (degB5 ew).x0 hdegW.1 rfl
      have h1 := hbd v1 hvW.2.1 u1v (degB5 ew).x1 hdegW.2.1 rfl
      have h2 := hbd v2 hvW.2.2.1 u2v (degB5 ew).x2 hdegW.2.2.1 rfl
      have h3 := hbd v3 hvW.2.2.2 u3v (degB5 ew).x3 hdegW.2.2.2 rfl
      dsimp only [r0v, r1v, r2v, r3v]; omega
    omega
  -- Bounds on eAY:
  have heAY_bounds : (nY6 > 0 → (nY6 + 1) / 2 ≤ eAY) ∧ eAY ≤ min (c2 nY6) ((3 * nY6) / 2) := by
    have hinc : 2 * eAY = ∑ y ∈ Y6, (AY.filter fun p => y ∈ p.1).card := by
      calc 2 * eAY = ∑ _p ∈ AY, 2 := by simp [eAY, mul_comm]
        _ = ∑ p ∈ AY, (p.1 ∩ Y6).card := sum_congr rfl fun p hp => by
            have hsub : p.1 ⊆ Y6 := fun y hy =>
              mem_filter.mpr ⟨(mem_filter.mp hp).2 hy, p, hp, hy⟩
            rw [inter_eq_left.mpr hsub, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1]
        _ = ∑ y ∈ Y6, (AY.filter fun p => y ∈ p.1).card := sum_inter_incidence AY Prod.fst Y6
    have hlo : nY6 ≤ 2 * eAY := by
      rw [hinc]
      calc nY6 = ∑ _y ∈ Y6, 1 := by simp [nY6]
        _ ≤ ∑ y ∈ Y6, (AY.filter fun p => y ∈ p.1).card := sum_le_sum fun y hy => by
            obtain ⟨_, p, hp, hyp⟩ := mem_filter.mp hy
            exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hyp⟩⟩
    have hhi3 : 2 * eAY ≤ 3 * nY6 := by
      rw [hinc]
      calc ∑ y ∈ Y6, (AY.filter fun p => y ∈ p.1).card
          ≤ ∑ y ∈ Y6, ac A y := sum_le_sum fun y _ => card_le_card fun p hp =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩
        _ ≤ ∑ _y ∈ Y6, 3 := sum_le_sum fun y hy => (hY6_prop y hy).2.2.2
        _ = 3 * nY6 := by simp [nY6, mul_comm]
    have hhi_c2 : eAY ≤ c2 nY6 := by
      rw [c2_eq_choose, ← card_powersetCard 2 Y6]
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        refine mem_powersetCard.mpr ⟨fun y hy => mem_filter.mpr ⟨(mem_filter.mp hp).2 hy, p, hp, hy⟩,
          pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1⟩
      · intro p hp q hq heq
        by_contra hne
        exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1
          q (mem_filter.mp (mem_filter.mp hq).1).1 hne).1 heq
    exact ⟨fun _ => by omega, by omega⟩
  -- Bounds on R0 and balScore
  have hR0_eq : R0 = ∑ f ∈ (univ : Finset I) \ {c0, c1, i2}, csz c f := by
    have hR0S : R0S = (Triples M).attach.filter (fun b => c b ∈ (univ : Finset I) \ {c0, c1, i2}) := by
      ext b; simp [R0S, hux']
    dsimp only [R0]; rw [hR0S]
    simp only [csz, cblk, card_eq_sum_ones]
    exact (sum_group_colors (Triples M).attach ((univ : Finset I) \ {c0, c1, i2}) c (fun _ => 1)).symm
  have hR0_lo : 4 ≤ R0 := by
    rw [hR0_eq]
    have hFcard : ((univ : Finset I) \ {c0, c1, i2}).card = 4 := by
      rw [← hux']; have h := card_sdiff_add_card_eq_card (subset_univ (used c A x))
      rw [card_univ, Fintype.card_fin, hux_card] at h; omega
    calc 4 = ∑ _f ∈ (univ : Finset I) \ {c0, c1, i2}, 1 := by simp [hFcard]
      _ ≤ ∑ f ∈ (univ : Finset I) \ {c0, c1, i2}, csz c f := sum_le_sum fun f _ => hpos f
  have hR0_hi : R0 + 3 + pop3 csz2v ≤ mT := by
    have hsum : mT = ∑ i : I, csz c i := by
      have h1 : mT = ((Triples M).attach.filter fun b => c b ∈ (univ : Finset I)).card := by
        simp [mT]
      rw [h1]
      simp only [csz, cblk, card_eq_sum_ones]
      exact (sum_group_colors (Triples M).attach univ c (fun _ => 1)).symm
    have hsplit := sum_sdiff (subset_univ ({c0, c1, i2} : Finset I)) (f := csz c)
    have hU0_sum : ∑ i ∈ ({c0, c1, i2} : Finset I), csz c i = csz c c0 + csz c c1 + csz c i2 := by
      rw [sum_insert (by simp [hc01, hc02]), sum_insert (by simp [hc12]), sum_singleton]; omega
    have hp0 := hpos c0; have hp1 := hpos c1; have hp2 := hpos i2
    have hpop : pop3 csz2v = b2n (decide (2 ≤ csz c c0)) + b2n (decide (2 ≤ csz c c1)) + b2n (decide (2 ≤ csz c i2)) :=
      pop3_mk3 _ _ _
    rw [hpop, hsum, ← hsplit, ← hR0_eq, hU0_sum]
    simp only [b2n, decide_eq_true_eq]; split_ifs <;> omega
  have hR0_bal : bit3 csz2v 2 = false → R0 ≤ 8 := by
    intro hbit
    have hcsz2_lt : csz c i2 = 1 := by
      have hb := (bit3_mk3 (decide (2 ≤ csz c c0)) (decide (2 ≤ csz c c1)) (decide (2 ≤ csz c i2))).2.2
      change bit3 csz2v 2 = _ at hb
      rw [hbit] at hb
      have hnot : ¬(2 ≤ csz c i2) := by simpa using hb.symm
      have := hpos i2; omega
    have hle2 : ∀ f ∈ (univ : Finset I) \ {c0, c1, i2}, csz c f ≤ 2 := by
      intro f hf
      have hfi2 : f ≠ i2 := fun h => (mem_sdiff.mp hf).2 (by simp [h])
      by_contra! hgt2
      have h3 : 3 ≤ (cblk c f).card := hgt2
      -- At most 2 disjoint blocks of color f can meet {v2, v3}, and none contains x!
      have hex : ∃ T ∈ cblk c f, Disjoint T.1 T0.1 := by
        by_contra! hall
        let hit (T : ↑(Triples M)) : V := if v2 ∈ T.1 then v2 else v3
        have hinj : Set.InjOn hit (cblk c f : Set (↑(Triples M))) := by
          intro a ha b hb heq
          by_contra hne
          have hdisj_ab : Disjoint a.1 b.1 := by
            by_contra hnd
            rw [not_disjoint_iff] at hnd
            obtain ⟨u, hua, hub⟩ := hnd
            exact hc a b hne ⟨u, mem_inter.mpr ⟨hua, hub⟩⟩ ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
          have hmem (T : ↑(Triples M)) (hT : T ∈ cblk c f) : hit T ∈ T.1 := by
            obtain ⟨u, hu⟩ := not_disjoint_iff.mp (hall T hT)
            have huT := hu.1; have huT0 := hu.2
            rw [hT0'] at huT0
            have hux' : u ≠ x := fun h => by
              subst h
              have : T = T0 := mem_singleton.mp (hT0_eq ▸ mem_filter.mpr ⟨mem_attach _ _, huT⟩)
              exact hfi2 ((mem_filter.mp hT).2.symm.trans (congrArg c this))
            rcases (show u = x ∨ u = v2 ∨ u = v3 by simpa using huT0) with rfl | rfl | rfl
            · exact (hux' rfl).elim
            · simp [hit, huT]
            · dsimp only [hit]; split_ifs with h2; exact h2; exact huT
          exact disjoint_left.mp hdisj_ab (hmem a ha) (heq ▸ hmem b hb)
        have himg : (cblk c f).image hit ⊆ {v2, v3} := by
          intro u hu; obtain ⟨T, _, rfl⟩ := mem_image.mp hu
          dsimp only [hit]; split_ifs <;> simp
        have hcard := (card_image_of_injOn hinj).symm.trans_le ((card_le_card himg).trans (by rw [card_pair hv23]))
        omega
      obtain ⟨T, hT, hdisj⟩ := hex
      obtain ⟨B, hB1, ⟨u, hu⟩⟩ := rebalance_one hc hbal (T := T) (j := i2) (by rw [(mem_filter.mp hT).2]; omega)
      have hT01 : T0 ∈ cblk c i2 := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
      obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz2_lt
      have hBeq : B = T0 := (mem_singleton.mp (hZ ▸ hB1)).trans (mem_singleton.mp (hZ ▸ hT01)).symm
      exact disjoint_left.mp hdisj (mem_inter.mp hu).1 (hBeq ▸ (mem_inter.mp hu).2)
    have hFcard : ((univ : Finset I) \ {c0, c1, i2}).card = 4 := by
      rw [← hux']; have h := card_sdiff_add_card_eq_card (subset_univ (used c A x))
      rw [card_univ, Fintype.card_fin, hux_card] at h; omega
    rw [hR0_eq]
    calc ∑ f ∈ (univ : Finset I) \ {c0, c1, i2}, csz c f
        ≤ ∑ _f ∈ (univ : Finset I) \ {c0, c1, i2}, 2 := sum_le_sum hle2
      _ = 8 := by simp [hFcard]
  -- Count sum_{p in AF} (p.1 ∩ Y).card = P + 2*eAY!
  have hAF_sum : ∑ p ∈ AF, (p.1 ∩ Y).card = (p0v + p1v + p2v + p3v) + 2 * eAY := by
    have hpart : AF.filter (fun p => (p.1 ∩ Y).Nonempty) =
        (AF.filter fun p => p.1 ⊆ Y) ∪ (AF.filter fun p => (p.1 ∩ Y).Nonempty ∧ (p.1 ∩ W).Nonempty) := by
      ext p; simp only [mem_union, mem_filter]
      constructor
      · rintro ⟨hpAF, ⟨y, hy⟩⟩
        obtain ⟨hyP, hyY⟩ := mem_inter.mp hy
        obtain ⟨hpA, hcol⟩ := mem_filter.mp hpAF
        obtain ⟨z, hzy, heq⟩ := ends (pair2 (hA.1 p hpA).1) hyP
        by_cases hzY : z ∈ Y
        · exact Or.inl ⟨hpAF, fun u hu => by rw [heq] at hu; rcases (show u = y ∨ u = z by simpa using hu) with rfl | rfl <;> assumption⟩
        · have hzx : z ≠ x := fun h => hcol (h ▸ mem_union_right _ (mem_pc.mpr ⟨p, hpA, by simp [heq], rfl⟩))
          exact Or.inr ⟨hpAF, ⟨y, hy⟩, ⟨z, mem_inter.mpr ⟨by simp [heq], mem_sdiff.mpr ⟨mem_univ z, by simp [hzx, hzY]⟩⟩⟩⟩
      · rintro (⟨hpAF, hsub⟩ | ⟨hpAF, hne, _⟩)
        · obtain ⟨hpA, _⟩ := mem_filter.mp hpAF
          obtain ⟨y, hy⟩ := card_pos.mp (by rw [pair2 (hA.1 p hpA).1]; omega : 0 < p.1.card)
          exact ⟨hpAF, ⟨y, mem_inter.mpr ⟨hy, hsub hy⟩⟩⟩
        · exact ⟨hpAF, hne⟩
    have hdisj_p : Disjoint (AF.filter fun p => p.1 ⊆ Y)
        (AF.filter fun p => (p.1 ∩ Y).Nonempty ∧ (p.1 ∩ W).Nonempty) := by
      refine disjoint_left.mpr fun p h1 h2 => ?_
      obtain ⟨w, hw⟩ := (mem_filter.mp h2).2.2
      exact (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem ((mem_filter.mp h1).2 (mem_inter.mp hw).1))
    rw [← sum_filter_add_sum_filter_not AF (fun p => (p.1 ∩ Y).Nonempty)]
    have h0 : ∑ p ∈ AF.filter (fun p => ¬ (p.1 ∩ Y).Nonempty), (p.1 ∩ Y).card = 0 :=
      sum_eq_zero fun p hp => by rw [not_nonempty_iff_eq_empty.mp (mem_filter.mp hp).2, card_empty]
    rw [h0, add_zero, hpart, sum_union hdisj_p]
    have h1 : ∑ p ∈ AF.filter (fun p => p.1 ⊆ Y), (p.1 ∩ Y).card = 2 * eAY := by
      calc ∑ p ∈ AY, (p.1 ∩ Y).card
          = ∑ _p ∈ AY, 2 := sum_congr rfl fun p hp => by
            rw [inter_eq_left.mpr (mem_filter.mp hp).2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1]
        _ = 2 * eAY := by simp [eAY, mul_comm]
    have h2 : ∑ p ∈ AF.filter (fun p => (p.1 ∩ Y).Nonempty ∧ (p.1 ∩ W).Nonempty), (p.1 ∩ Y).card =
        p0v + p1v + p2v + p3v := by
      let AFYW := AF.filter fun p => (p.1 ∩ Y).Nonempty ∧ (p.1 ∩ W).Nonempty
      have heq_YW : ∑ p ∈ AFYW, (p.1 ∩ Y).card = ∑ p ∈ AFYW, (p.1 ∩ W).card := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨hpAF, ⟨y, hy⟩, ⟨w, hw⟩⟩ := mem_filter.mp hp
        have hyP := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
        have hwP := (mem_inter.mp hw).1; have hwW := (mem_inter.mp hw).2
        have hyw : y ≠ w := fun h => (mem_sdiff.mp hwW).2 (mem_insert_of_mem (h ▸ hyY))
        have heq : p.1 = {y, w} := by
          obtain ⟨z, hzy, hz⟩ := ends (pair2 (hA.1 p (mem_filter.mp hpAF).1).1) hyP
          rw [hz] at hwP
          have : w = z := (show w = y ∨ w = z by simpa using hwP).resolve_left hyw.symm
          rw [hz, this]
        have hY1 : p.1 ∩ Y = {y} := by
          rw [heq]; ext u; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hu⟩; rfl; exact ((mem_sdiff.mp hwW).2 (mem_insert_of_mem hu)).elim
          · rintro rfl; exact ⟨Or.inl rfl, hyY⟩
        have hW1 : p.1 ∩ W = {w} := by
          rw [heq]; ext u; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hu⟩; exact ((mem_sdiff.mp hu).2 (mem_insert_of_mem hyY)).elim; rfl
          · rintro rfl; exact ⟨Or.inr rfl, hwW⟩
        rw [hY1, hW1, card_singleton, card_singleton]
      rw [heq_YW, sum_inter_incidence AFYW Prod.fst W, hWeq',
          sum_insert (by simp [hv01, hv02, hv03]), sum_insert (by simp [hv12, hv13]),
          sum_insert (by simp [hv23]), sum_singleton]
      have hf (w : V) (hw : w ∈ W) : (AFYW.filter fun p => w ∈ p.1).card = (pzS w).card := by
        congr 1; ext p; simp only [AFYW, pzS, mem_filter]
        constructor
        · rintro ⟨⟨hpAF, hY, _⟩, hw'⟩; exact ⟨hpAF, hw', hY⟩
        · rintro ⟨hpAF, hw', hY⟩; exact ⟨⟨hpAF, hY, ⟨w, mem_inter.mpr ⟨hw', hw⟩⟩⟩, hw'⟩
      rw [hf v0 hvW.1, hf v1 hvW.2.1, hf v2 hvW.2.2.1, hf v3 hvW.2.2.2]
      dsimp only [p0v, p1v, p2v, p3v]; omega
    rw [h1, h2]; omega
  -- Handshaking on Y: ∑_{y ∈ Y} rdeg M A y = 7 + eRYW + 2 * eRY
  let nw0 := r0v - (degB5 ew).x0; let nw1 := r1v - (degB5 ew).x1
  let nw2 := r2v - (degB5 ew).x2; let nw3 := r3v - (degB5 ew).x3
  have hnw_eq : nw0 = (nb E v0 ∩ Y).card ∧ nw1 = (nb E v1 ∩ Y).card ∧
      nw2 = (nb E v2 ∩ Y).card ∧ nw3 = (nb E v3 ∩ Y).card := by
    exact ⟨r7_arith_sub_eq _ _ _ (hdegW.1 ▸ hnb_split v0 hvW.1),
      r7_arith_sub_eq _ _ _ (hdegW.2.1 ▸ hnb_split v1 hvW.2.1),
      r7_arith_sub_eq _ _ _ (hdegW.2.2.1 ▸ hnb_split v2 hvW.2.2.1),
      r7_arith_sub_eq _ _ _ (hdegW.2.2.2 ▸ hnb_split v3 hvW.2.2.2)⟩
  have hsum_rdegY : ∑ y ∈ Y, rdeg M A y = 7 + (nw0 + nw1 + nw2 + nw3) + 2 * eRY := by
    have h1 : ∀ y ∈ Y, rdeg M A y = 1 + (nb E y ∩ W).card + (nb E y ∩ Y).card := by
      intro y hy
      have hdisj1 : Disjoint ({x} : B) (nb E y ∩ W) := by
        simp only [disjoint_singleton_left, mem_inter]
        intro h; exact (mem_sdiff.mp h.2).2 (mem_insert_self x Y)
      have hdisj2 : Disjoint (insert x (nb E y ∩ W)) (nb E y ∩ Y) := by
        refine disjoint_left.mpr fun u h1 h2 => ?_
        rcases mem_insert.mp h1 with rfl | h1'
        · exact hxY (mem_inter.mp h2).2
        · exact (mem_sdiff.mp (mem_inter.mp h1').2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
      have hun : insert x (nb E y ∩ W) ∪ (nb E y ∩ Y) = nb E y := by
        ext u; simp only [mem_union, mem_insert, mem_inter]
        constructor
        · rintro ((rfl | ⟨h, _⟩) | ⟨h, _⟩)
          · exact mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hy)
          · exact h
          · exact h
        · intro hu
          by_cases hux : u = x
          · exact Or.inl (Or.inl hux)
          · by_cases huY : u ∈ Y
            · exact Or.inr ⟨hu, huY⟩
            · exact Or.inl (Or.inr ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [hux, huY]⟩⟩)
      have hc := card_union_of_disjoint hdisj2
      rw [hun, nb_card hE2 y, card_insert_of_notMem (by simpa using hdisj1)] at hc
      change rdeg M A y = _ at hc
      omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hYcard]
    have hcommW : ∑ y ∈ Y, (nb E y ∩ W).card = nw0 + nw1 + nw2 + nw3 := by
      calc ∑ y ∈ Y, (nb E y ∩ W).card
          = ∑ y ∈ Y, ∑ w ∈ W, if ({y, w} : B) ∈ E then 1 else 0 :=
            sum_congr rfl fun y _ => by
              rw [← sum_filter, card_eq_sum_ones]; congr 1; ext w; simp [mem_inter, mem_filter, mem_nb, and_comm]
        _ = ∑ w ∈ W, ∑ y ∈ Y, if ({y, w} : B) ∈ E then 1 else 0 := sum_comm
        _ = ∑ w ∈ W, (nb E w ∩ Y).card :=
            sum_congr rfl fun w _ => by
              rw [← sum_filter, card_eq_sum_ones]; congr 1; ext y; simp [mem_inter, mem_filter, mem_nb, Finset.pair_comm, and_comm]
        _ = nw0 + nw1 + nw2 + nw3 := by
            rw [hWeq', sum_insert (by simp [hv01, hv02, hv03]), sum_insert (by simp [hv12, hv13]),
                sum_insert (by simp [hv23]), sum_singleton, hnw_eq.1, hnw_eq.2.1, hnw_eq.2.2.1, hnw_eq.2.2.2]
            exact r7_arith_sum4_eq _ _ _ _
    have hcommY : ∑ y ∈ Y, (nb E y ∩ Y).card = 2 * eRY := by
      calc ∑ y ∈ Y, (nb E y ∩ Y).card
          = ∑ y ∈ Y, (EY.filter fun e => y ∈ e).card := sum_congr rfl fun y hy => by
            refine card_bij (fun z _ => ({y, z} : B)) ?_ ?_ ?_
            · intro z hz
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_nb.mp (mem_inter.mp hz).1, fun u hu => by
                rcases (show u = y ∨ u = z by simpa using hu) with rfl | rfl; exact hy; exact (mem_inter.mp hz).2⟩, by simp⟩
            · intro a ha b _ heq
              have hay : a ≠ y := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp ha).1)).1).symm
              have ham : a ∈ ({y, b} : B) := heq ▸ (by simp : a ∈ ({y, a} : B))
              exact (show a = y ∨ a = b by simpa using ham).resolve_left hay
            · intro e he
              obtain ⟨heEY, hye⟩ := mem_filter.mp he
              obtain ⟨z, hzy, heq⟩ := ends (hE2 e (mem_filter.mp heEY).1) hye
              exact ⟨z, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ (mem_filter.mp heEY).1), (mem_filter.mp heEY).2 (by simp [heq])⟩, heq.symm⟩
        _ = ∑ e ∈ EY, (e ∩ Y).card := (sum_inter_incidence EY id Y).symm
        _ = ∑ _e ∈ EY, 2 := sum_congr rfl fun e he => by
            rw [inter_eq_left.mpr (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
        _ = 2 * eRY := by simp [eRY, mul_comm]
    rw [hcommW, hcommY]
  -- Color counts on Y for U0 = {c0, c1, i2} and F0
  let covU0_0 := (Y.filter fun y => c0 ∈ used c A y).card
  let covU0_1 := (Y.filter fun y => c1 ∈ used c A y).card
  let covU0_2 := (Y.filter fun y => i2 ∈ used c A y).card
  let tcU0_0 := (Y.filter fun y => c0 ∈ tc c y).card
  let tcU0_1 := (Y.filter fun y => c1 ∈ tc c y).card
  let tcU0_2 := (Y.filter fun y => i2 ∈ tc c y).card
  let pcU0_0 := (Y.filter fun y => c0 ∈ pc A y).card
  let pcU0_1 := (Y.filter fun y => c1 ∈ pc A y).card
  let pcU0_2 := (Y.filter fun y => i2 ∈ pc A y).card
  have hcov_split (col : I) :
      (Y.filter fun y => col ∈ used c A y).card =
      (Y.filter fun y => col ∈ tc c y).card + (Y.filter fun y => col ∈ pc A y).card := by
    have hdisj : Disjoint (Y.filter fun y => col ∈ tc c y) (Y.filter fun y => col ∈ pc A y) := by
      refine disjoint_left.mpr fun y h1 h2 => ?_
      obtain ⟨T, hyT, hTc⟩ := mem_tc.mp (mem_filter.mp h1).2
      obtain ⟨p, hpA, hyp, hpc⟩ := mem_pc.mp (mem_filter.mp h2).2
      exact disjoint_left.mp ((hA.1 p hpA).2 T (hTc.trans hpc.symm)) hyT hyp
    have hun : (Y.filter fun y => col ∈ tc c y) ∪ (Y.filter fun y => col ∈ pc A y) =
        Y.filter fun y => col ∈ used c A y := by
      ext y; simp [used, mem_union, and_or_left]
    rw [← card_union_of_disjoint hdisj, hun]
  have hreq_cov :
      reqC nw0 nw1 nw2 nw3 u0v u1v u2v u3v 0 ≤ covU0_0 ∧
      reqC nw0 nw1 nw2 nw3 u0v u1v u2v u3v 1 ≤ covU0_1 ∧
      reqC nw0 nw1 nw2 nw3 u0v u1v u2v u3v 2 ≤ covU0_2 := by
    have h1 (w : V) (hw : w ∈ W) (nw u_m : Nat) (hnw : nw = (nb E w ∩ Y).card)
        (hum : u_m = mk3 (decide (c0 ∈ used c A w)) (decide (c1 ∈ used c A w)) (decide (i2 ∈ used c A w))) :
        (if nw > 0 && !bit3 u_m 0 then nw else 0) ≤ covU0_0 ∧
        (if nw > 0 && !bit3 u_m 1 then nw else 0) ≤ covU0_1 ∧
        (if nw > 0 && !bit3 u_m 2 then nw else 0) ≤ covU0_2 := by
      rw [hum]
      have hb := bit3_mk3 (decide (c0 ∈ used c A w)) (decide (c1 ∈ used c A w)) (decide (i2 ∈ used c A w))
      rw [hb.1, hb.2.1, hb.2.2]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs with h
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
          rw [hnw]; exact hcovY_c c0 w hw h.2
        · exact Nat.zero_le _
      · split_ifs with h
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
          rw [hnw]; exact hcovY_c c1 w hw h.2
        · exact Nat.zero_le _
      · split_ifs with h
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
          rw [hnw]; exact hcovY_c i2 w hw h.2
        · exact Nat.zero_le _
    have a0 := h1 v0 hvW.1 nw0 u0v hnw_eq.1 rfl
    have a1 := h1 v1 hvW.2.1 nw1 u1v hnw_eq.2.1 rfl
    have a2 := h1 v2 hvW.2.2.1 nw2 u2v hnw_eq.2.2.1 rfl
    have a3 := h1 v3 hvW.2.2.2 nw3 u3v hnw_eq.2.2.2 rfl
    unfold reqC
    exact ⟨max_le (max_le a0.1 a1.1) (max_le a2.1 a3.1),
           max_le (max_le a0.2.1 a1.2.1) (max_le a2.2.1 a3.2.1),
           max_le (max_le a0.2.2 a1.2.2) (max_le a2.2.2 a3.2.2)⟩
  have hcov_tc : 3 - m0.cnt ≤ covU0_0 ∧ 3 - m1.cnt ≤ covU0_1 := by
    exact ⟨hb0Y_ge.trans (r7_arith_le_of_eq _ _ _ (hcov_split c0).symm),
           hb1Y_ge.trans (r7_arith_le_of_eq _ _ _ (hcov_split c1).symm)⟩
  have hreqCovMin_le : reqCovMin (3 - m0.cnt) (3 - m1.cnt) nw0 nw1 nw2 nw3 u0v u1v u2v u3v ≤ covU0_0 + covU0_1 + covU0_2 := by
    unfold reqCovMin
    exact Nat.add_le_add (Nat.add_le_add (max_le hreq_cov.1 hcov_tc.1) (max_le hreq_cov.2.1 hcov_tc.2)) hreq_cov.2.2
  have hreqMax_le : reqMax (3 - m0.cnt) (3 - m1.cnt) nw0 nw1 nw2 nw3 u0v u1v u2v u3v ≤
      max (max covU0_0 (max covU0_1 covU0_2)) (max (3 - m0.cnt) (3 - m1.cnt)) := by
    unfold reqMax
    exact max_le
      (max_le (hreq_cov.1.trans ((le_max_left _ _).trans (le_max_left _ _)))
        (max_le (hreq_cov.2.1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
                (hreq_cov.2.2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))))
      (le_max_right _ _)
  have hnY6_hi : nY6 ≤ 7 - reqMax (3 - m0.cnt) (3 - m1.cnt) nw0 nw1 nw2 nw3 u0v u1v u2v u3v := by
    have hc0 := card_union_of_disjoint (hY6_disj_U0 c0 (by simp))
    have hc1 := card_union_of_disjoint (hY6_disj_U0 c1 (by simp))
    have hc2 := card_union_of_disjoint (hY6_disj_U0 i2 (by simp))
    have hle0 : nY6 + covU0_0 ≤ 7 := by
      rw [← hc0]; exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq hYcard
    have hle1 : nY6 + covU0_1 ≤ 7 := by
      rw [← hc1]; exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq hYcard
    have hle2 : nY6 + covU0_2 ≤ 7 := by
      rw [← hc2]; exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq hYcard
    exact r7_arith_ny6_hi nY6 covU0_0 covU0_1 covU0_2 (3 - m0.cnt) (3 - m1.cnt)
      (reqMax (3 - m0.cnt) (3 - m1.cnt) nw0 nw1 nw2 nw3 u0v u1v u2v u3v)
      hle0 hle1 hle2 hcov_tc.1 hcov_tc.2 hreqMax_le
  -- Sum of used, ac, td over Y
  have hsum_acY_F0 : ∑ y ∈ Y, (AF.filter fun p => y ∈ p.1).card = (p0v + p1v + p2v + p3v) + 2 * eAY := by
    rw [← sum_inter_incidence AF Prod.fst Y, hAF_sum]
  have hsum_acY_split : (p0v + p1v + p2v + p3v) + 2 * eAY + pcU0_0 + pcU0_1 + pcU0_2 = ∑ y ∈ Y, ac A y := by
    have h1 : ∀ y ∈ Y, (AF.filter fun p => y ∈ p.1).card +
        b2n (decide (c0 ∈ pc A y)) + b2n (decide (c1 ∈ pc A y)) + b2n (decide (i2 ∈ pc A y)) = ac A y := by
      intro y _
      have hpc_card : (pc A y).card = ac A y := by
        unfold pc; exact card_image_of_injOn fun a ha b hb he => by
          by_contra hn
          exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
            (mem_filter.mp ha).2 (mem_filter.mp hb).2
      let U0 : Finset I := {c0, c1, i2}
      have h1 : (AF.filter fun p => y ∈ p.1).card = (pc A y \ U0).card := by
        refine card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp; obtain ⟨hpAF, hyp⟩ := mem_filter.mp hp; obtain ⟨hpA, hcol⟩ := mem_filter.mp hpAF
          exact mem_sdiff.mpr ⟨mem_pc.mpr ⟨p, hpA, hyp, rfl⟩, by dsimp only [U0]; rwa [← hux']⟩
        · intro p hp q hq heq; by_contra hn
          exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1
            q (mem_filter.mp (mem_filter.mp hq).1).1 hn).2 heq) (mem_filter.mp hp).2 (mem_filter.mp hq).2
        · intro col hcol; obtain ⟨hcolp, hnot⟩ := mem_sdiff.mp hcol; obtain ⟨p, hpA, hyp, rfl⟩ := mem_pc.mp hcolp
          exact ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, by dsimp only [U0] at hnot; rwa [hux']⟩, hyp⟩, rfl⟩
      have h2 : (pc A y ∩ U0).card = b2n (decide (c0 ∈ pc A y)) + b2n (decide (c1 ∈ pc A y)) + b2n (decide (i2 ∈ pc A y)) := by
        have : pc A y ∩ U0 = U0.filter (fun col => col ∈ pc A y) := by ext col; simp [and_comm]
        rw [this, card_eq_sum_ones, sum_filter]
        dsimp only [U0]
        rw [sum_insert (by simp [hc01, hc02]), sum_pair hc12]
        simp only [b2n, decide_eq_true_eq]; omega
      have hsp := card_sdiff_add_card_inter (pc A y) U0
      omega
    rw [← sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib, hsum_acY_F0]
    have hcnt (col : I) : ∑ y ∈ Y, b2n (decide (col ∈ pc A y)) = (Y.filter fun y => col ∈ pc A y).card := by
      rw [card_eq_sum_ones, sum_filter]; refine sum_congr rfl fun y _ => by by_cases h : col ∈ pc A y <;> simp [b2n, h]
    rw [hcnt c0, hcnt c1, hcnt i2]
  have hsum_acY_ge3 : 3 * nY6 ≤ ∑ y ∈ Y, ac A y := by
    calc 3 * nY6 = ∑ _y ∈ Y6, 3 := by simp [nY6, mul_comm]
      _ ≤ ∑ y ∈ Y6, ac A y := sum_le_sum fun y hy => (hY6_prop y hy).2.2.1
      _ ≤ ∑ y ∈ Y, ac A y := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  have hsum_usedY : ∑ y ∈ Y, (used c A y).card = 28 + covU0_0 + covU0_1 + covU0_2 := by
    have h1 : ∀ y ∈ Y, (used c A y).card =
        4 + b2n (decide (c0 ∈ used c A y)) + b2n (decide (c1 ∈ used c A y)) + b2n (decide (i2 ∈ used c A y)) := by
      intro y hy
      let U0 : Finset I := {c0, c1, i2}
      have hFsub : (univ : Finset I) \ U0 ⊆ used c A y := fun col hcol =>
        (mem_union.mp (by rw [hfull y hy]; exact mem_univ col)).resolve_left (by dsimp only [U0] at hcol; rw [hux']; exact (mem_sdiff.mp hcol).2)
      have hF : (used c A y \ U0).card = 4 := by
        have heq : used c A y \ U0 = (univ : Finset I) \ U0 := by
          ext col; simp only [mem_sdiff, mem_univ, true_and]
          exact ⟨And.right, fun h => ⟨hFsub (mem_sdiff.mpr ⟨mem_univ col, h⟩), h⟩⟩
        rw [heq]; dsimp only [U0]; rw [← hux']
        have h := card_sdiff_add_card_eq_card (subset_univ (used c A x))
        rw [card_univ, Fintype.card_fin, hux_card] at h; omega
      have h2 : (used c A y ∩ U0).card =
          b2n (decide (c0 ∈ used c A y)) + b2n (decide (c1 ∈ used c A y)) + b2n (decide (i2 ∈ used c A y)) := by
        have : used c A y ∩ U0 = U0.filter (fun col => col ∈ used c A y) := by ext col; simp [and_comm]
        rw [this, card_eq_sum_ones, sum_filter]
        dsimp only [U0]
        rw [sum_insert (by simp [hc01, hc02]), sum_pair hc12]
        simp only [b2n, decide_eq_true_eq]; omega
      have hsp := card_sdiff_add_card_inter (used c A y) U0
      omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hYcard]
    have hcnt (col : I) : ∑ y ∈ Y, b2n (decide (col ∈ used c A y)) = (Y.filter fun y => col ∈ used c A y).card := by
      rw [card_eq_sum_ones, sum_filter]; refine sum_congr rfl fun y _ => by by_cases h : col ∈ used c A y <;> simp [b2n, h]
    rw [hcnt c0, hcnt c1, hcnt i2]
  have hsum_tdY : ∑ y ∈ Y, td M y = (28 + covU0_0 + covU0_1 + covU0_2) - ∑ y ∈ Y, ac A y := by
    have h := sum_congr rfl fun y (_ : y ∈ Y) => used_card hc hA y
    rw [sum_add_distrib, hsum_usedY] at h
    exact r7_arith_add_sub_eq _ _ _ (by rw [add_comm]; exact h.symm)
  -- hb inequality from sum_{y in Y} (pd + 2*td) <= 77
  have hhb_ineq : 2 * eRY + (3 - m0.cnt) + (3 - m1.cnt) +
      reqCovMin (3 - m0.cnt) (3 - m1.cnt) nw0 nw1 nw2 nw3 u0v u1v u2v u3v +
      (nw0 + nw1 + nw2 + nw3) ≤ 14 + (p0v + p1v + p2v + p3v) + 2 * eAY := by
    have hsum77 : ∑ y ∈ Y, (pd M y + 2 * td M y) ≤ 77 := by
      calc ∑ y ∈ Y, (pd M y + 2 * td M y) ≤ ∑ _y ∈ Y, 11 := sum_le_sum fun y _ => d_bound hM y
        _ = 77 := by simp [hYcard]
    rw [sum_add_distrib, ← mul_sum] at hsum77
    have hpdY : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + ∑ y ∈ Y, ac A y := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => (residual_split hA y).symm
    have hs0 := hcov_split c0; have hs1 := hcov_split c1; have hs2 := hcov_split i2
    have hle_u : ∑ y ∈ Y, ac A y ≤ 28 + covU0_0 + covU0_1 + covU0_2 := by
      have h := sum_congr rfl fun y (_ : y ∈ Y) => used_card hc hA y
      rw [sum_add_distrib, hsum_usedY] at h
      exact r7_arith_le_of_eq _ _ _ (by rw [add_comm]; exact h.symm)
    exact r7_arith_hb (∑ y ∈ Y, pd M y) (∑ y ∈ Y, td M y) (∑ y ∈ Y, rdeg M A y) (∑ y ∈ Y, ac A y)
      eRY (nw0 + nw1 + nw2 + nw3) (p0v + p1v + p2v + p3v) eAY
      covU0_0 covU0_1 covU0_2 tcU0_0 tcU0_1 tcU0_2 pcU0_0 pcU0_1 pcU0_2
      (3 - m0.cnt) (3 - m1.cnt) (reqCovMin (3 - m0.cnt) (3 - m1.cnt) nw0 nw1 nw2 nw3 u0v u1v u2v u3v)
      hsum77 hpdY hsum_rdegY hsum_acY_split hsum_tdY hle_u hs0 hs1 hs2 hb0Y_ge hb1Y_ge hreqCovMin_le
  -- sumRU <= 100
  have hru_ineq : 45 + (r0v + pop3 u0v + p0v) + (r1v + pop3 u1v + p1v) +
      (r2v + pop3 u2v + p2v) + (r3v + pop3 u3v + p3v) + (nw0 + nw1 + nw2 + nw3) + 2 * eRY +
      reqCovMin (3 - m0.cnt) (3 - m1.cnt) nw0 nw1 nw2 nw3 u0v u1v u2v u3v ≤ 100 := by
    have h100 := sum_rdeg_add_used_le_100 hL hM hc hA
    have hdisj2 : Disjoint (insert x Y) W := disjoint_sdiff_self_right
    have hun : insert x Y ∪ W = univ := by
      ext v; simp only [W, mem_union, mem_sdiff, mem_univ, true_and, iff_true]; exact em _
    have hr_tot : ∑ v : V, rdeg M A v = rdeg M A x + (∑ y ∈ Y, rdeg M A y) + (r0v + r1v + r2v + r3v) := by
      rw [← hun, sum_union hdisj2, sum_insert hxY, hWeq',
          sum_insert (by simp [hv01, hv02, hv03]), sum_insert (by simp [hv12, hv13]),
          sum_insert (by simp [hv23]), sum_singleton]
      exact r7_arith_add4 _ _ _ _ _ _
    have hu_tot : ∑ v : V, (used c A v).card = (used c A x).card + (∑ y ∈ Y, (used c A y).card) +
        ((used c A v0).card + (used c A v1).card + (used c A v2).card + (used c A v3).card) := by
      rw [← hun, sum_union hdisj2, sum_insert hxY, hWeq',
          sum_insert (by simp [hv01, hv02, hv03]), sum_insert (by simp [hv12, hv13]),
          sum_insert (by simp [hv23]), sum_singleton]
      exact r7_arith_add4 _ _ _ _ _ _
    exact r7_arith_ru _ _ _ _ _ _ r0v r1v r2v r3v
      (used c A v0).card (used c A v1).card (used c A v2).card (used c A v3).card
      (pop3 u0v) (pop3 u1v) (pop3 u2v) (pop3 u3v) p0v p1v p2v p3v
      (nw0 + nw1 + nw2 + nw3) eRY covU0_0 covU0_1 covU0_2
      (reqCovMin (3 - m0.cnt) (3 - m1.cnt) nw0 nw1 nw2 nw3 u0v u1v u2v u3v)
      h100 hr_tot hu_tot hrx hux_card hsum_rdegY hsum_usedY
      hfW0.2.2.1 hfW1.2.2.1 hfW2.2.2.1 hfW3.2.2.1 hreqCovMin_le
  -- c2 inequality on Y (using linearity on M for B0, B1, R0S, AY, EY!)
  have hc2_ineq : c2 (3 - m0.cnt) + c2 (3 - m1.cnt) + eRY + 56 ≤
      3 * R0 + 2 * (p0v + p1v + p2v + p3v) + 3 * eAY + 21 := by
    have hlinM : Linear M := fun a ha b hb hab => QuadFrame.linear hL a (QuadCore.subset hM ha) b (QuadCore.subset hM hb) hab
    have hmassM := sum_choose_two_inter_le hlinM Y
    rw [hYcard] at hmassM
    have hch7 : (7 : Nat).choose 2 = 21 := by decide
    rw [hch7] at hmassM
    let R0B : S := R0S.image Subtype.val
    let AYB : S := AY.image Prod.fst
    have hR0B_sub : R0B ⊆ M := fun b hb => by
      obtain ⟨T, _, rfl⟩ := mem_image.mp hb; exact (mem_filter.mp T.2).1
    have hAYB_sub : AYB ⊆ M := fun e he => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact (mem_filter.mp (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1).1
    have hEY_sub : EY ⊆ M := fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).1
    have hb0M : b0.1 ∈ M := (mem_filter.mp b0.2).1
    have hb1M : b1.1 ∈ M := (mem_filter.mp b1.2).1
    have hb0_not_R0 : b0.1 ∉ R0B := fun h => by
      obtain ⟨T, hT, hTeq⟩ := mem_image.mp h
      have hT0eq : T = b0 := Subtype.ext hTeq
      exact (mem_filter.mp hT).2 (by rw [hT0eq, hb0c, hux']; simp)
    have hb1_not_R0 : b1.1 ∉ R0B := fun h => by
      obtain ⟨T, hT, hTeq⟩ := mem_image.mp h
      have hT1eq : T = b1 := Subtype.ext hTeq
      exact (mem_filter.mp hT).2 (by rw [hT1eq, hb1c, hux']; simp)
    have hdisj_TR_AY : Disjoint (insert b0.1 (insert b1.1 R0B)) AYB := by
      refine disjoint_left.mpr fun e h1 h2 => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
      have h2c : p.1.card = 2 := pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1
      rcases mem_insert.mp h1 with h | h
      · have := (mem_filter.mp b0.2).2; rw [h] at h2c; omega
      · rcases mem_insert.mp h with h | h
        · have := (mem_filter.mp b1.2).2; rw [h] at h2c; omega
        · obtain ⟨T, _, hTeq⟩ := mem_image.mp h; have := (mem_filter.mp T.2).2; rw [← hTeq] at h2c; omega
    have hdisj_TR_EY : Disjoint (insert b0.1 (insert b1.1 R0B)) EY := by
      refine disjoint_left.mpr fun e h1 h2 => ?_
      have h2c : e.card = 2 := hE2 e (mem_filter.mp h2).1
      rcases mem_insert.mp h1 with rfl | h
      · have := (mem_filter.mp b0.2).2; omega
      · rcases mem_insert.mp h with rfl | h
        · have := (mem_filter.mp b1.2).2; omega
        · obtain ⟨T, _, rfl⟩ := mem_image.mp h; have := (mem_filter.mp T.2).2; omega
    have hdisj_AY_EY : Disjoint AYB EY := by
      refine disjoint_left.mpr fun e h1 h2 => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
      exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_image.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, rfl⟩)
    let SubM := insert b0.1 (insert b1.1 R0B) ∪ (AYB ∪ EY)
    have hSubM : SubM ⊆ M := union_subset (insert_subset hb0M (insert_subset hb1M hR0B_sub)) (union_subset hAYB_sub hEY_sub)
    have hsum_le := (sum_le_sum_of_subset_of_nonneg hSubM fun _ _ _ => Nat.zero_le _).trans hmassM
    rw [sum_union (disjoint_union_right.mpr ⟨hdisj_TR_AY, hdisj_TR_EY⟩),
        sum_union hdisj_AY_EY, sum_insert (by simp [hb0_ne_b1, hb0_not_R0]), sum_insert hb1_not_R0] at hsum_le
    have hR0_sum : ∑ b ∈ R0B, (b ∩ Y).card.choose 2 = ∑ b ∈ R0S, (b.1 ∩ Y).card.choose 2 :=
      sum_image fun a _ b _ h => Subtype.ext h
    have hAY_sum : ∑ e ∈ AYB, (e ∩ Y).card.choose 2 = eAY := by
      calc ∑ e ∈ AYB, (e ∩ Y).card.choose 2
          = ∑ _e ∈ AYB, 1 := sum_congr rfl fun e he => by
            obtain ⟨p, hp, rfl⟩ := mem_image.mp he
            rw [inter_eq_left.mpr (mem_filter.mp hp).2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1]; rfl
        _ = AYB.card := by simp
        _ = eAY := card_image_of_injOn fun p hp q hq heq => by
            by_contra hne
            exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1
              q (mem_filter.mp (mem_filter.mp hq).1).1 hne).1 heq
    have hEY_sum : ∑ e ∈ EY, (e ∩ Y).card.choose 2 = eRY := by
      calc ∑ e ∈ EY, (e ∩ Y).card.choose 2
          = ∑ _e ∈ EY, 1 := sum_congr rfl fun e he => by
            rw [inter_eq_left.mpr (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]; rfl
        _ = eRY := by simp [eRY]
    rw [hR0_sum, hAY_sum, hEY_sum] at hsum_le
    obtain ⟨_, _, hl⟩ := used_cover_stats hL hM x Y hfull
    rw [hux_card, hYcard] at hl
    dsimp only [AF] at hAF_sum
    rw [hAF_sum] at hl
    have hlin (b : ↑(Triples M)) : 2 * (b.1 ∩ Y).card ≤ (b.1 ∩ Y).card.choose 2 + 3 := by
      have hb : (b.1 ∩ Y).card ≤ 7 := hYcard ▸ card_le_card inter_subset_right
      interval_cases (b.1 ∩ Y).card <;> decide
    have htot := sum_le_sum (fun b (_ : b ∈ R0S) => hlin b)
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hb0_ch : c2 (3 - m0.cnt) ≤ (b0.1 ∩ Y).card.choose 2 := by
      rw [c2_eq_choose]
      have hcard3 : 3 ≤ b0.1.card := (mem_filter.mp b0.2).2
      have hun : (b0.1 ∩ W) ∪ (b0.1 ∩ Y) = b0.1 := by
        ext u; simp only [mem_union, mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
        · intro hu; by_cases huY : u ∈ Y
          · exact Or.inr ⟨hu, huY⟩
          · exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [show u ≠ x from fun h => hxb0 (h ▸ hu), huY]⟩⟩
      have hdisj : Disjoint (b0.1 ∩ W) (b0.1 ∩ Y) := disjoint_left.mpr fun u h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
      have hc := card_union_of_disjoint hdisj; rw [hun, ← hm0_cnt] at hc
      exact Nat.choose_le_choose 2 (r7_arith_ch_arg _ _ _ hc.symm hcard3)
    have hb1_ch : c2 (3 - m1.cnt) ≤ (b1.1 ∩ Y).card.choose 2 := by
      rw [c2_eq_choose]
      have hcard3 : 3 ≤ b1.1.card := (mem_filter.mp b1.2).2
      have hun : (b1.1 ∩ W) ∪ (b1.1 ∩ Y) = b1.1 := by
        ext u; simp only [mem_union, mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
        · intro hu; by_cases huY : u ∈ Y
          · exact Or.inr ⟨hu, huY⟩
          · exact Or.inl ⟨hu, mem_sdiff.mpr ⟨mem_univ u, by simp [show u ≠ x from fun h => hxb1 (h ▸ hu), huY]⟩⟩
      have hdisj : Disjoint (b1.1 ∩ W) (b1.1 ∩ Y) := disjoint_left.mpr fun u h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_insert_of_mem (mem_inter.mp h2).2)
      have hc := card_union_of_disjoint hdisj; rw [hun, ← hm1_cnt] at hc
      exact Nat.choose_le_choose 2 (r7_arith_ch_arg _ _ _ hc.symm hcard3)
    exact r7_arith_c2 ((b0.1 ∩ Y).card.choose 2) ((b1.1 ∩ Y).card.choose 2)
      (∑ b ∈ R0S, (b.1 ∩ Y).card) (∑ b ∈ R0S, (b.1 ∩ Y).card.choose 2)
      R0 (p0v + p1v + p2v + p3v) eAY eRY (c2 (3 - m0.cnt)) (c2 (3 - m1.cnt))
      hsum_le hl htot hb0_ch hb1_ch
  let eRY_min := 5 * nY6 - eRYsub nw0 nw1 nw2 nw3 u0v u1v u2v u3v nY6
  have heRY_min_le : eRY_min ≤ eRY :=
    r7_arith_sub_le (5 * nY6) (eRYsub nw0 nw1 nw2 nw3 u0v u1v u2v u3v nY6) eRY heRY_lo
  have hp_le_of : ∀ (w : V) (ba : Nat), w ∈ W → ba + (pzS w).card ≤ ac A w → (pzS w).card ≤ 3 - ba := by
    intro w ba hw hba
    by_cases hp : 0 < (pzS w).card
    · exact r7_arith_p_le _ _ _ _ _ (hpz_rdeg w hw hp) hba (residual_split hA w) (pd_le_nine hM w)
    · omega
  have hp0_le : p0v ≤ 2 := hp_le_of v0 1 hvW.1 (le_trans (Nat.add_le_add_left (Nat.zero_le _) _) hfW0.1)
  have hp1_le : p1v ≤ 2 := hp_le_of v1 1 hvW.2.1 (le_trans (Nat.add_le_add_left (Nat.zero_le _) _) hfW1.1)
  have hp2_le : p2v ≤ 3 := hp_le_of v2 0 hvW.2.2.1 (le_trans (Nat.add_le_add_left (Nat.zero_le _) _) hfW2.1)
  have hp3_le : p3v ≤ 3 := hp_le_of v3 0 hvW.2.2.2 (le_trans (Nat.add_le_add_left (Nat.zero_le _) _) hfW3.1)
  have hr0_lo : (degB5 ew).x0 ≤ r0v := r7_arith_le_of_eq _ _ _ (hdegW.1 ▸ hnb_split v0 hvW.1)
  have hr1_lo : (degB5 ew).x1 ≤ r1v := r7_arith_le_of_eq _ _ _ (hdegW.2.1 ▸ hnb_split v1 hvW.2.1)
  have hr2_lo : (degB5 ew).x2 ≤ r2v := r7_arith_le_of_eq _ _ _ (hdegW.2.2.1 ▸ hnb_split v2 hvW.2.2.1)
  have hr3_lo : (degB5 ew).x3 ≤ r3v := r7_arith_le_of_eq _ _ _ (hdegW.2.2.2 ▸ hnb_split v3 hvW.2.2.2)
  have hr0_ny : r0v - (degB5 ew).x0 + p0v ≤ 7 := r7_arith_ny_of _ _ _ _ (hdegW.1 ▸ hnb_split v0 hvW.1) (hpz_nbY v0 hvW.1)
  have hr1_ny : r1v - (degB5 ew).x1 + p1v ≤ 7 := r7_arith_ny_of _ _ _ _ (hdegW.2.1 ▸ hnb_split v1 hvW.2.1) (hpz_nbY v1 hvW.2.1)
  have hr2_ny : r2v - (degB5 ew).x2 + p2v ≤ 7 := r7_arith_ny_of _ _ _ _ (hdegW.2.2.1 ▸ hnb_split v2 hvW.2.2.1) (hpz_nbY v2 hvW.2.2.1)
  have hr3_ny : r3v - (degB5 ew).x3 + p3v ≤ 7 := r7_arith_ny_of _ _ _ _ (hdegW.2.2.2 ▸ hnb_split v3 hvW.2.2.2) (hpz_nbY v3 hvW.2.2.2)
  have heRY_min_lo : 5 * nY6 ≤ eRY_min + eRYsub nw0 nw1 nw2 nw3 u0v u1v u2v u3v nY6 :=
    r7_arith_le_sub_add (5 * nY6) (eRYsub nw0 nw1 nw2 nw3 u0v u1v u2v u3v nY6)
  have hhb_min : 2 * eRY_min + (3 - m0.cnt) + (3 - m1.cnt) +
      reqCovMin (3 - m0.cnt) (3 - m1.cnt) nw0 nw1 nw2 nw3 u0v u1v u2v u3v +
      (nw0 + nw1 + nw2 + nw3) ≤ 14 + (p0v + p1v + p2v + p3v) + 2 * eAY :=
    r7_arith_hb_min _ _ _ _ _ _ _ heRY_min_le hhb_ineq
  have hru_min : 45 + (r0v + pop3 u0v + p0v) + (r1v + pop3 u1v + p1v) +
      (r2v + pop3 u2v + p2v) + (r3v + pop3 u3v + p3v) + (nw0 + nw1 + nw2 + nw3) + 2 * eRY_min +
      reqCovMin (3 - m0.cnt) (3 - m1.cnt) nw0 nw1 nw2 nw3 u0v u1v u2v u3v ≤ 100 :=
    r7_arith_ru_min _ _ _ _ heRY_min_le hru_ineq
  have hc2_min : c2 (3 - m0.cnt) + c2 (3 - m1.cnt) + eRY_min + 56 ≤
      3 * R0 + 2 * (p0v + p1v + p2v + p3v) + 3 * eAY + 21 :=
    r7_arith_c2_min _ _ _ _ heRY_min_le hc2_ineq
  have hsp_raw : 16 + pd M v0 + pd M v1 + pd M v2 + pd M v3 + (nw0 + nw1 + nw2 + nw3) +
      2 * eRY_min + (∑ y ∈ Y, ac A y) + 6 * mT ≤ 126 := by
    have h132 := sum_pd_add_6m_6q_le_132 hL hM
    obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
    have hq : 1 ≤ (L.filter fun b => b.card = 4).card := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
    have hm_le := triples_card_le_large hM
    have hdisj2 : Disjoint (insert x Y) W := disjoint_sdiff_self_right
    have hun : insert x Y ∪ W = univ := by
      ext v; simp only [W, mem_union, mem_sdiff, mem_univ, true_and, iff_true]; exact em _
    have hpd_tot : ∑ v : V, pd M v = pd M x + (∑ y ∈ Y, pd M y) + (pd M v0 + pd M v1 + pd M v2 + pd M v3) := by
      rw [← hun, sum_union hdisj2, sum_insert hxY, hWeq',
          sum_insert (by simp [hv01, hv02, hv03]), sum_insert (by simp [hv12, hv13]),
          sum_insert (by simp [hv23]), sum_singleton]
      exact r7_arith_add4 _ _ _ _ _ _
    have hpdY : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + ∑ y ∈ Y, ac A y := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => (residual_split hA y).symm
    exact r7_arith_sp_raw (∑ v : V, pd M v) (large L).card (L.filter fun b => b.card = 4).card mT
      (pd M x) (∑ y ∈ Y, pd M y) (pd M v0) (pd M v1) (pd M v2) (pd M v3)
      (∑ y ∈ Y, rdeg M A y) (∑ y ∈ Y, ac A y) (nw0 + nw1 + nw2 + nw3) eRY eRY_min
      h132 hq hm_le hpd_tot hpdx9 hpdY hsum_rdegY heRY_min_le
  have haY_le : max ((p0v + p1v + p2v + p3v) + 2 * eAY) (3 * nY6) ≤ ∑ y ∈ Y, ac A y :=
    max_le (r7_arith_le_of_eq5 _ _ _ _ _ hsum_acY_split) hsum_acY_ge3
  have hbw0 := hw_bounds v0 hvW.1 1 (b2n m0.b0 + b2n m1.b0) (mk3 true m1.b0 false) u0v
    (by have := htd_w v0 hvW.1; simp [hv02, hv03] at this; exact this) hfW0.1 hfW0.2.2.1 hfW0.2.2.2
  have hbw1 := hw_bounds v1 hvW.2.1 1 (b2n m0.b1 + b2n m1.b1) (mk3 m0.b1 true false) u1v
    (by have := htd_w v1 hvW.2.1; simp [hv12, hv13] at this; exact this) hfW1.1 hfW1.2.2.1 hfW1.2.2.2
  have hbw2 := hw_bounds v2 hvW.2.2.1 0 (1 + b2n m0.b2 + b2n m1.b2) (mk3 m0.b2 m1.b2 true) u2v
    (r7_arith_td23 _ _ _ (by have h := htd_w v2 hvW.2.2.1; simp only [true_or, ↓reduceIte] at h; exact h))
    hfW2.1 hfW2.2.2.1 hfW2.2.2.2
  have hbw3 := hw_bounds v3 hvW.2.2.2 0 (1 + b2n m0.b3 + b2n m1.b3) (mk3 m0.b3 m1.b3 true) u3v
    (r7_arith_td23 _ _ _ (by have h := htd_w v3 hvW.2.2.2; simp only [or_true, ↓reduceIte] at h; exact h))
    hfW3.1 hfW3.2.2.1 hfW3.2.2.2
  have hsp_ineq' : 16 +
      (r0v + max (1 + p0v + forcedA3 u0v (mk3 true m1.b0 false) csz2v) (2 * (pop3 u0v + p0v) + r0v - 11)) +
      (r1v + max (1 + p1v + forcedA3 u1v (mk3 m0.b1 true false) csz2v) (2 * (pop3 u1v + p1v) + r1v - 11)) +
      (r2v + max (p2v + forcedA3 u2v (mk3 m0.b2 m1.b2 true) csz2v) (2 * (pop3 u2v + p2v) + r2v - 11)) +
      (r3v + max (p3v + forcedA3 u3v (mk3 m0.b3 m1.b3 true) csz2v) (2 * (pop3 u3v + p3v) + r3v - 11)) +
      (nw0 + nw1 + nw2 + nw3) + 2 * eRY_min + max ((p0v + p1v + p2v + p3v) + 2 * eAY) (3 * nY6) + 6 * mT ≤ 126 := by
    have hpd0 : r0v + max (1 + p0v + forcedA3 u0v (mk3 true m1.b0 false) csz2v) (2 * (pop3 u0v + p0v) + r0v - 11) ≤ pd M v0 :=
      (Nat.add_le_add_left hbw0.2.2.1 r0v).trans (residual_split hA v0).le
    have hpd1 : r1v + max (1 + p1v + forcedA3 u1v (mk3 m0.b1 true false) csz2v) (2 * (pop3 u1v + p1v) + r1v - 11) ≤ pd M v1 :=
      (Nat.add_le_add_left hbw1.2.2.1 r1v).trans (residual_split hA v1).le
    have hpd2 : r2v + max (p2v + forcedA3 u2v (mk3 m0.b2 m1.b2 true) csz2v) (2 * (pop3 u2v + p2v) + r2v - 11) ≤ pd M v2 :=
      (Nat.add_le_add_left (by simpa only [Nat.zero_add] using hbw2.2.2.1) r2v).trans (residual_split hA v2).le
    have hpd3 : r3v + max (p3v + forcedA3 u3v (mk3 m0.b3 m1.b3 true) csz2v) (2 * (pop3 u3v + p3v) + r3v - 11) ≤ pd M v3 :=
      (Nat.add_le_add_left (by simpa only [Nat.zero_add] using hbw3.2.2.1) r3v).trans (residual_split hA v3).le
    exact (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hpd0 16) hpd1) hpd2) hpd3)
        (nw0 + nw1 + nw2 + nw3)) (2 * eRY_min)) haY_le) (6 * mT)).trans hsp_raw
  have htrue : checkM0M1 m0 m1 = true :=
    checkM0M1_sound m0 m1 ew p0v p1v p2v p3v r0v r1v r2v r3v u0v u1v u2v u3v csz2v nY6 eAY eRY_min mT R0
      hdisj0 hdisj1 hm0_0 hm1_1
      hp0_le hp1_le hp2_le hp3_le
      ⟨hr0_lo, fun hp => hpz_rdeg v0 hvW.1 hp⟩
      ⟨hr1_lo, fun hp => hpz_rdeg v1 hvW.2.1 hp⟩
      ⟨hr2_lo, fun hp => hpz_rdeg v2 hvW.2.2.1 hp⟩
      ⟨hr3_lo, fun hp => hpz_rdeg v3 hvW.2.2.2 hp⟩
      ⟨hr7 v0, hbw0.2.1, hr0_ny⟩
      ⟨hr7 v1, hbw1.2.1, hr1_ny⟩
      ⟨hr7 v2, hbw2.2.1, hr2_ny⟩
      ⟨hr7 v3, hbw3.2.1, hr3_ny⟩
      ⟨mk3_le _ _ _, hfW0.2.1⟩ ⟨mk3_le _ _ _, hfW1.2.1⟩ ⟨mk3_le _ _ _, hfW2.2.1⟩ ⟨mk3_le _ _ _, hfW3.2.1⟩
      (mk3_le _ _ _)
      (hbw0.2.2.1.trans hbw0.1)
      (hbw1.2.2.1.trans hbw1.1)
      (by simpa only [Nat.zero_add] using hbw2.2.2.1.trans hbw2.1)
      (by simpa only [Nat.zero_add] using hbw3.2.2.1.trans hbw3.1)
      (hfW0.2.2.1.trans hbw0.2.2.2)
      (hfW1.2.2.1.trans hbw1.2.2.2)
      (hfW2.2.2.1.trans hbw2.2.2.2)
      (hfW3.2.2.1.trans hbw3.2.2.2)
      (fun he => by
        have he' : ({v0, v1} : B) ∈ E := by simpa [ew] using he
        have h := hedge_ok v0 v1 u0v u1v rfl rfl he'
        exact ⟨h.1, h.2.trans (Nat.add_le_add hbw0.2.2.2 hbw1.2.2.2)⟩)
      (fun he => by
        have he' : ({v0, v2} : B) ∈ E := by simpa [ew] using he
        have h := hedge_ok v0 v2 u0v u2v rfl rfl he'
        exact ⟨h.1, h.2.trans (Nat.add_le_add hbw0.2.2.2 hbw2.2.2.2)⟩)
      (fun he => by
        have he' : ({v0, v3} : B) ∈ E := by simpa [ew] using he
        have h := hedge_ok v0 v3 u0v u3v rfl rfl he'
        exact ⟨h.1, h.2.trans (Nat.add_le_add hbw0.2.2.2 hbw3.2.2.2)⟩)
      (fun he => by
        have he' : ({v1, v2} : B) ∈ E := by simpa [ew] using he
        have h := hedge_ok v1 v2 u1v u2v rfl rfl he'
        exact ⟨h.1, h.2.trans (Nat.add_le_add hbw1.2.2.2 hbw2.2.2.2)⟩)
      (fun he => by
        have he' : ({v1, v3} : B) ∈ E := by simpa [ew] using he
        have h := hedge_ok v1 v3 u1v u3v rfl rfl he'
        exact ⟨h.1, h.2.trans (Nat.add_le_add hbw1.2.2.2 hbw3.2.2.2)⟩)
      hnY6_hi hnY6_deg heRY_min_lo heRY_min_hi heAY_bounds.1 heAY_bounds.2
      hhb_min hsp_ineq' (large_count hL hM) hru_min hR0_lo hR0_hi hR0_bal hc2_min
  rw [hfalse] at htrue; exact Bool.false_ne_true htrue

set_option maxHeartbeats 400000 in
private lemma no_rdeg7_ac2_td1 (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 7) (hacx : ac A x = 2) (htdx : td M x = 1) : False := by
  have hr7 : ∀ v : V, rdeg M A v ≤ 7 := fun v => rdeg_le_seven hL hM hc hpos hA hmin v
  let E := remaining M A
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  let Y := nb E x
  have hYcard : Y.card = 7 := (nb_card hE2 x).trans hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  let W := (univ : B) \ insert x Y
  have hWcard : W.card = 4 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (insert x Y))
    rw [card_univ, Fintype.card_fin, card_insert_of_notMem hxY, hYcard] at h1
    change W.card + 8 = 12 at h1; omega
  have hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ := fun y hy => no_add hA hmin (mem_nb.mp hy)
  -- Extract unique triple T0 containing x (card 3, since pd x = 9 and pd + 2*td + qd <= 11)
  have hspx := residual_split hA x
  have hpdx9 : pd M x = 9 := by omega
  have hqdx0 : (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 0 := by
    have := d_bound_quad hM x; omega
  have hti1 : (ti (M := M) x).card = 1 := by rw [ti_card, htdx]
  obtain ⟨T0, hT0_eq⟩ := card_eq_one.mp hti1
  have hT0_mem : T0 ∈ ti (M := M) x := by rw [hT0_eq]; exact mem_singleton_self T0
  have hxT0 : x ∈ T0.1 := (mem_filter.mp hT0_mem).2
  have hT0_card : T0.1.card = 3 := by
    have hge3 : 3 ≤ T0.1.card := (mem_filter.mp T0.2).2
    have hle4 : T0.1.card ≤ 4 := QuadFrame.maxSize hL T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1)
    by_contra hne
    have h4 : T0.1.card = 4 := by omega
    have hpos4 : 1 ≤ (M.filter fun b => b.card = 4 ∧ x ∈ b).card :=
      card_pos.mpr ⟨T0.1, mem_filter.mpr ⟨(mem_filter.mp T0.2).1, h4, hxT0⟩⟩
    omega
  have hT0_er : (T0.1.erase x).card = 2 := by rw [card_erase_of_mem hxT0, hT0_card]
  obtain ⟨w2, w3, hw23, hT0_er_eq⟩ := card_eq_two.mp hT0_er
  have hw2x : w2 ≠ x := (mem_erase.mp (hT0_er_eq.symm ▸ mem_insert_self w2 {w3})).1
  have hw3x : w3 ≠ x := (mem_erase.mp (hT0_er_eq.symm ▸ mem_insert_of_mem (mem_singleton_self w3))).1
  have hT0_vals : T0.1 = {x, w2, w3} := by
    rw [← insert_erase hxT0, hT0_er_eq]
  let i2 : I := c T0
  -- Extract the 2 A-edges incident to x: p0 = ({x, w0}, i0), p1 = ({x, w1}, i1)
  obtain ⟨p0, p1, hp01, hai_eq⟩ := card_eq_two.mp hacx
  have hp0_mem : p0 ∈ ai A x := hai_eq.symm ▸ mem_insert_self p0 {p1}
  have hp1_mem : p1 ∈ ai A x := hai_eq.symm ▸ mem_insert_of_mem (mem_singleton_self p1)
  obtain ⟨hp0A, hxp0⟩ := mem_filter.mp hp0_mem
  obtain ⟨hp1A, hxp1⟩ := mem_filter.mp hp1_mem
  obtain ⟨w0, hw0x, hp0_1⟩ := ends (pair2 (hA.1 p0 hp0A).1) hxp0
  obtain ⟨w1, hw1x, hp1_1⟩ := ends (pair2 (hA.1 p1 hp1A).1) hxp1
  let i0 : I := p0.2
  let i1 : I := p1.2
  have hp0' : (({x, w0} : B), i0) ∈ A := by simpa [i0, ← hp0_1] using hp0A
  have hp1' : (({x, w1} : B), i1) ∈ A := by simpa [i1, ← hp1_1] using hp1A
  have hw01 : w0 ≠ w1 := by
    intro h; subst h
    exact (hA.2 p0 hp0A p1 hp1A hp01).1 (hp0_1.trans hp1_1.symm)
  have hi01 : i0 ≠ i1 := fun h =>
    disjoint_left.mp ((hA.2 p0 hp0A p1 hp1A hp01).2 h) hxp0 hxp1
  have hi02 : i0 ≠ i2 := fun h =>
    disjoint_left.mp ((hA.1 p0 hp0A).2 T0 h.symm) hxT0 hxp0
  have hi12 : i1 ≠ i2 := fun h =>
    disjoint_left.mp ((hA.1 p1 hp1A).2 T0 h.symm) hxT0 hxp1
  have hw0W : w0 ∈ W := by
    refine mem_sdiff.mpr ⟨mem_univ w0, ?_⟩
    simp only [mem_insert, hw0x, false_or]
    intro h; exact (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨p0, hp0A, hp0_1⟩)
  have hw1W : w1 ∈ W := by
    refine mem_sdiff.mpr ⟨mem_univ w1, ?_⟩
    simp only [mem_insert, hw1x, false_or]
    intro h; exact (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨p1, hp1A, hp1_1⟩)
  have hw2W : w2 ∈ W := by
    refine mem_sdiff.mpr ⟨mem_univ w2, ?_⟩
    simp only [mem_insert, hw2x, false_or]
    intro h
    exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T0) hw2x.symm (by simp [hT0_vals]) (by simp [hT0_vals]) (mem_sdiff.mp (mem_nb.mp h)).1
  have hw3W : w3 ∈ W := by
    refine mem_sdiff.mpr ⟨mem_univ w3, ?_⟩
    simp only [mem_insert, hw3x, false_or]
    intro h
    exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T0) hw3x.symm (by simp [hT0_vals]) (by simp [hT0_vals]) (mem_sdiff.mp (mem_nb.mp h)).1
  have hw02 : w0 ≠ w2 := fun h => by
    subst h
    exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T0) hw0x.symm (by simp [hT0_vals]) (by simp [hT0_vals]) (hp0_1 ▸ (hA.1 p0 hp0A).1)
  have hw03 : w0 ≠ w3 := fun h => by
    subst h
    exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T0) hw0x.symm (by simp [hT0_vals]) (by simp [hT0_vals]) (hp0_1 ▸ (hA.1 p0 hp0A).1)
  have hw12 : w1 ≠ w2 := fun h => by
    subst h
    exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T0) hw1x.symm (by simp [hT0_vals]) (by simp [hT0_vals]) (hp1_1 ▸ (hA.1 p1 hp1A).1)
  have hw13 : w1 ≠ w3 := fun h => by
    subst h
    exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T0) hw1x.symm (by simp [hT0_vals]) (by simp [hT0_vals]) (hp1_1 ▸ (hA.1 p1 hp1A).1)
  have hWeq : W = {w0, w1, w2, w3} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro v hv; rcases (show v = w0 ∨ v = w1 ∨ v = w2 ∨ v = w3 by simpa using hv) with rfl | rfl | rfl | rfl <;> assumption
    · rw [hWcard, card_insert_of_notMem (by simp [hw01, hw02, hw03]),
          card_insert_of_notMem (by simp [hw12, hw13]),
          card_insert_of_notMem (by simp [hw23]), card_singleton]
  have husedx : used c A x = {i0, i1, i2} := by
    ext col
    simp only [used, mem_union, mem_tc, mem_pc, mem_insert, mem_singleton]
    constructor
    · rintro (⟨T, hxT, rfl⟩ | ⟨p, hpA, hxp, rfl⟩)
      · have : T = T0 := by
          have : T ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, hxT⟩
          rw [hT0_eq, mem_singleton] at this; exact this
        exact Or.inr (Or.inr (congrArg c this))
      · have : p ∈ ai A x := mem_filter.mpr ⟨hpA, hxp⟩
        rw [hai_eq] at this
        rcases (show p = p0 ∨ p = p1 by simpa using this) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨p0, hp0A, hxp0, rfl⟩
      · exact Or.inr ⟨p1, hp1A, hxp1, rfl⟩
      · exact Or.inl ⟨T0, hxT0, rfl⟩
  have hux_card : (used c A x).card = 3 := by
    rw [husedx, card_insert_of_notMem (by simp [hi01, hi02]), card_insert_of_notMem (by simp [hi12]), card_singleton]
  -- Pick representative blocks B0 of col i0 and B1 of col i1
  obtain ⟨B0, hB0_mem⟩ := card_pos.mp (hpos i0)
  obtain ⟨B1, hB1_mem⟩ := card_pos.mp (hpos i1)
  have hB0c : c B0 = i0 := (mem_filter.mp hB0_mem).2
  have hB1c : c B1 = i1 := (mem_filter.mp hB1_mem).2
  let hcore := no_rdeg7_ac2_td1_core hG1 hG2 hG3 hG4 hL hM hc hbal hpos hA hmin hrx hpdx9 hux_card hT0_eq
  -- Apply WLOG swaps on (w0,w1,i0,i1,B0,B1) and (w2,w3)
  have hswap4 : ∀ (a b c d : V), ({a, b, c, d} : B) = {a, b, d, c} := fun a b c d => by
    ext u; simp only [mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inr (Or.inl rfl)),
           fun h => by rcases h with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inr (Or.inl rfl))⟩
  have hswap4_01 : ∀ (a b c d : V), ({a, b, c, d} : B) = {b, a, c, d} := fun a b c d => by
    ext u; simp only [mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)),
           fun h => by rcases h with rfl | rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))⟩
  have hswap3_12 : ∀ (a b c : V), ({a, b, c} : B) = {a, c, b} := fun a b c => by
    ext u; simp only [mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
           fun h => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩
  have hswap3_01 : ∀ (a b c : I), ({a, b, c} : Finset I) = {b, a, c} := fun a b c => by
    ext u; simp only [mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
           fun h => by rcases h with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩
  by_cases hord0 : (B0.1 ∩ W).card ≤ (B1.1 ∩ W).card
  · by_cases hw3b0 : w3 ∉ B0.1
    · exact hcore w0 w1 w2 w3 i0 i1 B0 B1 hw01 hw02 hw03 hw12 hw13 hw23 hw0x hw1x hw2x hw3x
        hWeq hT0_vals hi01 hi02 hi12 husedx hp0' hp1' hB0c hB1c hw3b0 hord0
    · have hw3b0' : w3 ∈ B0.1 := Classical.not_not.mp hw3b0
      have hw2b0 : w2 ∉ B0.1 := by
        intro hw2b0
        have hsub : ({w2, w3} : B) ⊆ B0.1 ∩ T0.1 := by
          intro u hu; rcases (show u = w2 ∨ u = w3 by simpa using hu) with rfl | rfl <;> simp [hT0_vals, hw2b0, hw3b0']
        have hlin := QuadFrame.linear hL B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
          T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1) (fun h => hi02 (hB0c.symm.trans (congrArg c (Subtype.ext h))))
        have := (card_le_card hsub).trans hlin
        rw [card_pair hw23] at this; omega
      exact hcore w0 w1 w3 w2 i0 i1 B0 B1 hw01 hw03 hw02 hw13 hw12 hw23.symm hw0x hw1x hw3x hw2x
        (hWeq.trans (hswap4 _ _ _ _)) (hT0_vals.trans (hswap3_12 _ _ _))
        hi01 hi02 hi12 husedx hp0' hp1' hB0c hB1c hw2b0 hord0
  · have hord1 : (B1.1 ∩ W).card ≤ (B0.1 ∩ W).card := Nat.le_of_not_le hord0
    by_cases hw3b1 : w3 ∉ B1.1
    · exact hcore w1 w0 w2 w3 i1 i0 B1 B0 hw01.symm hw12 hw13 hw02 hw03 hw23 hw1x hw0x hw2x hw3x
        (hWeq.trans (hswap4_01 _ _ _ _)) hT0_vals hi01.symm hi12 hi02
        (husedx.trans (hswap3_01 _ _ _)) hp1' hp0' hB1c hB0c hw3b1 hord1
    · have hw3b1' : w3 ∈ B1.1 := Classical.not_not.mp hw3b1
      have hw2b1 : w2 ∉ B1.1 := by
        intro hw2b1
        have hsub : ({w2, w3} : B) ⊆ B1.1 ∩ T0.1 := by
          intro u hu; rcases (show u = w2 ∨ u = w3 by simpa using hu) with rfl | rfl <;> simp [hT0_vals, hw2b1, hw3b1']
        have hlin := QuadFrame.linear hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)
          T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1) (fun h => hi12 (hB1c.symm.trans (congrArg c (Subtype.ext h))))
        have := (card_le_card hsub).trans hlin
        rw [card_pair hw23] at this; omega
      exact hcore w1 w0 w3 w2 i1 i0 B1 B0 hw01.symm hw13 hw12 hw03 hw02 hw23.symm hw1x hw0x hw3x hw2x
        ((hWeq.trans (hswap4_01 _ _ _ _)).trans (hswap4 _ _ _ _)) (hT0_vals.trans (hswap3_12 _ _ _))
        hi01.symm hi12 hi02 (husedx.trans (hswap3_01 _ _ _)) hp1' hp0' hB1c hB0c hw2b1 hord1

end E19H4Absorb7Pd9H1_H1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1

def H1 : Prop := R7B2Decide.G1
def H2 : Prop := R7B2Decide.G2
def H3 : Prop := R7B2Decide.G3
def H4 : Prop := R7B2Decide.G4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 L M hL hM _h9 _hno6 c hc hbal hpos A hA hmin x
  by_contra! hgt
  have hle7 := E19H4Absorb7Pd9H1_H1.rdeg_le_seven hL hM hc hpos hA hmin x
  have hrx7 : rdeg M A x = 7 := by omega
  have hru := E19H4Absorb7Pd9.rdeg_add_used_le_ten hM hc hA x
  by_cases hu2 : (used c A x).card ≤ 2
  · exact E19H4Absorb7Pd9H1_H1.no_rdeg7_used_le_two hL hM hc hpos hA hmin hrx7 hu2
  · have hu3 : (used c A x).card = 3 := by omega
    have huc := E19H4Absorb7Pd9.used_card hc hA x
    have hsp := E19H4Absorb7Pd9.residual_split hA x
    have hpd := E19H4Absorb7Pd9.pd_le_nine hM x
    have hdb := E19H4Absorb7Pd9.d_bound hM x
    exact E19H4Absorb7Pd9H1_H1.no_rdeg7_ac2_td1 h1 h2 h3 h4 hL hM hc hbal hpos hA hmin hrx7 (by omega) (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1

