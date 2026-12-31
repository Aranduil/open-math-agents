import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1`

Closes the `A2` (`d3 = (1,2,2,2,2,2)`) branch of `H2.R1.H3.R1.H4.R1` via packed direct schedule witnesses.
-/

namespace E19H4R1H1
open Finset E19BatchAEngine E19H1Infra E19H1Closers1

-- ============================================================================
-- Pure-GMP kernel primitives + Lehmer perm720 + checkSchedH4
-- ============================================================================

private inductive WTree
  | L (v : ℕ)
  | N (k : ℕ) (l r : WTree)

open WTree

private def nl (k a b : ℕ) : WTree := N k (L a) (L b)

private def WTree.get : WTree → ℕ → ℕ
  | L v, _ => v
  | N k l r, x => if Nat.blt x k then l.get x else r.get x

private def pow2 (t : ℕ) : ℕ :=
  match t with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | _ => 32

private def bitAt (m t : ℕ) : Bool := Nat.beq ((m / pow2 t) % 2) 1

private def pop6 (a : ℕ) : ℕ :=
  (a % 2) + ((a / 2) % 2) + ((a / 4) % 2) + ((a / 8) % 2) + ((a / 16) % 2) + ((a / 32) % 2)

private def fut6 (a t : ℕ) : ℕ :=
  match t with
  | 0 => ((a / 2) % 2) + ((a / 4) % 2) + ((a / 8) % 2) + ((a / 16) % 2) + ((a / 32) % 2)
  | 1 => ((a / 4) % 2) + ((a / 8) % 2) + ((a / 16) % 2) + ((a / 32) % 2)
  | 2 => ((a / 8) % 2) + ((a / 16) % 2) + ((a / 32) % 2)
  | 3 => ((a / 16) % 2) + ((a / 32) % 2)
  | 4 => (a / 32) % 2
  | _ => 0

private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allLt n f

private def skipIf (b : Bool) (c : Bool) : Bool := if b then true else c

private def u1Of (k : ℕ) : ℕ := pow2 k

private def u2Of (k : ℕ) : ℕ :=
  match k with
  | 0 => 3 | 1 => 5 | 2 => 6 | 3 => 9 | 4 => 10
  | 5 => 12 | 6 => 17 | 7 => 18 | 8 => 20 | 9 => 24
  | 10 => 33 | 11 => 34 | 12 => 36 | 13 => 40 | _ => 48

private def cw1Of (k : ℕ) : ℕ :=
  match k with | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536 | _ => 1048576

private def cw2Of (k : ℕ) : ℕ :=
  match k with
  | 0 => 17 | 1 => 257 | 2 => 272 | 3 => 4097 | 4 => 4112
  | 5 => 4352 | 6 => 65537 | 7 => 65552 | 8 => 65792 | 9 => 69632
  | 10 => 1048577 | 11 => 1048592 | 12 => 1048832 | 13 => 1052672 | _ => 1114112

private def eppLb (k : ℕ) : ℕ :=
  if Nat.ble k 2 then 0 else if Nat.beq k 3 then 1 else if Nat.beq k 4 then 2 else 4

private def cwValidH4 (cw maxEpp : ℕ) : Bool :=
  let c0 := cw % 16
  let c1 := (cw / 16) % 16
  let c2 := (cw / 256) % 16
  let c3 := (cw / 4096) % 16
  let c4 := (cw / 65536) % 16
  let c5 := cw / 1048576
  Nat.ble c0 c1 && Nat.ble c1 c2 && Nat.ble c2 c3 && Nat.ble c3 c4 && Nat.ble c4 c5 &&
  Nat.ble c5 5 &&
  Nat.ble (eppLb c0 + eppLb c1 + eppLb c2 + eppLb c3 + eppLb c4 + eppLb c5) maxEpp

private def pick6 (d a0 a1 a2 a3 a4 a5 : ℕ) : ℕ :=
  match d with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

private def rm6 (d a0 a1 a2 a3 a4 a5 : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match d with
  | 0 => (a1, a2, a3, a4, a5)
  | 1 => (a0, a2, a3, a4, a5)
  | 2 => (a0, a1, a3, a4, a5)
  | 3 => (a0, a1, a2, a4, a5)
  | 4 => (a0, a1, a2, a3, a5)
  | _ => (a0, a1, a2, a3, a4)

private def perm720 (pid t : ℕ) : ℕ :=
  let d0 := pid / 120; let r0 := pid % 120
  let p0 := pick6 d0 0 1 2 3 4 5
  if Nat.beq t 0 then p0 else
  let (b0, b1, b2, b3, b4) := rm6 d0 0 1 2 3 4 5
  let d1 := r0 / 24; let r1 := r0 % 24
  let p1 := pick6 d1 b0 b1 b2 b3 b4 0
  if Nat.beq t 1 then p1 else
  let (c0, c1, c2, c3, _) := rm6 d1 b0 b1 b2 b3 b4 0
  let d2 := r1 / 6; let r2 := r1 % 6
  let p2 := pick6 d2 c0 c1 c2 c3 0 0
  if Nat.beq t 2 then p2 else
  let (e0, e1, e2, _, _) := rm6 d2 c0 c1 c2 c3 0 0
  let d3 := r2 / 2; let r3 := r2 % 2
  let p3 := pick6 d3 e0 e1 e2 0 0 0
  if Nat.beq t 3 then p3 else
  let (f0, f1, _, _, _) := rm6 d3 e0 e1 e2 0 0 0
  if Nat.beq t 4 then (if Nat.beq r3 0 then f0 else f1)
  else (if Nat.beq r3 0 then f1 else f0)

private def perm720OkOne (pid : ℕ) : Bool :=
  let p0 := perm720 pid 0; let p1 := perm720 pid 1; let p2 := perm720 pid 2
  let p3 := perm720 pid 3; let p4 := perm720 pid 4; let p5 := perm720 pid 5
  Nat.blt p0 6 && Nat.blt p1 6 && Nat.blt p2 6 && Nat.blt p3 6 && Nat.blt p4 6 && Nat.blt p5 6 &&
  !Nat.beq p0 p1 && !Nat.beq p0 p2 && !Nat.beq p0 p3 && !Nat.beq p0 p4 && !Nat.beq p0 p5 &&
  !Nat.beq p1 p2 && !Nat.beq p1 p3 && !Nat.beq p1 p4 && !Nat.beq p1 p5 &&
  !Nat.beq p2 p3 && !Nat.beq p2 p4 && !Nat.beq p2 p5 &&
  !Nat.beq p3 p4 && !Nat.beq p3 p5 && !Nat.beq p4 p5

private theorem perm720_ok : allLt 720 perm720OkOne = true := by decide +kernel

private def stairOk6 (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ) : Bool :=
  let cnt (k : ℕ) : ℕ :=
    (if b0 && Nat.ble s0 k then 1 else 0) + (if b1 && Nat.ble s1 k then 1 else 0) +
    (if b2 && Nat.ble s2 k then 1 else 0) + (if b3 && Nat.ble s3 k then 1 else 0) +
    (if b4 && Nat.ble s4 k then 1 else 0) + (if b5 && Nat.ble s5 k then 1 else 0)
  Nat.beq (cnt 0) 0 && Nat.ble (cnt 1) 1 && Nat.ble (cnt 2) 2 &&
  Nat.ble (cnt 3) 3 && Nat.ble (cnt 4) 4 && Nat.ble (cnt 5) 5

private def roundOkH4 (u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (perm : ℕ → ℕ) (bon : ℕ → ℕ → ℕ) (t : ℕ) : Bool :=
  let c := perm t
  let b0 := bitAt a0 t; let b1 := bitAt a1 t; let b2 := bitAt a2 t
  let b3 := bitAt a3 t; let b4 := bitAt a4 t; let b5 := bitAt a5 t
  (!b0 || !bitAt u0 c) && (!b1 || !bitAt u1 c) && (!b2 || !bitAt u2 c) &&
  (!b3 || !bitAt u3 c) && (!b4 || !bitAt u4 c) && (!b5 || !bitAt u5 c) &&
  stairOk6 b0 b1 b2 b3 b4 b5
    (bs0 + fut6 a0 t + bon 0 c) (bs1 + fut6 a1 t + bon 1 c)
    (bs2 + fut6 a2 t + bon 2 c) (bs3 + fut6 a3 t + bon 3 c)
    (bs4 + fut6 a4 t + bon 4 c) (bs5 + fut6 a5 t + bon 5 c)

private def radOf (n : ℕ) : ℕ :=
  match n with | 1 => 6 | 2 => 15 | 3 => 20 | _ => 15

private def maskOf (n idx : ℕ) : ℕ :=
  match n with
  | 1 => pow2 idx
  | 2 => u2Of idx
  | 3 => match idx with
    | 0 => 7 | 1 => 11 | 2 => 13 | 3 => 14 | 4 => 19
    | 5 => 21 | 6 => 22 | 7 => 25 | 8 => 26 | 9 => 28
    | 10 => 35 | 11 => 37 | 12 => 38 | 13 => 41 | 14 => 42
    | 15 => 44 | 16 => 49 | 17 => 50 | 18 => 52 | _ => 56
  | _ => 63 - u2Of idx

private def unpackWit (n0 n1 n2 n3 n4 n5 code : ℕ) : ℕ :=
  let r0 := radOf n0; let a0 := maskOf n0 (code % r0); let c1 := code / r0
  let r1 := radOf n1; let a1 := maskOf n1 (c1 % r1); let c2 := c1 / r1
  let r2 := radOf n2; let a2 := maskOf n2 (c2 % r2); let c3 := c2 / r2
  let r3 := radOf n3; let a3 := maskOf n3 (c3 % r3); let c4 := c3 / r3
  let r4 := radOf n4; let a4 := maskOf n4 (c4 % r4); let c5 := c4 / r4
  let r5 := radOf n5; let a5 := maskOf n5 (c5 % r5); let pid := c5 / r5
  a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736

private def checkSchedH4 (u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (bon : ℕ → ℕ → ℕ) (wit : ℕ) : Bool :=
  let a0 := wit % 64; let a1 := (wit / 64) % 64; let a2 := (wit / 4096) % 64
  let a3 := (wit / 262144) % 64; let a4 := (wit / 16777216) % 64; let a5 := (wit / 1073741824) % 64
  let pid := wit / 68719476736
  let perm := perm720 pid
  Nat.blt pid 720 &&
  Nat.beq (pop6 a0) n0 && Nat.beq (pop6 a1) n1 && Nat.beq (pop6 a2) n2 &&
  Nat.beq (pop6 a3) n3 && Nat.beq (pop6 a4) n4 && Nat.beq (pop6 a5) n5 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 0 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 1 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 2 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 3 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 4 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 5

private def dSc (s : ℕ) : ℕ :=
  match s with | 0 => 65536 | 1 => 4681 | 2 => 4680 | 3 => 4672 | 4 => 4608 | 5 => 4096 | _ => 0

private def stairOk6Fast (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ) : Bool :=
  let acc := (if b0 then dSc s0 else 0) + (if b1 then dSc s1 else 0) + (if b2 then dSc s2 else 0) +
             (if b3 then dSc s3 else 0) + (if b4 then dSc s4 else 0) + (if b5 then dSc s5 else 0)
  Nat.blt acc 65536 && Nat.ble (acc % 8) 1 && Nat.ble ((acc / 8) % 8) 2 &&
  Nat.ble ((acc / 64) % 8) 3 && Nat.ble ((acc / 512) % 8) 4 && Nat.ble (acc / 4096) 5

private def roundOkH4Fast (u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (bon : ℕ → ℕ → ℕ) (t c : ℕ) : Bool :=
  let b0 := bitAt a0 t; let b1 := bitAt a1 t; let b2 := bitAt a2 t
  let b3 := bitAt a3 t; let b4 := bitAt a4 t; let b5 := bitAt a5 t
  (!b0 || !bitAt u0 c) && (!b1 || !bitAt u1 c) && (!b2 || !bitAt u2 c) &&
  (!b3 || !bitAt u3 c) && (!b4 || !bitAt u4 c) && (!b5 || !bitAt u5 c) &&
  stairOk6Fast b0 b1 b2 b3 b4 b5
    (bs0 + fut6 a0 t + bon 0 c) (bs1 + fut6 a1 t + bon 1 c)
    (bs2 + fut6 a2 t + bon 2 c) (bs3 + fut6 a3 t + bon 3 c)
    (bs4 + fut6 a4 t + bon 4 c) (bs5 + fut6 a5 t + bon 5 c)

private def checkSchedH4Code (u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (bon : ℕ → ℕ → ℕ) (code : ℕ) : Bool :=
  let r0 := radOf n0; let a0 := maskOf n0 (code % r0); let c1 := code / r0
  let r1 := radOf n1; let a1 := maskOf n1 (c1 % r1); let c2 := c1 / r1
  let r2 := radOf n2; let a2 := maskOf n2 (c2 % r2); let c3 := c2 / r2
  let r3 := radOf n3; let a3 := maskOf n3 (c3 % r3); let c4 := c3 / r3
  let r4 := radOf n4; let a4 := maskOf n4 (c4 % r4); let c5 := c4 / r4
  let r5 := radOf n5; let a5 := maskOf n5 (c5 % r5); let pid := c5 / r5
  let d0 := pid / 120; let q0 := pid % 120
  let p0 := pick6 d0 0 1 2 3 4 5
  let (w0, w1, w2, w3, w4) := rm6 d0 0 1 2 3 4 5
  let d1 := q0 / 24; let q1 := q0 % 24
  let p1 := pick6 d1 w0 w1 w2 w3 w4 0
  let (x0, x1, x2, x3, _) := rm6 d1 w0 w1 w2 w3 w4 0
  let d2 := q1 / 6; let q2 := q1 % 6
  let p2 := pick6 d2 x0 x1 x2 x3 0 0
  let (y0, y1, y2, _, _) := rm6 d2 x0 x1 x2 x3 0 0
  let d3 := q2 / 2; let q3 := q2 % 2
  let p3 := pick6 d3 y0 y1 y2 0 0 0
  let (z0, z1, _, _, _) := rm6 d3 y0 y1 y2 0 0 0
  let p4 := if Nat.beq q3 0 then z0 else z1
  let p5 := if Nat.beq q3 0 then z1 else z0
  Nat.blt pid 720 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 0 p0 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 1 p1 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 2 p2 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 3 p3 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 4 p4 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 5 p5

private def nonBits4 (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match k with
  | 0 => (2, 3, 4, 5) | 1 => (1, 3, 4, 5) | 2 => (0, 3, 4, 5)
  | 3 => (1, 2, 4, 5) | 4 => (0, 2, 4, 5) | 5 => (0, 1, 4, 5)
  | 6 => (1, 2, 3, 5) | 7 => (0, 2, 3, 5) | 8 => (0, 1, 3, 5)
  | 9 => (0, 1, 2, 5) | 10 => (1, 2, 3, 4) | 11 => (0, 2, 3, 4)
  | 12 => (0, 1, 3, 4) | 13 => (0, 1, 2, 4) | _ => (0, 1, 2, 3)

private def bon0 (_ _ : ℕ) : ℕ := 0

private def bon23 (c2 c3 i c : ℕ) : ℕ :=
  (if Nat.beq i 2 && Nat.beq c c2 then 1 else 0) +
  (if Nat.beq i 3 && Nat.beq c c3 then 1 else 0)

private def bonS1 (w ca cb i c : ℕ) : ℕ :=
  if Nat.beq i w then
    if Nat.beq ca cb then (if Nat.beq c ca then 2 else 0)
    else (if Nat.beq c ca || Nat.beq c cb then 1 else 0)
  else 0

private def bonS2 (w ca cb vB cB i c : ℕ) : ℕ :=
  bonS1 w ca cb i c + (if Nat.beq i vB && Nat.beq c cB then 1 else 0)

private def bonS3 (w cw vB cB vC cC i c : ℕ) : ℕ :=
  (if Nat.beq i w && Nat.beq c cw then 1 else 0) +
  (if Nat.beq i vB && Nat.beq c cB then 1 else 0) +
  (if Nat.beq i vC && Nat.beq c cC then 1 else 0)

private def chkR1One (u0 u1 u2 u3 u4 u5 d0 vs : ℕ) (bon : ℕ → ℕ → ℕ) (code : ℕ) : Bool :=
  let n0 := 6 - 2 * d0 - (if Nat.beq vs 0 then 1 else 0)
  let n1 := 2 - (if Nat.beq vs 1 then 1 else 0)
  let n2 := 2 - (if Nat.beq vs 2 then 1 else 0)
  let n3 := 2 - (if Nat.beq vs 3 then 1 else 0)
  let n4 := 2 - (if Nat.beq vs 4 then 1 else 0)
  let n5 := 2 - (if Nat.beq vs 5 then 1 else 0)
  let b0 := 1 + (if Nat.beq vs 0 then 1 else 0)
  let b1 := 1 + (if Nat.beq vs 1 then 1 else 0)
  let b2 := 1 + (if Nat.beq vs 2 then 1 else 0)
  let b3 := 1 + (if Nat.beq vs 3 then 1 else 0)
  let b4 := 1 + (if Nat.beq vs 4 then 1 else 0)
  let b5 := 1 + (if Nat.beq vs 5 then 1 else 0)
  checkSchedH4Code u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 b0 b1 b2 b3 b4 b5 bon code

private def chkR1Entry (u0 u1 u2 u3 u4 u5 d0 baseR1 : ℕ) (bon : ℕ → ℕ → ℕ) (raw : ℕ) : Bool :=
  let skip := raw % 6
  let r0 := raw / 6
  let (r1, ok0) := if Nat.beq skip 0 then (r0, true) else (r0 / baseR1, chkR1One u0 u1 u2 u3 u4 u5 d0 0 bon (r0 % baseR1))
  let (r2, ok1) := if Nat.beq skip 1 then (r1, true) else (r1 / baseR1, chkR1One u0 u1 u2 u3 u4 u5 d0 1 bon (r1 % baseR1))
  let (r3, ok2) := if Nat.beq skip 2 then (r2, true) else (r2 / baseR1, chkR1One u0 u1 u2 u3 u4 u5 d0 2 bon (r2 % baseR1))
  let (r4, ok3) := if Nat.beq skip 3 then (r3, true) else (r3 / baseR1, chkR1One u0 u1 u2 u3 u4 u5 d0 3 bon (r3 % baseR1))
  let (r5, ok4) := if Nat.beq skip 4 then (r4, true) else (r4 / baseR1, chkR1One u0 u1 u2 u3 u4 u5 d0 4 bon (r4 % baseR1))
  let ok5 := if Nat.beq skip 5 then true else chkR1One u0 u1 u2 u3 u4 u5 d0 5 bon (r5 % baseR1)
  Nat.blt skip 6 && ok0 && ok1 && ok2 && ok3 && ok4 && ok5

private def chkR2One (u0 u1 u2 u3 u4 u5 d0 w : ℕ) (bon : ℕ → ℕ → ℕ) (enc : ℕ) : Bool :=
  let vs := enc % 6
  let code := enc / 6
  let n0 := 7 - 2 * d0 - (if Nat.beq w 0 then 0 else if Nat.beq vs 0 then 2 else 1)
  let n1 := 3 - (if Nat.beq w 1 then 0 else if Nat.beq vs 1 then 2 else 1)
  let n2 := 3 - (if Nat.beq w 2 then 0 else if Nat.beq vs 2 then 2 else 1)
  let n3 := 3 - (if Nat.beq w 3 then 0 else if Nat.beq vs 3 then 2 else 1)
  let n4 := 3 - (if Nat.beq w 4 then 0 else if Nat.beq vs 4 then 2 else 1)
  let n5 := 3 - (if Nat.beq w 5 then 0 else if Nat.beq vs 5 then 2 else 1)
  let b0 := if Nat.beq w 0 then 0 else if Nat.beq vs 0 then 2 else 1
  let b1 := if Nat.beq w 1 then 0 else if Nat.beq vs 1 then 2 else 1
  let b2 := if Nat.beq w 2 then 0 else if Nat.beq vs 2 then 2 else 1
  let b3 := if Nat.beq w 3 then 0 else if Nat.beq vs 3 then 2 else 1
  let b4 := if Nat.beq w 4 then 0 else if Nat.beq vs 4 then 2 else 1
  let b5 := if Nat.beq w 5 then 0 else if Nat.beq vs 5 then 2 else 1
  Nat.blt vs 6 && !Nat.beq vs w &&
  checkSchedH4Code u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 b0 b1 b2 b3 b4 b5 bon code

private def chkR2Three (u0 u1 u2 u3 u4 u5 d0 w baseR2 : ℕ) (bon : ℕ → ℕ → ℕ) (raw : ℕ) : Bool :=
  let e0 := raw % baseR2; let r1 := raw / baseR2
  let e1 := r1 % baseR2; let e2 := r1 / baseR2
  let v0 := e0 % 6; let v1 := e1 % 6; let v2 := e2 % 6
  !Nat.beq v0 v1 && !Nat.beq v0 v2 && !Nat.beq v1 v2 &&
  chkR2One u0 u1 u2 u3 u4 u5 d0 w bon e0 &&
  chkR2One u0 u1 u2 u3 u4 u5 d0 w bon e1 &&
  chkR2One u0 u1 u2 u3 u4 u5 d0 w bon e2

private def chkPairs5 (c0 c1 c2 c3 : ℕ) (f : ℕ → ℕ → ℕ → Bool) (baseU raw : ℕ) : Bool :=
  let e0 := raw % baseU; let r1 := raw / baseU
  let e1 := r1 % baseU; let r2 := r1 / baseU
  let e2 := r2 % baseU; let r3 := r2 / baseU
  let e3 := r3 % baseU; let e4 := r3 / baseU
  f c0 c0 e0 && f c0 c1 e1 && f c0 c2 e2 && f c0 c3 e3 && f c1 c1 e4

private def chkPairs5Hi (_c0 c1 c2 c3 : ℕ) (f : ℕ → ℕ → ℕ → Bool) (baseU raw : ℕ) : Bool :=
  let e0 := raw % baseU; let r1 := raw / baseU
  let e1 := r1 % baseU; let r2 := r1 / baseU
  let e2 := r2 % baseU; let r3 := r2 / baseU
  let e3 := r3 % baseU; let e4 := r3 / baseU
  f c1 c2 e0 && f c1 c3 e1 && f c2 c2 e2 && f c2 c3 e3 && f c3 c3 e4

private def chkS3Row (uC baseU : ℕ) (f : ℕ → ℕ → Bool) (raw : ℕ) : Bool :=
  let (r1, ok0) := if bitAt uC 0 then (raw, true) else (raw / baseU, f 0 (raw % baseU))
  let (r2, ok1) := if bitAt uC 1 then (r1, true) else (r1 / baseU, f 1 (r1 % baseU))
  let (r3, ok2) := if bitAt uC 2 then (r2, true) else (r2 / baseU, f 2 (r2 % baseU))
  let (r4, ok3) := if bitAt uC 3 then (r3, true) else (r3 / baseU, f 3 (r3 % baseU))
  let (r5, ok4) := if bitAt uC 4 then (r4, true) else (r4 / baseU, f 4 (r4 % baseU))
  let ok5 := if bitAt uC 5 then true else f 5 (r5 % baseU)
  ok0 && ok1 && ok2 && ok3 && ok4 && ok5

private def chkR2Slot1 (u0 u1 u2 u3 u4 u5 k0 k1 k2 k3 k4 k5 d0 minW baseR2 baseR2_5 tid hdr : ℕ)
    (tS1 tS2 tS3 : WTree) : Bool :=
  let w := hdr % 6; let r1 := hdr / 6
  let mode := r1 % 3; let r2 := r1 / 3
  let vB := r2 % 6; let vC := r2 / 6
  let kw := pick6 w k0 k1 k2 k3 k4 k5
  let uw := pick6 w u0 u1 u2 u3 u4 u5
  let uB := pick6 vB u0 u1 u2 u3 u4 u5
  let uC := pick6 vC u0 u1 u2 u3 u4 u5
  let (c0, c1, c2, c3) := nonBits4 kw
  Nat.ble minW w && Nat.blt w 6 &&
  if Nat.beq mode 0 then
    let raw := tS1.get (tid * 6 + w)
    chkPairs5 c0 c1 c2 c3 (fun ca cb e => chkR2One u0 u1 u2 u3 u4 u5 d0 w (bonS1 w ca cb) e) baseR2 (raw % baseR2_5) &&
    chkPairs5Hi c0 c1 c2 c3 (fun ca cb e => chkR2One u0 u1 u2 u3 u4 u5 d0 w (bonS1 w ca cb) e) baseR2 (raw / baseR2_5)
  else if Nat.beq mode 1 then
    Nat.blt vB 6 && !Nat.beq vB w &&
    allLt 6 fun cB => skipIf (bitAt uB cB) (
      let raw := tS2.get ((tid * 6 + w) * 6 + cB)
      chkPairs5 c0 c1 c2 c3 (fun ca cb e => chkR2One u0 u1 u2 u3 u4 u5 d0 w (bonS2 w ca cb vB cB) e) baseR2 (raw % baseR2_5) &&
      chkPairs5Hi c0 c1 c2 c3 (fun ca cb e => chkR2One u0 u1 u2 u3 u4 u5 d0 w (bonS2 w ca cb vB cB) e) baseR2 (raw / baseR2_5))
  else
    Nat.beq mode 2 && Nat.blt vB 6 && Nat.blt vC 6 && !Nat.beq vB w && !Nat.beq vC w && !Nat.beq vB vC &&
    allLt 6 fun cw => skipIf (bitAt uw cw) (
      allLt 6 fun cB => skipIf (bitAt uB cB) (
        chkS3Row uC baseR2 (fun cC e => chkR2One u0 u1 u2 u3 u4 u5 d0 w (bonS3 w cw vB cB vC cC) e)
          (tS3.get (((tid * 6 + w) * 6 + cw) * 6 + cB))))

private def chkR2Slot3 (u0 u1 u2 u3 u4 u5 k0 k1 k2 k3 k4 k5 d0 baseR2 baseR2_3 tid hdr : ℕ)
    (tS1 tS2 tS3 : WTree) : Bool :=
  let w := hdr % 6; let r1 := hdr / 6
  let mode := r1 % 3; let r2 := r1 / 3
  let vB := r2 % 6; let vC := r2 / 6
  let kw := pick6 w k0 k1 k2 k3 k4 k5
  let uw := pick6 w u0 u1 u2 u3 u4 u5
  let uB := pick6 vB u0 u1 u2 u3 u4 u5
  let uC := pick6 vC u0 u1 u2 u3 u4 u5
  let (c0, c1, c2, c3) := nonBits4 kw
  Nat.blt w 6 &&
  if Nat.beq mode 0 then
    chkPairs5 c0 c1 c2 c3 (fun ca cb e => chkR2Three u0 u1 u2 u3 u4 u5 d0 w baseR2 (bonS1 w ca cb) e)
      baseR2_3 (tS1.get ((tid * 6 + w) * 2)) &&
    chkPairs5Hi c0 c1 c2 c3 (fun ca cb e => chkR2Three u0 u1 u2 u3 u4 u5 d0 w baseR2 (bonS1 w ca cb) e)
      baseR2_3 (tS1.get ((tid * 6 + w) * 2 + 1))
  else if Nat.beq mode 1 then
    Nat.blt vB 6 && !Nat.beq vB w &&
    allLt 6 fun cB => skipIf (bitAt uB cB) (
      chkPairs5 c0 c1 c2 c3 (fun ca cb e => chkR2Three u0 u1 u2 u3 u4 u5 d0 w baseR2 (bonS2 w ca cb vB cB) e)
        baseR2_3 (tS2.get (((tid * 6 + w) * 6 + cB) * 2)) &&
      chkPairs5Hi c0 c1 c2 c3 (fun ca cb e => chkR2Three u0 u1 u2 u3 u4 u5 d0 w baseR2 (bonS2 w ca cb vB cB) e)
        baseR2_3 (tS2.get (((tid * 6 + w) * 6 + cB) * 2 + 1)))
  else
    Nat.beq mode 2 && Nat.blt vB 6 && Nat.blt vC 6 && !Nat.beq vB w && !Nat.beq vC w && !Nat.beq vB vC &&
    allLt 6 fun cw => skipIf (bitAt uw cw) (
      allLt 6 fun cB => skipIf (bitAt uB cB) (
        chkS3Row uC baseR2_3 (fun cC e => chkR2Three u0 u1 u2 u3 u4 u5 d0 w baseR2 (bonS3 w cw vB cB vC cC) e)
          (tS3.get (((tid * 6 + w) * 6 + cw) * 6 + cB))))

set_option maxRecDepth 200000 in
private def T_R1 : WTree := N 2766794 (N 1743478 (N 1034518 (N 778259 (N 246374 (N 148499 (N 126883 (N 116969 (N 116099 (L 0x1565972d3d4ec7a9ea8fdd9413714390ab4ed6d2) (nl 116759 0x2f2dc5fe93dbbace1933cba2726a402b2f406e7e 0x2f2dc5fe93dbbace1933cba2726a402b2f3f9bb2)) (N 120329 (nl 119909 0x2f2dc5fe93dbbace1906ee1b7eec202f9cecd252 0x12c57756474b92316bcfd3ede1f6db37c4f5c3b2) (nl 121274 0x2dda7ad82873b7982f2e912eabbdc751a08c20d2 0x2dda7ad8327dd4d0c696310f0e630ef8547bd13e))) (N 133827 (N 130453 (nl 127093 0x124c4a363db73ede1784174af76251c4aa89c392 0x124c4a363db73ede17c7639561860a419cc0f152) (nl 131384 0x1553d1696796bd6ad56fd2040547f8740eba26d2 0x2dda7ad8327dd4d0c696310f0e9251d0be98a652)) (N 134774 (nl 134534 0x27aa886cc909107ef3dfc89c69d1b6ca196e9a12 0x2daa0264fff2c5f7bd5a7d391373e54ed63bef32) (nl 148274 0x2dda7ad8327dd4d0c696310f0e6643d13feab432 0x2dda7ad8327dd4d0c696310f0e6643d13fef1cf2)))) (N 228342 (N 221354 (N 217994 (L 0x2dda7ad8327dd4d0c696310f0e62bd93d97897b2) (nl 221144 0x2f42c6fd4bed09b549e7418ad543ea505a12d1b2 0x12c5775643589d3a8f449bfa00a50732bea414d2)) (N 222749 (nl 222299 0x27a74d31eef707a5be666a03a51625a68eb77ad2 0x2f42c6fd4c544bb7ad5a83704f4759157ea8a712) (nl 228118 0x2dda7ad8327dd4d0c696310f0e630ef856ba237e 0x124c4a363db73ede17c7639561860a419b56d372))) (N 232649 (N 231702 (nl 231478 0x3e47dfba0df225a07d3f9af5c8e4efbf51ff52 0x159c8616336753b063495fc4fb1950edf9cddb52) (nl 232409 0x27aa886ce9565fcc59d7d07b15eae5f06610c552 0x30142f6ebe6c37967e0a9bbf28eb5b1928680e12)) (N 235799 (nl 235769 0x2dda7ad8327dd4d0c696310f0e62eb2aba34e152 0x2daa0264ff79bf2c7a1d4c973c71a23546e50432) (nl 246149 0x2daa0264fff2c5f7bd5a7d391373e54ed8680e12 0x2dda7ad8327dd4d0c696310f0e62d86e0ece6c12))))) (N 384509 (N 279899 (N 278518 (N 271754 (L 0x2dda7ad8327dd4d0c696310f0e62d86e0ece6c12) (nl 272699 0x12dc15f265f1a28f60db76d9e838921bdf780c12 0x12dc15f26ffbbfc7f3798fa746e17dbc73950832)) (N 278952 (nl 278728 0x20ac02601141f81b5a572c30e713ca85a340052 0x124c4a363fdd541d5142e318674860d9ab0e1272) (nl 279659 0x3e47df9af8b8adb4fb2a49b76b54919606b672 0x124c4a363db73ede1be865224829e1148cb38332))) (N 286199 (N 282809 (nl 282326 0x124c4a363db73ede1be8652249e0264df97cc592 0x2dda7ad8324ad6448071c2f545377e985cc7a692) (nl 286169 0x12c57756474b92316bcfd3ede3b47a049e32b732 0x12c5775646d28b6627ea5d94e8b5c6a91f1e5d12)) (N 293624 (nl 293399 0x12c57756474b92316bcfd3ede3b47a049e32b732 0x124c4a363db73ede1be8652249e013914dfe6c12) (nl 384283 0x124c4a363db73ede1be8652249e013914dfe6c12 0x132c3d30bafffa6169d496a25ebfa1eb6a736852)))) (N 445259 (N 398024 (N 387659 (nl 387643 0x33ce11ca0912fc9a2dbd4de568252f338cc4b732 0x132c3d30a78231c19988bf7e6e7a4b727e5a4752) (nl 398009 0x132c3d30b1e7eabf5e295bd057969f2cb3818e12 0x12521f2a41efd05e427dbddbacb8cf200aeaac12)) (N 438043 (nl 434683 0x12521f2a41efd05e41e0b68358bd0c620a31ac12 0x163bd8771741be5659dbc4ef59593a634f00bd92) (nl 438059 0x44fade22b8fb08512aea9983f66f94e5a0031d12 0x2e9209729c02933d569d5bf0870fb4ebcc5e7732))) (N 495659 (N 488667 (nl 445274 0x2de863df69d0bfbd8b5774c0b0c44663366bec12 0x2de863df69d0bfbd8ae74aef5035046dc830ec12) (nl 488669 0x52ae0e1fe330bc3edfe91c6455f2e1fc363747b2 0x2e9209729c5f0b7c9547a2c37e3ea03f99531d12)) (N 600524 (nl 495674 0x13345143e3b49ad046fdf92635082feee36c1f52 0x13345143e3b49ad046fdf92635082feee36c1f52) (nl 777599 0x31b2b939b4982ab8e84a5384bbf8fe2f7ea93f4 0x13ae21ddcc7f32e2261190e19c737788cf9a4f32)))))) (N 893187 (N 840134 (N 825509 (N 788593 (N 778469 (L 0x125ad6b76ab1caf2e9c30573c4c33872210c4866) (nl 788383 0x125ad6b76ab1caf2e99627ecd04e63ac8b51ebc6 0x159c880e7be2edf9fd787c313a01c8744b7854c6)) (N 818984 (nl 791967 0x4491db21581e26c95da07f4f3b7a026a245376c6 0x525d47581aa56d2e64ae79793efd2950962ebdc6) (nl 824849 0xc44be2318d3cb7607919d529ff35c0ed75430c6 0x2f2dc7f6cb4072b8fd8f058f086756c5ffcfd072))) (N 830024 (N 828659 (nl 825719 0x2f2dc7f6cb4072b8fd8f058f08688385219e0ec6 0x2f2dc7f6cb4072b8fd62280814f333230f0ed3e6) (nl 829079 0x12c5794e7eb04a1c502b0dda79a4daf33d2ca1a6 0x2dda7cd05fd86f831389cb1b434888a7184feec6)) (N 835843 (nl 835633 0x2dda7cd069e28cbbaaf16afba461525247312b32 0x124c4c2e751bf6c8fbdf51378d6a040b163626c6) (nl 839203 0x124c4c2e751bf6c8fc229d81f700239d0d16b2e6 0x1553d3619efb7555b9cb0bf09b4faaba79bbcfc6)))) (N 872969 (N 857024 (N 843284 (nl 842577 0x2dda7cd069e28cbbaaf16afba49a0417299a4f46 0x27aa8a65006dc869d83b0288ffd8c9bd931bacc6) (nl 843524 0x2daa045d37577de2a1b5b725a97228a8c8f14926 0x2dda7cd069e28cbbaaf16afba46df617aba5c126)) (N 872099 (nl 857249 0x2dda7cd069e28cbbaaf16afba46df617abaa29e6 0x2dda7cd069e28cbbaaf16afba46a6fda4533a4a6) (nl 872759 0x2daa045d36de77175db87c346ee195797cc30372 0x2daa045d36de77175db87c346eec2831af07aae6))) (N 882883 (N 879689 (nl 879059 0x2daa045d36de77175da20d70f524489a659aac06 0x2dda7cd069af8e2f5eb2f85ab510e4f9d4f590a6) (nl 880649 0x2f46043064f57c1770312fc07e9286db98a8a1c6 0x2dda7cd069e28cbbaaf16afba46ac13ec036de32)) (N 889813 (nl 883093 0x124c4c2e751bf6c8fbdf51378d696dab852337e6 0x124c4c2e751bf6c8fc229d81f78dbc8807128b06) (nl 890759 0x1553d3619efb7555b9cb0bf09bd3d4b8fc24afc6 0x2dda7cd069e28cbbaaf16afba49a04172a53b346))))) (N 954899 (N 936868 (N 929894 (N 893909 (L 0x27aa8a65006dc869d83b0288ffd969108b5792e6) (nl 926744 0x2daa045d37577de2a1b5b725a97b979541f6fc26 0x2dbd67be7e50e74f407779e60b955005e7513666)) (N 931049 (nl 930104 0x9a61e5f6527845ab709a3a73a177c73efc16c6 0x2dbd67be6d95614646190f1ad8a2383e6293dac6) (nl 931499 0x2dbd67be7e50e74f3fcf73fde1c551f070f757e6 0x2dbd67be7e50e74f3fcf73fde1c551f070fc8652))) (N 941159 (N 940228 (nl 937092 0x124c4c2e751bf6c8fc229d81f700239d12738b06 0x3e49d7f16882c24b5fc862be043eb6c8de3906) (nl 940452 0x159c880e6acc0b9b47a499b19121033466299606 0x27aa8a6520b0f06904ba5942de263fb76f9b7546)) (N 944519 (nl 941399 0x2e8ed02ff0da3c7ea94a7dca1aa5fcd8c3d6bee6 0x2dda7cd069e28cbbaaf16afba46a9d7125ef1c46) (nl 944549 0x2daa045d36de77175e7846b4d9a7a0267835f506 0x2daa045d37577de2a1b5b725a97228a8cbd6bee6)))) (N 991062 (N 981674 (N 980294 (nl 955124 0x2dda7cd069e28cbbaaf16afba4611bc80230cee6 0x2dda7cd069e28cbbaaf16afba4611bc80230cee6) (nl 980714 0x2dda7cd0697b4ab94b724d1c1f7bb18af0fc73c6 0x2f42c8f583b903a291b5bd5ce54f0b5bead3fbc6)) (N 984342 (nl 984118 0x2f42c8f583b903a291b5bd5ce54f0b5bea63b406 0x124c4c2e751bf6c8fc229d81f78dbc880c6f6326) (nl 990838 0x3e49d7f172aa1084d879878bd097362b0dd126 0x159c880e6acc0b9b47a499b1912103346635f126))) (N 1031114 (N 995144 (nl 991784 0x27aa8a6520bb17b73e330a67abf29836d1cbd246 0x30143166f5d0ef816265d5abbef30d5f94231b06) (nl 1030904 0x2daa045d36de77175e788683d279547bb2a01126 0x2df11b6c925fbbc5dfca40cf6f01d82483ae6206)) (N 1032074 (nl 1031849 0x2f5ca2cc8da5a9adf0d84e63d7c82a115a9230a6 0x2df11b6c925fbbc5e65cb41419fb877e8394d526) (nl 1032749 0x12dc17eaa76077b2d7d4c993dce93002df501526 0x2df11b6c9292ba52329b26b5095563c36f353072))))))) (N 1538774 (N 1193833 (N 1045799 (N 1039034 (N 1035659 (N 1034728 (L 0x86fe84a42060a44ebacbf36a34655b9acb8e46) (nl 1034952 0x124c4c2e6f2018297e735128e52abd159ed61a46 0x3e49d7d253ebbf4373e84f0a18abe7a3116286)) (N 1038088 (nl 1035899 0x2daa045d36de77175db87c346ede6f1161ad3626 0x2daa045d36de77175db87c346ee29e6b04b55286) (nl 1038312 0xab0d2631b17671f4276e82389e1525080262846 0x1a9d137ccb150ea22dcd1633502ba57d0d6a766))) (N 1042649 (N 1041959 (nl 1041686 0x124c4c2e751bf6c900439f0ede31935af86e9026 0x2f46043064f57c1770312fc080e5eed9f6aaba46) (nl 1042184 0x2dda7cd069af8e2f5eb2f85ab52796fea8cdc426 0x12c5794e7eb04a1c502b0dda79bc2c4b09edc426)) (N 1045349 (nl 1045319 0x2dda7cd069e28cbbaaf16afba46a9d712607d286 0x2dda7cd069730ac9bcc03d2e389a8a4e2d97e006) (nl 1045544 0x2dda7cd069af8e2f5eb2f85ab52796fea8cdc426 0x12c5794e7e3743510c4597817ebd78ef8ad96a06)))) (N 1093033 (N 1049624 (N 1046024 (L 0x2daa045d37577de2a1b5b725a97b9795443bc426) (nl 1049399 0x2dda7cd069e28cbbaaf16afba46a9d71260728b2 0x2daa045d36de77175db87c346eebf1a76a66b906)) (N 1059749 (nl 1056149 0x2daa045d36de77175db87c346eebf1a76a66b906 0x2dda7cd069e28cbbaaf16afba46a8ab47a897906) (nl 1063124 0x2dda7cd069e28cbbaaf16afba46a720034fd0f72 1))) (N 1106759 (N 1096393 (nl 1093259 0x132c3f28f2640fd76a98457ca7ea989f0f8da346 0x33cc7624cfd8d5d5bf2b3f26aae7d3f9bf032906) (nl 1096409 0x132c3f28dee6e9ac7de3f96b0481fdb8ea148246 0x2e8ed02ff1ed0a63f32b4959f9b923625083fee6)) (N 1143658 (nl 1106774 0x2db4b2298cf3a4a57ccd61eb2564fedfb78ccee6 0x2db4b2298cf3a4a57c46c9564b1f7c860012cee6) (nl 1147018 0x132c3f28f264b24c4e2fd08ef4c75431d62e7546 0x132c3f28dee6e9ac7de3f96b0481fdb8ea155446))))) (N 1248042 (N 1197884 (N 1197193 (N 1194058 (L 0x163bda6f4ea676413e20901875a1dcabf1547d66) (nl 1194509 0x163bda6f4ea676413e36fedbef60eca9babbca86 0x340029d2e41aa8d8b2108be8cc455ed73151d626)) (N 1197418 (nl 1197209 0x4e01e1463ec5d6712c1211c1ae2af8911fbe2a06 0x2e920b6ad3674b283af895dd1d17673238198426) (nl 1197659 0x44fae01af05fc03c0f45d3708c77472c0bbe2a06 0x2e920b6ad3674b283af895dd1d17673238198426))) (N 1211399 (N 1201274 (nl 1201259 0x340029d2e41aa8d8b1977d581081c86ecd2a6b86 0x2de865d7a13577a86fb2aead46cbf8a9a226f906) (nl 1208009 0x2de865d7a13577a86f4284dbe63cb6b433ebf906 0x2de865d7a13577a86fb2aead46cbf8a9a226f906)) (N 1247817 (nl 1211624 0x32ecddc45cbda7ac4206dc365a580a9928e029e6 0x3273b0a45e5b6a8d4e75aa05d347fd485989a4a6) (nl 1247819 0x52ae10181a957429c4445650ebfa9442a1e6cb86 0x2e920b6ad3cd4840d3b8c76969084fb56bcca006)))) (N 1309274 (N 1251674 (N 1248284 (nl 1248269 0x52ae10181a957429c4445650ebfa9442a1f254a6 0x2e920b6ad3c3c3677dd4760f67f77dca00f8e846) (nl 1251659 0x2e920b6ad3674b283af895dd1d17673238198426 0x2e920b6ad21c2ba00f7fb72ee94d1838766e24e6)) (N 1258649 (nl 1258409 0x2e920b6ad21c2ba00f7fb72ee94d1838766e24e6 0x2e8ed02ff0dfb32b311c096391115176b06900e6) (nl 1258874 0x2de865d7a13577a86f4284dbe63cb6b433ebf906 0x2de865d7a13577a86f395bbec99573c624bf7906))) (N 1534259 (N 1527734 (nl 1413899 0x7ab5130ec53e266c680669c39f50d8db435ac7c 0x7d07a560a99e42737d75342388015e4bc81b8d4) (nl 1533599 0x125ad8afa21682ddce1e3f605acaeab88c7b32ba 0x125ad8afa21682ddc9cadff455c41c76fa259c26)) (N 1537409 (nl 1534469 0x125ad8afa21682ddce1e3f605acaeab88b60f59a 0x125ad8afa21682ddcdf161d9665615f2f59b0fda) (nl 1537829 0x12c57b46aae209ee77a65c0956dc72fe6e5c915a 0x125ad8afa33f5dbdf3968b3db1f4a25d9ec6f0ba)))))) (N 1652561 (N 1595203 (N 1552274 (N 1547953 (N 1544383 (L 0x125ad8afa21682ddce1e3f605acaeab88c782d26) (nl 1544593 0x124c4e26ac80aeb3e03a8b242371b6518137cfba 0x124c4e26ac80aeb3e10d59518bb076cd97ec9ada)) (N 1551327 (nl 1548884 0x1553d559d6602d409e2645dd2eb897a3229b03ba 0x2dda7ec8a14744a68f4ca4e83aa1b65d95f609fa) (nl 1552034 0x525d495032f77574e4da43f99f612a9ada1c2cba 0x2daa06556ebc35cd8610f1123eec42043b69d4da))) (N 1584659 (N 1565999 (nl 1565774 0x2dda7ec8a14744a68f4ca4e83a75a85e1760ce1a 0x2dda7ec8a14744a68f4ca4e83a75a85e176536da) (nl 1583999 0x2dda7ec8a14744a68f4ca4e83a722220b0eeb19a 0x478cddcca5a4dae8569483384a31485e5d1dd66)) (N 1586024 (nl 1585079 0x20ac4166c61b9cd3aef83ca6e9b255e104e57ba 0xc44c01b4dc1ff2504d25449ee892ae77e91a4da) (nl 1594783 0x2f2dc9ef02a52aa3e1ea3f7b9e7035cb8dac3826 0x20ac4166fdd8f577e5be69c3e0ae951ccac73ba)))) (N 1635059 (N 1631249 (N 1601951 (nl 1596134 0x124c4e26a68e54edba17f3345e3682b6c0a73fda 0x124c4e26ac80aeb3e49ed8fb761e5b214372603a) (nl 1602434 0x2dda7ec8a114461a43234b35fff4971b71b6f9ba 0x12c57b46b6150207348647c70fba6fa4fa5e561a)) (N 1632329 (nl 1631909 0x47a6b7a493406dcb6eeeb8e46328f806b3f1066 0x87007ce644bff8b2000fc7e102971f67e56fda) (nl 1633274 0x2daa06555d87a8f94c4ec99a5f4d946b66ffccfa 0x2daa06556e432f024213b62104f3da781bcf2b26))) (N 1642453 (N 1636649 (nl 1635689 0x20ac4167aa6bb9a51c02a5f02790dc30ffe2d9a 0x2f2dc9eef1e9a49aec2552f4fa5fdca6d85a743a) (nl 1642033 0x2f2dc9ef02a52aa3e1ea3f7b9e79a4b806b1eb26 0x87007cdb85188f331605e00452ba03ab3204da)) (N 1645813 (nl 1643384 0x124c4e26a684d01462ce8b157b326f5c050f57fa 0x2daa06556e432f024213b621051920f7e3a9443a) (nl 1646759 0xab0d45b527c1f0a26d222101fe90496e7bc8b3a 0x124c4e26ac80aeb3e49ed8fb761e5b21442bc43a))))) (N 1697399 (N 1687049 (N 1653524 (N 1652834 (L 0x2f4606289c5a3402548c69ad16eda12062659fda) (nl 1653059 0x2dda7ec8a114461a430e32474b2f49451244091a 0x12c57b46b6150207348647c70fc3de917364091a)) (N 1685894 (nl 1667024 0x2dda7ec8a14744a68f4ca4e83a75a85e1760ce1a 0x2dda7ec8a14744a68f4ca4e83a75a85e176536da) (nl 1686104 0x9a63de2db730308fcbd42709a92a0daa4ab45a 0x2dbd69b6a4fa19312a7449076ea9ea84ca814bfa))) (N 1696018 (N 1689254 (nl 1687499 0x2dbd69b6b5b59f3a242aadea77cd0436dcb264da 0x2dbd69b6b5b59f3a242aadea77cd0436dcb79346) (nl 1690199 0x9a63de1cfbaa27980df2a04924091a92ebf7ba 0x9a63de2db730308fcbd42709a92a0daa47a0da)) (N 1696452 (nl 1696228 0x20ac4166fdd8f577e5be69c3a80a1352c1c0a1a 0x124c4e26a77b0f6dac9605715770f1891e3bd0fa) (nl 1697159 0x3e4bd00aaee303702fb05fe1886a0e20a23a1a 0x124c4e26ac80aeb3e49ed8fb75e1ec94b5920bda)))) (N 1736714 (N 1703699 (N 1700309 (nl 1699826 0x124c4e26ac80aeb3e49ed8fb75ef8adad0da293a 0x2dda7ec8b055dfd1880b947b2d9f92aba6d1c23a) (nl 1703669 0x12c57b46b6150207348647c70fba6fa4fd43cbda 0x12c57b46b59bfb3bf0a0d16e166b78ab0256e3fa)) (N 1711124 (nl 1710899 0x12c57b46b6150207348647c70fba6fa4fd43cbda 0x124c4e26ac80aeb3e49ed8fb75e60931ad1bdbda) (nl 1736294 0x124c4e26ac80aeb3e49ed8fb75e60931ad1bdbda 0x21fc51532b80a818694a1d44de536f51f90f59a))) (N 1740599 (N 1739654 (nl 1737674 0x2f42caeda9faf38220f9ca6a45cc05d8e4d45a1a 0x2f42caedbab6798b16beb6f0e9e5cdea16456a1a) (nl 1739864 0x2dda7ec890247c9b3376273d666fec66301514ba 0x21fc515331f4c83df11229dc71f475a052936ba)) (N 1741499 (nl 1740824 0x2dda7ec8a0e002a42fcd8708b58363d15c4738fa 0x12c57b46b6150207348647c70e063fc49e3278fa) (nl 1743268 0x2dda7ec8a14744a68f4ca4e83a7273852e303d66 0x87007cdb85188f331605e0003c17a20104e63a)))))))) (N 2391479 (N 1970774 (N 1804904 (N 1754774 (N 1750436 (N 1744649 (N 1743702 (L 0x124c4e26a684d01462ce8b157b326f5c0503e91a) (nl 1744409 0x3e4bd009b8a3aa27cf223ba0205e2e087b163a 0x2daa06556e432f024213b62104e62157cd5be7fa)) (N 1747062 (nl 1746838 0x2daa06556e432f024213b62104ea50b170587b3a 0xab0d45b527c1f0a26d222101fe90496e6526d5a) (nl 1747784 0x1a9d330041608d507380b4fcb0a6c9e363ed15a 0x124c4e26ac80aeb3e49ed8fb743945a163579d1a))) (N 1754069 (N 1750934 (nl 1750709 0x2f4606289c5a3402548c69ad16eda1206289df3a 0x2dda7ec8a114461a430e32474b2f4945147027fa) (nl 1751399 0x12c57b46b6150207348647c70fc3de91759027fa 0x2dda7ec8a14744a68f4ca4e83a724fb791aafb3a)) (N 1754294 (nl 1754099 0x2dda7ec8a0d7c2b4a11b771acea23c9495b67c1a 0x2dda7ec8a114461a430e32474b2f4945147027fa) (nl 1754549 0x12c57b46b59bfb3bf0a0d16e14c52b35f521bc1a 0x2daa06556ebc35cd8610f1123f8349dbafde27fa)))) (N 1794326 (N 1764899 (N 1758149 (L 0x2dda7ec8a14744a68f4ca4e83a724fb791c235a6) (nl 1758374 0x2daa06556e432f024213b62104f3a3edd621c5fa 0x2daa06556e432f024213b62104f3a3edd621c5fa)) (N 1771874 (nl 1768499 0x2dda7ec8a14744a68f4ca4e83a723cfae64485fa 0x2dda7ec8a14744a68f4ca4e83a722446a0b81c66) (nl 1793878 1 0x87007cd58939efb5a8affc93bd30f4f6419b3a))) (N 1797959 (N 1797238 (nl 1794809 0x2daa06557dcc15e23ffd3678db333ac593106f7a 0x87007ce644bff8b2000fc7e2ad69fa2029431a) (nl 1797686 0x20ac416692c2687196c26b14f1ac56dbcc81a3a 0x2f2dc9ef116f0279a41a683b7d4da7d7b214b45a)) (N 1798649 (nl 1798184 0x3e4bd01a7dae8c7a08fdee30c4055b913b9d1a 0x13345534473fe5c4c64d6fd5b91801babddb9d1a) (nl 1804679 0x124c4e26ac80aeb3e49ed8fb75ef8adad0f2df7a 0x2dda7ec8a114461a3c7bbf02a3081916202decfa))))) (N 1903259 (N 1852183 (N 1812149 (N 1804949 (L 0x12c57b46ac0ae4cea1e82ef9af5d54240a5936fa) (nl 1805399 0x12c57b46b6150207348647c70fc3de9175a8d11a 0x2dda7ec8a14744a68f4ca4e83a724fb791c235a6)) (N 1849033 (nl 1819124 0x124c4e26ac80aeb3e49ed8fb75ef781e257485fa 0x2dda7ec8a14744a68f4ca4e83a722446a0b81c66) (nl 1849259 0xf29f2fac4c412e59d87a8664ee5ddb5f86033a 0x33cc781d073d8dc0a386791340eeefe099ab39fa))) (N 1862774 (N 1855559 (nl 1855543 0x132c412129c8c7c24ef37f693df24ae57b48b03a 0x132c4121164ba1975f761bd3a366448d190823fa) (nl 1862759 0x2e8ed2282951c24ed78683468fc0d5a8bc3f0bda 0x2db4b421c4585c9061289bd7bb6cb1262347dbda)) (N 1902583 (nl 1899658 0x2db4b421c4585c9060a20342e1272ecc6bcddbda 0x2780066adae5ed823713fcc85cc720d0c12a03a) (nl 1902808 0x132c412129c96a37328b0a7b8acf067841e9823a 0x132c412129c96a37328b0a7b8acf06784130f03a)))) (N 1916759 (N 1906409 (N 1905959 (nl 1905943 0x33ce15ba77dc6c6ff673c1be943493c0643ad11a 0x132c412112bfeea2e238634d13e1fdcf55a03c1a) (nl 1906168 0x132c412120b15a9526dfcfa983a603b98af7a7fa 0x132c4121164ba19761754e785322ab1eb2f93c1a)) (N 1910009 (nl 1906634 0x132c412120b15a9526dfcfa983a603b98af7a7fa 0x33ce15ba77dc6c6ff5fc48d19881512151a5787a) (nl 1910024 0x1252231ab0b940340b3431b4d8c833ace260c5fa 0x1252231ab0b940340a972a5c84cc70eee1a7c5fa))) (N 1956778 (N 1920374 (nl 1920149 0x1252231ab0b940340b3431b4d8c833ace260c5fa 0x32eb421f2384235cb7245cf123bdff1fbc9b36da) (nl 1956553 0x32419c8bf21d2e2492da757f5b4785fade04b19a 0x1637038f204d5639476f31973efb4721637936fa)) (N 1957259 (nl 1956809 0x1637038f204d5639476f31973efb4721637936fa 0x2e920d630acc03131f53cfc9b31f1978a3d4911a) (nl 1964009 0x34002bcb1b7f60c395f2b744a6897ab538e5787a 0x2de867cfd89a2f93540de899dcd3aaf00de205fa)))))) (N 2308274 (N 2065274 (N 2010809 (N 2007402 (N 2007177 (L 0x32ecdfbc94225f9726621622f05fbcdf949b36da) (nl 2007179 0x52ae1210522d2aa0f5247a705ebb27191abdc07a 0x2e920d630b32002bb8140155ff1001fbd787acfa)) (N 2007434 (nl 2007419 0x52ae12105223a5c792fb962fc92d966393e5539a 0x2e920d630b287b525dfe169caa4e04cc70c936fa) (nl 2007659 0x2e920d630acc03131f53cfc9b31f1978a3d4911a 0x2e920d630acc03131f53cfc9b31f1978a3d4911a))) (N 2014874 (N 2014409 (nl 2010824 0x2e920d630980e38af3daf11b7f54ca7ee22931da 0x2e920d630980e38af3daf11b7f54ca7ee22931da) (nl 2014649 0x13345534527e0aa60fb46cff6117947bbae2393a 0x2de867cfd89a2f93539dbec87c4468fa9fa705fa)) (N 2021399 (nl 2018024 0x2de867cfd89a2f93539495ab5f9d260c907a85fa 0x2de867cfd89a2f93539dbec87c4468fa9fa705fa) (nl 2021624 0x32ecdfbc94225f9726621622f05fc0d6418bd432 0x3273b29c95c0227832d0e3f2694fb38572379d92)))) (N 2296979 (N 2286884 (N 2173274 (nl 2122649 0x7ab532923b89a51aadba088cffcbfd41ff0b988 0x7d07c4e41fe9c121c328d2ece87c82b283cc5e0) (nl 2286224 0x7d07c4e41fe9c121c328d2ece87c82b283cc5e0 0x1252231ab0b940340abb5c43ccdb44cbede55f92)) (N 2293619 (nl 2287094 0x1252231ab0b940340abb5c43ccdb44cbede48c5a 0x1252231ab0b940340729f5844e1c53badd36d2fa) (nl 2296769 0x2f2d286d349b52c7d9847768944b9234ff9b12da 0x12c4d9c4eebc92fb9200ab762b8aa08d8163f7ba))) (N 2303967 (N 2298374 (nl 2297924 0x159be884e4e271b31d50706e2669cb43074777ba 0x132c41211f612765dec25d012966851009d354da) (nl 2303743 0x2dd9dd46e3045b696a1417202b645cd152b9b4b2 0x124baca4ee3dc576bbd4e473e709a7ff7fda12da)) (N 2307327 (nl 2307103 0x3daa4e6a922e5a35391a940acfff191836ceba 0x159be884e4e271b31d50706e2669cb43074777ba) (nl 2308034 0x525d495052502d5835092b8fa10dcc3878ffacba 0x132c41211f612765dec25d012966851009d354da))))) (N 2354143 (N 2337704 (N 2321774 (N 2311394 (L 0x2dd9dd46e3045b696a1417202bfe9798d7937f3a) (nl 2311424 0x132c4121164ba197623f33579a89afff573fc6fa 0x132c41211f612765dec25d012966851009d354da)) (N 2336624 (nl 2321999 0x1252231ab0b940340abb5c43ccdb44cbef592cda 0x1252231ab0b940340abb5c43ccdb44cbef592cda) (nl 2337284 0x335095b10752a820602b1be0cf00ac6750784ba 0x335095b10752a82075c13a3c0b653d3c20b84ba))) (N 2345174 (N 2344019 (nl 2338649 0xc3c0a865b828c4ef3711944eefceec453f63fda 0xc3c0a865edb40b72889f422a80b6868a473353a) (nl 2344229 0x20a2294aca70b0c822fb5896fb7faaf1d1e6fda 0x2791aea1e05394846b6ed3443f9518ca468b26ba)) (N 2347379 (nl 2345624 0x2f2d286d44624166bcb1b1b38ff4d1df10af161a 0x2f2d286d44624166bcb1b1b38f6b8e042e3318b2) (nl 2348324 0x12c4d9c4edc7fb9179788e086802f0a636ff42ba 0x12c4d9c4f7d218ca0f4db9ff01435edfbcd01f92)))) (N 2361824 (N 2355524 (N 2354577 (nl 2354353 0x20a2294b19aa61a592358d42c09906fee8e6fda 0x124baca4e84b6bb094df656c4fbf71f1830e36ba) (nl 2355284 0x3daa4e4b7f3f465879105ad9d6ea7685749fda 0x124baca4ee3dc576bf664b33676adbcf751f161a)) (N 2358434 (nl 2357951 0x124baca4ee3dc576bf664b3367699d2984bf3b3a 0x2dd9dd46e2d15cdd1deabd6df17d8656342979ba) (nl 2361794 0x12c4d9c4f7d218ca0f4db9ff01435edfbc73c83a 0x12c4d9c4f75911fecb6843a607f467e5c4c6363a))) (N 2387684 (N 2369249 (nl 2369024 0x12c4d9c4f7d218ca0f4db9ff01435edfbcd0d61a 0x124baca4ee3dc576bf664b33676ef86c6f8e5bda) (nl 2387024 0x124baca4ee3dc576bf664b33676ef86c6f8e5bda 0x34ee3321deec86bb61e14277aab7f6b297473ba)) (N 2389274 (nl 2388314 0x34ee3321deec86bb61e14277aab7f6b297473ba 0x155ce588b4098c058d94a94e0986b22a0351e9fa) (nl 2391269 0x155ce588babaf4d5efe36e50b1910230e428e83a 0x865efb2801d6bb8cc781ffd1c4c5a257674bfa))))))) (N 2554199 (N 2426624 (N 2402774 (N 2397989 (N 2394419 (N 2392424 (L 0x2da964d39f44bfbc27163bd252a494e6ded802da) (nl 2392874 0x2da964d3b00045c51cdb2858f66f10928da2491a 0x2da964d3b00045c51cdb2858f5e5c3c4435cb3d2)) (N 2395799 (nl 2394839 0x20a2294bc63d25d2c879c96f2e6cd10b39de79a 0x2f2d286d33a6bb5dc6ecc52ceacd9bf47a3b5dda) (nl 2397779 0x2f2d286d44624166bcb1b1b38f6b8e042c01d81a 0x2dd9dd46e2d15cdd1743313a94910850e07bf1ba))) (N 2401393 (N 2398949 (nl 2398724 0x2f4564a6de174ac528513ecefbcadc42304a31ba 0x2dd9dd46e2d15cdd1dd5a47f3cb8387fd4b5d292) (nl 2399624 0x12c4d9c4f7d218ca0f4db9ff014ccdcc35d5d292 0x2dd9dd46e3045b696a1417202b645cd1537f73d2)) (N 2401827 (nl 2401603 0x865efb1d422f520ddd7817f1c506dcc3774bfa 0x124baca4e841e6d73d95fd4d6cbb5e96c7764eda) (nl 2402534 0x3daa4e4b75ba6d0296947391a94d68caed7bfa 0x2da964d3b00045c51cdb2858f66f10928da2491a)))) (N 2412194 (N 2408561 (N 2405187 (nl 2404963 0x2da964d3b00045c51cdb2858f66d3299a512e33a 0xab032d9943935cd019994481171f3d1aa2f0b3a) (nl 2405909 0x1a931ae45d31f97e1ff7d87bc935bd8fed6ad5a 0x124baca4ee3dc576bf664b3365c234dc2457551a)) (N 2409059 (nl 2408834 0x2f4564a6de174ac52f53dbe50876905b24d81fda 0x2dd9dd46e2d15cdd1dd5a47f3cb8387fd3a0e93a) (nl 2409524 0x12c4d9c4f7d218ca0f4db9ff014ccdcc35d5c43a 0x2dd9dd46e3045b696a1417202bfe9798d795233a))) (N 2412899 (N 2412419 (nl 2412224 0x2dd9dd46e294d9777be2e952c02b2bcf5826933a 0x2dd9dd46e2d15cdd1dd5a47f3cb8387fd4b6891a) (nl 2412674 0x12c4d9c4f75911fecb6843a6064e1a70b89b251a 0x2da964d3b0794c9060d8634a310c39167024891a)) (N 2416499 (nl 2416274 0x2dd9dd46e3045b696a1417202bfe9798d9d34e1a 0x2da964d3b00045c51cdb2858f67c9328989445fa) (nl 2423024 0x2da964d3b00045c51cdb2858f67c9328989445fa 0x2dd9dd46e3045b696a1417202bfb2c35a8b705fa))))) (N 2506212 (N 2459669 (N 2455602 (N 2429999 (L 0x2dd9dd46e3045b696a1417202bfb115b7361319a) (nl 2455392 1 0x514e502d4a103f2d41132d7c91d1248dd27f5fa)) (N 2456549 (nl 2456519 0x5231a9b5533d5aa47e60408cd326b8d2e411f0fa 0xf29f2f91a692c675f019e21b0dbcca023101fa) (nl 2458976 0xf29f2f9df3df09e20da9fbf35a9eea4cff4bda 0x5581e595670bc72084152a17ded99d75562f273a))) (N 2502642 (N 2470049 (nl 2459699 0x2e8ed22829eabdf3b5828a5dc20eab80744923fa 0x2e8ed228248a7697ab12de550c13ccf4067f0bda) (nl 2500874 0xf29f2fa1700b38e32034d784450d632b0ed5ba 0x292cd1dcdf23f8bc78c1af7efc8c699fd98679d2)) (N 2503769 (nl 2502852 0x4e38ff7661981222fec8898311ab99394f2121a 0x553ace85ec96abbdbad2281215a9abc9607c0d1a) (nl 2503799 0x278006696a76d17688462b785eecbe5fe9b1e1a 0x27800669f555a3ec80f23febfa012f3735967fa)))) (N 2513924 (N 2510099 (N 2509586 (nl 2507144 0x53b70aec583e34f570dcc4c9fcf6ad37e574d15a 0x278006696a76d17671c20ab21a36d533310533a) (nl 2510069 0x559bbf6c70f9b215b169ae286f9bad9a939a3d3a 0x3014335f2eeb9844a816d3332cf050fc01c63c1a)) (N 2510549 (nl 2510294 0x3014335f2981299a642e7605a93288dcaa18e7fa 0x3014335f2b5fe5502adddb97db687fe733b17c1a) (nl 2510774 0x3014335f2981299a642e7605a93288dcaa18e7fa 0x29300d17c069f60aad1dbf3993d8f93b03905e3a))) (N 2551499 (N 2524049 (nl 2517299 0x3014335f2981299a642e7605a93288dcaa18e7fa 0x2780066a670e589d5b47dacef261c7f2778f1da) (nl 2524499 0x3014335f2ccaf9b1fcc6f6d98b1df69ef5f10dda 0x2f3a1558c95936e151dc2ac5add658aeb28785fa)) (N 2553476 (nl 2553252 0x2946abb3e944e23df22788da904fbb131c7679d2 0x52ae12105223a5c79f41fe8911bacc66c73eff7a) (nl 2554169 0x558520d04849847f296677301cc43599e3ba6f7a 0x2e920d630b287b526231856eb4204f438abff01a)))))) (N 2662168 (N 2571299 (N 2558024 (N 2557319 (N 2556612 (L 0x2e920d6301f533d91499bc148a4b8f341236031a) (nl 2556836 0x5431d5a9e5c6925f0305753dcd1860df8dae6c3a 0x559d5d09e0d981bac8428e591d7834a7ac7af45a)) (N 2557544 (nl 2557349 0x13345534542f2746d3d5b8a19ec2c33dc52b80fa 0x133455344e8792c2038d55a63cde3b1759375d1a) (nl 2557799 0x133455344965fb04007174deda02b3eda23766fa 0x133455344e8792c2038d55a63cde3b1759375d1a))) (N 2561399 (N 2560904 (nl 2560679 0x2917d0de27619478ae0a2b8d600650731e98427a 0x163bdc677229f2474423c30a5f49b2af02b7acfa) (nl 2560949 0x163bdc677229f2473feefe638b76b3193f5936fa 0x163bdc67777503b8393b4e326aa838883084911a)) (N 2564549 (nl 2564324 0x29300d17c0a71be532a805785d806eb0c698427a 0x2e920d6305c6ef0c89be598718eddfbb6484911a) (nl 2567699 0x2e920d6305c6ef0c89be598718eddfbb6484911a 0x2e920d630980e38af3daf11b7f54ca7ee22931da)))) (N 2611559 (N 2581874 (N 2575124 (nl 2571749 0x13345534527e0aa60fb46cff6117947bbae2393a 0x2de867cfd89a2f935213d476634da0ce766785fa) (nl 2578499 0x2de867cfd89a2f935213d476634da0ce766785fa 0x29300d17c094b4a77f9dad59494002641b6bb8d2)) (N 2608409 (nl 2608393 1 0xf29f2f91a692c671b69450067a6ec20293ee3a) (nl 2611543 0xf29f2f91869decd4d6ec0dd9586bc7db5f4bda 0x132c4121164ba1975f761bd3a366448d190823fa))) (N 2621924 (N 2614919 (nl 2614917 0x2e8ed2282951c24ed78683468fc0d5a8bc3f0bda 0x52aad6d56fb5700e24a12da773663578dd4293da) (nl 2621909 0x2e8ed22829eabdf3b5828a5dc20eab80744923fa 0xf29f2fa1700b38e32034d784450d632b0ed5ba)) (N 2661943 (nl 2659018 0xf29f2fa1700b38e32034d784450d632b0ed5ba 0x278006696a76d17644a9d5679176273be908b3a) (nl 2661959 0x132c412112bfeea2e238634d13e1fdcf55a03c1a 0x132c412120b15a9526dfcfa983a603b98af7a7fa))))) (N 2712809 (N 2665784 (N 2665317 (N 2662409 (L 0x132c4121164ba19761754e785322ab1eb2f93c1a) (nl 2662634 0x132c412120b15a9526dfcfa983a603b98af7a7fa 0x2ab095767385f45e1a786a058c7369a887cad11a)) (N 2665542 (nl 2665319 0x525d49505213a9f29eead97855d0acb1730b6ffa 0x132c4121211757adbcff064d8c3b607c25c4fc1a) (nl 2665769 0xedc6575de84e623ca4cf6fe39edccc93acaffa 0x132c4121164ba197623f33579c30aeae2d09de1a))) (N 2676149 (N 2669174 (nl 2669159 0x132c412120b15a9526dfcfa983a603b98af7a7fa 0xedc65744d3c7c171524ed0be2bb00d4568f1da) (nl 2675909 0xedc65744d3c7c171524ed0be2bb00d4568f1da 0x132c4121142b0304afecb9e7f16b61b95c0fcdda)) (N 2712553 (nl 2676374 0x1252231ab0b940340a972a5c84cc70eee1a7c5fa 0x1252231ab0b94034093bf304182428b66fc505fa) (nl 2712778 0x163bdc677229f2473feefe638b76b3193f5936fa 0x163bdc677229f2473feefe638b76b3193f5936fa)))) (N 2719559 (N 2716152 (N 2715927 (nl 2713259 0x163bdc6771f6f3baf77526980f34867527f4911a 0x2aca6f4d7da6dddf93dfd904e0470ee51c4ce31a) (nl 2715929 0x52ae1210522d2aa0f5247a705ebb27191abdc07a 0x2e920d630b32002bb8140155ff1001fbd787acfa)) (N 2716184 (nl 2716169 0x52ae12105223a5c79f41fe8911bacc66c738139a 0x2e920d630b287b525dfe169caa4e04cc70c936fa) (nl 2716409 0x2e920d630acc03131f53cfc9b31f1978a3d4911a 0x2e920d630acc03131f53cfc9b31f1978a3d4911a))) (N 2723624 (N 2723159 (nl 2719574 0x2e920d630980e38af3daf11b7f54ca7ee22931da 0x2e920d630980e38af3daf11b7f54ca7ee22931da) (nl 2723399 0x13345534527e0aa60fb46cff6117947bbae2393a 0x2de867cfd89a2f93539dbec87c4468fa9fa705fa)) (N 2730149 (nl 2726774 0x2de867cfd89a2f93521414455c1f4c3049b505fa 0x2de867cfd89a2f93539dbec87c4468fa9fa705fa) (nl 2730374 0x32ecdfbc904f6bda960686e3fcc814024535b6da 0x3273b29c95c022783150628c65d1d5b27e7f319a))))))))) (N 3863219 (N 3272817 (N 3153539 (N 3096658 (N 3052993 (N 2777624 (N 2773769 (N 2767019 (L 0x2e920d630b287b525dfe169caa4e04cc70c936fa) (nl 2770169 0x2e920d630b287b52622faffbfdff30106cb3f53a 0x2e920d630b287b526231856eb4204f438723cdfa)) (N 2777174 (nl 2773799 0x133455344965fb0404a30e3e2c5d6b8e3be36f5a 0x13345534527e0aa60fb46cff6117947bbae2393a) (nl 2777399 0x2e8ed22828446b1615774350271903bd1c240dda 0x2de867cfd89a2f93539dbec87c4468fa9fa705fa))) (N 3045584 (N 2878649 (nl 2824424 0x2de867cfd89a2f9368b41d2a1926a78e421305fa 0xf29f2f8fdb9fd7c87bf29df76899b2f3126118) (nl 2929274 0x31b2f840a12f281573b191177cef46fcf60ae0c 0x7df06d73794703c05b431da735912832994ee0c)) (N 3046468 (nl 3046258 0x125b52cd0c7b0dc117e2e740aa8644702109f726 0x125b52cd0c7b0dc11ef0056919e8049b3bd8c8a2) (nl 3052319 0x125b52cd0c7b0dc118a4dfed31cd0fa494e35b42 0x125b52cd0c7b0dc117e2e740a9acee5072937322)))) (N 3057524 (N 3056143 (N 3053217 (L 0x125b52cd0c7b0dc118a4dfed31cd0fa493792322) (nl 3055679 0x4d507688c9c08891b532689f94189ba8e81b02 0x13ae9df37065e7fa98d9a7fbf153cf5ab1a4d402)) (N 3056577 (nl 3056353 0x1b8d7d66ac1d0b2a17cf9cbcd12bfe5a717f402 0x125b52cd0e98800b5837bd221732c0ba1b087802) (nl 3057284 0x4d507668ca79fa2dde30bf164c65f999b82d02 0x125b52cd0c7b0dc117dafb0dea64cc1e01448922))) (N 3070784 (N 3067634 (nl 3067408 0x125b52cd0c7b0dc117d7395e8d45a0b05917f026 0x132d5cc04f15a01be65610c567ab766e1e545622) (nl 3070768 0x186a61335e02fc479758a52dd131d21e6499a242 0x132d5cc03ef315b7d58fc86bfedc73250f060c42)) (N 3081149 (nl 3081134 0x132d5cc03e5a1a12f091243ec391ae5cef945622 0x12533eb9d960b4547a333ccff061c3fa03d92722) (nl 3095984 0x12533eb9d960b45479aca43b161c41a04c5f2722 0x1b8d7d66ac1d0b2a38a2f6340b929320ba8f802))))) (N 3117808 (N 3103827 (N 3102719 (N 3097078 (L 0x1b8d7d66ac1d0b2aa80dec836e9577021c2f602) (nl 3098009 0x125b52cd0596a6646a4485d08d75b72ec990a722 0x125b52cd0c7b0dc1185d92246eee55413d958382)) (N 3103393 (nl 3102929 0x2f3e6c33349b1355f8e40521fb3b81d9b2ce322 0x125b52cd0596a6646a4485d08cf060712612ec86) (nl 3103603 0x1b8d7d66ac1d0b2a2211720083a8bd1cb599722 0x125b52cd0596a6646a4485d08d75b72ec9e78e02))) (N 3107201 (N 3104774 (nl 3104534 0x4d507668ca79fa2dde30bf176797cf878ef722 0x125b52cd0c7b0dc117dafb0de9a43392ee717d62) (nl 3106753 0x125b52cd0c7b0dc117d7395e8d45a0b058603026 0x4c39a4476cca902534686c3f4e09a1ab8dc6e02)) (N 3114658 (nl 3107684 0x525e64ef7af7a178b44342a7e96e03e44854d502 0x132d5cc03cd5a36d95330657d3c68efe9e147d26) (nl 3114884 0x272a59013da583b4b6cc3d084270120294b0c62 0xf4e5f0953ffe436c87ef7cc1431133a7928f482)))) (N 3148634 (N 3128399 (N 3121184 (nl 3121168 0x132d5cc04f15a01be65610c567ab766e22a64582 0x132d5cc03ef315b7d4c5e38cb724e338f95a4c82) (nl 3128384 0x132d5cc03e5a1a12f091243ec391ae5ceedb0c62 0x12533eb9d960b4547a333ccff061c3fa04928b22)) (N 3147058 (nl 3146384 0x12533eb9d960b45479aca43b161c41a04d188b22 0x4d50766c232e6261117303173e183365ae2702) (nl 3147688 0x4d50766c232e6266a1363070efada9ec101a02 0xabfd901b2767e175ec9a15e4253209ae088cd42))) (N 3150853 (N 3150179 (nl 3149969 0x125b52cd0c7b0dc1185d92246eee55413e4ee782 0x17023299ef13a6d14485f95e56f2e8a7015bf42) (nl 3150643 0x170232999e43d1bac5683fb04f283fa4aea08a6 0x1b8d7d66ac1d0b2a17cf9cbcd12bfe5a5a6ea42)) (N 3151784 (nl 3151077 0x125b52cd076e106fb09b3fba1077c90e0fafa622 0x4d50766aa1e4058186aeb8d964a21639aaaf42) (nl 3152024 0x125b52cd0c7b0dc11672b901878f1dd1d6f2ec62 0x125b52cd0c7b0dc117d7395e8d45a0b059199426)))))) (N 3208002 (N 3168433 (N 3157811 (N 3154437 (N 3153793 (L 0x2f3e6c32c984864fa9e80673560cbfec3c7a4a6) (nl 3154213 0x4d50766c232e625f05934066bf1599e13b23e2 0xabfd901b2767e175ec9a15e4253209ae0899222)) (N 3157153 (nl 3155159 0x1b8d7d6641067e24b30d13a0ffcfe4d69a704a2 0x125b52cd0c7b0dc117dafb0dea31cc7de926ac62) (nl 3157363 0x4d507668ca79fa2dde30bf12b9ed9671e91d02 0x1b8d7d6641067e23f2e34c9216b49e93bcd3402))) (N 3161908 (N 3158309 (nl 3158084 0xabfd901d2b2480b61f2634c08aff6ee69203f22 0x4d50766c232e62610986d056e98566f7611a26) (nl 3158774 0x132d5cc03cd5a36d95330657d45427e99925f526 0x125b52cd0c7b0dc117d7395e8d45a0b059199426)) (N 3165283 (nl 3162134 0xeee1f67beca9a52d0cc5667884fcbb98e17462 0x186f3a0bafdf98558fd871fa1dad3e1640925882) (nl 3168208 0x272a59013da583b4b6cc3d0842701202a047062 0x132d5cc04f15a01be65610c567ab766e22a71782)))) (N 3175649 (N 3171793 (N 3171568 (nl 3168884 0x132d5cc04f15a01be65610c567ab766e1e53ab82 0x186f3a0bafdf98558fd871fa1dad3e1640925882) (nl 3171584 0x132d5cc03b6762c35588f86177198f1f196c8282 0x132d5cc03e5a1a12f091243ec391ae5cef947062)) (N 3172259 (nl 3172034 0x132d5cc03ef315b7d4c5e38cb724e338fa647062 0x132d5cc03e5a1a12f091243ec391ae5cef947062) (nl 3175634 0x186a61335e02fc479759295a8d28c195e69c8c62 0x12533eb9d960b4547a333ccff061c3fa049ee642))) (N 3204642 (N 3185774 (nl 3182384 0x12533eb9d960b45479aca43b161c41a04d24e642 0x12533eb9d960b4547a333ccff061c3fa049ee642) (nl 3185999 0x176ff2e02e31fb12ae14fef7d7e3714eb2d66122 0x16de89869686a7395bc8972c1f90e1f5c3289be2)) (N 3205769 (nl 3204852 0x4c39a448dc82e8b1e72b213c0916c5caabb3b22 0x52414fdd717aa2eecef4948e30b5169f429e9e42) (nl 3205799 0x1024557afe3db10ce868fc950414ad4d308a942 0x1024557b171d68f7efbeee378b662c354a6f322))))) (N 3258402 (N 3219059 (N 3208949 (N 3208226 (L 0x4c39a446fa9d6e1582cd043ed99a12f35d47d82) (nl 3208919 0x52414fdd8fd7655ce1ec3d27860eac6718849d82 0x1024557afe3db10cdbcaaea084c0db63a6a8f42)) (N 3215909 (nl 3215893 0x1024557b171d68f7efbeee378b662c354a6f322 0x272a58ffcd3667a8c46215a7771f186e0d5d482) (nl 3219043 0x272a58ffc6d6961f35912473802e9081df08222 0x132d5cc03ef315b7d4c5e38cb724e338f95d7a42))) (N 3229424 (N 3222419 (nl 3222417 0x132d5cc03e5a1a12f091243ec391ae5cf1c08222 0xeee1f6868fc282afef0df547afa886a5e1ce22) (nl 3229409 0x132d5cc03ef315b7d4c5e38cb724e338f95d7a42 0x12533eb9d960b45479b0a5b96bd41e39d0598502)) (N 3255462 (nl 3255042 0x12533eb9d960b45479b0a5b96bd41e39d0598502 0x4dd741b97b619804bb949fb74b05507af9247e2) (nl 3256394 0x53c6b114767b7d3fcd7c37d6e18d0a2bd5d5ac62 0x287a68eb4e4b561c11a98cfc2de3e868e4b2a82)))) (N 3263143 (N 3259349 (N 3258836 (nl 3258612 0x525e64ef5ca50658dab69ed97969313df2489a82 0x53c9ec4f763d8f60b9a9c4ae16ae7b5e1689d162) (nl 3259319 0x53c6b114950116ebe730eebb672c620309447e82 0x132d5cc037da6ae51120eaa18d7f577a5ff12762)) (N 3259799 (nl 3259544 0x132d5cc03cf41958419d19c63db7536ed952cb42 0x132d5cc03ef315b7d4c5e38cb725070695cfc362) (nl 3260024 0x132d5cc03cf41958419d19c63db7536ed952cb42 0x55eb54ebaeb25f74c8d9d267cecb196abf5b526))) (N 3269459 (N 3266518 (nl 3263159 0xeee1f668716ad8eb1f1a8bbbb0d16f1863aa82 0xeee1f667d86f340620765e80660ca6fc8d9342) (nl 3269443 0x272a58ffcd3667a8c46215a7771f186e0d6a682 0x132d5cc03b6762c35588f86177198f1f196eeb62)) (N 3269909 (nl 3269668 0x132d5cc03e5a1a12f091243ec391ae5cf1c08f42 0x132d5cc03ef315b7d4c5e38cb724e338f95d8762) (nl 3270134 0x132d5cc03e5a1a12f091243ec391ae5cf1c08f42 0x6e278e83f0692a252ee6f1f150c228589e22962))))))) (N 3475558 (N 3323669 (N 3310649 (N 3283409 (N 3273269 (N 3272819 (L 0x525e64ef7abb1e13123b6e8cba235df05c989742) (nl 3273042 0x132d5cc03b6762c35588f86177198f1f196eeb62 0xeee1f6868fc282afef0df547afa886a5e1db42)) (N 3276659 (nl 3273284 0x132d5cc03ef315b7d58fc86bfedc732511324562 0x132d5cc03e5a1a12f091243ec391ae5cf1c08f42) (nl 3276674 0xeee1f66d7b3be1df00dc77b393507b9b469622 0xeee1f66d7b3be1df00dc77b393507b9b469622))) (N 3309236 (N 3283874 (nl 3283649 0x132d5cc03cd27725233d4efc5528945dc9a1ee22 0x12533eb9d960b45479aca43b161c41a04d24e642) (nl 3309026 0x12533eb9d960b4547e0cca4b18c52c613800a642 0x5275038ba3a7cf0f3bff2bd779879d75f6dff7c2)) (N 3310154 (nl 3309929 0x53e08aeb9eedbcf74d66f479c94a2f59ee29ebe2 0x1343fb5c64179059dd32b41adc045571663d9842) (nl 3310199 0x1343fb5c67a3434e5a6a55e164a5f203b6509742 0x1343fb5c659b648a56fd3a7f6e8fb3eca96b7462)))) (N 3317384 (N 3316693 (N 3313543 (L 0x1786917c6214bf48a1ad217b845ef448f75cd966) (nl 3313559 0xeee1f668716ad8e9b82e541fbfd19283619362 0xeee1f667d86f340620765e80660ca6fc99ee62)) (N 3316918 (nl 3316709 0x272a58ffcd3667a897848eb3f8ff1cdb6d1a642 0x272a58ffc6d6961f35912473802e9081e093862) (nl 3317159 0x272a59013da583b4b6cc3d0842701202a704242 0x272a58ffc6d6961f35912473802e9081e093862))) (N 3320759 (N 3320278 (nl 3320053 0x190a5515eca5115e683b8a1f944126c9d452fb62 0x132d5cc03b6762c35588f86177198f1f1ae1a642) (nl 3320309 0x132d5cc03ef315b7d2c09a27ffbb34a4d43aea42 0x132d5cc03e5a1a12f091243ec391ae5cf1d93862)) (N 3323429 (nl 3323427 0x190a5515eca5115e683b8a1f944126c9d452fb62 0x525e64ef7af7a178a859c0a4032ca8fe29bf7fc2) (nl 3323652 0x132d5cc03b6762c35588f86177198f1f1d0b5c42 0xeee1f668716ad8e9b82e541fbfd19288f7fee2))))) (N 3381284 (N 3331124 (N 3327059 (N 3323684 (L 0x132d5cc03ef315b7d4c5e38cb724e338fad04242) (nl 3323909 0x132d5cc03e5a1a12f091243ec391ae5cf1d93862 0x132d5cc03e5a1a12f091243ec391ae5cf1d93862)) (N 3330659 (nl 3327074 0xeee1f66d7b3be1df00dc77b393507b9b469622 0xeee1f66d7b3be1df00dc77b393507b9b469622) (nl 3330899 0x12533eb9d960b45479b0a5b96bd41e39ce2d8d82 0x12533eb9d960b45479aca43b161c41a04d24e642))) (N 3367783 (N 3337649 (nl 3334274 0x12533eb9d960b4547e0cca4b18c52c613800a642 0x12533eb9d960b45479aca43b161c41a04d24e642) (nl 3337874 0x176ff2e0396d74168c4d00c2538693cb275c21a6 0x16de89869686a7395d491892230ebbd209ee1c66)) (N 3374293 (nl 3370933 0x71153be14ca79d78c649d34365ebc011defec82 0x71153be14ca79d78c649d34365ebc011defec82) (nl 3381283 0x71153be016bc9974ab3785960a436d76e4c7d42 0x702c9350d4a8ea883625e0c7b69d455c48cf482)))) (N 3428534 (N 3424693 (N 3421783 (nl 3421333 0x702c9350d4a8ea883625e0c7c84f444ed30c802 0x712f15b88fe9054b3bc81017c2171480e21fe82) (nl 3422008 0x712f15b88fe9054b3bc81017c2171480e21fe82 0x461381177b3e1cef7b2acc51b2585f625853bcc2)) (N 3425158 (nl 3425143 0x712f15b720aa8469d8a524139685d28dbe82e62 0x712f15b720aa846a0582ab0714a5ce2075fe982) (nl 3428533 0x712f15b8933763faa94b7525e936049b69db362 0x70466d2817ea525aaba41d9c09ef9a522985c82))) (N 3472183 (N 3435509 (nl 3435283 0x70466d2817ea525aaba41d9c1ba19944a82d922 0x1942e19c50d5e068ed8e7251ff8828e22d777e42) (nl 3435524 0x1868c395ed641d984483a0b8b170dc4127bee942 0x514e984c3a1f86bbe7666bd93c6ab74ded8844e942)) (N 3475303 (nl 3472633 0x195309c2c9312daceb58b0ea50c643c32129e2c2 0x462d5aee855f0670f490a5ad461bb0d59b43bcc2) (nl 3475543 0x195309c2b92b31d4d968025932e2398dcc1ae942 0x195309c2b92b31d4db6bf5e9230ca95ae3598542)))))) (N 3814994 (N 3529544 (N 3486134 (N 3478934 (N 3475783 (L 0x195309c2c928edbd5ca6a0fc6990bd4f069db362) (nl 3478933 0x195309c2c928edbd5ca6a0fc6990bd4f069db362 0x70466d2817ea525aaba41d9c09ef9a522985c82)) (N 3482759 (nl 3482533 0x70466d2817ea525aaba41d9c1ba19944a82d922 0x1868c395ed641d984401c90f163d18b745779882) (nl 3482774 0x1868c395ed641d984483a0b8b170dc4127bee942 0x51501dad71247d6eea1f87311e0efaef87e044e942))) (N 3526167 (N 3489524 (nl 3489509 0x1868c395ed641d984483a0b8b170dc4127bee942 0x18f554173493c277336752794359005e74cc65c2) (nl 3525927 0x5151a1710ab8d3fe53be9e2e9700a111fbdaa8e422 0x588411f1f52638bc591eacedee2571866ee8c2c2)) (N 3526393 (nl 3526168 0x586bd5b85ba38b755ac960359ab4627f50abcfe2 0x195309c2b92b31d4db6bf5e9230ca95ae3598542) (nl 3529543 0x195309c2b92b31d4dc35dac86ac43946f791df82 0x70466d27c74d41cb60e9b0e81e33e5fc99df542)))) (N 3638009 (N 3536534 (N 3533159 (nl 3533143 0x70466d27c74d41cb60e9b0e81e33e5fc99df542 0x1868c395ed641d9844cbadee5cdbe23278a6c6a2) (nl 3533174 0x1868c395ed641d984401c90f175838a66b361082 0x5160da023ed01a6f9f87c03d0382834771ab361082)) (N 3536774 (nl 3536759 0x1942e19c50d5e068ed8e725200acaeca66aa7122 0x1868c395ed641d9848d69a0cc1f3d1f3df75a942) (nl 3583784 0x5160da023ed01a6f9f8c24e42fcc8f9ec9b13aa942 0x515bdc76f4ce2ff00987c310528bca5eefa965111c))) (N 3805797 (N 3804899 (nl 3688634 0x515b600e99fc97a87e3eb0895662df6cfc0804258c 0x5172325e70b7b4892fc0191e4cd709f0210cd4658c) (nl 3805573 0x125b52cd0c7b0dc117e2e740aa86222fb1c5a426 0x125b52cd0c7b0dc11ef00569171c6faa90417d5a)) (N 3812308 (nl 3811634 0x4d507668fd788685f10c753307c5c6fd80fe1a 0x125b52cd0c7b0dc117e2e740aba1421ed6abf45a) (nl 3812322 0x125b52cd0c7b0dc11815324913efea39fc9ab25a 0x53b1b015bcbc3e00471933732929051f91efbc1a))))) (N 3829467 (N 3815999 (N 3815472 (N 3815099 (L 0x13ae9df36f712099e279021a11c93273a5fedd3a) (nl 3815458 0x13ae9df36e4875b05884d21a88584f7718b3dc26 0x12c57b46aae239e5177dc47c72cd923e61ea3b3a)) (N 3815759 (nl 3815696 0x1b8d7d6641067e23e8c19dfe1a4854add203cfa 0xabfd901d2b2480b61f2634c055e5a06534932da) (nl 3815969 0x125b52cd0c7b0dc11c3633d5fbeb616f6b27555a 0x125b52cd0c7b0dc118a4dfed31b0bb78f21778ba))) (N 3826093 (N 3817124 (nl 3816899 0x125b52cd0c7b0dc11c3633d5fbeb616f6c526446 0x125b52cd0c7b0dc11c3633d5fbeb616f6ad82d26) (nl 3825883 0x125b52cd0c7b0dc11c3633d5fbeb616f6c526446 0x159c8a06b348154afa3bcc34a02ad806cffe05ba)) (N 3827009 (nl 3826109 0x4492f8b8b82a52d4b54c4e5035dc1ab0a5cb94ba 0x2dda7ec8a14744a68f4ca4e838ef62e8f24561fa) (nl 3827024 0x2dda7ec8a14744a68f4ca4e838ef62e8f24561fa 0x2dda7ec8a14744a68f4ca4e838ba854ff153933a)))) (N 3856484 (N 3840524 (N 3830159 (nl 3829469 0x525e64ef7ab19939bc5a487a3939a9b2d2e7dbba 0x2dda7ec89831eeceae45aae9b86f479d0dcb94ba) (nl 3830174 0x132d5cc048086b8fb23b89a26e94be32478455da 0x132d5cc048086b8fb23b89a26e94be32478455da)) (N 3855973 (nl 3855299 0x31c4b2332ba66a1ca8bae25dc2334a6307e29d2 0x1b8d7d66ac1d0b2a38a2f6340b929320b7ad33a) (nl 3856421 0x1b8d7d66ac1d0b2a37bd9cacb64139d3e55553a 0xabfd901b59c33f34d12dcf289d0ac8016dafd3a))) (N 3862708 (N 3862244 (nl 3862034 0x125b52cd0c7b0dc11c3633d5fc78fa5a641f3dba 0x2f3e6c33349b1355f8e40522222c6fe08a8915a) (nl 3862349 0x125b52cd0596a66469e4615cf0f39db1a19f953a 0x125b52cd0c7b0dc117e2e740ac2edb09d0c69d66)) (N 3862946 (nl 3862722 0x1b8d7d66ac1d0b2a37bd9cacb64139d43959eba 0x1b8d7d6641067e23e8c19dfe4688947f87b02ba) (nl 3863009 0xabfd901b59c33f34d12dcf289d0ac801ca5b43a 0x125b52cd0c7b0dc11c3633d5fc78fa5a63c91bba)))))))) (N 4028384 (N 3930687 (N 3910469 (N 3880079 (N 3866579 (N 3864374 (N 3863249 (L 0x125b52cd0c7b0dc118a4dfed315bc37f026316da) (nl 3864149 0x125b52cd0c7b0dc11c3633d5fc78fa5a67079346 0x125b52cd0c7b0dc11c3633d5fc78fa5a641c3826)) (N 3866096 (nl 3866068 0x125b52cd0c7b0dc11c3633d5fc78fa5a67079346 0x12c57b46ac0ae4ce9eb11bd07390d03b9e972e3a) (nl 3866159 0x53c9ec4f763d8f60c57e2dc345b275ccb067f51a 0x12c57b46aae239e5177dc47c756bd3235e17ae9a))) (N 3874259 (N 3873343 (nl 3873133 0x125b52cd0e98800b5837bd22142ca29c00cc6dba 0x124c4e26ac80aeb3e03a8b2422e9c880bfec9bba) (nl 3873359 0x124c4e26ac80aeb3e10d8512aa41d42a03ff01da 0x124c4e26ac80aeb3e49ed8fb746c9e0c30d4b43a)) (N 3876703 (nl 3874274 0x124c4e26ac80aeb3e49ed8fb746c9e0c30d4b43a 0x124c4e26ac80aeb3e49ed8fb7437c0732fcbd33a) (nl 3880077 0x1553d559d754f4a15486ebbf0f3563ee8913d4ba 0x525e64ef5c93418ff62368d915f8b2aa562bbbba)))) (N 3907109 (N 3887774 (N 3880559 (L 0x2dda7ec89831eeceae45aae9b86f479d0d13d4ba) (nl 3880574 0x132d5cc048086b8fb23b89a26e94be3246cb0c1a 0x132d5cc048086b8fb23b89a26e94be3246cb0c1a)) (N 3906373 (nl 3905699 0x31c4b2332ba66a1ca8bae25dc2334a631378dd2 0x4d50766c232e6261117303173e183364c7703a) (nl 3907045 0x4d50766c232e6261031d6aa1e9029e97a1f23a 0x125b52cd0c7b0dc121d84e1a2146eb819490b03a))) (N 3909958 (N 3909494 (nl 3909284 0x125b52cd0c7b0dc11c3633d5fc826946dd24f0ba 0x17023299ef13a6d14485f95e7de3d6add916d7a) (nl 3909599 0x170232998ef75baf656028cc02d23d12f4f883a 0x17023299ef13a6d14485f95e7de3d6ade68d066)) (N 3910196 (nl 3909972 0x87007cdb8afea1d34151f7d2c737bccb5db6da 0x87007cd4d995d17c305817b9d2c3f3cdfad0da) (nl 3910259 0x522dec7c48268a60b333ad92f0c97ed8d16f505a 0x125b52cd0c7b0dc11c1e6f3dbb8d807b1492b7da))))) (N 3916784 (N 3913122 (N 3911624 (N 3910499 (L 0x125b52cd0c7b0dc1173c9de0cf46adbdea2b2efa) (nl 3911399 0x125b52cd0c7b0dc11c1e6f3dbb8d807b17dd7d66 0x125b52cd0c7b0dc11c1e6f3dbb8d807b159f2b26)) (N 3912974 (nl 3912854 0x125b52cd0c7b0dc11c1e6f3dbb8d807b17dd7d66 0x2f3e6c32c984864fa9e806736c786e22fa56c3a) (nl 3913108 0x125b52cd0c7b0dc117e2e740ac3976b56bf24866 0x4d50766c232e6261031d6aa1e9029e97ae403a))) (N 3916468 (N 3913634 (nl 3913570 0x4d507668ca79fa39b299d4467b5c6b9f856dda 0x125b52cd0c7b0dc121d84e1a2146eb819407079a) (nl 3913844 0x125b52cd0c7b0dc11c3633d5fc826946dd25b59a 0x125b52cd0c7b0dc118a4dfed31e95c69fdc8623a)) (N 3916559 (nl 3916496 0x4d507668ca79fa2d7e0c4b76bd2ad6f10b4b3a 0x525e64ef5e148beceb603879b3f41c687a3c121a) (nl 3916720 0x4d50766c232e626537e21175bc02345a209d9a 0x12c57b46aae239e5177dc47c73c585ae5662a4da)))) (N 3921509 (N 3918149 (N 3917204 (nl 3917189 0x12c57b46aae239e5177dc47c73c585ae519bdd9a 0xabfd901b2767e175ec9a15e4253209ae2519cba) (nl 3917249 0x125b52cd0e98800b5837bd2214ba3b86fb819cba 0x125b52cd0c7b0dc11c3633d5fc826946df603d66)) (N 3920593 (nl 3920383 0x125b52cd0c7b0dc11c3633d5fc826946dd21eb26 0x124c4e26ac80aeb3e03a8b24225c38892d0d6cda) (nl 3920609 0x124c4e26a7799775192f30f75a9409d1784852fa 0x2daa06556e432f024213b6210370c9dbe23b583a))) (N 3927313 (N 3923758 (nl 3921524 0x2daa06556e432f024213b6210370c9dbe23b583a 0x2daa06556e432f024213b621033bec42e132773a) (nl 3923968 0x124c4e26ac80aeb3e03a8b2422e9c880bffb457a 0x124c4e26ac80aeb3e10d8512aa41d42a0568823a)) (N 3927359 (nl 3927328 0x1553d559d754f4a15486ebbf0f3563ee89cd38ba 0x1553d559d754f4a15486ebbf0f3563ee89cd38ba) (nl 3928259 0x2dda7ec8a14744a68f4ca4e838ef62e8f25e183a 0x2dda7ec8a14744a68f4ca4e838ef62e8f25e183a)))))) (N 3977954 (N 3964274 (N 3931409 (N 3930719 (N 3930689 (L 0x53c9ec4f763d8f60c5ac611f00759970c76bdada) (nl 3930702 0x2f4606289344de2a73856fae92970d39e5cd38ba 0x525e64ef5c93418ff62368d915f8b2aa500a2afa)) (N 3930959 (nl 3930734 0x2dda7ec89831eeceae45aae9b86f479d0dcd38ba 0x2dda7ec8a14744a68f4ca4e83a782f733c8354da) (nl 3930974 0x132d5cc047d56d036629f48872b901e8ee94701a 0x132d5cc047d56d036629f48872b901e8ee94701a))) (N 3945149 (N 3931874 (nl 3931649 0x132d5cc048086b8fb23b89a26e94be324784701a 0x2dda7ec8a14744a68f4ca4e83a724fb791bdcc1a) (nl 3935024 0x2dda7ec8a14744a68f4ca4e83a724fb791bdcc1a 0x31c4b2332ba66a1ca8bae25dc19dec9a67ac3f2)) (N 3964181 (nl 3963957 0x7d11dd00041854f416b1af6dcfee2b9acc49ed2 0x9a63de3c0ec9320d350c6048de8df8b59c22fa) (nl 3964244 0x52414fdd8f98fa988a370c173423265d9d97affa 0x2dbd69b6a5eee091e0d4eee94d35a25b4ea3ea5a)))) (N 3974368 (N 3967394 (N 3967317 (nl 3965174 0x2dbd69b6b5b59f3a242aadea77cd0436dcb5785a 0x1024557bfaa99b90d8116026803e5e8eb06f2da) (nl 3967331 0x9a63de1cfbaa2797a7e32dc5831d08bea5db1a 0x53c9ec4f75cc26102cb33c45e675cce8069c903a)) (N 3967604 (nl 3967424 0x9a63de1df071885007690ea7bff02d10c999ba 0x9a63de2db730308fcbd42709a92a0daa4ab45a) (nl 3968324 0x2dbd69b6a5eee091e0d4eee94d35a25b4f1059ba 0x1024557bfaa99b90d8116026803e5e8eb06f2da))) (N 3975284 (N 3974592 (nl 3974384 0x124c4e26ac80aeb3e10d8512aa41d42a095bd9fa 0x124c4e26ac80aeb3e49ed8fb736286f0798d8afa) (nl 3974594 0x3e4bd028d5478dfa4923a5ebe6b4179248c7fa 0x124c4e26ac80aeb3e10d8512aa41d42a03ff1c1a)) (N 3977728 (nl 3975299 0x124c4e26ac80aeb3e043a033639eee11dce081da 0x124c4e26ac80aeb3e043a033639eee11dce081da) (nl 3977952 0x159c8a06a3258ae6e260798007a3bea785dc3ffa 0x525e64ef7af7a178a859c0a407e0d245e3cb843a))))) (N 4018229 (N 4014869 (N 3981794 (N 3978434 (L 0x2dda7ec89831eeceae45aae9b86f479d0ff7c0ba) (nl 3978449 0x132d5cc048086b8fb23b89a26e94be3249b081da 0x132d5cc048086b8fb23b89a26e94be3249b081da)) (N 4014357 (nl 3988799 0x132d5cc03ef315b7d4c5e38cb724e338f95d79fa 0x31c4b2332ba66a1ca8bae25da6d2d5d4640b5b2) (nl 4014805 0x21fc515410fa38306d4c78c075df64e9545f63a 0x53c6b1149499d4e97e1b9291c86471032b3ee23a))) (N 4017824 (N 4017731 (nl 4017717 0x2f42caedaaefbae2d368f7efbfd2960d09e66b9a 0x525e64ef7af7a178a7f99c3067300a0c4129f81a) (nl 4017794 0x525e64ef7ac35e02a0ed7e7aa15908320f10ad3a 0x2dda7ec8911943fbe9d6cd1f470c4c36b79476ba)) (N 4018019 (nl 4017955 0x2dda7ec8a0e002a42fcd8708b58363d15c4a4c7a 0x12c57b46b2220d1057fb0fd32cb46bbf99cc1afa) (nl 4018214 0x12c57b46acffac2f5710a1b1569664cb50ca2eba 0x2f42caedb20865b59509fd4af94dd5cc29acf6ba)))) (N 4021842 (N 4019174 (N 4018499 (nl 4018274 0x27a751225eb53edc3d7d83beb1c1ea03edacf6ba 0x2f42caedbb1dbb8d7610f7497b56bda25621d47a) (nl 4018724 0x2dda7ec8a14744a68f4ca4e83a7273852e303d66 0x132d5cc047a1298d52e94949dd23f247a702cafa)) (N 4021618 (nl 4019624 0x132d5cc048086b8fb23b89a26e94e1ffe622cafa 0x2dda7ec8a14744a68f4ca4e83a7273852e303d66) (nl 4021634 0x124c4e26a7799775192f30f75a9409d17da52b1a 0x2daa06556e432f024213b621025d4cc7190b181a))) (N 4024993 (N 4022534 (nl 4021844 0x522dec7c48268a60b31d3ecf77062e707392191a 0x2daa06555e7c7059fd6d79abb81d78b9ac486d3a) (nl 4022549 0xeee1f6783829812a19a0c4d3736c8333fd92fa 0xeee1f6783829812a19a0c4d3736c8333fd92fa)) (N 4028338 (nl 4025217 0x124c4e26ac80aeb3e10d8512aa41d42a03fe645a 0x3e4bd028d5478dfa4923a5ebe6b4179248103a) (nl 4028353 0x159c8a06a3258ae6e260798007a3bea785e89b1a 0x159c8a06a3258ae6e260798007a3bea7853b923a))))))) (N 4090274 (N 4072934 (N 4036049 (N 4028849 (N 4028577 (N 4028562 (L 0x159c8a06ac3ae0bec367737e882b7ccdc67eb47a) (nl 4028564 0x53c9ec4f763d8f60c5ac611f00759970c7901a3a 0x2f4606289344de2a73856fae92970d39e7f892ba)) (N 4028609 (nl 4028594 0x525e64ef7af7a178a859c0a407e0d245e3cc563a 0x2dda7ec89831eeceae45aae9b86f479d0ff892ba) (nl 4028834 0x2dda7ec8a14744a68f4ca4e838ef62e8f47de91a 0x132d5cc047d56d036629f48872b901e8f0c08efa))) (N 4031969 (N 4029524 (nl 4029284 0x132d5cc047d56d036629f48872b901e8f0c08efa 0x132d5cc048086b8fb23b89a26e94be3249b08efa) (nl 4029749 0x2dda7ec8a14744a68f4ca4e838ba854ff380913a 0x2dda7ec8a14744a68f4ca4e839db64a329f0567a)) (N 4032644 (nl 4032194 0x2dda7ec89831eeceae45aae9b86f479d0ff892ba 0x132d5cc03b6762c35588f86177198f1f196eeb1a) (nl 4032674 0x132d5cc03ef315b7d58fc86bfedc73251132451a 0x132d5cc048086b8fb23b89a26e94be3249b08efa)))) (N 4069124 (N 4068565 (N 4068341 (nl 4043024 0xeee1f666a677ea3f133553faae1c92080821d2 0x31c4b2332ba66a1ca8bae25dc2334a63143e8f2) (nl 4068404 0x5275038ba3a7cf0f3cc910b6c13f2d620896effa 0x2df11d64bd566970b5e8969895914a2db7e8d0fa)) (N 4068629 (nl 4068614 0x12dc19e2d4bb126530f75a06ca3a6b8c0b9805fa 0x2f5ca4c4bbf50bc0f7bde23ab660015e792d3d9a) (nl 4068674 0x12dc19e2d5afd9c5dcbb7d6bb917d290ce2585fa 0x12dc19e2dec52f9dbc30038072f0e2494b0e359a))) (N 4072034 (N 4070249 (nl 4069574 0x2df11d64c9f7723d16f660a19f5d1609daf03d66 0x1343fb5c70b8992639e5455bd37f848492fb741a) (nl 4072018 0x2df11d64c9f7723d16f660a19f5d1609daf03d66 0x87007cd67e01506c0955de7436fb7bb9da223a)) (N 4072452 (nl 4072228 0x87007ce644bff8b2000fc7e02495696f523b9a 0x124c4e26a7799775192f30f75a9409d17dca223a) (nl 4072454 0x522dec7c2a0832b6f8d13706f7e88cc34021c67a 0x2daa06555e7c7059fd6d79abb81d78b9afe5a2fa))))) (N 4076999 (N 4075814 (N 4075588 (N 4072949 (L 0xeee1f6783829812a19a0c4d3736c833409ee1a) (nl 4075393 0xeee1f6783829812a19a0c4d3736c833409ee1a 0x20ac4166fdd8f577e5be69c3e0ff5190ca5883a)) (N 4075634 (nl 4075603 0xab0d45b527c1f0a27324683baab985aee0d2c3a 0x124c4e26a7831c4e707899163e264c76c3d0235a) (nl 4075812 0x124c4e26ac80aeb3e49ed8fb736286f07d20099a 0x53b1b015bcb657eda6ede75b5580250f21a8475a))) (N 4076084 (N 4075844 (nl 4075827 0x2f2dc9eef12a9590acdaa7743762d6e5dc1d23da 0x3e4bd00ab6efe434124404c3f6dd237561475a) (nl 4075859 0x124c4e26ac80aeb3e10d8512aa41d42a079d23da 0x124c4e26ac80aeb3e49ed8fb746c9e0c33aebb1a)) (N 4076534 (nl 4076099 0x3e4bd01a7dae8c75daa2ad13962e949c89381a 0x3e4bd01a7dae8c75daa2ad13962e949c89381a) (nl 4076774 0x124c4e26ac80aeb3e043a033639eee11dcf9381a 0x124c4e26ac80aeb3e49ed8fb7437c07332c8757a)))) (N 4082594 (N 4079234 (N 4079201 (nl 4079186 0x124c4e26ac80aeb3e49ed8fb75589fc66920567a 0x53c9ec4f763d8f60c5ac611f00759970c76c023a) (nl 4079204 0x525e64ef7af7a178b44342a7e9745f254ef9b77a 0x2dda7ec89831eeceae45aae9b86f479d0dcd601a)) (N 4080149 (nl 4079684 0x2dda7ec8a14744a68f4ca4e838ef62e8f47ebb1a 0x132d5cc048086b8fb23b89a26e94be3249c9381a) (nl 4082579 0x2dda7ec8a14744a68f4ca4e838ba854ff398757a 0x2dda7ec89831eeceae45aae9b86f479d0ff89fda))) (N 4083299 (N 4083044 (nl 4082804 0x2dda7ec89831eeceae45aae9b86f479d0ff89fda 0x132d5cc03b6762c35588f86177198f1f1d0b5bfa) (nl 4083074 0x132d5cc03ef315b7d4c5e38cb724e338fad041fa 0x132d5cc048086b8fb23b89a26e94be3249c9381a)) (N 4083749 (nl 4083524 0x132d5cc048086b8fb23b89a26e94be3249c9381a 0x2dda7ec8a14744a68f4ca4e83a724fb791c235a6) (nl 4086449 0x2dda7ec8a14744a68f4ca4e83a724fb79c9a8276 0xeee1f666a677ea3f133553faae1c92080821d2)))))) (N 4194884 (N 4180468 (N 4130308 (N 4126468 (N 4093649 (L 0x31c4b2332ba66a1ca8bae25dc2334a63143e8f2) (nl 4126258 0x31c4b2332ba66a1ca8bae25dc2334a63143e8f2 0x3cf2a6151f689bb98e68e96a3a061d40fa9af8fa)) (N 4127159 (nl 4127158 0x3cf2a6150c09eb7945b5277957cbf1fddbb25f1a 0x71153be14ca79d78c649d34365ebc011defec3a) (nl 4129828 0x71153be00b63f6665784e2c3e3fcbec7d4884da 0x3cf2a6150c09eb7945b5277958e67b8d705ddb1a))) (N 4133669 (N 4133202 (nl 4130309 0x71153be14ca79d78c649d34365ebc011defec3a 0x71153be00b63f6665784e2c3e3fcbec7d4884da) (nl 4133668 0x5942b883bfc40e9b581df35ba0c96f3a465ec73a 0x71153be016bc9974ab3785960a436d76e4c7cfa)) (N 4180258 (nl 4140659 0x71153be016bc9974ab3785960a436d76e4c7cfa 0x51a9ddce5bde03ae032d7d55f44fc342772a5052b2) (nl 4180438 0x474e900443d0305b132ef6627e3391453ffc061a 0x46138117645467ca39f6199d51a3184c1c8f283a)))) (N 4183842 (N 4181158 (N 4180708 (nl 4180483 0x46138117645467ca39f6199d51a3184c1c8f283a 0x461381177b484fd8572e508a17eab83dd083bc7a) (nl 4180709 0x712f15b88fe9054b3bc81017c2171480e21fe3a 0x712f15b7191a17b5ba8cf782ffd592ffdb9d1fa)) (N 4181399 (nl 4181384 0x712f15b88fe9054b3bc81017c2171480e21fe3a 0x6e278e83f0692a252eef34bcf50be2cbe42ec1a) (nl 4183812 0x514ea7f26244ebf972b3cb15d4385ff5ed2a9b943a 0x595c925ac9a874b72f92a72e77db2a2d5ead9d3a))) (N 4184518 (N 4184068 (nl 4183843 0x595c925ae7c6cc60f5c986cf9b13519c5b4e901a 0x461859efb62f1c7987af4532b788518ba601bbba) (nl 4184069 0x712f15b720aa8469d8a524139685d28dbe82e1a 0x712f15b720aa8469d8a524139685d28dbe82e1a)) (N 4184549 (nl 4184534 0x712f15b720aa846a0582ab0714a5ce2075fe93a 0x712f15b7877f036b4cfcacbba7998388a09d1fa) (nl 4187909 0x514ea7f2624520df5daaa80d105b04a3697f59d1fa 0x514e948f00f1b96aeaf31de538464119d6d06d6ad2))))) (N 4235384 (N 4234453 (N 4231558 (N 4231078 (L 0x51722d039a16ad16455c3fdb11ab095d6bc25d11f2) (nl 4231108 0x462d5aee75633d81ba6ce13b0113d3fbb633231a 0x462d5aee85693959d09429e5abae09b11373bc7a)) (N 4234436 (nl 4232009 0x195309c2c9312daceb58b0ea50c643c32129e27a 0x190a5515eca5115e683c0e4c4e85c27108b3be1a) (nl 4234452 0x595e2ff858deb1db8cb2b49761b648d967f5ea5a 0x595e2ff858a22e75eaa98aa76b2c7ef8a24a265a))) (N 4234918 (N 4234678 (nl 4234468 0x461859efbd5a2e8a144a79b39cdd313dbe32fbba 0x461859efbd5a2e8a144a79b39cdd313dbe32fbba) (nl 4234679 0x195309c2b92b31d4d968025932e2398dcc1ae8fa 0x195309c2b92b31d4d968025932e2398dce449efa)) (N 4234949 (nl 4234934 0x195309c2b92b31d4db6bf5e9230ca95ae35984fa 0x195309c2b86d67b466e1b475c576f53dda227b1a) (nl 4235159 0x5160d309cacd0d47e3b6978f3301cb5db0d7727b1a 0x195309c2b86d67b466e1b475c576f53dda227b1a)))) (N 4285542 (N 4245509 (N 4238309 (nl 4235399 0x18f554173493c277336796d7049c860d9810e57a 0x5160d309cacd0d47e3b692ce47c350699dcdad37da) (nl 4242134 0x515b8cc9d3f7eee3fdeb9783f9ec9b48d5b86d6ad2 0x515b5c5160cc38991c83a5b4d90b12e5609a5d11f2)) (N 4285092 (nl 4285077 0x51722d039a16ad16455c3fdb11ab095d6bc25d11f2 0x595e2ff858a22e75eaa98aa76b2c7ef8a24a265a) (nl 4285302 0x595e2ff85865089b6507400167b50f5c334e9d3a 0x588411f1f52638bc591eacedee2571866ee8c27a))) (N 4285799 (N 4285769 (nl 4285544 0x586bd5b85ba38b755ac960359ab4627f50abcf9a 0x195309c2b92b31d4db6bf5e9230ca95ae35984fa) (nl 4285784 0x195309c2b92b31d4dc35dac86ac43946f791df3a 0x195309c2c24087acb8e19bfeda7c845432527b1a)) (N 4292534 (nl 4288919 0x5160e9a866f98ddf633ebe2c7c235ce0eb72527b1a 0x515b8cc9d3f7eee3fde99ce93b6ff21aa7946ba2f2) (nl 4295909 0x514e948f00f88e2ee29467c9ed5f79f33ce8016632 0x516565413a435857af71ec46cc87d755aed0a606d2)))))))))

set_option maxRecDepth 200000 in
private def T_R1_FB : WTree := N 87479964 (N 63787464 (N 38272476 (N 38272470 (N 38272466 (nl 38272465 0x16ed0351b723b8d712c7ebc6b4b971ba7af5430f 0x125c870aeb8b6e54ab0d3c70125bf28493f9aa81) (nl 38272467 0x16ed0351b723b8d712c7ebc43d030330b6b74181 0x16ed0351b723b8d712c7ebc43d4f260479ce7bc3)) (N 38272472 (nl 38272471 0x12444ad15245e6e8266f628514e1d446ebf9aa81 0x16ed1217565a98d3216af442abfe26a256699469) (nl 38272473 0x125e42339ad3e81f886b3a5729192f8f843f4a89 0x16d4d5ddbd1511669ce38ff1552cd54a51425e3b))) (N 38272482 (N 38272478 (nl 38272477 0x16d4c7181dde316a8e2a11d93f8899c3462d6111 0x125e42339b107ced1e17bc8762e5ff1eac354af9) (nl 38272479 0x16ed3e6834f1465dd578b57dd158d7dbffeb6f0f 0x16ed3e6834f1465dd578b57dd158e9c2ce24a56f)) (N 38272484 (nl 38272483 0x16d4c7181dde316a8e2a11d93fd426377830da73 0x16ed121756972da0b72dec0c8c72e187c79abd5b) (nl 38272485 0x16ed3e6834f1465dd578b57dd158e9c2ce24a56f 0x16ed3e6834f1465dd578b57dd2360a4519ba0583)))) (N 63787476 (N 63787470 (N 63787466 (nl 63787465 0x16ed044dd2d614cc84f588bcffbd4addb0d2c989 0x16ed044dd2d614cc84f588ba884d591fedd730fb) (nl 63787467 0x16ed044dd2d614cc84f588ba8806dc53ec94c7fb 0x16ed044dd2d614cc84f588ba8852ff27afac023d)) (N 63787472 (nl 63787471 0x16d4c81439908d600057aecf8ad33ae245d730fb 0x16ed3f6450a3a25347a652741d3021f51b6f7a07) (nl 63787473 0x962a0181c23c5dadb75921a54e26a3fc9ff1027 0x16ed3f6450a3a25347a652741d30ca3b7abc7147))) (N 63787482 (N 63787478 (nl 63787477 0x16d4c81439908d600057aecf8a8c72e67c0ae78b 0x92609881759909690f70c2fb8d5ca4e2f0b3097) (nl 63787479 0x9643db587259f60498e9087532e9e531e090feb 0x92609881759909690f70c2fb84933596ebc78dd)) (N 63787484 (nl 63787483 0x16d4c81439908d600057aecf8ad7ff5aae0e60ed 0x16ed3f6450a3a25347a652741d3033dbe9a8b067) (nl 63787485 0x962a0181c23c5dadb75921a54561e7ad23a38dd 0x16ed3f6450a3a25347a652741d39e3684f978bfd))))) (N 92947464 (N 87479976 (N 87479970 (N 87479966 (nl 87479965 0x124fb9a2dafb855386af6b3b96bda6e6a5c93003 0x16d33a38822e906e15bdc91bc0fe6f6c38f39fb5) (nl 87479967 0x9628388f705d530fce7692a95ea26951060d6b5 0x1706fcac356975505c41dc291ab71be72cb4e23d)) (N 87479972 (nl 87479971 0x16d33a3883daeaa22da93ba25a2a207dcb7b1fb5 0x16eceea371822db4b50a0b9015f498cbe611c323) (nl 87479973 0x962afd9d7495f49eb56affabffd8aaf80de1943 0x170737c2b5205cfdaa17ebddde1c80885a179e3b))) (N 87479982 (N 87479978 (nl 87479977 0x925ecf8f42525c8a10bfee08a7c30e8831ed645 0x9261949d27f4fedb3d0ccb0eac04c62eb7d79b3) (nl 87479979 0x962afd9d1ad227cfd2aa6ba36ca708226c5bea5 0x959dbbd85ba34cffa3cea3a8873358de69558dd)) (N 87479984 (nl 87479983 0x16d6843902fdf2e13c65a0a72277b879aadba0ed 0x125f5cd6a63b3903b3bf6c6b71836e0235b43d5b) (nl 87479985 0x965f9da562f67968781804503350c77673038dd 0x170737c2b3568f410860832753a024165f206bfd)))) (N 92947476 (N 92947470 (N 92947466 (nl 92947465 0x124fc8687a6ee8b5375b9da9fbf75f11a9dad003 0x16d348fe21a1f3cfc669fb8a2638287c60ee838d) (nl 92947467 0x9628388f705dafe4e2cd2b461cd7751bb621a8d 0x1706fcac35697b1dad8745b2e69a6bbeb3cce23d)) (N 92947472 (nl 92947471 0x16d348fe234e4e03de556e10bf63d98df376038d 0x16ecd01c16ac87963f7adfcd09fc55ffcd1466fb) (nl 92947473 0x962be9f76802d7b00d4e3961508c836a7d8fd1b 0x170737c2b4e3cd9a602f569499d154d6e02f9e3b))) (N 92947482 (N 92947478 (nl 92947477 0x925ecf8f42525c8a10c0127eeccd35a4a01ba1d 0x926280f71f2b34f6466895ec4c3f7c5e7801d8b) (nl 92947479 0x962be9f712085deadd6d9289c0429924ec0a27d 0x959dbbd85ba3a9d4b8253c4545685656dad58dd)) (N 92947484 (nl 92947483 0x16d6843902fdf2e13c65a2ee86c85a064dd540ed 0x125f5cd6a63b3903b3a8f8f24a9e01e1acb59d5b) (nl 92947485 0x965f9da562f67968781828c6785ae040a29d8dd 0x170737c2b3568f410860832753a024165f206bfd)))))

set_option maxRecDepth 200000 in
private def T_R2_HDR : WTree := N 2766794 (N 1743478 (N 1034518 (N 778259 (N 246374 (N 148499 (N 126883 (N 116969 (N 116099 (L 1297) (nl 116759 1297 1297)) (N 120329 (nl 119909 1297 1297) (nl 121274 1297 1297))) (N 133827 (N 130453 (nl 127093 1297 1297) (nl 131384 1297 1297)) (N 134774 (nl 134534 1297 1297) (nl 148274 1297 1946)))) (N 228342 (N 221354 (N 217994 (L 2595) (nl 221144 1297 1297)) (N 222749 (nl 222299 1297 1297) (nl 228118 1297 1297))) (N 232649 (N 231702 (nl 231478 1297 1297) (nl 232409 1297 1297)) (N 235799 (nl 235769 1297 1297) (nl 246149 1297 2594))))) (N 384509 (N 279899 (N 278518 (N 271754 (L 2595) (nl 272699 1297 1297)) (N 278952 (nl 278728 1297 1297) (nl 279659 1297 1297))) (N 286199 (N 282809 (nl 282326 1297 1297) (nl 286169 1297 1297)) (N 293624 (nl 293399 1297 2594) (nl 384283 2595 1297)))) (N 445259 (N 398024 (N 387659 (nl 387643 1297 1297) (nl 398009 1297 1946)) (N 438043 (nl 434683 1946 1297) (nl 438059 1297 1297))) (N 495659 (N 488667 (nl 445274 1946 1946) (nl 488669 1297 1297)) (N 600524 (nl 495674 1946 1946) (nl 777599 63601 1297)))))) (N 893187 (N 840134 (N 825509 (N 788593 (N 778469 (L 1297) (nl 788383 1297 1297)) (N 818984 (nl 791967 1297 1297) (nl 824849 1297 1297))) (N 830024 (N 828659 (nl 825719 1297 1297) (nl 829079 1297 1297)) (N 835843 (nl 835633 1297 1297) (nl 839203 1297 1297)))) (N 872969 (N 857024 (N 843284 (nl 842577 1297 1297) (nl 843524 1297 1297)) (N 872099 (nl 857249 1946 2595) (nl 872759 1297 1297))) (N 882883 (N 879689 (nl 879059 1297 1297) (nl 880649 1297 1297)) (N 889813 (nl 883093 1297 1297) (nl 890759 1297 1297))))) (N 954899 (N 936868 (N 929894 (N 893909 (L 1297) (nl 926744 1297 1297)) (N 931049 (nl 930104 1297 1297) (nl 931499 1297 1297))) (N 941159 (N 940228 (nl 937092 1297 1297) (nl 940452 1297 1297)) (N 944519 (nl 941399 1297 1297) (nl 944549 1297 1297)))) (N 991062 (N 981674 (N 980294 (nl 955124 2594 2595) (nl 980714 1297 1297)) (N 984342 (nl 984118 1297 1297) (nl 990838 1297 1297))) (N 1031114 (N 995144 (nl 991784 1297 1297) (nl 1030904 1297 1297)) (N 1032074 (nl 1031849 1297 1297) (nl 1032749 1297 63601))))))) (N 1538774 (N 1193833 (N 1045799 (N 1039034 (N 1035659 (N 1034728 (L 1297) (nl 1034952 1297 1297)) (N 1038088 (nl 1035899 1297 1297) (nl 1038312 1297 1297))) (N 1042649 (N 1041959 (nl 1041686 1297 1297) (nl 1042184 1297 1297)) (N 1045349 (nl 1045319 1297 1297) (nl 1045544 1297 1297)))) (N 1093033 (N 1049624 (N 1046024 (L 1297) (nl 1049399 2593 2594)) (N 1059749 (nl 1056149 2595 3244) (nl 1063124 2595 63601))) (N 1106759 (N 1096393 (nl 1093259 1297 1297) (nl 1096409 1297 1297)) (N 1143658 (nl 1106774 1946 1946) (nl 1147018 1297 1297))))) (N 1248042 (N 1197884 (N 1197193 (N 1194058 (L 1297) (nl 1194509 1297 1297)) (N 1197418 (nl 1197209 1297 1297) (nl 1197659 1297 1297))) (N 1211399 (N 1201274 (nl 1201259 1945 1946) (nl 1208009 1946 2595)) (N 1247817 (nl 1211624 1946 63601) (nl 1247819 1297 1297)))) (N 1309274 (N 1251674 (N 1248284 (nl 1248269 1297 1297) (nl 1251659 1297 1946)) (N 1258649 (nl 1258409 1946 1946) (nl 1258874 1393 63601))) (N 1534259 (N 1527734 (nl 1413899 63601 63601) (nl 1533599 1297 1297)) (N 1537409 (nl 1534469 1297 1297) (nl 1537829 1297 1297)))))) (N 1652561 (N 1595203 (N 1552274 (N 1547953 (N 1544383 (L 1297) (nl 1544593 1297 1297)) (N 1551327 (nl 1548884 1297 1297) (nl 1552034 1297 1297))) (N 1584659 (N 1565999 (nl 1565774 1297 1946) (nl 1583999 2595 1297)) (N 1586024 (nl 1585079 1297 1297) (nl 1594783 1297 1297)))) (N 1635059 (N 1631249 (N 1601951 (nl 1596134 1297 1297) (nl 1602434 1297 1297)) (N 1632329 (nl 1631909 1297 1297) (nl 1633274 1297 1297))) (N 1642453 (N 1636649 (nl 1635689 1297 1297) (nl 1642033 1297 1297)) (N 1645813 (nl 1643384 1297 1297) (nl 1646759 1297 1297))))) (N 1697399 (N 1687049 (N 1653524 (N 1652834 (L 1297) (nl 1653059 1297 1297)) (N 1685894 (nl 1667024 1297 1946) (nl 1686104 1297 1297))) (N 1696018 (N 1689254 (nl 1687499 1297 1297) (nl 1690199 1297 1297)) (N 1696452 (nl 1696228 1297 1297) (nl 1697159 1297 1297)))) (N 1736714 (N 1703699 (N 1700309 (nl 1699826 1297 1297) (nl 1703669 1297 1297)) (N 1711124 (nl 1710899 1297 2594) (nl 1736294 2595 1297))) (N 1740599 (N 1739654 (nl 1737674 1297 1297) (nl 1739864 1297 1297)) (N 1741499 (nl 1740824 1297 1297) (nl 1743268 1945 1297)))))))) (N 2391479 (N 1970774 (N 1804904 (N 1754774 (N 1750436 (N 1744649 (N 1743702 (L 1297) (nl 1744409 1297 1297)) (N 1747062 (nl 1746838 1297 1297) (nl 1747784 1297 1297))) (N 1754069 (N 1750934 (nl 1750709 1297 1297) (nl 1751399 1297 1297)) (N 1754294 (nl 1754099 1297 1297) (nl 1754549 1297 1297)))) (N 1794326 (N 1764899 (N 1758149 (L 2593) (nl 1758374 2594 2595)) (N 1771874 (nl 1768499 2594 2595) (nl 1793878 63601 1297))) (N 1797959 (N 1797238 (nl 1794809 1297 1297) (nl 1797686 1297 1297)) (N 1798649 (nl 1798184 1297 1297) (nl 1804679 1297 1297))))) (N 1903259 (N 1852183 (N 1812149 (N 1804949 (L 1297) (nl 1805399 1297 3244)) (N 1849033 (nl 1819124 2594 2595) (nl 1849259 1297 1297))) (N 1862774 (N 1855559 (nl 1855543 1297 1297) (nl 1862759 1297 1946)) (N 1902583 (nl 1899658 1946 1297) (nl 1902808 1297 1297)))) (N 1916759 (N 1906409 (N 1905959 (nl 1905943 1297 1297) (nl 1906168 1297 1297)) (N 1910009 (nl 1906634 1297 1945) (nl 1910024 1946 1946))) (N 1956778 (N 1920374 (nl 1920149 1946 1946) (nl 1956553 63601 1297)) (N 1957259 (nl 1956809 1297 1297) (nl 1964009 2595 1946)))))) (N 2308274 (N 2065274 (N 2010809 (N 2007402 (N 2007177 (L 1946) (nl 2007179 1297 1297)) (N 2007434 (nl 2007419 1297 1297) (nl 2007659 1297 1297))) (N 2014874 (N 2014409 (nl 2010824 1946 1946) (nl 2014649 1946 1393)) (N 2021399 (nl 2018024 63601 63601) (nl 2021624 63601 63601)))) (N 2296979 (N 2286884 (N 2173274 (nl 2122649 63601 63601) (nl 2286224 63601 1297)) (N 2293619 (nl 2287094 1297 1297) (nl 2296769 1297 1297))) (N 2303967 (N 2298374 (nl 2297924 1297 1297) (nl 2303743 1945 1297)) (N 2307327 (nl 2307103 1297 1297) (nl 2308034 1297 1297))))) (N 2354143 (N 2337704 (N 2321774 (N 2311394 (L 1297) (nl 2311424 1297 1297)) (N 2336624 (nl 2321999 1946 2595) (nl 2337284 1297 1297))) (N 2345174 (N 2344019 (nl 2338649 1297 1297) (nl 2344229 1297 1297)) (N 2347379 (nl 2345624 1297 1945) (nl 2348324 1297 1297)))) (N 2361824 (N 2355524 (N 2354577 (nl 2354353 1297 1297) (nl 2355284 1297 1297)) (N 2358434 (nl 2357951 1297 1297) (nl 2361794 1297 1297))) (N 2387684 (N 2369249 (nl 2369024 1297 1946) (nl 2387024 2595 1297)) (N 2389274 (nl 2388314 1297 1297) (nl 2391269 1297 1297))))))) (N 2554199 (N 2426624 (N 2402774 (N 2397989 (N 2394419 (N 2392424 (L 1297) (nl 2392874 1297 1945)) (N 2395799 (nl 2394839 1297 1297) (nl 2397779 1297 1297))) (N 2401393 (N 2398949 (nl 2398724 1297 1297) (nl 2399624 1297 1945)) (N 2401827 (nl 2401603 1297 1297) (nl 2402534 1297 1297)))) (N 2412194 (N 2408561 (N 2405187 (nl 2404963 1297 1297) (nl 2405909 1297 1297)) (N 2409059 (nl 2408834 1297 1297) (nl 2409524 1297 1297))) (N 2412899 (N 2412419 (nl 2412224 1297 1297) (nl 2412674 1297 1297)) (N 2416499 (nl 2416274 1297 1946) (nl 2423024 2595 1946))))) (N 2506212 (N 2459669 (N 2455602 (N 2429999 (L 2595) (nl 2455392 63601 1297)) (N 2456549 (nl 2456519 1297 1297) (nl 2458976 1297 1297))) (N 2502642 (N 2470049 (nl 2459699 1297 1297) (nl 2500874 1946 2595)) (N 2503769 (nl 2502852 1297 1297) (nl 2503799 1297 1297)))) (N 2513924 (N 2510099 (N 2509586 (nl 2507144 1297 1297) (nl 2510069 1297 1297)) (N 2510549 (nl 2510294 1297 1297) (nl 2510774 1297 1297))) (N 2551499 (N 2524049 (nl 2517299 1297 1946) (nl 2524499 1946 2595)) (N 2553476 (nl 2553252 63601 1297) (nl 2554169 1297 1297)))))) (N 2662168 (N 2571299 (N 2558024 (N 2557319 (N 2556612 (L 1297) (nl 2556836 1297 1297)) (N 2557544 (nl 2557349 1297 1297) (nl 2557799 1297 1297))) (N 2561399 (N 2560904 (nl 2560679 1297 1297) (nl 2560949 1297 1297)) (N 2564549 (nl 2564324 1297 1297) (nl 2567699 1297 1946)))) (N 2611559 (N 2581874 (N 2575124 (nl 2571749 1946 2595) (nl 2578499 2595 2595)) (N 2608409 (nl 2608393 63601 1297) (nl 2611543 1297 1297))) (N 2621924 (N 2614919 (nl 2614917 1297 1297) (nl 2621909 1297 1946)) (N 2661943 (nl 2659018 1946 1297) (nl 2661959 1297 1297))))) (N 2712809 (N 2665784 (N 2665317 (N 2662409 (L 1297) (nl 2662634 1297 1297)) (N 2665542 (nl 2665319 1297 1297) (nl 2665769 1297 1297))) (N 2676149 (N 2669174 (nl 2669159 1297 1946) (nl 2675909 1946 1946)) (N 2712553 (nl 2676374 1946 63601) (nl 2712778 1297 1297)))) (N 2719559 (N 2716152 (N 2715927 (nl 2713259 1297 1297) (nl 2715929 1297 1297)) (N 2716184 (nl 2716169 1297 1297) (nl 2716409 1297 1297))) (N 2723624 (N 2723159 (nl 2719574 1946 1946) (nl 2723399 1946 1946)) (N 2730149 (nl 2726774 63601 1393) (nl 2730374 1946 63601))))))))) (N 3863219 (N 3272817 (N 3153539 (N 3096658 (N 3052993 (N 2777624 (N 2773769 (N 2767019 (L 1297) (nl 2770169 1297 1946)) (N 2777174 (nl 2773799 1946 1946) (nl 2777399 1946 63601))) (N 3045584 (N 2878649 (nl 2824424 63601 63601) (nl 2929274 63601 63601)) (N 3046468 (nl 3046258 1297 1297) (nl 3052319 1297 1297)))) (N 3057524 (N 3056143 (N 3053217 (L 1297) (nl 3055679 1297 1297)) (N 3056577 (nl 3056353 1297 1297) (nl 3057284 1297 1297))) (N 3070784 (N 3067634 (nl 3067408 1297 1945) (nl 3070768 1297 1945)) (N 3081149 (nl 3081134 1297 1946) (nl 3095984 1946 1297))))) (N 3117808 (N 3103827 (N 3102719 (N 3097078 (L 1297) (nl 3098009 1297 1297)) (N 3103393 (nl 3102929 1297 1297) (nl 3103603 1297 1297))) (N 3107201 (N 3104774 (nl 3104534 1297 1297) (nl 3106753 1297 1297)) (N 3114658 (nl 3107684 1297 1297) (nl 3114884 1297 1297)))) (N 3148634 (N 3128399 (N 3121184 (nl 3121168 1297 1297) (nl 3128384 1297 1946)) (N 3147058 (nl 3146384 1946 1297) (nl 3147688 1297 1297))) (N 3150853 (N 3150179 (nl 3149969 1297 1297) (nl 3150643 1297 1297)) (N 3151784 (nl 3151077 1297 1297) (nl 3152024 1297 1297)))))) (N 3208002 (N 3168433 (N 3157811 (N 3154437 (N 3153793 (L 1297) (nl 3154213 1297 1297)) (N 3157153 (nl 3155159 1297 1297) (nl 3157363 1297 1297))) (N 3161908 (N 3158309 (nl 3158084 1297 1297) (nl 3158774 1297 1297)) (N 3165283 (nl 3162134 1297 1297) (nl 3168208 1297 1297)))) (N 3175649 (N 3171793 (N 3171568 (nl 3168884 1297 1297) (nl 3171584 1297 1297)) (N 3172259 (nl 3172034 1297 1297) (nl 3175634 1297 1946))) (N 3204642 (N 3185774 (nl 3182384 1946 1946) (nl 3185999 1946 2595)) (N 3205769 (nl 3204852 1297 1297) (nl 3205799 1297 1297))))) (N 3258402 (N 3219059 (N 3208949 (N 3208226 (L 1297) (nl 3208919 1297 1297)) (N 3215909 (nl 3215893 1297 1297) (nl 3219043 1297 1297))) (N 3229424 (N 3222419 (nl 3222417 1297 1297) (nl 3229409 1297 1946)) (N 3255462 (nl 3255042 1946 1297) (nl 3256394 1297 1297)))) (N 3263143 (N 3259349 (N 3258836 (nl 3258612 1297 1297) (nl 3259319 1297 1297)) (N 3259799 (nl 3259544 1297 1297) (nl 3260024 1297 1297))) (N 3269459 (N 3266518 (nl 3263159 1297 1297) (nl 3269443 1297 1297)) (N 3269909 (nl 3269668 1297 1297) (nl 3270134 1297 1297))))))) (N 3475558 (N 3323669 (N 3310649 (N 3283409 (N 3273269 (N 3272819 (L 1297) (nl 3273042 1297 1297)) (N 3276659 (nl 3273284 1297 1297) (nl 3276674 1946 1946))) (N 3309236 (N 3283874 (nl 3283649 1946 1946) (nl 3309026 2595 1297)) (N 3310154 (nl 3309929 1297 1297) (nl 3310199 1297 1297)))) (N 3317384 (N 3316693 (N 3313543 (L 1297) (nl 3313559 1297 1297)) (N 3316918 (nl 3316709 1297 1297) (nl 3317159 1297 1297))) (N 3320759 (N 3320278 (nl 3320053 1297 1297) (nl 3320309 1297 1297)) (N 3323429 (nl 3323427 1297 1297) (nl 3323652 1297 1297))))) (N 3381284 (N 3331124 (N 3327059 (N 3323684 (L 1297) (nl 3323909 1297 1297)) (N 3330659 (nl 3327074 1946 1946) (nl 3330899 1946 1946))) (N 3367783 (N 3337649 (nl 3334274 2595 1946) (nl 3337874 3244 2595)) (N 3374293 (nl 3370933 1297 1297) (nl 3381283 1297 1946)))) (N 3428534 (N 3424693 (N 3421783 (nl 3421333 1946 1297) (nl 3422008 1945 2595)) (N 3425158 (nl 3425143 1297 1945) (nl 3428533 3244 1946))) (N 3472183 (N 3435509 (nl 3435283 1946 63601) (nl 3435524 1946 1946)) (N 3475303 (nl 3472633 1297 63601) (nl 3475543 1297 1297)))))) (N 3814994 (N 3529544 (N 3486134 (N 3478934 (N 3475783 (L 3244) (nl 3478933 63601 1946)) (N 3482759 (nl 3482533 1946 1946) (nl 3482774 1946 1946))) (N 3526167 (N 3489524 (nl 3489509 1946 1946) (nl 3525927 1946 1297)) (N 3526393 (nl 3526168 1297 1297) (nl 3529543 63601 1946)))) (N 3638009 (N 3536534 (N 3533159 (nl 3533143 1946 1946) (nl 3533174 1946 1946)) (N 3536774 (nl 3536759 1946 2595) (nl 3583784 2041 63601))) (N 3805797 (N 3804899 (nl 3688634 63601 63601) (nl 3805573 1297 1297)) (N 3812308 (nl 3811634 1297 1297) (nl 3812322 1297 1297))))) (N 3829467 (N 3815999 (N 3815472 (N 3815099 (L 1297) (nl 3815458 1297 1297)) (N 3815759 (nl 3815696 1297 1297) (nl 3815969 1297 1297))) (N 3826093 (N 3817124 (nl 3816899 1297 1297) (nl 3825883 63601 1297)) (N 3827009 (nl 3826109 1297 1297) (nl 3827024 1297 1297)))) (N 3856484 (N 3840524 (N 3830159 (nl 3829469 1297 1297) (nl 3830174 1297 1297)) (N 3855973 (nl 3855299 64039 1297) (nl 3856421 1297 1297))) (N 3862708 (N 3862244 (nl 3862034 1297 1297) (nl 3862349 1297 1297)) (N 3862946 (nl 3862722 1297 1297) (nl 3863009 1297 1297)))))))) (N 4028384 (N 3930687 (N 3910469 (N 3880079 (N 3866579 (N 3864374 (N 3863249 (L 1297) (nl 3864149 1297 1297)) (N 3866096 (nl 3866068 63601 1297) (nl 3866159 1297 1297))) (N 3874259 (N 3873343 (nl 3873133 1297 1297) (nl 3873359 1297 1297)) (N 3876703 (nl 3874274 1297 1297) (nl 3880077 1297 1297)))) (N 3907109 (N 3887774 (N 3880559 (L 1297) (nl 3880574 1297 1297)) (N 3906373 (nl 3905699 64039 1297) (nl 3907045 1297 1297))) (N 3909958 (N 3909494 (nl 3909284 1297 1297) (nl 3909599 1297 1297)) (N 3910196 (nl 3909972 1297 1297) (nl 3910259 1297 1297))))) (N 3916784 (N 3913122 (N 3911624 (N 3910499 (L 1297) (nl 3911399 1297 1297)) (N 3912974 (nl 3912854 63601 1297) (nl 3913108 1297 1297))) (N 3916468 (N 3913634 (nl 3913570 1297 1297) (nl 3913844 1297 1297)) (N 3916559 (nl 3916496 1297 1297) (nl 3916720 1297 1297)))) (N 3921509 (N 3918149 (N 3917204 (nl 3917189 1297 1297) (nl 3917249 1297 1297)) (N 3920593 (nl 3920383 1297 1297) (nl 3920609 1297 1297))) (N 3927313 (N 3923758 (nl 3921524 1297 1297) (nl 3923968 1297 1297)) (N 3927359 (nl 3927328 1297 1297) (nl 3928259 1297 1297)))))) (N 3977954 (N 3964274 (N 3931409 (N 3930719 (N 3930689 (L 1297) (nl 3930702 1297 1297)) (N 3930959 (nl 3930734 1297 1297) (nl 3930974 1297 1297))) (N 3945149 (N 3931874 (nl 3931649 1297 1297) (nl 3935024 63601 64039)) (N 3964181 (nl 3963957 64039 1297) (nl 3964244 1297 1297)))) (N 3974368 (N 3967394 (N 3967317 (nl 3965174 1297 1297) (nl 3967331 1297 1297)) (N 3967604 (nl 3967424 1297 1297) (nl 3968324 1297 1297))) (N 3975284 (N 3974592 (nl 3974384 1297 1297) (nl 3974594 1297 1297)) (N 3977728 (nl 3975299 1297 1297) (nl 3977952 1297 1297))))) (N 4018229 (N 4014869 (N 3981794 (N 3978434 (L 1297) (nl 3978449 1297 1297)) (N 4014357 (nl 3988799 1297 64039) (nl 4014805 1297 1297))) (N 4017824 (N 4017731 (nl 4017717 1297 1297) (nl 4017794 1297 1297)) (N 4018019 (nl 4017955 1297 1297) (nl 4018214 1297 1297)))) (N 4021842 (N 4019174 (N 4018499 (nl 4018274 1297 1297) (nl 4018724 2595 1297)) (N 4021618 (nl 4019624 1297 63601) (nl 4021634 1297 1297))) (N 4024993 (N 4022534 (nl 4021844 1297 1297) (nl 4022549 1297 1297)) (N 4028338 (nl 4025217 1297 1297) (nl 4028353 1297 1297))))))) (N 4090274 (N 4072934 (N 4036049 (N 4028849 (N 4028577 (N 4028562 (L 1297) (nl 4028564 1297 1297)) (N 4028609 (nl 4028594 1297 1297) (nl 4028834 1297 1297))) (N 4031969 (N 4029524 (nl 4029284 1297 1297) (nl 4029749 1297 63601)) (N 4032644 (nl 4032194 1297 1297) (nl 4032674 1297 1297)))) (N 4069124 (N 4068565 (N 4068341 (nl 4043024 64039 64039) (nl 4068404 1297 1297)) (N 4068629 (nl 4068614 1297 1297) (nl 4068674 1297 1297))) (N 4072034 (N 4070249 (nl 4069574 63601 1297) (nl 4072018 63601 1297)) (N 4072452 (nl 4072228 1297 1297) (nl 4072454 1297 1297))))) (N 4076999 (N 4075814 (N 4075588 (N 4072949 (L 1297) (nl 4075393 1297 1297)) (N 4075634 (nl 4075603 1297 1297) (nl 4075812 1297 1297))) (N 4076084 (N 4075844 (nl 4075827 1297 1297) (nl 4075859 1297 1297)) (N 4076534 (nl 4076099 1297 1297) (nl 4076774 1297 1297)))) (N 4082594 (N 4079234 (N 4079201 (nl 4079186 63601 1297) (nl 4079204 1297 1297)) (N 4080149 (nl 4079684 1297 1297) (nl 4082579 1297 1297))) (N 4083299 (N 4083044 (nl 4082804 1297 1297) (nl 4083074 1297 1297)) (N 4083749 (nl 4083524 1297 2594) (nl 4086449 63601 64039)))))) (N 4194884 (N 4180468 (N 4130308 (N 4126468 (N 4093649 (L 64039) (nl 4126258 64039 1297)) (N 4127159 (nl 4127158 1297 1297) (nl 4129828 1297 1297))) (N 4133669 (N 4133202 (nl 4130309 1297 1297) (nl 4133668 1297 1297)) (N 4180258 (nl 4140659 1297 64039) (nl 4180438 1297 1297)))) (N 4183842 (N 4181158 (N 4180708 (nl 4180483 1297 2595) (nl 4180709 1297 1297)) (N 4181399 (nl 4181384 63505 1297) (nl 4183812 1297 1297))) (N 4184518 (N 4184068 (nl 4183843 1297 1946) (nl 4184069 1297 1297)) (N 4184549 (nl 4184534 63505 1297) (nl 4187909 1297 64039))))) (N 4235384 (N 4234453 (N 4231558 (N 4231078 (L 64039) (nl 4231108 1297 63601)) (N 4234436 (nl 4232009 1297 1297) (nl 4234452 1297 1297))) (N 4234918 (N 4234678 (nl 4234468 1946 63601) (nl 4234679 1297 1297)) (N 4234949 (nl 4234934 1297 1297) (nl 4235159 1297 1297)))) (N 4285542 (N 4245509 (N 4238309 (nl 4235399 1946 1393) (nl 4242134 64039 64039)) (N 4285092 (nl 4285077 64039 1297) (nl 4285302 63601 1297))) (N 4285799 (N 4285769 (nl 4285544 63601 1297) (nl 4285784 1297 1297)) (N 4292534 (nl 4288919 1297 64039) (nl 4295909 64039 64039)))))))))

set_option maxRecDepth 200000 in
private def T_R2_S1_0 : WTree := N 1476898 (N 889647 (N 761299 (N 701816 (N 696596 (N 661406 (L 0x8b728455d58ee47790637b47595f89030475e04ee3739b5b7f2d9b093c5d953fac3313da7ae65d85190a5ce0) (nl 696595 0x8b7558a0db68bc55e41f09eb08bb24cdd0d7e6baeaceb99c1baf641fa6e071f66500665f9527048ae0277f28 0x8c07a874c72b7a88663797269c5e3c743451c254f81bb1323a81b3c7d24095338254fbf83485110c7b663fe0)) (N 700556 (nl 700555 0x15694c09600526a698d72e3443bc5e92e48bab4e5907e23f31d61b3d6e879e6245849e66838c41a27f0b29d68 0x8bba88e2c89e31a2f3c4f969a7653e77fc97da177f91c8a066ad4f7c38a7500ca04fb0999f53e470fbfd5da0) (nl 701815 0x15694c09600526a698d8f87ff83baaaa9bae30b39feda753eafbc5d4e4c7d4919935d3861784ac6b3f7e67b28 0xb094dd0299118705e1bea282bffddff0e3c11bd76ebd5f4010ce6d407a10cba822052672053a4c23ef7869a0))) (N 721975 (N 719455 (L 0x15694c095ffe8574648b0be87775770b64a2d556964535a7f811e303323c2e5a494f78f28a5e7f826eb618728) (nl 719456 0xafbccf5bc33598fca63e2929a2ba735705393151fd5d548b758378b4209ff49b286069de0d7d08d8ee15e0e0 0xafe0d1a230b74b243e3ed9e02f71fd52c8c2baf9b8bfd486d02217dd2be45e095de8f883ea3015b1c65d00c0)) (N 727645 (nl 721976 0xb3f5139df10853f12c2a526423864929e57ec973a0ab089f07e610124b4c182f3ed11ebf78cc11fed50bf8e0 0xb41915e45f1dcf05ca0fd90d01402f4d342463e3560ea41e0f4c188a08e30ff7c06b8183250a13b7ad5318c0) (nl 727646 0x8a578d271bda286d5cf76ef68bacb9d83fae8a79163c2b53811b604995f5b3a5e0f66eec219e4fa792b54f20 0x15e1af8780256c1a8d58cd53c6e90785c46fa8f216ec8cced478c0fa5830889a7e2f5f0b0ae1b6d5ef9fc1f00)))) (N 788306 (N 762560 (N 761300 (L 0x227dc9377750d1edeca8302fbeeec36db35d28fd298c7e3a0edee5a58906521935876ead84c92e9a8cfdd1020) (nl 762559 0x21fedee963b4a7d0a1907f90580db5596688753d718ab3109c082d0894f7c4a9b7ef4488a74d35a56301afd10 0xb094dd028f86fdf3349fc61e954a1000a6578de93185ba0f7e0c993d3b7177ab88d455bf1ca50713eeffede0)) (N 782720 (nl 782719 0x15e07cf0ec16fc58d69c0b254bd1d5bc55a27e7a1225b2d4b97a25953d05b6387e7018bad9a102042c79cad0 0xb3f5139df6ca0c170eeffeb30fe16a286f93c604d023b8b0ba1197b32dec19efff95783da875bda8d4187120) (nl 788305 0xb41915e4c30166e0bbe7795d92a8288a6b970109a6f8d73741485af133cafd31cc67219fec830e4eedf05068 0xac14943379c2946bfe06079f9b766ba14e2d74b858bbed36ff5b63ea1b4e720154a5d71f579cb385df1848e0))) (N 807206 (N 802964 (nl 802963 0x173344dc33fba4f19191fbab78c26a148361dad5219ce145cd9a2cb6ebf179f071c8fcc65044861ab6bc1bbf0 0x2c5c823e6de1c16e9259ca2bf7d67f207e7da9d17385834ba770f57cd4e07fcb962debfbb439e730299dc820) (nl 807205 0x279bb8c99e8b326d2b70e2cc69a815c7efddaeb57af19a488481a339adb877f9a49770985bd5d0193a62da9c0 0x8a9a76aeffcf3fcd11cd5bd6a84d4013f9cc05f40385705922532e825ed3a2d3dc9cbe932157feadb00d4f20)) (N 808646 (nl 808645 0x15f01af480946285eaf50c270320c5087ea591880a6079efeb3eea1bcd7d53efb9bb4ffd50789098a6fead988 0x15c5a6718c047bad8170e2cd98cceac13e2924a7020fc3b39a4a0d9b3d780b6a8f9319ef76b3ff95595c35f20) (nl 889646 0x15e1af87987985d02bb846ea74d29c065d2eac5f695e06e49fd03687520b9f0e13babcda0e622f489a0dafd20 0x5589402a0595d257a1c6b07ef5a77cd17fdcb53e0cf7fa80155284e9deb052d46ab508557036f9c8a33e4b520))))) (N 1370053 (N 1328125 (N 1307965 (N 890997 (L 0x557d31b023ef8105842bb3c4cfa7927f3045aa8f5fe7834fd654a07268257b4d48c4923b8bdd853c135a8d0b8) (nl 890998 0xf24fcefe0f830ad5459f4ecc34ac7bf00f25af0a729b8192ed8f8b59dd3650cdf5ed7bcef43023d210db088b8 0xf3c0bd293b917d3e0e7708abba622298ddfd21f48d68c742c17dbbc5c65371be943068e634e44193680423888)) (N 1326865 (nl 1307966 0x1135ce05cc69b96ee26629497c102770929c5ed729f879bc98f3bb11a43e523921806ebc55a47869245623288 0x1135d640d5351a78817bb3ef06315d67c0b2bf5fd305b7f1a2c09270e5a4ed8a5cf020fc12b46d996aa3f4e40) (nl 1326866 0x13b976b17e7f6ad4cd60c38cb834dc00589e429dfeacbe3b1104839a682798f463a144567dd8c1c108cf69a48 0x13bbb6d5e5a4b832c0e748a477438dc4f54c11b77cf76ef673522c02787892160fbb8769fa8b209795495f3d8))) (N 1336495 (N 1333795 (nl 1328126 0x17f1baf3abdc460b2e4b120aad7ab7b82682cdc04e7ef313cfe341c2cd2395dc580d8ef1f0cfc449a350b3288 0x17f3fb18140b3c144cb847d14906397e276b5ba0b61604d8dad58a9ad3bead9975e3b2787e2566771c7490c58) (nl 1333796 0x1560916d8c879ccc9868837a402dc91941447fde40b6db7b99638c313406975d737ba732420ac919c1720c988 0x15f01af4681d7bf2cb9e2be42476fb792ea7fb8cecc2e36f3f009f68156cfbf138d42f4d7e7f1b8e24f3392d8)) (N 1368709 (nl 1336496 0x15c6e2b963cfe97cb539d316d9f87522937a27defe616903457fe9ba587ff036fb90de064d5c36df3d7a4f848 0x15c635e1aaef9ab30f52f3363e7ff848fac20d1639a26eb3a692b06de27e9eb6b39733aac21dceae5dccbce58) (nl 1368710 0x2c1e43cbd6c6366bec59348a9a52441061c90bcdc83ba462b6e7ce99034f21dba0dd3050d3e187bff4dce688 0x162d648b0eac734803323244070f232cd77284e56fd54f58ed004647259761075fa6abfa57d787c12c3a1430)))) (N 1394456 (N 1388870 (N 1370054 (L 0x265ca42b1d85460f5b746edc70b4e1d80cd3dbb47e801af763e1467d7d26c5544522ac802fdf318021e803988) (nl 1388869 0x274a02b5bfe174b29d645ca33c416f1ee6f1e8f088c933215bf8bf8615e301d3fd4c8ed1ccab470ddf1cf42b0 0x1f5432677b3f991b95b3e2f7619eb4ac7830dcdf491c851c928d10547e06da860986037b05cbe24ddcb50cd48)) (N 1390214 (nl 1390213 0x1f56728be90cf3dcdab89574a0ef6f46dbd84ba501f9589af24b7d3b5712999ddfb9369bd61c7df492df0dc90 0x27c4baebd760ba985c2592f0ae568ef9ad846be7c3b7d39d6892f05696f3901f0441b2710cedb29fbb58e7288) (nl 1394455 0x27c6fb10435d88cc55302d5b9ddb3d407f76d363c91f8e1e229efb037b21fa58ccc8bcb8ab38fab3fec05ae18 0x1560916d8c879ccc9868837a402d137be9e703d1783dd4bacc444560c32cd98559826a068d8ec2ee24bbfb688))) (N 1414616 (N 1395896 (nl 1395895 0x15f01af46dbbe0aaf23ca81fcfa452ea27479691f30415517ac321d52217b2d160170b5653fda00184f5cf818 0x155790e0fa925e41c90d03216981974c6b8b5de7ab29531e1832a95247e1c34f8bcd57a017a64ed092090d8c8) (nl 1414615 0x15e1b30d813e31d0501f2c264fed4bc8f640e4faee3941a285f7c2a5cbe51b6d7a16cb27516150e1adccb1608 0x17c037d2c622df1c1a5209952b5101020b0f148708e7bdd7bd35a678231be367ff68e03ad53d74b57573d3810)) (N 1414796 (nl 1414795 0xb164f17a6f3aceb9d4c6c803d9db40c4da9274a6da3689f36e9bbce227e9da0410de7e498ffeb010ea3889b0 0x1560916d8c879ccc9868837a402dc91941447fde40b6daae8395c98bf783934bf33c4ed1c313ebc072a144d5e) (nl 1476896 0x15f01af480759b7e023b2864ca59aea33a048daa4709ab0a4cae316b1c906cedce2b6d5d8f2a648b76472fd20 0x19a92fce2fe328dafd5e6b89beebf4b700b6712d1c08a1a36426b6960814a2a1c6cbadee27a6431e453b25e08)))))) (N 2305699 (N 1677956 (N 1671109 (N 1630525 (N 1478247 (L 0xc96b0f730d8c256741189687130ab1097b4fc8d5192d0f8f2a273e54991e98f3a6590c125bc48971dc660acf0) (nl 1478248 0xf24fcefe0f830ad5459f4ecc34ac7c03b23900572347d4fa19bf993b83a23d344cb98f4a6a69b1f9c91a2b0b8 0xf3c0bd293b917d3e0e7708abba622315b3d35da539b0472e114181bbb16f3e4929af77095b5224b47b4c5a488)) (N 1636195 (nl 1630526 0xa24a9e1605b2bf5051e5e5544465cb2fdf054cd6097be389aec6c32578c7d70950391526d15590846918beb0 0xa2514e0d2ace2b413a1dfad6ec99db09312815005e96b4bea1d801cf14431345840f7a9d59138f876bb5d3d8) (nl 1636196 0x15f0e8b843fc46e57b6a7cd882a743666e2f04e686705b2d67b59993a4599393d4ec34a4a37715f0db33755b0 0x15f01af468249323db92ea45d014d46e2d0aceecda68534ad5b908a830937f8439cb500eca99f4a72150a0ad8))) (N 1672370 (N 1671110 (L 0x2349409658e7633807f871c8dfa0745efc78169271e11f77963a31f13ef07c19a526af6b3446db444b766d630) (nl 1672369 0x234b6c27318d9e6710f50fa3222010dd473e13c64d6e417f39535064a978f40057bb8096159af9f2a6c7ae320 0x1f5480984ec951b10ca20f0bd658e75214e4950960d38a0514f7c47c08681b21ee53ce09dd24c94ef58968630)) (N 1673714 (nl 1673713 0x1f56ac29269b573e845af52dda6501af8c3e9889ef422749c468b3be3f72e56db1cc9485b6d4918712941a320 0x27c5091ca919e6a0870b54952f4509b0fb41a1037f6bc1088f546f5883bd936efbc006ebe80a963999d57f670) (nl 1677955 0x27c734ad82bd284f82cbbe97c218212b0f935a66f445b895efc03cd6a01356677a3af76fce5cdee90614cb4a8 0x15f0e8b843556e20ac6c0ff3af18f31e61d808676e699241ff6237f960eec37f7906bd4b6ddfa6a983b6860f0)))) (N 1717015 (N 1693957 (N 1679395 (L 0x155faf16205cfab846aeb6fa882222e53221a634020353f7c1ad2504c7f6887c0b2e86eb32b4d4d7105e6fea8) (nl 1679396 0x15e367e2e2b5f90f9c286857e055d3fec408b75e0f725fcb7691b27fc8add80809c02082ce0c8decc097970f0 0x155615a8d67a85b18d692cc4ea2367613d17e217c40dfb1afde2d2d04e3a9f98c0dff1e0e3ebe7f5be0b49070)) (N 1696855 (nl 1693958 0x279c868d62d12ede94263c896eb734284d50babe5fc8110833ad06c72c071364ad5a5d3fd08f4aadeaa9e7670 0x279bb8c98d37b49aa36c23fbc53b2bbb19b7933f734707237eda0cbd9c77d23cecd00152cab330d76958d7908) (nl 1696856 0x15f0e8b843fc46e57b6a7cd882a8109b3e88d8822116bbdcfbd5f9ced3dfcec332d62b6be5d3672f40684c2b0 0x15f01af46dcda1b7f1cfc6216b180f9111777c6cb32c4051aa0db61b9ff2091d36c56333872b25712e1d19608))) (N 1760396 (N 1717195 (nl 1717016 0xb20b9ceaf35370846195e24133a1a8cb2ba090e89ef5ece4220fc08865fc2a8576f4d57c387a5c1180ced038 0xb1fec0aec4926d8fa1a8d282eb9257be37d61dbe411c339dc1ca81f85782f1e8471b2bd458750d4d18c7c1d8) (nl 1717196 0x15f0e8b843fc46e57b6a7cd882a80ca6d8ddce675fd3fd1a2e15cc01430222881fa24836cac8b3cbe02fce586 0x15f01afb36cf52fcba726aa1e867e62c3c9c16677382fe4f5e9925e8943a63a9242d40a2143decd2c70d34c60)) (N 1761747 (nl 1760398 0x197f4d632fdaaeee7a3dec20193a81dcaeb4e820139c09341183935edb80aceef8a94a200d97a91e2f17cd870 0xc96b0f730d8c256741189687130ab1097b4fc191be5d1353f892baf4b8e0e2490f8eb413e797a0dd5b414a518) (nl 1761748 0xf24fcefe0f832aa7d033f808a57d0399536354620a5c946647da9f99ff36ddc5805f7fc85629d85f9319a7a60 0xf3c0bd293b92478ac895ced0878fca2858f2bd0f1b4675cb7f7f97efc30dcd51f2053905484e8684b64c54218))))) (N 2628260 (N 2325956 (N 2307056 (N 2305700 (L 0x22005da27c9f2d6edaf396764b4212849247be27e608a8b3976b298dbf5dc47e72ee853002c06d7ea2a1e7798) (nl 2307055 0x228a7c4e0e76aa38c5a999157ce45da945fcfd2ea10f0a89b9ac69a9acbb3bb8b6dc50abeceec1795f8394e58 0x17302ebf65d7410f89abd7a5a024661394fb67e574ca52c2c01d0a5fc4a996180455f541c588d7dd3636f4ed8)) (N 2325860 (nl 2325859 0x173344e2b20a1cffd519e34ee89f9a596aca1e91b2efa6ec8c92fc96a9dbb1f024a4c28e72c774c025561bbf0 0x2a2623f1a6f21ef258d0c4b7973c98278538725c7d5e184c375d0bdd6e9a4fb78f50add0ceb84dfb445ad558) (nl 2325955 0xb164f17a868999dacf7e992ef2d0a09e7c9292118d043d711542ef93369ced5c0e7d7efeeeecbd5bbabda9b0 0x1560916d9230ab60aea07d701d7624ee86d2dbf36159f303c2777be24e4a2acc3b03cfbe1f617cbeaf2c1d558))) (N 2388147 (N 2388057 (nl 2388056 0x15f01af4802b0773473fbf6ba55cc272528aaed780caf07c47b24e91f5a5e9ece7b5a8df20af7bd4893d889b0 0x57e8e68f397beaabc8e9a4e36292981045442a669d95977d5209b1c1a5d8795e876ca89d1fecc9a4ade0d65f0) (nl 2388146 0x557dde87dc9a9a31ae892a9de331b1de3f501fcd19b3a6c8b6950631fe791ec1888519c25f6ee80fb1028ce18 0x55894029fff76b66831ebea3a3d48e7a62096dd99a2613db10e74d4e3a1a6a6c169709bc4fa11a1644ee36700)) (N 2608100 (nl 2608099 0x557dde87dc9a9a31ad93f41cdab28e6bf8dd305acebc3a239f10c3edb2e2b1b948ed08d3bfe816a1eecbfc1f8 0x228c34a464f4850bf83a38fa00e5bae041d143aaacab4f759da5d9d07c22bb44c6befddc03a2002364633fd40) (nl 2628259 0x228a7c4e0e7dc169d59e5777288308061132e9e2a71e8139ef01942836b91fe96ab737156a4ed9ccec0afde30 0xb20b9ceb5737085f536d8291c515a927cb1bbe17a6f22af6c501f3a9f29136a6dec92696c868c1f56d70de40)))) (N 2932003 (N 2671556 (N 2628355 (L 0xb1fec0aedb278091ccd9327014dc55c3ae664cca29e7a444dca3d0c8b682f56675b5060e71f7fc3f886d6fd8) (nl 2628356 0x15f0e8b849a5557991a758b41daa922c65ed000ddb6f1a84cd34eccda3cf10421a6cbc4b5c649030e40d7de40 0x15f01af48095909567c55aaddca313f9cfa3bcca1f99325f92a0c5b53b7582e8d52e329fcd0211b0fdef971d8)) (N 2671646 (nl 2671557 0x57e451b2d4609f876fb0742e6148676a67ec0422fd57dad54809c08b129e7c9220c24279c413df78dd277e058 0x557dde87dc9a9a31ae892a9de331b1de3f501889bee3aa8d850082d21e3b68172a0fc2598bde880fb10a46640) (nl 2671647 0x54fda2c5553075c0fdf14752a7d546925115b6a4c05be1439fde932784f9e0d89f511522159280162ec32d568 0x557dde87dc9a9a31ae86ee369c859efde67db47b1732a08ceb989cd208b489331f457eb3e21a99eeeecbfc1f8))) (N 2973956 (N 2932015 (nl 2932004 0x275001b7b9d7828b56e39864335fafdf96301780dfa8d07c6712fa6db8a06bdc96820fdc4355ebad0df7403a8 0x274e979236eb19895fde7bdc12426901bbe067a4309ed1525e110b46fb0c26ae8d25a97f6903e8a2632991fd8) (nl 2932016 0xb20b9cec820da9a99f21fbae14b9ddcf3388d0b264b5051a135f0e02bfbfdc44bb19c5f7adabb38145cf05a8 0xb1fec0aec4926d8fa1a8d282eb92efa040c0e6d1a293f287fb536b149df28d8ea7b3602a088b82d698f421d8)) (N 2974046 (nl 2973957 0x55073fb89a83cbbaac432127d70780e3178580d0017d185ae9b92fbb95842b60744ed690f77f4d0c5bfb158a8 0x557dde87d6fc33409048773cdc54e21cccec631ded4777eba59665e280844c8f6de3f3c560a1d5b49adc20af0) (nl 2974047 0x55073fb89a83cbbaac477d716768dd0dbb57db8dcd15b1239577e4457cb5c3106f6e90b0b88387732ecae7420 0x557dde87d6fc334090479ec1eaa67a123f51f1b9ab469c48131f5aea803dd8a8ca0a2072a312dd27b497e6bf8))))))

set_option maxRecDepth 200000 in
private def T_R2_S1_1 : WTree := N 5946374 (N 5283896 (N 5013800 (N 4913906 (N 4730299 (N 4669556 (N 4665596 (L 0x8bfddf0f85fc7b7984861a2a1d52401a9c861c200c7d62027823d8c36b755978def518617bd63884cf2eed66) (nl 4669555 0x1182c125d03d98a4d3d763d1b9bb5051057863cd8b1ac4d81ea31ea4db9c4fb8d063178e6c5d60db62299dffc 0xa6b27458393744565ee61a440f07a147051ba3a97e8830beb633397edbf3183e0f9366fd89dcb0e3ee93ca66)) (N 4670815 (L 0xa6d6769ebad196ac831bf638f6c7af32e68e17b0d50e3e2f70ede0d9b8a8ba94b03b3dc509156fa4ae2189bc) (nl 4670816 0xb35b411ec82942d063fbf518df70c870e29176ccbd2c88ddd2f02b830c850ec9c3789de2f26125a29a7df9b4 0xb37f43653a7a24d575680af5bce07e2e06af91da7ad67fce719e16c6f7ee377d1c6e52382c001395bb9588cc))) (N 4731560 (N 4730300 (L 0x1e32e73bb963440487fb9f3ca4e9ad883839d0ab409bad18bacfae029a16d1ed5a57872a74fdca4b732635166) (nl 4731559 0x1e3527602690ccd46797a02a44e93d38fe4c79be91ae1be9cb67dfeb67d8890fc56a6b037f41fd73f8e3e0edc 0xb35b411ec17d75188f2c49727daf14fd02f3233312ebe4262bf01a31cda45394d89f4fb360bbe1c0d71c6626)) (N 4751804 (nl 4751803 0xb37f43659e5dbcb0673fab464e5485880c6f002a0106282c46744c704565cf0f2a16e01e8bbb4d2060e95e24 0x265b6b332264ab8841a841f94a73fe04446ea880464f1b0feb19c97667320af5f710d9737eb60edea2bc0f9b4) (nl 4913905 0x274e975d89e3e55e5ce269975794c27c8f77ed8a2ed301ff5b36b4b9a77ab393e10d36363c98a6aa5062ca084 0x47a1554e0494baa05d6b41d44cd931aff1436e71bd33c07e331e9ab20abbe06b57e14ec2599836fcb8f94c20)))) (N 4971955 (N 4953055 (N 4949095 (L 0x8b7555560b1774fd58c6621e32623944d7f80e64c43c55b82e5e72d272a570f5044af456fcc89bf5c7af62b4) (nl 4949096 0x4836796cf66a20dacb7c8a85814c8de788ecead36526950e24042a98d041ea75dbf03f982465c41305da5a60 0x1577bac11853752700fdbc227594cc8ce1e8dbfc9a7aedfbd9dce291e1ae73187b59c3662228c8af2dd250e8c)) (N 4954315 (nl 4953056 0x281f57a42aa64dd0ddec03ac83b2736ac051ecdec8b4572a9aacd01e7fb2b351cda7e7c061190a96b9efe760 0x284210b142c7992985ac29a54bde302d372754b4ab724022d64924b2e9829fd929d3be0eeab30d82e8acb84c) (nl 4954316 0x2c579be65875422d6e0a64d1193756d1356f39ec4dd06f00a385068f22f283b62a85e96e71febeadbad7e760 0x2c7a54f36fbada0fa07167adf22832fc910c5d6fa7b858924b5dba55a35d010a160dfe0178043a3709e51f34))) (N 4974476 (N 4971956 (L 0x6beba053f2743f4f0b831c8887a8c4ca59d459d06a6845245bf6d475c3d3b59698b0a1fd4969dea8e403d3e0) (nl 4974475 0x6c0fa29a5ff5f176a383cd3f14604ec603d47d5c77fb720f1e5cec29233bc4858a148123c5649a1e8c38d0cc 0x7023e496204333ab9ba17dad1d396f445e44317ecd2b535ac1c5d7b9f4ca9a527b1d8288ff7d98bcb98966ae)) (N 4980146 (nl 4980145 0x7047e6dc8e5c75582f54cc6be6224f94b3f658d360b52ff8843c01b4133ae010abf04d5ff33759ac151458cc 0x46865e1f4b18cebfc26371835e6c58cdd0505f825b0737e3d94a5ba2de7eb0d8ce35ae3eeddd1a8b5d962a20) (nl 5013799 0x15e1af52d32057a504a342d6f98378cd33491cffc7ff464d589e8aeec32fe000749d734b0e6b5047bbdfd5f0c 0x2227f56a976e43a88b742e6d4fb16c718fac114061fa78a032ffccf28ae92ce12285ed58d3646910015776b20))))) (N 5142147 (N 5055463 (N 5035219 (N 5015059 (L 0x222a20fb6ea6a95694bdf87b00c1f532a6c53146460f6ebc979904111b32eb5574eb4d73b118ecf7808c93d6c) (nl 5015060 0x2c579be64b24b91573ad1af2bcee82f0d4ef4add6dd07acffb109468050e88ae513f158de4fe1df9bfc52260 0x2c7a54f3d39e71ea924907fe8390b8757c4d571ddd19ef2fda1eaeadbd4cbb9b14e2d692b668bd46233dbcb4)) (N 5040805 (nl 5035220 0x7023e4962608b2697434f211f4cfb9474cc29966b5c24d48faff417c4174b1c558e79e5e4a32ff023617ee60 0x7047e6dcf2400d33212c6cbc779679fda6a95e44e002b1c1ea15ac0306eca6830543ad3be8b0544355b19074) (nl 5040806 0x6843652ba9013abe634afafe8064bd14a2c89d36c5c6cfed64ceefb66d81c4f41c68a99ba9d8ca69a9f923e0 0x173344a786f6907c08dc712eab5cdb5bf23b5b2364cc97d296783f9dfb910db1bc60fa575e2baf9d581c2fbfc))) (N 5059706 (N 5055464 (L 0x26a83e39b7070d632833cdaca0ac5ca3b0d766543265d3913379ea86497a2890568507f921e1766aed56e5320) (nl 5059705 0x26aa7e5e36c8a98e582464d713dbea4ea7f68cb882bfad39260e10a9aee084e10866fc8db5fda99880e082cac 0x46c947a72ed515f5ded522639bc6e8c0e699ade9ce32d83a956a0b6637b8152099703961a99415917aee2a20)) (N 5061146 (nl 5061145 0x15a7c8020da66dcd14287d7ec9c158595bbca9ad8cbc94593a216372902ae7ec99e371703c3d04b475c4d31e4 0x15c5a63cdeff6737f8bb5850cb675c08ae9b27219fa69d755b74f7853f48a4b01a05c0a51a54326b7644d3a20) (nl 5142146 0x15e1af52eb74715aa302bc6da76d0d4dcc082225d3b4d00f5bffa61168004aa497ae5aa68e2503a7e089c3d2c 0x55893ff55890bde7453406bee779d04720020f07ad3c5d75961ffa2f6e9f0fcf200d974f0a524a80819fc552c)))) (N 5237815 (N 5232595 (N 5143497 (L 0x557d317b76ea6c9527990a04c179e5f4d06b0459002be645572215b7f8143847fe1d213525f8d5f3f1bc070c4) (nl 5143498 0xf24fcec9627df664e90ca50c267ecf65af4b0190bceb86f1bdbc249c73398174c38dbe16d306e07775ff5f0c4 0xf3c0bcf48e8c68cdb1e45eebac34760e7e22747ad7b8cca191aa55085c56a26561d0ab2e13bafe38cd287a094)) (N 5236555 (nl 5232596 0x8c07a529f6d6aa04033de8a29268030a6b5682164730cd558c9730e981f3d075ef1a1cf4813030fe2bbbe76c 0x1577f45e55de48b1ee0961d5fd91bce0c4546ce4a37614812fd18877277fc0222328c1e6079b7f587b7438180) (nl 5236556 0x28243ab1631365161d47eae8be3d54e2a7ba3b639dec1182bf0dfb8663bb85672dae9d49b33c6b81dfd1746c 0x2845aa851b74d1d8566684ddcbab2537042e728222fe7bf626493f783eca49272a85fedbd1de7817c2cb2b40))) (N 5274356 (N 5237816 (L 0x2c5c7ef3911b299c45a378df453703f88a8ace6e0c001fce8c8a14fa8dc7c5adf789f9a768c92b98e0b9746c) (nl 5274355 0x2c7deec7489d1c50139b27a2782ec866e96067061d5ed008d3fe387e2b4cba3fe9d1d3ad0701824be4039228 0xafbccc10f2af481278761ca0c629f7a1dabe425bbb9b7f841f82cd5b6fa5c6915d70a3933e597f9409e560ec)) (N 5278136 (nl 5278135 0xafe0ce576a57cf1a27c915548379dfce4914fbfb1eee018e8e62fdb873c0594153bc1578cff2a3c41c9458cc 0xb3f5105320b70c98a0d1aa974d2f488dcf9017166d7093b2e729968a3caa54745ad73c492945f9a7df6af3ba) (nl 5283895 0xb4191299981f3646cc4be64d429a35d229ba76168facc4ccd9f00e0cdfde57177d92e660babb5a732eb0eb9a 0x8a5789dc4b88e114d19ec729b553ce4f46ceb222efa9c76f93ca6ef60245fe369ee395d1ed12c7768377b72c)))))) (N 5641370 (N 5560466 (N 5344555 (N 5298559 (N 5297299 (L 0x15e1af52d32057a504a342d6f98378cd33491eb8814355f990a830846e2534310222fcd78aa48b35361bd5f0c) (nl 5297300 0x2228439b6af865b5f990e32cd3bd938bd13c4778fb58d0e0b7290a5201004d59afffef674b869f1eb3b58f82c 0x222a5a98ac317ce181c99e2e88bee53db91d248f973f9280c52d0c485f2035d54c7f1cdeaf8ba3a0ce2e7b060)) (N 5338879 (nl 5298560 0x2c5c7ef3871ec2ca49dd817880006510422ac7eb26b7afeda624c298959d9e7d6a7ba4b27fcb8ae4e5a6af6c 0x2c7deec7ac80b42b0572c7f309972aecd54c1b11dbbf54930f1c94c627de3d20462910ddf0cc27dafd5c2fa8) (nl 5338880 0xb3f5105329945447081e3dea96c806497bd955ec6d4f672f4514beeb9a06ea3354eb3087163e5fed5bf97b6c 0xb4191299fc02ce21be23869dd40dd3ff689f1f002a82d30ca7efabd89671d473e97a815f9e8e625d758d32b4))) (N 5359124 (N 5344556 (L 0xac1490e8a9714d1372ad5fd2c51d8018554d9c6232298953120a7296879ebc921292fe0523112b54cfdab0ec) (nl 5359123 0x173344a786f6907c08dc712eab5cdb5bf23b509b8bf3aa7089c99c4101e62586f5bc9a92d0075a79fd382fbfc 0x26f090f77c86cc292edd09729c2911da251e61f08daa0103e578d10b67c4d83fe462ac07797351399fb4fe02c)) (N 5363456 (nl 5363455 0x26f2d11bfba859f97a0bd6b9b74c408c67347151a814a1d639b931f0ef1e2ac26e6928f49a18b79a227eee9cc 0x8a9a73642f7df8748674b409d1f4548b00ec2d9ddcf30c7535023d2ecb23ed649a89e578eccc767ca0cfb72c) (nl 5560465 0x15f01abfd38f4e10623f81aa35bb364fed7f074e74b7431aa76e59a5e371ff863daeedc9d03b64f7ed7ac1994 0x1572442b488c36d975457c0169552e3f2de5864e803bc00023a00575b40cec2d09ad411f242193e12b9736788)))) (N 5588995 (N 5580625 (N 5579365 (L 0x1572e8c7f86c477b2562c28bbce31af3ff519fc34a758d1fcd74c0d68c45766f5c1f040b521f05f5bf1498074) (nl 5579366 0x17ecec455cccdd981aee7376bfd11c5aa381ff08148a0e2d3271cc51997cc1fd3acedd6772664ab1615b30548 0x17ef2c69c35347d68370bfa3385cdced07b7fc358f403ef107d814a4045ccfd10f132cc4513d1025bf3f9ca0c)) (N 5586295 (nl 5580626 0x17ecec455c2d8479b44368c14e76fca1135ad5d87c68a7f59cac2c17d2e2dfe795d7ca1f9c193b654ea945488 0x17ef2c69c45c77aeaf9db74f5772c499fc07b684bf07d6e7de40bb715bc23ec4510477394ee51cc3772d9ea0c) (nl 5586296 0x156043080bf4a0b44a9861055c6b14bbb9a601ffe9a789f6dab5b7f7444eb50468be45076eceb5c7fe201a488 0x15a7c801f598e24c98895aea27b7f000a9d43a411fd2ef8f027213bf205d1136ffd88abfcc5fe8bd11b94d2e4))) (N 5621210 (N 5588996 (L 0x157e8fc6f14b52ad3b4959b3cf65d52548d515c37c94082f00a21fab9efd802fcecd025e808632cd5a62ed348) (nl 5621209 0x15c635acfe1fcf0f618e018dc8312ba703ff34e875e1ce4eeef3df8e561fd003df79f7f71ea80d88aca9bce64 0x222891cc3d2d21d765c6179dc6c4b596e16494c1d64cef231137ded8605790a9be497f825debc12d545a52e88)) (N 5622554 (nl 5622553 0x162d614048584b05cef5b80560e54207d0c3361efbb9b949d4eeac8cb32ffe52bd8de1df5cf94588e34105a4 0x2660d60e6c14ed0bed869c54e7add4d7d5fea4bcb050655c30106769241eba18b6b0dad9727be8730fb1a9488) (nl 5641369 0x274a028112dc603d14aed51dbc5dfd8e85e240a41af9bf499efd6ddb73fdabee6533bb90e2adb7eed75a105a4 0x23009f73134281124f5bc03e9ef2ad479e2eae7a5d45b95da38c904be6bb11f531f93e9dbe8432367c59cfa88))))) (N 5730748 (N 5667115 (N 5646955 (N 5642713 (L 0x2302df9781afadc4f9c2ef2af8bef689488bf975142bf912878f0688bc8b1eee8124762d2fdafc1269baeb27c) (nl 5642714 0x27bfec3d87b1bc9d62c10d25f09f212aae2e388d32e1d3eacc324860b1167c6971d56060793b33bf1305a9488 0x27c22c61f57f9031a68dcb03915725eacfecd8cb816a1dae845552e48b2d8fb6ea7bee5f68b271e68e44ac33c)) (N 5648395 (nl 5646956 0x156043080bf4a0b44a9861055c6a3e3ea54a432b4f80bb900c76ccfc280286ad7d018ad97612845c616a09188 0x15a7c801fade7eef9e32e8f25836255629dbc86e315d0a56015161341c069641a682b6f8a6e96ef3929be3824) (nl 5648396 0x1552c232aae39cb2e516ca366a19cd4c3c5f31252dcd82a24aaefa9ec09c4cfacd3382cae3301f7eaef1ab3c8 0x15e1b2d8d4391d5d5d7b1207e2238d478c17e31edb9cbddc95c7f4bbfa2723af592e9d4ceea445672048c5614))) (N 5667296 (N 5667116 (L 0x17bfe96d45936c2fa422edd77b2b9856c32da07fa582734b564121b362940d05448f28089a613623b221e1310) (nl 5667295 0xb164ee2f9ee98761496e2037037da3d28481beb277847e612f41c9141717dc5227404afc4f24a64b00b561e4 0x156043080bf4a0b44a9861055c6b14bbb9a601ffe9a78916d5daf593b5fee957963f56a28e9dbc6e8f89e285e)) (N 5729398 (nl 5729396 0x15a7c8020df104abf2396b447442cffa08583ad6298735c077f809b8402dc506be15a508e610f3803ac343d2c 0x19a93002dce83d508613f6064b4ed0d11205851dc2125ad9eb1483dfc0c5aff8242ae648f6b4721c7e5f7c614) (nl 5730747 0xc52dfc8290800fd1938fc679c091784ee04ccb68acb6e9579f802669f27465841602d4cf6284e3ef41921ad24 0xf24fcec9627df664e90ca50c267ecf79525e52dd6d97da58e9ec327e19a56ddb1a59d19249406e9f2e3e818c4)))) (N 5904709 (N 5884285 (N 5881765 (L 0xf3c0bcf48e8c68cdb1e45eebac34768b53f8b02b84004c8ce16e1afe47726eeff74fb9513a28e159e070b0c94) (nl 5881766 0x17f1babeff76c71d8b9d6ec4b022f9630d80dd413afc4b37054c00c9e18d1357c1ac1e60d1b544c013b949254 0x17f3fae365fcf7c697d5c5a85c8b7b81428a773d40592c8578ab85fe7b734d8e55dd605dd6e3fbd3f3d4d4be4)) (N 5890045 (nl 5884286 0x17f1babefed73195a595878de01547ae6523e29a7b4b4bc50dd77a2ab1c287df540f959b9eb5c17401075e194 0x17f3fae36706279ec402bd547ba0aac59644d167206cce14ced5c8c058c2272f4f88f20e21aac6c3049f102e4) (nl 5890046 0x15609138df8288570fb2f8fd72c83a60b1b68258de4db53d5a8e7d1bfacb9c067f5a79a09ec21096b07e33194 0x15f01abfbb18677d42e8a16757116cc09d8171535719ac99fb300ef22b61a787bcc7cd19fe41efed6b6f4d2e4))) (N 5906054 (N 5904710 (L 0x2228dffd10ecc272b3291e0622f5d3b8d8384b110d01c9a36df40c2c4459659f15a2cfed229717fc06b86bb94) (nl 5906053 0x11abcf37c9462e15c32a15d7872ce4ccab05aaa0df82222e98c42c64ad967e07f04bc08f4424b01dbd5f7898 0x2661243f3f9f8415987a3e013da78362c9480799ecf2078d135f45fdb747e698b7771367ea9e1e81c20fc2194)) (N 5945030 (nl 5945029 0x2701e9608aeb020494953e79800ec2f99e70922f4fe68ac32adb9736ee7a36641b4158e306b3ee9824fbf7898 0x2348f230d8c2036ed6a81f833bbbafc884b84e0f84813d50aad23a8f200382d666ace02c16160d052eb7e8794) (nl 5946373 0x234b3255468f5e301baa610d9c2f558ac306c3d6b7c863e3027ca0f3bfb5d165bf24324a21436e0cdb58dbedc 0x27c4bab72a5ba622d3700873e0f100411df66a8e561f4e770d9a177c70f0b6a1b174778a18fbe9cdc563c2194))))))) (N 6558200 (N 6234206 (N 6207110 (N 6186685 (N 5970865 (N 5950705 (L 0x27c6fadb981e9645cb547168c5b058c5c8b7e8f21314400130ecc6f497ef0b506a69ec7e70c0f86db9506ee24) (nl 5950706 0x15609138df8288570fb2f8fd72c784c35a59064c15d4ae7c8d6f364b89f1de2e65613c74ea460a6b13c821e94 0x15f01abfc0b6cc3569871da3023ec43196210c585d5ade7c36f2915f380c5e67e40aa922d3c07460cb71e3824)) (N 6185425 (nl 5970866 0x17c0379e191dcaa6919c7f185deb72497b811701a67e97997e609762e9e0e8110b47b2a931f4bc32647ffa01c 0xb164ee2f9ee98761496e20370382553bc829d10d7fa31c9f3192b5838734936c50185b118c2bf60551f9c9bc) (nl 6185426 0xa24a9acb3f5343463bed1e285e3ea5b285d3e9f71230c70841f3846f2a15682cba0e1b79e87189b8d651a73c 0xa2514ac2646eaf37242533ab0672b58bd7f6b221674b983d3504c318c590a468ede480f0702f88bbd8eebc64))) (N 6191096 (N 6186686 (L 0x1602e9a6d2ec93d9d95ed619d0d12cefd5c8d7dc40bdb1014af54e6ae06031c8be2849aeab5840892f04245bc) (nl 6191095 0x160354a6453e4a98e7e25771fb546ded6aeb045ee60f5e149a2662557a17e58c8165b00613d420795f2df5ae4 0x15f0e88396f7326ff2b4f25bb541b4addd087a798576edd3488f6cacffcb983b07b3af2466604c38c6107f73c)) (N 6192446 (nl 6192445 0x15f01abfbb1f7eae52dd5fc902af45b59be4447fd96ee5f0b692dbc18c05842b6c92ca8e8d832aef0c2daac64 0x15f0e88396f7326ff2b4f25bb541b4addd087aacf0c7245823e5091dba4e3f2a58dfd2712339ea5021af895bc) (nl 6207109 0x15f01abfbb1f7eae52dd5fc902af45b59be444b344bf1c7591e8783246882b1abdbeeddb4a5cc90667ccb4ae4 0x23013bd4b9ed2adce57019485831bcf7b2864cd1b44c5ad0ddc5d41e30c56d101d51f523a07c795f25a28163c)))) (N 6215395 (N 6209713 (N 6208369 (L 0x230352d1fccca875632bd57512dcfc10488f394e12e92835dbb6228a839678166fa8e941ee9ce4566650ade20) (nl 6208370 0x23013bd4ba569447f1e0b17e0af1f6abc69230adbc95a1a1825aaa7d50438b1c328aaa42c4ae7b64fc643d07c 0x230352d1fc2c9ceea17d1c7417f793ee38c541abcb2407285f3af1e360138a962355c8f954cbc97320a376060)) (N 6213955 (nl 6209714 0x27c0889f2ec63d21be5753265799d7e6ceb1c4959801666a32884cfa73df087deaa1c54082ae90c853719367c 0x27c29f9c709c8ae20ff6b14dab74cd39b32167532cf239d4aa0483103343a74f66ff3c00ed0c799ea0a5c2fa8) (nl 6213956 0x15a8e3f6a4faf85be7bd4ad3a883e8ce6343f13672ef79b66621e9f1061db966fb5f803bfbd4a1c013029a0fc 0x155fe87eb0b100d522bc63c0fce56b029f11c02adffece3bf210e41119693934ef64b5b8a6b822fd4d0c7d9a8))) (N 6228530 (N 6215396 (L 0x15e367ae35b0e49ca9844e39728c31fff6213c420d95bdfcd27a9b1488c438790d6bbf8c68b5246bccf3110fc) (nl 6228529 0x15518097c45a21dc0cef8521ff400632f6f8e94c2fabb7fb6d5d40f13de6b5fe58469b5fae16dff3fab956b70 0x23494061ac4bbc044d964b97b075e26e1fd37b070dd1c97ad131ca84daef1a46b8779c9c5ce79dae3c633687c)) (N 6229874 (nl 6229873 0x234b6bf2841dc191c54cc0c6d5a4e7f37505a97cff1e09b4c93e0548235c5509fc24e8ee3fc118f1d3018ed6c 0x27c508e7fddaf419fd2f98a2571a25364482b691c96072eb9da23b49a08aa466995f68d79868049cf9719367c) (nl 6234205 0x27c73478d5b813d9fa16341af4b292728005590caffd3bcfc58e2d0f670002ed85d9d5fe3add191d5303dbcb4 0x15f0e883965059ab23b68576e1b36465d0b17e2dd8c05b6cbb91a78376e36f15fcfa5b17eda27b08ca329a0fc))))) (N 6273266 (N 6255895 (N 6251755 (N 6250117 (L 0x155faee17357e642bdf92c7dbabc942ca293a8ae9f9a2db982d815ef8ebb8d25170d59598f6c1c53ff6a966b4) (nl 6250118 0x26f17b89f725dc09b1a158f382344fe01a6b261d29523bd7518b6f67d1e0089245986dcd25b58d1a9e03fb67c 0x279bb894e032a0251ab62567809623830ce589ebb56bb569b4b829031cd8ddebcd67bed368e1876d2752eb914)) (N 6253105 (nl 6251756 0x15f0e88396f7326ff2b4f25bb54279b410006ded6cffacdd958068428bef123f155dc89b8b1f792506f3c1abc 0x15f01abfc0c88d42691a3ba49db280d88050f2331d83097759b125b739b01912d7fd618695f676d0749b19914) (nl 6253106 0x15f0e88396f7326ff2b4f25bb54281e2ad624e488b6d8507b8056958e9d47a59b6c9c93865963b8e86e4602bc 0x15f01abfc0c88d42691a3ba49db280d88050f2331d83097c663d25a5b5e6b4b3bab9010006edf9d074992d614))) (N 6271916 (N 6255896 (L 0x15e367ae35ad5b70d1e347823eeee6709f6a1865e8feb9bf9e5f5f5bdfaae46f485fc6d2b99c85002cf3110fc) (nl 6271915 0x15e1b2d8d438e0f3de1e3586836ffb71bb58c9df7941dbeffd215ce66eca8dc47f8881c7cb4445672048c5614 0x17c986608ae73b63c39e185d7082f99e7c793717e97110f25187a4d144244b7e727d5b03fd6cb0aaa48901044)) (N 6272096 (nl 6272095 0x17c8b89cc75c0e7f904949577cfe65431b8b195e6b84d857a6e3a1d6836e1d5dbf6d29ff2f74d1e81808901e4 0x15f0e88396f7326ff2b4f25bb5427be2a05ecbe3973f19c225ac5ea93d83523ae0e3d13ee846ee81ccf2ce592) (nl 6273265 0x15f01ac689ca3e89c7ce26d9b00702e28d0f2c7743f93887de73a6051b0ae6442f4ded9614d3fbb73089c3d2c 0xb20b99a02302292bd63d3a745d48bd421937ed4f44627f8fe506b929c546e3edb62eb24434a7a205e8901044)))) (N 6297747 (N 6276145 (N 6274795 (L 0xb1febd63f441263716502ab615396c35256d7a24e688c64984c17a99b6cdab508655089c54a25341808901e4) (nl 6274796 0x15f0e88396f7326ff2b4f25bb5427dee47b73a563fd05752a248484a990c296f0290cc357162299d00a40e592 0x15f01ac689ca3e89c7ce50837a9e488a8f7157533294421c807bfc6a1d2a4edfc2e77b6786dd38eabcc343d2c)) (N 6296396 (nl 6276148 0x6980be79a88b6587d1ae36697ef4a9313dfe68a5b3cbc9bf14f8515766c597cd9873044f35df2fbcd40fbb8c 0xf3c77d61e84f101510470db2ef8375f5ee29099d354c153a56e9cbf99af2944915fcd53e04c86d91993581674) (nl 6296398 0x197dedbc24f12b933eccfd60acdc8851b1ac2f7812acd4439e62efd805836ff90b0a25a1521736bbb4e06b370 0xc96b0f3e608710f6e485ecc704dd047f1b75141808ad18b2c8bf54374ee412efdd2ef65bc3aa59d205d9c4524))) (N 6336899 (N 6297748 (L 0xf207b5a8da8cd1c1c53cd70f9e3a35dbf94555cb3af67795519c423e1d7a004634d7d28405b38a8686ba2b0c4) (nl 6336898 0xf3bd5cbdf334eaf0dd97dbb2787251c1d65c68fd10146acc5f472a83566249c33aff6f4a55bbc693a9ec5a494 0xc96b0f3e608710f6e485ecc704dd047f1b751b5b5ea176497960303a48cf9f4435911e8b5efaaff0d00dc4524)) (N 6358498 (nl 6358497 0xdf0903c5f630bce6ffd4729e9ae1d7a72a0c88aa2bb0bceeeb17591ef3914f36b1a7ef75404840d422e0f8c54 0xf24fcec9627df664e90ca50c267ecf65af4b0190bceb86f1bdbc249c73398174c38dbe16d306e251047b088c4) (nl 6558199 0xf3c0bcf48e8c68cdb1e45eebac34760e7e22747ad7b8cca191aa55085c56a26561d0ab2e13bb00125ba423894 0x21fb8ef42cecdedac7681d26daa8baebccae584370076b0bf17e5b282ab3c84dfebe5f72e3598e2cdf4ff5298)))))) (N 7185956 (N 6882110 (N 6640556 (N 6578359 (N 6559555 (L 0x228a7c19617192ef19e0fabf04d5bb17288fcd492139c27206dfea50848580ecb5922a8a49852bcebe3094e64) (nl 6559556 0x16e7dbccf352aa400fb8ed4fb6b4b13e2695eb014580ef650e4389122c9c39f06028d0af4e8aa54b72e5029d8 0x173344ae050c2292157d6ecab9040e5196a0046d6b085b9bd1f45d7f548af2360350d40b01fcd5784c1c2fbfc)) (N 6578455 (nl 6578360 0x29d9390cac05c86e9a299b33c77bd7909714538e2dab41b9012f7eb2f0ac84bac4682470084a58df0f3bb058 0xb164ee2fb638254012f74e641b5ad1fccbe18be5861fd8ef77afd397976aa6ca90879df77bceb7e3e88da9bc) (nl 6578456 0x15604308116bf64fd887ec8af3df5736a1e3c0ee7615d6deb7202750f139f2687db1a7c9e2fa9d6cebda2b058 0x15a7c8020da66dcd14287d7ec9c129bd292e23b3a5a830df66198af010fa25a486280a70d7ce7a64b00b561e4))) (N 6640647 (N 6640557 (L 0x57e8e65a8c76d63b6c56fb2395679e2229ec2f362bede749e8bebf45cc8b2ac5e96646ac2e1cea155b9bf75fc) (nl 6640646 0x55358b956a160364caa7b0a6595dee201ca227cf3d8d55acfae6262eb07681814fded85df14404be599fc064c 0x55893ff552f256f6268c14e3d6a9948c46b172a9287e63a7a79c5ad260cd1bd37890a7cb5dd13a86f2a95770c)) (N 6861950 (nl 6861949 0x55358b956a160364c9b517b988d7f4f26f52d3e684090dc800f831a48c4e8e841cef1d5a3455743b9369a2a04 0x22005d6dcf9a18f9523e0bf97ddc83cc02b9c0a2839f827558961a788622c9277ecd579e5f77b4fb91ae0dfa4) (nl 6882109 0x228a7c19617195c33cf40e98af7ecef0b4d672f50b65d3b475dbd933c2afe74f3acfee786379836107e694e64 0x2a2620a6d6a0d799cd781ceac0e3ac9e8c589a0656cbb4684a0c1a89daea9a484d3dd4b69a2cc5ca351d3d64)))) (N 7183159 (N 7164349 (N 7162999 (L 0xb164ee2fb63852824425f1621c77b5156a29ee783270d01cd839e83495e7a6c44db75bc65798dbd640eda9bc) (nl 7163000 0x2248b02b95199b55d98a97aef2ec93a3fa321cca1cebcf2c8a1602d419161e768c31a3cdbb54ca81cf414004c 0x2246f7d53ea2d7b3b6eeb62c1a89e0c9c993c302175f00f0db71bd2bd3ac831b3029dd072201a42b56e8fe13c)) (N 7167055 (nl 7164350 0x228c346fb7ef70966f84ae7d33802c27b0aab971170218a059d5495a921766db4ab29ba88364d482aadf53d4c 0x228a7c196178acf44ce8ccfa5b1d794d800c5fa911754a64ab3103b24cadcb7feeaad4e1ea11ae2c328711e3c) (nl 7167056 0x1734fd045a718b2be6e7c3812bf49e0446ce5ef67826e9b2c2741f71ef5cc6b1d28812001fe1354e987471b0c 0x173344ae03faaaa5397882fd823e10591a04ed2bbfa063539217c6c0a89110f804cfb6c8868e0ef8201c2fbfc))) (N 7183256 (N 7183160 (L 0xb20b99a090d78c553d74bb65def29af922da555c965c7d6089f342e50bd9b8f2cd57a5d96140108e3b34344c) (nl 7183255 0xb1febd640b7555ee28d688ad4d74e217fc85558c23ab9019021ed7f849e7b607efaec8d12ff2b1f6362eafe4 0x15f0e8839ca0410408f1ce3750450373d4c675d445c5e3af89645c57b9c3bbd89e605a17dc2764902a8991e4c)) (N 7184510 (nl 7184509 0x15f01abfd3907c1fdf0fd0310f3d85413e7d329089effb8a4ed0353f516a2e7f5921d06c4cc4e610446bab1e4 0xb20b99a086e5c106c814dac4eebcbd9eb8b31a7e4c5ebda287f8ec4b51dbf00f1e03035ec49607e9d5321e4c) (nl 7185955 0xb1febd640ad6393941808aa33e836a3a9bfda930cf5436f09f9ac96a15cdaeceb4eee2d66e254233f02eafe4 0x15f0e8839ca0410408f1ce3750450373d4c6753a03d540288a3586eb448db07bf59c8df51872fa563d6991e4c))))) (N 7486916 (N 7248057 (N 7207556 (N 7187305 (L 0x15f01abfd3907c1fdf0fd0310f3d85413e7d329089effb8a4ed0353f516a2e7f5921d06c4c805e82d1c4d31e4) (nl 7187307 0x6980be912665b0292cdccd13735d5297ff92d33f9c71626b3425a53ba4635830d07be79b230066e7f1be9df4 0x580613a0548b224fd3a552afefef561c49eee4d976b1f213c00465780582c446b1b57d5ba3dcc4d97a15a08b2)) (N 7207646 (nl 7207557 0x579c385d9f6a6673ef4e1b96b9aefc3cbeffec30fb21bcf653d7af881b2731fe588e95a0fd51c91662f01bb58 0x557dde532f9585c151f680ddd5040553df7572535f280d8305cdf817ae2a2511df68515325f9d8c78f6bc064c) (nl 7207647 0x54f90db4431011ee13891208fd966705c1f7672b5aebfe482d00e6e2ad9b6e24d497663e8af25db3b48bcb068 0x557dde532f9585c151f444768e57f27386a306ff52fa6d26ac5ebe16fbd60259f58cd2227c54ad95855e8b691))) (N 7268397 (N 7248058 (L 0x557dde532f9585c151f680ddd5040553df7572535f280d8305cdf817ae2a251217bd51e8c95a66e6599fc064c) (nl 7268396 0x56eecc7e5bb1e68d0f82730b0883486ad94011846cbc6849ddfa37c40ed93b77bd38df08f4702af23945ae924 0x55893ff55890bde74519a3c8c1288a05a753ca21a71598253257c66c39c5a1a93adf3fee4634e4608151d770c)) (N 7486904 (nl 7486903 0x557d317b76ea6c95277e9108f937c05e31e7f2c9872af01a4e88dc3d6d6a2c9b962b15f697803733f16dd8204 0x270c7d3ee9fc98d53833f719256690d1ebf2d0fb6e57283a1e3425024dfaf5c2ca3f5a18bebae374f8d3543b4) (nl 7486915 0x270b131967102fd3412eda91044949f411a3211ebf4d2910153235db9066b094c0e2f3bbe468e06a4e05a5fe4 0x17c98660a333c2413020dbea2f911f1916554766a12d257d5d24f7ab0b76449fe3253a2bfa9d8f975ad9045b4)))) (N 7509956 (N 7489615 (N 7488253 (L 0x17c8b89cc75c0e7f904949577cfeb0362728c8c8950b14543ba43d7c29596fb481eed3cf204b8c8cb00b561e4) (nl 7488254 0x275001830cd26e15ce2e0de765fa212705098d4749ff99a7234269f7ce9517731a75ada8c318c00c5473543b4 0x274e975d89e60513d728f15f44dcda492ab9dd6a9af59a7d1a407ad11100d2451119474be8c6bd01a9a5a5fe4)) (N 7489705 (nl 7489616 0xb17b90f320f3df0ec5284cc6aee3d6f7ad68d19b77a00df2c056b24c8613bc34038d09e0a9d8f975ad9045b4 0xb164ee9af22b80a6a7a0943787d1bc0a45bc53a55764991a14b68f5096adc36c52bd5d0304b8c8cb00b561e4) (nl 7489706 0x15f0e883af682fe17ee762c3c1d035e1e8cc51a6414bcf8289d99a34107ea7ea705e50fbfa9d8f975ad9045b4 0x15f01abfd3907c1fdf0fd0310f3dc6fef99fd3083529be596858e0052e61d2ff0f27ea9f204b8c8cb00b561e4))) (N 7510047 (N 7509957 (L 0x550779212afd1bd5238e15d93cb224b37b3be801083cf90519d33353c45a65df566a926c6f9d8cd1e1c3b33a8) (nl 7510046 0x557dde5329f71ed033b5cd7cce273581c8063635b16a763488e9098f3118c09662f124e41e84014c61b99aafc 0x550779212afd1bd5238fd48ed61d0935ca6d597c9da6875c1a9f3c4fd4dc4027c9b8366c9530b2a0b49384f20)) (N 7550457 (nl 7550456 0x557dde5329f71ed033b4f501dc78cd773a6bc4d0321543370914340f8fe8c7a76f5bed19fc94862c212a1beb1 0x5597ab623aef5e49fad1868eabaf785ce86567d04d0b9b8216ae017b7e397cf0325b66194efbc00cf882df224) (nl 7551896 0x557dde5329f71ed033b5cd7cce273581c8063635b16a763488e9098f3118c09662f124e41e84014c61b99aafc 0x19a93002dce83d5085ab539fec5dba1284ec323075ac95b58684c5e9995920a1a20e01d07bbafd9559c43742c)))))))

set_option maxRecDepth 200000 in
private def T_R2_S1_2 : WTree := N 10460870 (N 9860305 (N 9507955 (N 9267560 (N 9224455 (N 9205555 (N 9201595 (nl 9166406 0x8ad8ae8bdc29826c9a67dc39e5da6dc344523ec0622d9d64f41178eaee0996a6d8cb774c4a60d943e18cab20 0x8b75520b3ac62da4cd6dba515c094dbbdf18360e9da9f1d4410d816eef770a77b2452d6b6f1699bfacec7286) (nl 9201596 0x8bfddbc4b53d97d1dcada22e06ece6587054aea1253382a9a99b49ad1876aae399c10495f47a05b41c0d7c20 0x113aa7d09b475f8c27520b5863e39285729f3f95a4cb816fc277334fd45d4a901de127bd3cefb38ff155bdd6e)) (N 9206815 (nl 9205556 0x239a287d025ce0afddcd6795e0c96227d64432a0985df783d4a9e49509852f342e645938fea55dd00c9732e0 0x23bce18a1a7e2c08858d8d8ea8f51eea4d18e5ec11f8510c42a46cbcf8618d7f10cdc997bc60e3837aaa4b2e) (nl 9206816 0x2c0ab1015a34c963b0cbbc64da4b909b67a97e75ed08ed1c0677bb5f28668fdf9459e486e5640703e21cc5ae 0x2c2d6a0e6cc9662818359acabc5b267e589b936383ae7931fac2cb77e2aff929a6e85edbdcf6d67e100ac72e))) (N 9232645 (N 9226975 (nl 9224456 0xa6b2710d72a2bebaa600f0fc5ce850d1311ceb898a3fd57eeff0d2703f783c4bc05aa5d9e4bd94dde2834660 0xa6d67353e02470e23e01a1b2e99fdacd0e2fde04d2f36a0c4478d6324a217490345531d7c579f4e3740ab1b6) (nl 9226976 0xb35b3dd3f7d7fb77d8a34d4c0917dce7e9b1a1ad4b9d8d1f369901cb15f0c59a8c5380538321d4f4e36b4660 0xb37f401a6a28dd7cea0f6328e69314865b5feb386c2c7a17d290ebc0c62249b8d2d511a26007ee2a88beb0c6)) (N 9266299 (nl 9232646 0x89bdb75d2601f63e1bd601636a7b54735263b8e17887effa3c0f391b08e0e1fb21b0e9f71490bcd286298920 0x15e1af1e261b432f7bedb85a2c1dea14a6ec3a7ffb25157bfebfdc2d5393a9f8a1e78daa44abff2ab5c468706) (N 9266300 (L 0x1deae27a1a622e0db1c87da33e005188c4f5c5653c4d9c5ac69507b939293436219dd92f640cd296f76224d60) (nl 9267559 0x1ded0e0af19a93bbbb1247b0ef10da49dc0ee2470a5f23a61aa3c0a5e2d36ae2dc78cb67bc01e38ad54c43d16 0x2c0ab101538c84d7b39d1775ac2726ab3769463aa708a01464ff03672b20da8562bdf676a79e6d495eab4d60))))) (N 9312206 (N 9293306 (N 9287720 (nl 9287719 0x2c2d6a0ed0acfe030a0d3b1b4dcf50e74b4e98d502fbfafb609c75d5b5f555cbcbb8a82d3eafe05b51230ad6 0xb35b3dd3f12c2dc003d3a1a5a75629740a13190cf6a4b1ffd77f92e357f2072bbb6e5a797c463440e8588160) (nl 9293305 0xb37f401ace0c7557dbe7037977fb99ff46a0e4e6a18e10b56151e008f095a55d0c2b3af3fc6a6ed6e19bb61e 0xa30a35e5292fba29fdc8cf7255a4491b7a11cc9d87c07e61ad359ce7c9f6d90c4b41aa1f101be9f6d28c82e0)) (N 9307964 (nl 9307963 0x17334472d9f17c068026e6b1ddf74ca365de6c7cbb7d853422691626a58847dda7f026b26a317034a430c23f6 0x26a36f8b665c21f46b3e2964c56d01dfdcdaad334116f976deca55dfc98f3affa5309988ee6a56cdc236b4660) (nl 9312205 0x26a5afafe67a160b78b02210eeb58583b7963d59303a5a1ba8d769436007a8c748891e6897cc7bb9c9658c87e 0x8a90a9feea542d3ad3422635d2b6e69b26ef75f906ef5d720d0d56868388a2381d7837ac5a09af107a8c82e0))) (N 9394647 (N 9313646 (nl 9313645 0x116ab5119103b619014a35e1fb4c8a977cdd430741426bb50f35ccbf7de29f75a9da565e0f6d0ddfb43eaf1b6 0x15c5a60831fa52c27005cdd3fe01cd501f0d299c3d3d77371c9fe709784319aa9033edec0fb704f7e27359920) (nl 9394646 0x15e1af1e3e6f5ce51a4d31f0da077e953fab563eb117af7cfe9e9b686221bb24cfad6fda059cd37bc50ed6526 0x55893fc0ab8baa1740da93da011087472c74bfefba0d8c9901f632b52dc943df29e5ed6571a1c4fcf6599ed26)) (N 9395998 (nl 9395997 0x557d3146c9e558c5233f971fdb109cf4dcddb5410cfd1568c2f84e3db73e6c5807f5774b8d4850706675e08be 0xf24fce94b578e294e4b3322740158665bbbdb9bc1fb113abda3339252c4f41d8ed733bc7324622f3eab9388be) (N 9503995 (L 0xf3c0bcbfe18754fdad8aec06c5cb2d0e8a952ca63a7e595bae216991156c62c98bb628de72fa40b541e25388e) (nl 9503996 0x4836762222c84068192d96f8477a9f9b765ba87b8b9c54fdcbba53f07f2e8c5c9cab4e58f9d6a57da69b8e66 0x1577ba8c6b1242c2e8f6f5c088e818b7fc5bc08fb48a98fc57495753693e2bacfd1c5b2246b7cf17b110be686)))))) (N 9787496 (N 9571219 (N 9516145 (N 9510475 (nl 9507956 0x281f545949c208f58fc3e11dbbf6571c3d933eb59970eaeea1c55806ca3b2857d5bbaf2910a775dcc6006b66 0x28420d66681a735f4091d51f3eaca513d931ccbf1029194c15946702a26ba1c01f6dde860adb85359c939046) (nl 9510476 0x2c57989b8823fad4e2b1bd0442de6b483c8ea0c3ba71a25dbba94da5350ba7fc7de2b2d6c7bd5e9b71ea9ab4 0x2c7a51a89680f740cc62d44c10740d77e6641f57e5dbe9f85d93a206cacef4125ff54397aebb9cf0008bf72e)) (N 9568699 (nl 9516146 0x46865ad47a59eb181a8af9874806ff0ba41ef555952fccc725082bf38be3b5d67aa474c0f2332a42d5f75e26 0x155611b97b54494bc223a9e598803fbf2bcfa283c54079621b8e1f5aa11763a88a956135888cbcd0d7e53cd6e) (nl 9568700 0x2227f535ea3425a1604f3f347c144d8cce82feb63ee388b1d5f8134dd444efb6096a72a77a6a769b009cff266 0x222a20c6c16576f27cb732191416059ff52fd680bb1df00e040e189af585c3871f90aae0010d096767cb01566))) (N 9611707 (N 9576805 (nl 9571220 0x2c57989b7ad371bce8547325e6959767dc0f5a6cf9a489d42e6e4a6c7ece35a99c3245aefd331ab9ae890726 0x2c7a51a8fa648f1bbe3a749ca1e814d1ec238da76c0b92563269d7c007c2ea91331c80bdb078d8dd665b64ae) (nl 9576806 0x684361e0d8ac6a3a00514c7a766e83aad9cd5d13814af830ecf21545e179d57c556f31f859b8ef67225a57e6 0x172eaf9674d62ca3f251592d60af4e4821b39f328e7c09f10c058f86fb1f842910a9cd281eda9c2674294765e)) (N 9614605 (nl 9611708 0x26a83e050a01f8ed9f7e432fd346cdeb21496a6a2a7e61659d21bf3cf379e9cfcc6fb97680a8f1ae3032d9ab4 0x26aa7e298a8a78faf0a41bb254ae60c2c6ed75728f678e3319a6a79161f5cd6712c51ae7cb0417932865954a6) (N 9614606 (L 0x46c9445c5e83ce9d537c7a96c56dfd37edb9381b01f985322849e605a786ab19008281ef9b303480ca5a57e6) (nl 9787495 0x15a7c7cd60a159578b72f301fc5bdc09b17c16936e9699cac8939c76439dc22f9bc14c64e5aaaff46cf0bd9de 0x8c07a1df268562ab77e540d5bc0f17817276a9c0209e69719f463f95ee41c8e62adcef9087497086b35ab366))))) (N 9810356 (N 9793976 (N 9791456 (nl 9791455 0x1577f429a8d5e3a34b2ce10d6fc7d1c9d5af540479e2a1297b26708c5cb73a1230df905606f6a44f779acc186 0x282437668299335e13fe91d202f058ec8831b743f00438a7028bd86dee4065a502e47f8bc234f51066f53466) (nl 9793975 0x2845a73a4aee80ee289e7854ef18be94f6c23b973191c57c9681b34d9d8e0f7db3180bcc22eda4db05346b46 0x2c5c7ba8c0c9e243ba4ad1126ede186f91aa354578a1532ba4ae5c1476878a51235ba701f27de1564d704066)) (N 9799646 (nl 9799645 0x2c7deb7c7880de892ab1e491a7ff997fc2dc236d0d7daa6cdf07072bfb1c8f2ce427da6bfdf1c5ba954964fc 0x8a5786917ac67441522548766b5126ac4a81de7244f828666e10b863a3db36cb2533578a41ac06ff0b168326) (nl 9810355 0x15517cdd16356fbabddd30cc8edee2b145061a17e2b4338086b3efaeb88e5453deb42d6c23335e5514934a86e 0x8bba824d179daf00bcb393ca0f87c6ccb294689cea69c2309ea790907e91522aa01037f6d908c45691089da6))) (N 9819896 (N 9814136 (nl 9814135 0x15694ba005f45c8953131b8957fadefd9db5fbc8f59407944d3b2754616229da9a3a0fc22759987890a8ac72e 0xb094d66cf86ef854cb0d52e9134c08def200aa58b4cc2eb93ba1c31064e65dc8534da218409989ee74763074) (nl 9819895 0x1a18ba9d15583cf972935197235444b22e90dd672268353862cdf855c9047eafe75473ca60623e381ca759fc 0x8a5786917ac9fd6d29c64f2d9eee748d1a9d47f629d25c52df883f36c1531047894f9c11c542f5fe3a9af3e6)) (N 9852200 (nl 9852199 0x155611b97b54494bc223a9e598803fbf2bcfa29f4f75b4cf7898675de40e7f8cfd8dcdfb373747be52213cd6e 0x22284366bdf3514070db58b0065804d341ae49f398efaaa27853fb3cb7e7c2a6e727530f7d96ddb19c2f84766) (N 9854719 (L 0x222a5a63ff2917d2deed1d65faf5df8e0dcde28d61e0272024c49a0fa5ce9e88e34450f2ff87401302550f066) (nl 9854720 0x2c5c7ba8b6cd7b71be84d9aba9a77987494ac96ca08fb60929aeb631ed0581deac63f3c274278d0052652c26 0x2c7deb7cdc6476641c8984e23975aed5987fbe39ae89cd406818ee84d28c60b5c561b029aca3f79f2f056fae))))))) (N 10182955 (N 10115366 (N 9917005 (N 9880555 (N 9874879 (nl 9860306 0xac148d9dd8e3e9d195a345db815268a18a9bddb64825b3fa0a8366b3725dcb3dade11639f334802357797ce6 0x16e69675ecafc4d9cfc8312c060f22c27f1ed6f52f4f15688527bc7a7b50164ac68f35d8ebf8c9aab0d75515e) (nl 9874880 0xb094d66ceee46f421dee7684e89838eeb497ad08492dd817e4c804b1732c2db93b353e50573053a635de4426 0x1a18ba9d793bd4d4646af1e7b4c7e2df6d758650bd3e437830cd96305f2b923c1eb8f83eb075556863fead16)) (N 9915367 (nl 9880556 0xac148d9dd91c7c8f0fb3b14ebb2746ae8c525c3eedadb1969a2d98061ee873568e467b10b040af89b5ac6da6 0x172eaf9674d62ca3f251592d60af4e4821b39f3463092a1d3e88094d7fe2f37e71faa56a7c9a170319454765e) (nl 9915368 0x26f090c2cf81b7b3a6277ef5cec38321959067a1e04442eaf79d898df4ff49b50a74a31adbbeff79f3da82c26 0x26f2d0e74fff544fab64d8e5c99a4d27b7d232ef6445443a2c7b8c97730abc87652a1b82b98f2d6e0704011c6))) (N 9921145 (N 9918355 (nl 9917006 0x8a9a70195f2cb11bfb1c0c3cfb9b6902080c5211015d406bf6b7844370fc53eb6ce35f3e172bc53cff797ce6 0x15f01a8b2620267794ab2db55be699a7e0084a2ad535b52bf97b3d8c97bfb61be2f32233e3d3bcebe4a6ac18e) (nl 9918356 0x8a9a70195f2cb11bfb1c0c3cfb9b6902080bb7cf10b9b96cc7e217be5d86bd7ac0b674475ed65f9cfe8364e6 0x15f01a8b266c6438ee2b4e83a4d68b504973712eaea6ad1d10b75667068fa0ac720f8d3b8f241449a54efb58e)) (N 10002146 (nl 9921146 0x15c5a60831fa52c27005cdd3fe01cd501f0d299c3d3d77371c9fef70cb01ef9a9f2e19878fe68684ad18b0326 0x15e1af1e3e6f5ce51a4d31f0da077e953fab563eb117af7cfe9e9b686221bb24cfad6fda059cd37bc50ed6526) (N 10002147 (L 0x55893fc0ac7b65ea1b133a9be40563041f26615d2d187fe86c93d6f0a35185ab039f5a6571a1c4fcf6599ed26) (nl 10115365 0x557d3146cad51497fd783de1be0578b1cf8f56ae800808b82d95f2792cc6ae23e1aee44b8d4850706675e08be 0x157243f69a7df28bc055f4c92d948d12bdc14134f9607132ec56ea8b2febb71eb71eda6f7461268c9de1ca78e))))) (N 10135526 (N 10122296 (N 10116626 (nl 10116625 0x1572e8934a5e032d70733b53812354f64ca2be2dc9e6c3d34e59aa704d02ae57a4cf11d5b054c61d95030586e 0x1aa840066e1a877fc4b4317b0b4569844ae6c1e8f1fbe2ed73a847d08e33ed5224aaab82be6d728c6914948e) (nl 10122295 0x1ab289d16c1b919ac6889a20442434d161a90d6bdd0c1ef612be0b361c9036a1046ac16edbe87b3c1750386e 0x156042d35eec0312ea41cfd15b675030c2adee5ae882f26066d9c0355e4c5018370416ca5eac367fb86aae48e)) (N 10124996 (nl 10124995 0x155faeacc0a2a933ec040270d1df8cefbdd3a39aa81efaddf777312a7e11a595356bed72fc83d63d95d9cc546 0x157e8f9244463e3cdeb6aff3c138289a813eae88c39fd7358d33de854bb8f7b849eb53cb53cb93c12e946d34e) (nl 10135525 0x15c63578511aba9f04fb57cdb9d5444d95fbe0377d1fdac4108fa49bff34de501544dfdea406ad3c9cf0e9806 0x17ecec10afc7c9229238e8f9f26b6ef345c4ef2322eb6832796c455328f1eb3496fe95655dac052ac0f45454e))) (N 10176110 (N 10141196 (nl 10141195 0x17ef2c35164e3360fabb35266af74e347b5b0e56d3b99c1170d27d07f529b80a7b5b73e947b436eee3ac31206 0x156042d35eef8c3ec1e2d6888f0586032a17faa2fce3f4c510c0b5a59c3df77bb80f4f4519170f7ae6cb2954e) (nl 10176109 0x15a7c7cd4893cdd70fd3d06d5a5261481d77563dd992068c7441d2e29dbc842ce0fa2e89679320a68c2b472de 0x2c615eb5e8dc515792bae7a13b09027b2309c5607ae7aaa381959b6d1198734a0e46f4fbf1f814a7120e6e8e)) (N 10177370 (nl 10177369 0x2a5ffc71ca677540a9e582123b383313d0156e60161cf43127059f06b4f13efaaf2673e328b7264dd7187c1e 0x28291a73bec171b8fb8911041d684d8e2296a5fa8b80b6bedea423924c17d79fdaa8886f743bef0843b6ee8e) (N 10178713 (L 0x1ab289d1cfff2975b8603a70d5864f35bb08b1151f15b246992094c348f00f7fac05eaf0016188bd2b0e9d9e) (nl 10178714 0x2c615eb605dd8cfc67a5fe74a15d2b8c66d24baa2b5eb72d064ecdb6011b15ac8c6402b55b8a72a85503d48e 0x2792550a2b68165e13ff25ee007a0e4f5d324bfb2ab1e13858f92292c010cbe44c1332feda77f5b3453d93d9e)))))) (N 10417766 (N 10222015 (N 10198957 (N 10184395 (nl 10182956 0x156042d35eec0312ea41cfd15b6742f67771d4831d123772ba0b0e88e9e58dd5b7bba3e8353342c233b49d18e 0x155faeacc5e845d6f1ab1f862380ad6d1a1ac6e55684f70c9f89fbec98610fe2b23ef430537c2b7caea903eae) (nl 10184396 0x1552c1fdfde2116e6025272d8f8968397ccefdb476a875e66ab82e3a1d19614ad1490d7637e21a53da1ba53ce 0x1556153f7c709937bd8f4567ccdfaf0a9aae61bc5fc6007249f98161c012d893d5119e1e2d9cd5db3055dd076)) (N 10201855 (nl 10198958 0x27bfec08daaca827da0b82a9233a0d2d575c6d3e55be6aa7288913a252f7ed5b5442e2ae54a3362e0cf38205c 0x27c22c2d487a7bbc1dd84086c3f19732438feb0a24a5d5035c3d56bc76b51103d72db0b0a3650b6d3d19f8b36) (nl 10201856 0x156042d35eef8c3ec1e2d6888f04af8615bc3c01ce0d5ccda8846765aa8c5aa859e1529fbd188f66a5bc4dd8e 0x15a7c7cd4dd96a7a157d5e758ad0969d9d7ee45135740545cc7354e0446c27edbec1b61f85b965d1541a7601e))) (N 10265396 (N 10222195 (nl 10222016 0x2a693edb5bbec1dfab34e42a39c1c7dc1652ec4e80101e470a3a8032e2f68d1ead211de9467a49819d205316 0x17c3e9ee779a9a3b1938756a5e43f5eb4a12720bf971f1c8102b6ca12ad5c3ad25e5953dfb7caffea770689de) (nl 10222196 0x156042d35eef8c3ec1e2d6888f0586032a17faa2fce3f3e64f08f33dacfbd2b71e3f48be8bebe469da1b62864 0x15a7c7cd60ebf0366983e0c7a6dd41417bfb6eef06ea152e1a96ff0f3a4f41e796ff2ec961e68f895d0e5b466)) (N 10266747 (nl 10265398 0x197f4dcc89e4d39b570ca6445628b085005d715981ecd5f39655d410fae62ef09222efa5157c787e576da4076 0xc52dfc4de37afc018f365394da282f4eecbf7c50b988187b0b565eefb19e9993e7862a502937d5d7351f7a51e) (N 10266748 (L 0xf24fce94b57902676f47db63b0e60e0efffb5f13bc4dc523b571f4c234a1f926b64d6f8f6fe06f816cf7d7a66) (nl 10417765 0xf3c0bcbfe1881f4a67a9b22b92f8d49e058ac7c0cd37a688ed16ed17f878e8b327f328cc62051da6902a8421e 0x1135cd9c718b6a3d473316ed2295a0c2ff98c26d4f88665d73445868e3522729994ea974488efb2896f7b6a4e))))) (N 10443595 (N 10426046 (N 10420286 (nl 10420285 0x1135d5d77a56cb46e648a192acb6d6ba2daf22f5f895a4927d112fc824b8c27ad4be5bb4059ef058dd4588606 0x162cda448419560aa5dbbf8beaf360d922c4b0ec6c52c9bdfaff4b7ebd2fb83aff58314d633efdf67c73b98e) (nl 10426045 0x162d5df510cf66a4973469e48d06c04c042ab976fd26ad0e97ccc172d3996d4eb6535549343e50fae150d546 0x1123cc7935c47132ceacf29ca0bcbaa997d6c7c100c7b19fc25909298d89954cb5b2ccb0670ea63caaeca098e)) (N 10437926 (nl 10437925 0x11229bf0f06667bbbf6769574dc840aaefa6c5cd587b3adeeaf83bb2c17268ca92c2a2edeb568982fb8fcc546 0x17f1ba8a5271b2a802e7e447e2bd6aaa7df2dfbbd893243ffb3fc1027fb67fab8c76a8f88ea162b22da2f7e8e) (N 10439185 (L 0x17f3faaeb8f7e3510f203b2b8f25ecc8b62d93204470282e01dca85a0d1c2d761b215fc8719ec52f91ed7e45e) (nl 10439186 0x13b97648247541e9bbf5ae931d69be8f3982479339da71cfbe033208a568262c345adcaf3ea197da4bf13358e 0x13bbb66c8b9a8f47af7c33aadc788f02a5f7b5c07a9ab200776cd6b5d4acbcb2a4b7bf52e2d4d348f94a8a2de)))) (N 10448995 (N 10444945 (nl 10443596 0x15609104327d73e186fd6e80a562a99c7ad00c8948f8e279d0da912d5824479fcd38845d7d58bc86aa1d1ba4e 0x15f01a8b0e135307ba3316ea89abdbfc69cc1ec3b29f6ac33f96164060c6b322d070612b5bb529d206123d45e) (nl 10444946 0x15609104327d73e186fd6e80a562aba822287afbf18a1f4057967d8b4b24cdb0cc5b1ff014307d9191a18858e 0x15f01a8b0e135307ba3316ea89abde081124970de58b17488a74f319ca32e7107a9f7dc8e2769ab9bee1472de)) (N 10459609 (nl 10448997 0x15c6e25009c5c09966030f385e012af620518e4437be8c6df8f000763efb9347361c6ebe6a75124d11abcf84e 0xf251284426cf14ed399e99d7bb2ffb551f7734fc0c5422cae03ad318f9d8e57e6c57f814b87f9ccb1438e1336) (N 10459610 (L 0x2c6641c3218238c66a53fbaf66ff147f01a7fd42f67b16aecaa080e3794898151265afe83c127be31f6d938e) (nl 10460869 0x2a639645a34d2394b080230a5a71e0f10ea39876be242bf6d4e8ac224bf7186957d26e738fe571528968b89e 0x282dfd80fabb7b6dd1b97789e07a2fad8fd214fa326be2f3d9e48f57ba4f23d9a61a948e628b67638dfa0d4e)))))))) (N 11095555 (N 10550248 (N 10505605 (N 10481030 (N 10466456 (N 10462214 (nl 10462213 0x1ab623a5a8e5324e2157c27b46c7eab1787139b5b998f02d4393805a66ba95fb5494fe8ce1d0421299f7d89e 0x2c6641c33e83746b3f3f1282cd5acaddd31776e0bd7d1303e2d19c0daf39452270f960c7616bda93e137b28e) (nl 10466455 0x27928ea768f676eb9a8e9e6ea78e8207dc3d77b7b67eac5c91b181510e19edaacfdae6022a6ed41fc6f08b89e 0x1560910432766189d7bb61123e271ceb8e36267f5c99dbc01385dcdba1c5bedbfede3e6a6fd17bcdf7068f68e)) (N 10467896 (nl 10467895 0x155fe84a0376a664783a9806ca94a66a6069ce02e675cae4119d241b1ba4e85fce36ea4034d2af28eb57119ae 0x15579077a08bbe8a517745fa212794751763121c174297f84c6f2154e571ec5b31d228cd2e13c41fbd33078ce) (nl 10481029 0x15518063175549d52fb9b7e34fc60c5dbd1fde18aac03081a4a83c0ccfa46c552c8eef4c8a94535f6d03eab76 0x2c1e3d363623a7bad5a7e4f0eda06cfe70095b217b16dc9adc45ebf1dbed64dc9a8d29d338bc2f92f8ca48ce))) (N 10486706 (N 10482374 (nl 10482373 0x162d5df56e09e496ec80e2aa5a5d4c1ae5b21366b5e41ed217d39c0d7aa7703bf70abeb0b256200d8fa4b436 0x2c1e3d364be494767558360f7a594ccace2fba4e0467152ac9c98296be47839fedc540abcbcbc3702c69798e) (nl 10486705 0x274a024c65ddecf9c02777ebd10330a22e92f124b3d66139f809fc95600f6e6f0ec6b09e59fff69dd639882b6 0x1123cc793559f497929fa07984cebb797b94e9c4b8a810398efd0613871d5141826144eb88fd2300dc217768e)) (N 10502618 (nl 10502617 0x11229bf0f63a0f9ae4bccea4ec74aa0446dbd6b87d6dc4f6afdb616017a2061dc5f44a4ca7e7ba4d085c45076 0x27c4ba827d5691ad4aba7df7138bec43c7249f3da46ec4f44861693d8531be1a58c342d2dde77446984e2f98e) (N 10504255 (L 0x27c6faa6eb1981d0429ee6ebf849f3459911b69e796ee8bae53fcfadde3ba38f71157cb056dadcf8fbb9bb61e) (nl 10504256 0x15609104327d73e186fd6e80a561f60acacb08c6b36b8815ea3a27c26f01e0ae9e06f968e0fa3c72690e4028e 0x15f01a8b13b1b7bfe0d1932634d9357909c428d5a3627cf301435a77d5a7fb709bb4a2f9bfaa01049fd07601e))))) (N 10525765 (N 10524415 (N 10508395 (nl 10505606 0x15609104327d73e186fd6e80a561f60acacaff2294614fbdf2e5d0a7e9a48e20918bf8533321eab26908008ce 0x15f01a8b13b1b7bfe0d1932634d9357909c428d5a3627cf301435a77d5a7fb709640d376d525051660807601e) (nl 10508396 0x15579077a088355e79d63f42ed8a4d1ff862c44ce4867688cba2c00e2e5d665fc658e85834bf2a3e663a8d8ce 0x15e1b2a4273408ed00e86847d3f6019c84b0d8145ad675a43e635ac2633117903c8d908154a6b1e4c8a757e0e)) (N 10524595 (nl 10524416 0x2a6e21e89468327a5a6efeef995ec0b5ab2c25048efc6a6522f7dd99a92570331e52a8d7c275da3dd23f7816 0x17c8b86819eac731487134d64ed8fa3826fc98d5ce42876b9353f70c39eff6bcf72ea3f3df4eb9792da4af1b6) (nl 10524596 0x15609104327d73e186fd6e80a562a99c7ad00c8948f8e1af4152ce7f59bc915ebe56fbb9ada58e35bd32c4d64 0x15f01a8b266b7292f0cfe9c164f74b8a1bb79961d3544bb2eb5210ecb9ea0faa3ef95b088d73cb8b150ed6526))) (N 10528645 (N 10527295 (nl 10525766 0x2a6e21e88a76672be58c1bae6ef9db62677fde35502513aee663b049ac0709f574fdac50ec527199723f7816 0xb1feba1922c4b3aeba8e8277dab7653601a5d51b5774db80310149125bcbf949bf3e45f92735fcbb874af1b6) (nl 10527296 0x15609104327d73e186fd6e80a562aba8222884d37be48e3205ebab61850d777c02d74e69e02cc72e46d2c4d64 0x15f01a8b266b7292f0d0136b2f8e91321e19c43dc1ef55478d5a6751bc097845d292e8d9ff7d08bea14856526)) (N 10548896 (nl 10528648 0x66ce59cccd9fcfe808701439a67cadc5c95835f6c81dc28dc167845e96f1b46b4df6fefc8bc92afbd88abb86 0xf3c77d2d3b49fb9f877739b3c42e23267c5f08defc37c0cecdcd54248e8bcb1de33772d592f002cd7dba93e6e) (N 10548898 (L 0x197dedf0d1e6429c03473a31bcbbb88b9c259f0761e4269c881d36d5167b1b26a2c97d35116423a1dd3641b76) (nl 10550247 0xc96b0f09b381fd26e02c79e21e73bb7f27e7cc436b72a56ce53668c007f9d354071499b98c62f856ea0d3acf6 0xf207b5742d87bdf1c0e3642ab7d0ecdc05b80df69dbc044f6e1356c6d68fc0aa5ebd75e1ce6c290b6af55b0be)))))) (N 10789105 (N 10765958 (N 10610998 (N 10589398 (nl 10589396 0xf3bd5c89462fd720d93e68cd920908c1e2cf212872d9f7867bbe3f0c0f780a2764e512a81e7465188e278a48e 0x19a9303789ed51c60ec98082d7b1acef95347af0e3b93e2a1993028084adb3b54410fca570f56af886e7d5e0e) (nl 10610997 0xc96b0f09b381fd26e02c79e21e73bb7f27e7d386cb1e404c97be937cce89b454dc472186def47e75b4413acf6 0xf24fce94b578e294e4b3322740158665bbbdb9bc1fb113abda3339252c4f41d8ed7361749bbf80d5e8b6388be)) (N 10763270 (nl 10763269 0xf3c0bcbfe18754fdad8aec06c5cb2d0e8a952ca63a7e595bae216991156c62c98bb64e8bdc739e973fdf5388e 0x23013ba00ce816675cba8ecb8acc2e3f26296813f4a97e73d998eb0c0daf690fb326291ce096122154c2cf876) (nl 10765957 0x2303529d4fc793ffda764af845776d57b9013a470ba669261eebfde6255453f791648fe263db35e554ca0a066 0x27c0886a81c128ac35a1c8a98a33bb9a5118349f0196b18b72d1365b11e4949fd6a911c0027627fa27d025e76))) (N 10783430 (N 10768856 (nl 10768855 0x27c29f67c397766c874126d0de101317d80d7e9407504f95c413d508cb6b0c79ca1679258531170a12b07287c 0x15a8e3c1f7f5e3e65f07c056db1e5a15d6e70d19770674b69a0add644234c4de3a9a6889e3523bc2b9580aab6) (nl 10783429 0x155fe84a03abec5f9a06d9442f7fdc4a0f83c20b3ba50476b40cff8f6af82620ae77abb5761c00a2ac77119ae 0x2349402cfedd3a4cf68d5ccf44d556eddef4a6ba3b754bb9749b37f7adf6d0124cb73947bf66f263f0c1c9076)) (N 10786118 (nl 10786117 0x234b6bbdd783757bff89faa98754f36c282215b83ee8c35fbfbf07244ab7a3dc2106d840a30e7a004a3ffc566 0x27c508b350d5dfa4747a0e2589b41bc27f69a0401cbed11fef27ce1f7b740e2115f14ae920ae78e3843e25e76) (N 10787755 (L 0x27c7344428b2ff647160a99e274dda8193c0a9bdeb5067c79d8808ed0fdddbe1a30f2febbfb0b1f7bda78f4ae) (nl 10787756 0x15f0e84ee94b45359b00fafa144dd5ad4454a3b4fbe18eb47e07f24a24a653501d07f29b1efd596c9e976c2b6 0x155faeacc652d1cd3543a200ed5705741305ab293d31077b440306da55806cac1f75ef3cb4532cf66fc903eae))))) (N 10829696 (N 10828075 (N 10791895 (nl 10789106 0x15f0e84ee94b45359b00fafa144dd5ad4454a3b4fbe18edce267f1be065b3056dba7f637fe69b288a9880aab6 0x155faeacc652d1cd3543a200ed5705741305aa8efb4063f444d4316de04a614f7b5e8bd34bec2cf66fc903eae) (nl 10791896 0x15e3677988abd02c4cf1a479645e89d25278aa777c0f93cd2efd4a9c5ff9d42acc36e5dccd6b1d0acd6fac0f6 0x1556153f7c705cce3e3268e66e2c1d34c9ef487cfd6b1e85b152e98c34b642a8fb6b82990a3cd5db3055dd076)) (N 10829425 (nl 10828076 0x17c9862bdde226ee3ae88de0a31d62b752ba7eacf5e6fa6235154376e0af552b1aa46ebf949570b35dc79383e 0x17c8b8681a643c6e7030e55805e0dfa711447c61fb6ffe2b2d15d53da78e35e0d206170fc590750fa917ba9de) (N 10829426 (L 0xb20b965552b0e1d34ae492a786fb6d03b450fc8c1d67349e6e09f01b59088b830fa07473b3c335232e79383e) (nl 10829695 0xb1feba1924c4052514c9eabea36112748103aa5de53b3008c3803698fd66fbf27b9ccfea92b5d23a917ba9de 0x15f0e84ee9f21dfa69ff67dee7dcef35bb5a6010ce41c134b5672f37815c5fcab7287c70ccebc5c3d99f3b58c)))) (N 10872898 (N 10832399 (nl 10832398 0x15f01a91dcc52a16d52a36650cd4aae8e710569164b19c2c88ce58b88a46fefffcc054620b789105f20e5b466 0xf3c77d2d3b49fb9f877739b3c42e23267c5f08defc37c0cecdcd54248e8bcb1de33772d592f002cd7dba93e6e) (nl 10872896 0xe12118a4308d9ab7eb1e037650dd8ca0c8ccad48a79326247446338f09313fc714b8d341f870b8d33bdab101e 0x197f4dcc89e4d7d98ba901193200ce026b9065b906d8fc065a9afde89537b2cf649f7fea80ac4257e5e94d876)) (N 10914748 (nl 10914747 0xc96b0f09b471b859622be9c8d9a433b0e39e3aa65e2f840c2f54c46a8afad6b2a7ca7f486ac795e1331c7a51e 0xf24fce94b6689dc766b2a20dfb45fe977774281f126df24b245194cfaf5045378e294703776018d5e8b6388be) (N 11094199 (L 0xf3c0bcbfe27710302f8a5bed80fba540464b9b092d3b37faf83fc53b986d66282c6c341ab81436973fdf5388e) (nl 11094200 0x21fb8ebf7fe4413967118bf2d9a5e080fd6350e719f43dc26be2fcdf707bed04bb19101fbfd70198519a8929e 0x21fede8009a58495d7618b776e69c7b123787a8a392d9209cfc06205377137833e0514153857bbba64943b0ee))))))) (N 11500556 (N 11416850 (N 11176556 (N 11133259 (N 11113099 (nl 11095556 0x16e7db9845788d3e33806ef1c2c1b2680aad0a375db5df296d44bd58492f9c95c29ea738c2c0ba0b452f969de 0x172eaf9cf2b67b982c5be0551b3b620056a9ff9bdd71fd809727d3a95e9b29471a78e26f80f565ec5c294765e) (nl 11113100 0x21fb8ebf7fe7ca653eb292aa0d432c333d2050e68343d5db6aac58d221b0b1ad86be518ee9dfc89fc7fa8929e 0x228a7be4b46c7e79912b704237702c5e9c32e945daf8d8a2fc89ac396b1ebf288499dd26c9fe0f4dc2e5ad25e)) (N 11133355 (nl 11133260 0x2a693edbbfa259ba9d0c847acb3856c9e46435f70a5fde662afb0ee5034cf734151e812ce85a025046e7065e 0x6e2d8e5c39a33f38767c9dfed42f3d7fdacbecf3e2c27ef2be83f1708df48bd037f398faa3906ad8e2ab87de) (nl 11133356 0x156042d36466e1da4fd2620e2679c87e1255c2ced1bc0d19791c42cf42c8df543cc49dc6b25e7b124b44bf05e 0x15a7c7cd60a159578b72f301fc5b9b049cd157cc830b104d08b880470b1b9624be271fa44f464a389490689de))) (N 11397949 (N 11176646 (nl 11176557 0x57e451497a56726881eec5d9eb1ae9ffc1ff977668fba77ff7974ca4bc9d7d9a7f5e3067048f9cd4d9469f05e 0x55358b60bd10ef94c64e3dc172f4a5202914d8b74a5e84d066bc5eb46fa0b59121622ddeb7f6f6a64d2d1fe46) (nl 11176647 0x54fda25bfb2648a2102f98fe31a7c927ab2949f82bffadee4f6c1f412ef8e1e0fdb799d03443ed46704c4e56e 0x55358b60bd10ef94c64e9eee233f09e824e35de8cf2fcfe0894c92521c4a93f46bd8350169a4751108237c1fe)) (N 11415499 (nl 11397950 0x22005d392258a85a3694c95741e17de6bbf8e1207fc54b5ced88f8afa6f797241550625ba6cbbbf5001c6b11e 0x21fede8009704442fbb87b1737a798010f71ec9d20dbfc43e101ab73e4946a59dbdae087086678c78e4a2989e) (N 11415500 (L 0x22005d3922950483c988817cb076f513732bc2e9b5e625b4c4b16ee9d0804f8fed81bccdd98a226b8b4c7b79e) (nl 11416849 0x2246f7a09196ac0d1e446d4da185afe30f62dc63be2ecc2983ec7b2b3a4366342038224db35cd4f58ccbad25e 0x1dc818f6f537b07a69e71498a73defc1e1bff7be91583e99d1d9906239f310aea3fcb89f8457d55b300b3c39e))))) (N 11437010 (N 11435660 (N 11419556 (nl 11419555 0x228a7be4b46c814db43e841be2194038287998af99d73d9688fac020badd87e419f8e4789ea2845d459bad25e 0x17302e560bcd182c3a7513c7242d1be721d2ce4aae27762d738d211bab2539283ee185f9ebd9c5c2a88188ede) (nl 11435659 0x1733447957fff41c85e31f706ca8502cf93a11ab1f8cdaee44fe94b34127ae12e71b87e8760cd5c34030c23f6 0x2a6e21e8f84bca554c469f402ad343fc20c557e57dd628d03eca2a24a017415799dea2aab2ff9f0c7c062b5e)) (N 11435756 (nl 11435755 0xb1feba193a137ecfb6e3cc91aa9d6dbfd062e2c2e24f10865354ca4b47779ad27b0d9f216fa8ee50010afbb6 0x15609104382682759d35687682ab077d67b6e0e89c87a68744cd5db7dbd40efc4f4b380fa0ffd4de0e96b155e) (nl 11437009 0x15f01a8b2620de8835d4aa720a91a501350758b6c8849914a680b37305bc0603a3a85bdf17ea2007b43eaf1b6 0x2a6e21e8ee59ff06d763bbff006dfc797c828cd0d1d8b2051879e92fdfd3dce5e4bd43a5b74d95e72e77155e))) (N 11439807 (N 11438456 (nl 11438455 0xb1feba193a137ecfb6dbfcbbae405e3f5dfb29ddd292708970b913d0443d0fadfa692b52dc58ab938dec38b6 0x15609104382682759d35687682ab077d67b6e0e89c87a68744cd5db7dbd40efc4a9ecf5645b26aa42176b155e) (nl 11439805 0x15f01a8b2620de8835d4aa720a91a501350758b6c8849914a680b37305bc0603a3a85bdf17ea2007b43eaf1b6 0x66ce59e451b1399a6cae08e3ee43d000ac19786e8f63beacb9e3904d290b15108805dda878ea6226f6399dee)) (N 11460057 (nl 11460056 0x5806136ba7860dda4aefc8332289c763bd9218f25414d18162a35aceffa434c6e9b4928f1b5494ad5e9ab30ac 0x579c3828f2555496ce80242b70006049d8049c11929bfdd43adb4e94624f502d94f688989984f7f85f0f3cb5e) (N 11460146 (L 0x557dde1e829071f14d9d0df8ee9abc53ebe8233b6bf93ca671a4309d6d545921e940a7698d495344041de061e) (nl 11460147 0x54f90d7f95fb0010f2bb1a9db3e7cb12dafc1712d557d8bc1ad69d2cf0da8843a141d6b04c4d8c69f614ec06e 0x557dde1e829071f14d9ad191a7eea9739315bf2cc4484dfa7a5153c34941d08c28663b674f783c2502530b697)))))) (N 12043064 (N 11740855 (N 11739319 (N 11520896 (nl 11500557 0x57e8e625df71c1cb0fc45163c83ca43343e666a08f4f06ae3d5e140740efed7c74382b8a739e98d0c856d0df6 0x557dde1e829071f14d9d0df8ee9abc53ebe823a5668759b861dfa3f5023585335ee6363fc44f5b6990696061e) (nl 11520897 0x55893fc0ab8baa1740c030e3dabf4105b3c67b09b3e6c7489e2dfef1f8efd5b944b79604ad845edcf60bb0f06 0x557d3146c9e558c523251e2412ce775e3e5aa3b193fc1f3dba5f14c32c9460aba0036c0cfecfb1b06627b19fe)) (N 11740669 (nl 11739320 0xb20b9655c08644fcb21c13990899af705d0cd45f4498a47e712d0fdc8c2335b85909643de4df9519cf1d5c46 0xb1feba193b240e959d7de0e0772d38e3312dd74e298d2aa0421da0abbe9462f3f8b27ab437aec3cffaea57de) (nl 11740670 0xb20b9655b69479ae3cbc32f81863d215f2e5694c5f67bb2e76003cbbbadfb1aa2d199d08dd4ed2271b1b4646 0xb1feba191e1b45c0dcf70a6c6244c120028dd5e6a5b3540eb7b6a3a80033539a1c80dc861d7f1f0aa07e57de))) (N 11784056 (N 11743557 (nl 11740856 0x15f0e84eef9b2c8e803c43ba82df74bb486991b749dcde9f54865003e2294d84b1f2f0855fa9f133fee824646 0x15f01a8b268b67aa565a45b441d7f688b22066a96752daf7f16f2a964b8b9eff9120e59fc43cb5e428f0bd9de) (nl 11743558 0x5806136ba7860dda4aefc8332289c763bd9218f25414d18162a35aceffa434c6e9b4928f1b5494ad5e9ab30ac 0x570c815d825769e67ef55421dd4e0a955e5920f70a264888297980eb69c3a685d9bfb7647ce6f5ecf2cf1f294)) (N 11824646 (nl 11784057 0x57e451497a5676a6b68b20aec6f3077cca4070ee334b0a0d5782fb20a30d8355a5850aed23ff986a6c617e05e 0x557dde1e83802d23cf9c7ddfa9cb3485a79e919e59da7ca13acee4eb0a03322a4b8e5d29900d58ce4d2d1fe46) (N 11824647 (L 0x55893fc0ac7b6549c2bfa0ca95efb9376f7ce96ca1c807436758b33f959eaec1a7054bc4ad845edcf60bb0f06) (nl 12043063 0x557d3146cad513f7a5248e0acdfeef8ffa11121481dd5f388389c910c94339b4025121ccfecfb1b06627b19fe 0x279c862420f908081dfbce4bea0da82f2d57e0a554ff287cfd6f3ae6a5903e9d35699991b49d79e3f87866bae))))) (N 12045955 (N 12044414 (N 12043076 (nl 12043075 0x279bb860452154467e243bb9377b394c3e2b620748dd1753dbee80b7c37369b1d4333334da4b76d94daab87de 0x17c9862bf63bf030100877eab873914e6eacca0f12aa734f2532296f73f0292837dbfc650426596b3f5e16dae) (nl 12044413 0x17c8b8681a643c6e7030e55805e1226b7f804b710688622603b16f4091d3543cd6a5960829d456609490689de 0x279805db513a98d770ea79674e33a720a72b606d46bfd01faf4d0524c6fe55aa10b729b1fa7b4359b27866bae)) (N 12044516 (nl 12044515 0x2796e9e6a1d88a75a57c21d9e45bcc40426d492fe929c7f61a0bb079f725c89d5b6dc3552029404f07aab87de 0xb20b9656e16b1af88870ac14680806bd5b536502c14556300d58054c6dc0e7e5ee0833cae60f531523e16dae) (N 12044605 (L 0xb1feba1923efdede8af782e93ee1188e688b7b21ff24439df54c625e4bf3992fdaa1cdfd40ef226a770689de) (nl 12044606 0x15f0e84f02631b6bf631d846f46aa7295c6f85bf1eaeaef02c788f8b0aa0186aa85d662f72155f6b3f5e16dae 0x15f01a8b268b67aa565a45b441d838466d430721128c9dc70af7d55c2883437f4726ffd297c35c609490689de)))) (N 12064946 (N 12064856 (nl 12045956 0x15f0e84f02631b6bf631d846f46aa7295c6f85bf1eaeaef02c788f8b0aa0186aa85d662f72155f6b3f5e16dae 0x15f01a8b268b67aa565a45b441d838466d430721128c9dc70af7d55c2883437f4726ffd297c35c609490689de) (nl 12064857 0x550778ec7df80764c6fb6c192e846e4b204f86ac466effed0e315953488648600a10813d2e00de0016f62d3ae 0x54f0d276cad8e13d004e97cf10e6093cdaccfb08bbfbe77e2496fa42bde445445da2ffd0b45b6df3fa64513f6)) (N 12086456 (nl 12064947 0x550778ec7df80764c6fd2acec7ef52cd6f80f82ebeca2f37d11e1908f305b74dd148c6cf888940f86dced049b 0x54f0d276cad8e13d0052f8433589b92b7edc59f46deb8acdb1d8108d8d237c37605028f4126bf2d3b9d4cdc3f) (N 12086457 (L 0x55073f4f4079a2d9f31dcda7baac27cb5366212bb0fdc593207064075e0484c0b03b2c616797323eda35158ae) (nl 12087896 0x557dde1e7cf20a5fd72323bcbff9890742893ac5151f47bdcdaa6f80883315c2b98fe67adae0463bc1282a2f6 0x197f4dcc89e4d39b56a4402cf3e0c8e4a1a06c6c0a710723c46520a85af5ad1a0594b870d1926a3cf26ee7426))))))))

set_option maxRecDepth 200000 in
private def T_R2_S1_3 : WTree := N 14820297 (N 14329886 (N 14026226 (N 13842619 (N 13781875 (N 13722566 (N 13721305 (nl 13717346 0x8ad8ae8bdc29826c9a4dd21b474e82926661f21e6532016c43300d05f1b235eb484097d7bca3582d4556c560 0x8c0f97c4db69d3c4e8cd1902a407014c1eef4d4a2a4518d557f3d3a30ec129777fe1f67657ceedf6133c0cc0) (N 13721306 (L 0x8bb0bc32b208f9a1ad6deea4d774ac9658faa4ef8ce0a8c1f907ad97e6f2774d11ccea80c219d6edb87deb20) (nl 13722565 0x8bc239a56560ff63e26fa9ef23f08b96af839dfe825782beb3c4cbc6d46c089ecc37333b588dbee2161c7e80 0xb08b10527d98a0646ebc4e689097170de27f250d7f2cc36bac4e5166eebdd370885ce721a92c6e333bc505ae))) (N 13761716 (nl 13761715 0xb08901904ace3ec8be181ea5196a30d518bdae90d000ec77e31665ca2bb382e79ff790375271650d67370e80 0x2c0ab1015a34c963b0cbbc64da4b909b67a8e41a6c5950dd82ec779d759b63162c82dea8ecbc89fbba070c20) (N 13780615 (L 0x2c2d6a0e6cc9662818359acabc5b267e589b92ee60667aea3b5570b95b4aed912a9014ba229816e1202faf28) (nl 13780616 0xb35b3dd3f7d7fb77d8a34d4c0913c36aa863091819e95d9d0946e73860a8974f67ae4adad999980b03ae05ae 0xb37f401a683c6cfe5cedb83501a7fa421b5152a007710c002d8b0d5d7b612822923dd0b1fa03ea91422aadb0)))) (N 13790247 (N 13787545 (nl 13781876 0xb35b3dd3f136c9438ab6b5cb4229eeb0673eefa93a23bbe1062a82285838e14e380532cf51a67b85495c8660 0xb37f401a6a28dd7cea0f6328e682f8c069256c914fea2d3929fd9d309a406e61b83638c3020f54258f6aadb0) (N 13787546 (L 0x8a90a9feea542d3ad3422635d2b67de0153dd7d11b0af6f5580075221bf92baa1c68390e67c9040fac145c20) (nl 13790245 0x116ab51177ecfac05978e667e7456f37211eb00c28c0131bc2e9d9382dcdfbe07261cee473d2dde27847d5300 0x15c5a60831f8ff51ff294f88c3974cbf352878cd173641c0bb3fbf74f85c589105e53b3e561ee5faedd529a20))) (N 13822460 (nl 13822459 0xedcbc2ca9148916b615c1445da1b6ccee65454ed13a42c826549dfde54784712178dba92dae34eca480e4c730 0x2c0ab1014cf264fb14f28d634c73cfd83470e7843a29c10db54f7c5aadf220fb711a4eaa7c4bf041323c8d60) (N 13823803 (L 0x2c2d6a0ed0acfe030a0d3b1b4dcf50e74b501c3298fb31fb0a37d3f2e8c9080019cc13ddd2ec0dadd742fed0) (nl 13823804 0x265b6afe755f5e7ffb78a71109d49a6da7def47e12075d94239bfbcd40ebd1eea5a27e41241b2b660cd0805ae 0x265d968f4d23b288cd4faf457bec7ad5b73ca1f977d858b92d5f2933f15b3ffc847870e46660f09429d140ed8))))) (N 13868545 (N 13848206 (N 13843963 (nl 13842620 0xb35b3dd3f136c9438ab6b5cb42296ffdcacfee24529e096b57415821a3f2d004eb4b06f74277eb8e4949c160 0xb37f401ace0c7557dbe7037977faed40df00620ba997059c2981a1edd1c42d091cfa00aa08db10c2d8ba1090) (N 13843964 (L 0x26a36f8b665c21f46b3e2964c56d01dfdcdaa1e62f19b65fc2c44c8a7a6713ac459407c2b89d2d5369e650660) (nl 13848205 0x26a5afafd355566f26939b4f8fec1cf032c953906739e95183f0b0b461aa2b473b89dbc2381612566cab15218 0x8a90a9feea542d3ad3422635d2b6e69b26ef75f906ef5d720d0d56868388a2381d7837ace9df013fa576c2e0))) (N 13849646 (nl 13849645 0x116ab5117e2b343e08917e8732a17a05d7b4692c5c9813830367417eddd5fccea83ded857c725b3eb45262c18 0x89b89c5817f6921993b9404f60ad3182fcc0964480962555689d8bf4044a022b5a332f28f384ea3996bd3920) (N 13868365 (L 0x15e1af1e2bb3bec60f8151dc43f58a6d752dac8664cb629c62c978f5a2efe65b854cfb2c6256e749047944a08) (nl 13868366 0xb08b10527da33be7f59f628e2b6f00b052d1666960dd84a71072aee5e50989c977ffdd21c11cbe4fe1cba976 0xb164eae4ce984008be15786a2d254dbb490a6ae30fc7bae3c83788feb91ea5c7ae8aae22f07353413c39bdb0)))) (N 13931998 (N 13930646 (nl 13868546 0x8a90a9feea542d3ad3422635d2c309784ccc6784b2958746b411e6568afcf7435d54a1f76243097e27306736 0x116ab51190e4ef111890580e59882d4eb1b668c1d9b4ac2b58dfd9986142607a0c70773ae49a5743b0cd43120) (N 13930647 (L 0x55893fc0a5ed4326229b44654f31624ae1d60a760ad5b72b0ca77ed146a722acff74851b6e9034afaf6de9208) (nl 13931997 0x50f878a4ed09edcf1d3c58557667b76ba77c627170ac610961fcb01ab14be79b6509ecf4a6a7d067721b6e4b8 0xf24fce94b578e294e4b3322740158679606997bd037559c5c52367b140b0c00ffa9e8c241985ccff4c1b6e4b8))) (N 14023705 (N 14019745 (L 0xf3c0bcbfe18754fdad8aec06c5cb2d8b6203f50b19ddcbf9bca550316e7dc124d79473e30a6e3fb9fe4d9d888) (nl 14019746 0x47a15203340e69b62f83f5f37ed3f50f270b8af5dc15f23144c4ef1fc0e0fd4954f75275a96e51861cc36660 0x8b75520b2d21cb0f6bbd6d4721b13936279c5a059dc92490040cd6848ef731f77ed285a94445626f7eba54e8)) (N 14023706 (L 0x47a15203340e69b62f798b80d901230b81aeab279adf71b6fc4bff7136da0fdf91ba6c217ac3ff668fea8c20) (nl 14026225 0x8b75520b306a4f33138c106cd345a8bc38ef451d516eec3aafbcb9f6672c86b418dde10e7a1637a0b87e3aa8 0x85552228bcb86bb379d38aaec28f65f73132717f650937d67be5c82820f2dc3a9b3682aa9a2078c1331a6ae)))))) (N 14131705 (N 14073747 (N 14065375 (N 14031896 (nl 14031895 0xac03d5b3f1f2d859e85d7713870f13b5141ca23f8574180b2b2c0f1e1740b75b1b85c7d0929d788a429e1aa8 0x46813fcf6c6ed456631da40c4f629649009cb39c01e5f5801fd53497e1026730b5fff52e0295e9a53f276a20) (N 14064115 (L 0x8a41b3a2905ae6a878c785a863909e8082eb103e5f12409887a065fcc1b8ab652200c57a6d03299956196c20) (nl 14064116 0x2c57989b7790fd521fe2424251898c161df8770da5f013290b511353a15cfc7c4a27776fec7e0cde20c92760 0x2c7a51a89577c768a035dc9ff15a465a7bcf25284ab0e188f772cfb22a718de689910666f9f71406cdf4b440))) (N 14071045 (nl 14065376 0x281f54595ac6a6cb830db58390310b7685003fc0d9b485dfc6a09deda54c6f33bd4922a2b8557d63db1aa6ae 0x28420d666923a3376cbecccb5dc6ada62ed5c9c79ec2e0c4518a96ffb79fc572810c25de58ac5c6dedb4b440) (N 14071046 (L 0x46c9445c5e4b3bdfd96c0f238b989386d46bdb37392e037d0df403ec7c64fdf9f1b7da911528612dd9276a20) (nl 14073745 0x155faeacc0a7a383a4c7e77ebbbd5ce030be4f1b674c68f4ca62d8dc792d77ac6ce9a5f7244ce037928f3c168 0x15c5a60831f8ff51ff294f88c3974cbf352878cd173641d50470d78fca11a2932e64c15ac2a5f01081a6a3b20)))) (N 14124859 (N 14084276 (nl 14084275 0xf208d586614fa16a6a75787c1fd95a67175d327e7a8517ab322e669beda372a52c7e187aaa4e68cbfc0ed0418 0x7023e14b4ff1ec531048d5e046e083bb65645928a698ef76d474e666611958cd87f245cdced2c3549173ad20) (N 14089945 (L 0x7047e391b766627591703891869b5b112cba2519eae624118b5771492a67f7493bdb066a5064ccd1e1a634c0) (nl 14089946 0x46d380fc1b3d2544b839f50acfaf3d3ed08b6794a8938fc3873059c21f7e39abe0298d80d1ac21814380fd20 0x15a7c7cd47f30a3facfb9aafb0c22ffc077688f13623423d785a620e901cdc6c306ee57edc5030d3745855300))) (N 14126120 (N 14124860 (L 0x2c57989b7790fd521fe2424251909836b0b691c97686765a526127447c9c87e134533e10f34f7ce720b66260) (nl 14126119 0x2c7a51a8f4a3317a3dd1af60077edad90c2f33e3849e37911f853919d75ad5f01b51264e00c2d0a417441720 0x281f54594d761db388b06ba533e837962481054a6447b45c77f66aec8f5d1cb50abda5bd2481782217b91320)) (N 14127463 (L 0x28420d66cd073b125f68ca4f04a5e0038dd797b49e611b4c9bf9491d6c79b0a26249833797ae5a7c01fae720) (nl 14127464 0x2c57989b949238f6f4cd5915b7ec6cfb804154f7aea25591c51081ff9b82a716087b921f6ff1313550681320 0x2c7a51a8f3c35ce7704ddd1bdaf27ae6ddf0488f9c4309175eff4e19685c4e4b3a9f0b537c8cc361913b58a8))))) (N 14170945 (N 14147708 (N 14133145 (nl 14131706 0x46c9445c5e4b3bdfd96c0f238b97343e0912c366a74a96656eae242267915ac2666844a50a4ce4ab5c7f6a20 0x155faeacc650b217baffe17499057b529d6100d8d2c19753bdbb382ab7bc93364912f2415767ac28ab0b032a8) (N 14133146 (L 0x46813fcf6c4e86f3921ae4de0fad8c168a2951906a92fe2f3ab14c8ebe0cc6ea7c0f2d1810340b92d3d4da20) (nl 14147707 0x155611b980ecc4e255b74367b057e017fba9a13e6226d71984933d83a143f91df5106a84685b8a4bf4b7dc470 0x26a83e050a01f8ed9f7e432fd346cdeb21496a6a2a7e61659d21bf3cd2b0462adea82631c93a93bb9a474a6ae))) (N 14150606 (nl 14150605 0x26aa7e2976ec835f191d981bf690683a5b0811d3f6190ab332d8fdf690987bed33d61ee2e468da5db40d24530 0x24bf1dbe01a40695fab10eea30516247794fe71a9796160bd60d1bb114a497bea75e6f71ecccbdd27ce363e0) (N 14170765 (L 0x15a7c7cd4e3143bd5c0f50e93e6452b4a9113d7578cde9b1007a59bf3ecdc5567cb7a0a603bad307bf2caeff0) (nl 14170766 0x293f668d229ecee8c985d664ba3dc6f43819d3c23530838b6dffed5e3756a27ef1cedc2b5a57701f2b8a63e0 0x17c3e9ee7742c0f7d2a682f6aab05595f68323823258448d9281d39d2f4dba93a21846f5c544d748cc75aa5d8)))) (N 14215498 (N 14214146 (nl 14170946 0x46c9445c5e83ce9d537c7a96c57be7f3099327dfd64076a6cf7cf3580a88096a741675743437c2d764480836 0x15a7c7cd60ece1dc66f752cd21ac0c17b1583a21ca94d50a0c20091a7a47e0024060262f3f3ddf8b019348060) (N 14214147 (L 0x54fda25bfb26494268d135f0bbb41452ddef6e4bbf212b7f904af8782fcb0a9f8c0343cd54819aaf994a90c70) (nl 14215497 0x55358b60bd10eef46e2fe10ec3bccbf38e03c921f1438219d052661ae27bcfcc60b4ecf4a6a7d067721aeae60 0xf24fce94b57901c7170ea4888921aa842d8acc61ca08cbcc05841d7a9d61e9ad432153875915f365161aeae60))) (N 14326105 (N 14322145 (L 0xf3c0bcbfe1881eaa0f707b506b347113331a350edaf2ad313d2915d06138d939b4c70cc44b3aa18a394d97618) (nl 14322146 0x8b727dc0348242a334b422ddaec9f167854a90e494ccff6d4bb45a0b91eae274870fb0d765479e0c89402220 0x8b75520b3a5c1a81886fb1815e258d3251ac97509c281dade8362321fc6dbf2b3fdd035c7f8ba058fb12e468)) (N 14326106 (L 0x8b727dc0348242a334800ea071af6bba254c59ba9ecafdcd118864879499f41ec58755b2c11abc3efa9b9ce0) (nl 14329885 0x8b75520b3a5c1a81883b9d44210b0784f1ae6026a6261c0dae0a2d9dff1cd0d57e54a837db5b6344c1b8bf28 0xcda7dfee3fc7cad44c768f497ff12620815519b55ad4159e86d1df594df748fc585e053a8a6d43efea9d220))))))) (N 14435456 (N 14392345 (N 14357247 (N 14348875 (N 14335646 (nl 14335645 0xcdd5249e9d6548b9882f798475aae2cd47758075d085f9a84eee70bff6251467e5332d8c2e77b44c5c6f468 0x8a526b8c6d17b6d50abd35b2859002131aef335010a6288bce9d6a7af2172b6a5a91fe9b5cd1ae7acba02220) (N 14347615 (L 0x8a41b3a2905ae6a878c785a863909e8082eb11f70265f76e5844e63084bd8aeb2d487fad73a02be07e32e468) (nl 14347616 0x2c5c7ba8b036e4c0f77b56507d8668c5a445deed4c44af6f899558876b825ca45e24ddb7d9935f43d10d4060 0x2c7deb7c784bd4f788427fd5a1c57fa32cbfd8731b1c68a89caa01b34b33833f906591e75e990d2094481f40))) (N 14354545 (nl 14348876 0x28243766936c8e3a5aa6c991bc30b89dda1bdfb531884ef370296e835853b30369258fbb6a58d372b6a04c60 0x2845a73a4b238a7fcb0ddd10f55239ae0b4dd9598f9faf533e6d868d582f23b9d0ce3d810e35fb9da5e958f6) (N 14354546 (L 0x8a9a70195ebb8ba106fb355687f1442cf2edbbc5465d06ef5a3ba4d6b84be55bf6bbef6d78a3f1ea0e468f20) (nl 14357245 0x155fe849fe32770e91d38d3243ba4d341329e01d25efaab9f0bb36088b147e8d44d7ea1afd93acfbcf3d49c68 0x157da17b40004e69cbd2aeb7ea76f87b148c1c4154ed27f06ca3cf20eddb76dd6fc4bc21ae376e9c64be06020)))) (N 14374795 (N 14366516 (nl 14366515 0xf251284426cf144ce16562fc936b97c5fcaa4b2e7e05833095c6c8138e58da6ba8e1ea3cbf27757b620692f08 0x8bba824d1768a56f1a136730d6116c5a7c595750f954944b467ff228e73a2c4141939d3c8a21e4717009a9a0) (N 14369035 (L 0x15694ba005f45c895312f1df8d63915181f662d08368a6bb24acffb206bb58f79e02fa3f52a7d26c3e00bcb28) (nl 14369036 0xd22828bd70bc9d8a84b72cee14507a9ad1947974f4b0bbf755a9caf7d5f42a387553d35e3d7d46adda63c6e 0x1a18ba9d15583cf972935197235444b22e90e72ca755189ee0d9edbcb3dd458fca3bbadf5af249fb2d474df6))) (N 14386676 (N 14374796 (L 0x8a9a70195eb3c104fd32e3cbf9dd0dd49f2985f93f58061e85324545a23cb71cb1bcb45a6d1e361b80caffe0) (nl 14386675 0x155611b97b54494bc223a9e59881044871011bcd6a1dc256ea89ecffb6e4743edfd331d343a5a07830fb3c168 0xb3f50d085065c540157902ca76d63c4a6128bbb872a51bb558c7bae62fb4d1e1b1f459984f80e436a89d38e0)) (N 14387935 (L 0xb4190f4eb7da0e206571f1f28d902d8371b90b5dc82403bc2f667664a9a4b64d119bd84fa99f4254a1fd5cc0) (nl 14387936 0xb3f50d084673f9f1a0961f894c7177b193049232f8aa6017ec19e43c271009a893d4efb089172d52d039cbae 0xb4190f4eb73af16b7e23c3be7aee76be84455332f50748e3f8cfe6aec580b31b80eac8a1ccd798f8fc38df8e))))) (N 14410963 (N 14397747 (N 14393695 (nl 14392346 0x8aa4acb91be607c35fb2778318092cd0696c27163ba347d716f43b6878d06b97ac58650715c6f23d78a02220 0x15f01a8b0e11a9511b96282860318141f89f2a682cf2aafdde9dec77fb67e5c220410eaa679084a0e3422a058) (N 14393696 (L 0x8aa4acb91be607c35fb2778318094d8adef30e40c4b7143f82b301480e61dae6556d8e3a787ebf0ff1de8f20) (nl 14397745 0x15f01a8b0d728c9c3447f9f44d8bf7760995e900de07b20c34c32285a2b898a210c9143a8a27e2301dc455300 0x15c5a60831f8ff51ff294f88c3974cbf352878cd173641d65e94f586812400aef0603801194f6e9c64be06020))) (N 14408360 (nl 14408359 0xf251284426cf144ce16562fc936b97e47bcb0eb05af4edfcc08d0e5395852b859e9b75fed4b74f15980692f08 0x2c5c7ba8b036e4c0f77b56507d9040dafe07cc8de86c91884e1b50da37f19ff4b1001e7cc1b1c9d9d6758760) (N 14409619 (L 0x2c7deb7cdc2f6cd27a1a2026333d926db317e824ecfd6424e61fb95313a4c41d6010da872552ab32ee9bc220) (nl 14409620 0x28243766897027685ee0d22af6fa19b591bc73dc5976b1d0f529c8c0ab7e783f0364af9be06bde68bb953820 0x2845a73aaf07225abdb7da949c337a073a33c846e0df5636d1a8606813736e756a45f63cfd2fa974b5009460)))) (N 14416646 (N 14415205 (nl 14410964 0x2c5c7ba8cd382065cc666d23e3ea0c4cec86809bf27ce0291fa05e489bb6c73704aa0337329ff3dacb2f0820 0x2c7deb7ccca59f27e3779d1060f8ed5e36ef267275a227c4f5c853a8e6d0776f48961c3ea23ef52dd2e563a8) (N 14415206 (L 0x8a9a70195ebb8ba106fb355687edd70e3ebe2f36eec42c9aedefc25476d0026548c7760f9dc87567919e8f20) (nl 14416645 0x155fe84a03a9ccaa1fc318b7db2e730856dd5b386f093ad69c10f2bbdf071ccf7c029d5da6c4afd4e7b910da8 0x8a526b8c6cbb101cc9dc42fb20c901396c92e737f21b83a87675488bcc59f21f4c1a7c87734ea851054aff20))) (N 14431123 (N 14429779 (L 0x15517cdd1b9c3258c9285bde60e28a8f748dbe5832de52d0319a0bca20badd385bbb5c617e5307d03165e9f70) (nl 14429780 0xb094d66ceee46f421dee7684e89838eeb497ad75faea081cde82eb8e25f80c831766ee7a5d709059df0e5020 0x1a18ba9d793bd4d4646af1e7b4c7e2df6d7709ae533d7a77da68f4d36e2f8c1e9430991012f20c30ea1ea110)) (N 14431124 (L 0x26ba8d5919fecd3d5f882182475ba477bd7fc2b8c3000dfc9d97187c21f7ff567efd3016f759531918576d020) (nl 14435455 0x1a18ba9d6947f40689d4006d68f5c23d0f27a469a25727241e8b9bdf7c25484aa474230de370bdbadb5ea110 0x8a9a701954bf24cf0b353defc2c14655b42eb8819a87add3c040f017265194281f284d54d966f518eef3eda0)))))) (N 14498997 (N 14473166 (N 14454355 (N 14451368 (nl 14451367 0x172eaf9674d62ca3f251592d60af4e4821b3b6cffa787a0639f2e9ca4da3ee5cf7bb86ad445f4fc6ef7746a58 0x26f090c2cf81b7b3a6277ef5cec38321959067a1e04442eaf79d89920c26ffbc773de91b06f61a5209edf5360) (N 14453005 (L 0x26f2d0e73c6f8fea16dae2f51fe08ff098e3153eaeeeb939f49971bc0ee5fcb525375dbf65aff1752e47526a8) (nl 14453006 0x250c05582c77a87ea81028853ba8d0f61abda80c256965df3d5fa06ad458f2d0aa2272c068c84e8eb20288e0 0x15f01a8b135745f4214227236f8c9c63937470ed94707e2e55afda4ef7319e583c61b0b992a794d25168aeff0))) (N 14457145 (nl 14454356 0x8a526b8c6d37895f9f6672235618629eb78ac32bd8c91fcc0f1632dbb7315bb930c319d801c84e8eb10c70e0 0x15f01a8b13b0c619e35e2120ba0a69e86be47cd77f9f1089b6539c2a89b5a24ae3b847e1a5cc3b24dc38aeff0) (N 14457146 (L 0x8a526b8c6d2c3597bdfd19e19472bd536fffe292763abecdaede0dc88a793db6fb227537b1c4b197054aff20) (nl 14473165 0x15e1af1e2bb3bec60f8151dc43f58a6d752dac8664cb629c62c978f5a2efe65b854cfb2c6256e749047944a08 0x298c4e274d3d673fd4758b43bf5dc6311d74011b7c0d68728cb3d2745a93afcfc59a411d987240db60a988e0)))) (N 14476045 (N 14473346 (nl 14473345 0x17c8b8681a4538fd0800a0d914250eeef959a412205ef75182e680ff303c9144d0fe60c4c36de440442b98d88 0x8a9a70195f2cb11bfb1c0c3cfba72506de7a93ec411058a8842c44454b0a5419f0b037864fd25f9595be2d36) (N 14474515 (L 0x15f01a8b266c6438ee435bc6dbc466903b0375f5273f16f5ee7c00f7120d79ac328fa7fd1e65f2df7493c3120) (nl 14474516 0x8a9a701956ae28c8f744ea1ffcbb12b4bf071a1d9a204d71a3c9ed2f3888f4396e995df5fa745696ffb370e0 0xb1feba1922d3ce0e91c5a2cf87a406f302562560342ab5e744ef6d2483b4e9c1482b7cc6ebe3b9e04d3e8188))) (N 14477396 (N 14476046 (L 0x8a9a70195f2cb11bfb1c0c3cfba745c15402188f6fcb20d4cdba12680018b5ee38b562897845ef1e2fc35f20) (nl 14477395 0x15f01a91dcc56682ea988344cb244f4a750bde4140d6785c45d9a4ab7f81fdb5bff33f1ae49a5743b0cd43120 0x15c5a60831fa52c27005cdd3fe01cd501f0d299c3d3d77371c9fef70cb01e339f1cd37c60a5af489595c35f20)) (N 14497646 (L 0x15e1af1e3e6f5ce51a4d31f0da077e953e12b154a49fc95a4542cc9c4ea74e41f2d5813ae536fad02493c3120) (nl 14497647 0x54f90d7f95fb00b14b5cb5959dee2e74273ed970c7d6daa3c2ac05270b2ce977a9e2515d506945d31f132e770 0x557dde1e82907150f57be734bdccb62442cf2c0d87adbb6b0615f4c01ead5f4729583aa8775ac40f721b6e4b8))))) (N 14739115 (N 14559748 (N 14538146 (nl 14498998 0xf207b5742d87bd5168aa2d4f900c8950d05567a04baa43ad8b6087836baee9219b275d07b6155aac7c1b6e4b8 0xf3bd5c89462fd680810531f26a44a536ad6c7ad220c836e4990b6fc8a497329ea14ef9ce061d96b99f4d9d888) (N 14538147 (L 0x55893fc0a5ed4326229b44654f31624ae1d60a760ad5b72b0ca77ed146a722acff74aac8d8099291ad6ae9208) (nl 14559747 0x557dde1e82907150f57c13b2486c6b7efc362a63dcaf2f69eebc3cd6d4b1f777c647ecf4a6a7d067721b6e4b8 0xf24fce94b578e1f48c79fb4c185122da865b1365cd9f5309f78069e1c16e6a5029dd489a8368b276f9dc4bcb8))) (N 14732354 (nl 14732353 0xf3c0bcbfe187545d5551b52b9e06c9835532864fe86c98b9cb6e9a4daa8b8b40c82035b1c41cd038510566c88 0x2660d5d9bf10bae15ab95385e72f785160d86840911a60d9ca58e595dd98cdca800b2ce6aa9e04249ac5eb288) (N 14733613 (L 0x2640bfb57d296d1fec2bfd2cf731c6fc3ab1eb9da6ef2a82e1801b14a38682234504327e56ce512572f987018) (nl 14733614 0x28291a73d88038f30801f6f3eeafcbbaaf43f5ac32897f37efe34a05912ad2e84c2c9f3957bdda1165a7e288 0x1ab289d1dc6d6797cbb44ff1b912f13e60c65e094bc2f32235c6d3156e05fab3ebe4f29ffe63f259f88af198)))) (N 14753858 (N 14739295 (nl 14739116 0x17bfe938988e57ba1b6d635aadc6097b4a99bd1ae0755640432fb8fd952744dbfb0a941af734b0a5556e9c588 0x17bf5511ffe3656766db444061ca7d5c6328c135b8c9b682d2bfc5b83d0bdf8deba31ea6be74b76c3be1032a8) (N 14739296 (L 0x156042d35eec0312ea41cfd15b683616b2a42496a1b978ff9cf0bcd909c2339f4ba66d49244ee7f4581ca57c8) (nl 14753857 0x155faeacc64110c035ceed17b35ec8c5befb5640c896c3b2a654138664259e55926fb28c17b5f6ad58b7dc470 0x27bfec08da9f2959f212ccf8c2f87ebe43a01230729c1d8ab4fb76eb79b4f242c18843c5839e80ea3dfd81456))) (N 14758195 (N 14758015 (L 0x27c22c2d487a7bbc1dd84086c3f172196c854c6b022e356a5c710450afb66027fe80a3775becc15180eb6a670) (nl 14758016 0x2a693edb5bbec1dfab34e42a39c1c7dc1652ec4e80101ddb9a0fe1a741e882a76e3fb4a780e22c096464d188 0x17c3e9ee649556e32deb3b64e5b52c9d2b6cd7f2f6e753e66c604d4282fb5d7cbb6e9169bc3e1385d3ec62c18)) (N 14758196 (L 0x156042d35eef8c3ec1e2d6888f0586032a17faa2fce3f3e6fe3b968ccd1081bf53a968ee7fe0457a2e7c62c5e) (nl 14820296 0x15a7c7cd4e323563599ee4be0668e2c61f68a5705ae3144ad48ba67b62b486d07b6c2d2d8bd2647a517944a08 0x55073f4f41695f4d25ae145d26e104a26ec97663956c747a53fde8c17bb3192de57f3accf6265ef0884a90c70)))))))) (N 15669260 (N 15325196 (N 15061765 (N 15022796 (N 15017113 (N 15005248 (nl 15005247 0x55358b60b862447682626f371c96dc73662f1f8bf686f1c73b92da960ac85a0145573cf18b582b49f517cb278 0xf251284426cf14ed399e99d7bb2ffb5ac08f849c45cd3749bb6655d945b427e752021a9cfe6c7b1dcd5ef4730) (N 15015853 (L 0xf3c2166f52dd8756027653b740e5a2038f66f786609a7cf98f5486452ed148d7f04507b43f2098df24888cae8) (nl 15015854 0x2661240a929b19584832e4c6c9ef72dba5ad7becd838c2a0f1cf65c1077727869ae9487e104e2be33e5870788 0x2640f952bab7c8052c95a73c79269fa2c67d4ad2a46015ff43f160af5b9f7ac8f6e6852fe3b56b90ee577cc98))) (N 15022615 (nl 15017114 0x282dfd8111262061df9b0b021aad6b0c1b892150766409cf4a73264e915ef309484ca18018a94dfcf1dbc088 0x1ab623a5b553707034abd7fc2a5a2cc6517919d2088fa565c14cbefa4e98171c286022d4f9f969047528ac98) (N 15022616 (L 0x17c037696c18b63108e6f49b9085e13f728ed58b4ac301bfe91adac974dd635b9a0ad7b910cc69b118c08ea88) (nl 15022795 0x17bf8eaf3d3c7ff9cb9e788c5671370a3128837ad921c4c9dd913c09903beb2f1e6e3c532f550430788f10da8 0x1560910432766189d7bb61123e280fe681f1b51dd3a29a7fb2651f0d9861df1d9a1f3b9a1a8091c03b3407cc8)))) (N 15057517 (N 15037274 (nl 15037273 0x155fe84a039a2b529a922163a80582738cfb18841461b1cec1c6100cd19fe189ee45a4692dad74319565e9f70 0x2c1e3d364be494767558360f7a594ccace2fb9e052aae525d00e9afa9a969a6c72037fda918c00e53d01bcc8) (N 15042865 (L 0x162d5df583cad1528c3133c8e723d9d6637d04147e2fa3cad11a5bcec7c58a5d04a2aab7027c20a5e6441070) (nl 15042866 0x138372de6efc493ec3cb3402d72c86af7628a22144464be9b42cf9f78e7830c2564451c1a94b9a0386ab76a88 0x138242562fdc644215e7bb87147568d47ca15a870cbfb59e96ec897d4928e54be8968a819de22fc15067bfd70))) (N 15060416 (N 15057518 (L 0x27c4ba827d4c270efd8be21114fa22392a72074174572bbf90b0d4215b1b5864b8d9ee0880680bc12e57ed388) (nl 15060415 0x27c6faa6eb1981d0429ee6ebf84a352a58ec890b1ae0c231e651eb3b76d4e501b242604846a923252f895b2d0 0x2a6e21e89468327a5a6efeef995ec0b5ab2c25048efc69f9b2cd3f0e081765bbdf713f95fcddbcc59983f688)) (N 15060595 (L 0x17c8b868073e4ec2a1295f4a04aca4d94c7ffedc16b470595407b38b43c80f3f616a743e4ec559b53fa262c18) (nl 15060596 0x15609104327d73e186fd6e80a562a99c7ad00c8948f8e1aff08571ce79d14066f3c11be9a199ef461193c515e 0x15f01a8b13b1b7bfe0eaedb7c0813d4226c7ab73a7d0eee60f43da7d41d812b5e1d4a415dc43c018547944a08))))) (N 15144296 (N 15064646 (N 15063295 (nl 15061766 0x2a6e21e88a76672be58c1bae6ef9db62677fde3550251343763911be0af8ff7e361c430f26ba542138aca188 0xb1feba17f729067dbc5396c31f145181698de71ec2b9c3b7a5c280f0be0beb4edf588899a15b113005262c18) (N 15063296 (L 0x15609104327d73e186fd6e80a562aba8222884d37be48eff5394b0f8f4a51f77605614620e9ca0749b3407cc8) (nl 15064645 0x15f01a8b13b1b7bfe0eb17618b1882ea2929d64f966bf8653bf9312cb40f65e5b1d0cc232e31108be0ab13e08 0x15579077a08835610fe7afa14d263e36dc5e8f723940f12b31562705a158999f274836f6a76671f66e0435cc8))) (N 15083546 (nl 15083545 0x5be79cefe94e176e560205ec0e5b3cef561b5145f01d2c6f3af378eba6ecea19e3def0e1c2b5f99487944a08 0x15609104327d73e186fd6e80a562aba8222884d37be48e3205ebab61850d6b1b55766ca8559891c03b33c515e) (N 15103796 (L 0x15f01a8b266b7292f0d0136b2f8e91321fb238bc1bcf726e97ba3a90c754e9e586a48b33d147301300cd43120) (nl 15103797 0x550778ec7ee7c3d7f98bafd74d3741b212bc91793705fd4fd613f6fd9391d983f03c44179d0e0a140e132e770 0x557dde1e7de1c6d309ae755d16a6d080c5503dc4140a6cbbde12bf7768f16ddb592006418c587e176e14cb278)))) (N 15319514 (N 15146997 (nl 15144297 0x5597ab2d8eda064cd0ca3ea6fe7a6bad72217302a4cc6139957777eedcf99d8fa363d380e99df086597d43208 0x557dde1e7de1c6d309aea1daa14685db7eb73c1c671ff21e097afb9488f0d2c6ad9a87ab63982cd24e42848e0) (N 15146998 (L 0xf24fce94b578e294e4b3322740158679606997bd037559c5c52367b140b3bf79f8151355f9a2409eb21b6e4b8) (nl 15319513 0xf3c0bcbfe18754fdad8aec06c5cb2d8b6203f50b19ddcbf9bca550316e80c08ed50afb14ea8ab359644d9d888 0x27c0886a7ff114f1e853173c53cf3a0b1311084ffbec3438ea7dd75840a936e03cc1230b517c77fb686a54470))) (N 15325015 (N 15320857 (L 0x27c29f67c397766c874126d0de0fa143e32b269e78c6f8f4aae316f6de9e6dab803518a5428cfc3f45fefb460) (nl 15320858 0x27c0886a81c128ac35a1c8a98a33bb9a4f7fa7eace56a0f46dd5b4f9521a400150d3de31156c9c0f4c4a54470 0x27c29f67c38908ccc4e7e653958f73a04395d8a054d98c238ee1cc43211a512be15bac751438e2769b1271c76)) (N 15325016 (L 0x17c505e30db93374ce0c1bbc033c221608077155b27ae3e03581d5ae358536cba38dba74e30e0334bb51f76b0) (nl 15325195 0x2a639645a6b09da6a47ac8d9cdad59dfee9fe0980a70f34047437823f5bb6cb912b8bd1743cc670f4d910da8 0x15a8e3c1f7f5e3e65f07c056db1f4d10c90a0f03bacf22df33ee9e34792b5be4b5037c9f223559cba8c2914f0)))))) (N 15368395 (N 15345266 (N 15343915 (N 15339674 (nl 15339673 0x155fe84a03cf7421df7149d99f80771acbe56645650018b1510048fedec50028d3e5f5947907e09f8165e9f70 0x2781846f2c3a8e565631644ff782b6bf94ea72cd0451a9fe270b2fc7043811697d0c0bf1f3dd7a326c494dc70) (N 15341017 (L 0x2783b00005d9666008ab8848c376f552160245b0893ff8d8b7047a5677e08af5d80e6d3921e6159272a1fb960) (nl 15341018 0x27c508b350d5dfa4747a0e2589b417812ac7ab0b17ac8b7e136d9472a314bc631448d411ddde451368b74dc70 0x27c7344428a7e531ec4146a531c060fd103e10a9a981ea37bcc2aa8fee288195afd7319d19ec888b3804ed960))) (N 15344095 (nl 15343916 0x17c9862bdcd7dc385b59441b43e716058e36d13a2b52c8a109c340d259f1a4bd61812823168a7f19794158eb0 0x2a5ffc71d11ef480584754a5ab1fec8026be72782331238946a3ecd29e3fd570229cf58b273f2c4b82b032a8) (N 15344096 (L 0x15f0e84ee94b45359b00fafa144e893ef2c11ac35e2ed7b77f57baf57d8437a3e70426d258002e6240224e986) (nl 15345265 0x155faeacc64116687bf4bb88d87e2b71115685ec161e89bcf17c20b4579aed39fbd88247e248631b44b7dc470 0xb20b965550c1ddd95ed4e6774cea6c3e5e7f7eaf10d54aeb1dbfedbcd9367124dc77c792f4dbcf06131f76b0)))) (N 15364075 (N 15346796 (nl 15346795 0x2a5ffc71d11ef480584754a5ab1fec8026be68d40426eb1953b695f7761a5766272add02bb246d4382b032a8 0x15f0e84ee94b45359b00fafa144e8b4a9a19893606c01547fbf3a496d90d0ed8543f142825589cadedf2914f0) (N 15348145 (L 0x155faeacc64116687bf4bb88dca28987dadc81900b6fd95323e054573afaf9ca80a976da7568631b44b7dc470) (nl 15348146 0x15e3677988abd02ee30314d7c3fa7ae934dbe8e89d89fdd88fb530332224ae57a53affd95dccb1129c92bf4f0 0x5bb0a29b2c3b3b1f213b1460b874507e74826b786f9e0567da9dc0200a9d66cc11e55c7aeb5f6ad58b7dc470))) (N 15365426 (N 15364076 (L 0x17c9862bdde226ee3ae88de0a31e1c490e2a78204c62ae7afe28ca256ba2fa31651f5d17960a6b6a082c40eb0) (nl 15365425 0x17c8b86807a98ff562d87748ea9db6557dbc42c67f46580f23995c340e938b0787ab6c09b7945c24e8cb98d08 0xb20b965552b0e1d34ae492a786fb6ad50a69d352bf26be60da8c3fe609193f9f17f3d462c72cc175d3cdf6b0)) (N 15365695 (L 0xb1feba17f9193d943f4309ccef2e7d5b488010a622a0c21218dd1f5a2c8e3ffb35f320dbe613270e87328308) (nl 15365696 0x15f0e84ee9f21dfa69ff67dee7dceafb820afd4fa926cdcffd1cd364cd9aff3eb477c5c7016d92760532bf4f0 0x15f01a9191da7832a28ab2e4c02e014e71e6474ef1f6eead9aeba95dd32eb9a90f925db46832a4d3317944a08))))) (N 15430497 (N 15387296 (N 15385945 (nl 15368396 0x15e3677988a847030b620e20905d2afcbd680904b80513ff95a0068db031cf885196d7fcd595ebc8a992bf4f0 0x5be79cefe94a50d660343dd6232011967a4590d2af9294748f5fb4dd46455c2116bd782164b7fbf747944a08) (N 15385946 (L 0x15f0e84ee9f21dfa69ff67dee7dcef35b9c1d35c9b01b09db06badd6d08bfa5781dc660d5d4d59cba8c24e986) (nl 15387295 0x15f01a91dcc52a196b3ba6c36c709bffc9737cccacf430ac3525f0e3e9c7d1bd2e389622eb12b85a519348060 0x15f0e84ee9f21dfa69ff67dee7dcef35b9c1c98510a741ab686eba9610a155a7e0d74c3f8d8b0b9276c24e986))) (N 15406197 (nl 15406196 0x15f01a91dcc52a196b3ba6c36c709bffc9737cccacf430ac3525f0e3e9c7d1bd3aaf02bbddef301300cd43120 0x550778ec7ee7c3d7f98bafd74d3741b212bc9179322a5eab55204fa0ad3faf2db1d439f62ae6cff60c102e770) (N 15427796 (L 0x54f0d276cbc89db032def7f63d66dd471676312887fb0b643b9f0ba429d9768f675550f99e808cd07aa3014e8) (nl 15427797 0x55073f4f41695f4d25ae145d26e10e7f191f31b01c85b61c67a9e6530c31d1d05ad6e996845724d2864790c70 0x557dde1e7de1c6d309aea1daa14685db7eb73c1a6de77f5dee9c564073cf64a55eaa1b89f529892bf314cb278)))) (N 15470998 (N 15450747 (nl 15430498 0xf24fce94b57901c7170ea4888921aa842d8acc61ca08cbcc05841d7a9d64e9174097dab9393267047c1aeae60 0xf3c0bcbfe1881eaa0f707b506b347113331a350edaf2ad313d2915d0613bd8a3b23d93f62b5715299f4d97618) (N 15450748 (L 0xf24fce94b578e1f48c79fb4c185122ee8c607856e2f40c5fd769171c21d048860cf1ea3b4d72409eb21b6e4b8) (nl 15470997 0xf3c0bcbfe187545d5551b52b9e06ca008dfad5a4f95c7e93ceeaff9c4f9d499ae9e7d1fa3e5ab359644d9d888 0xf24fce94b578e1f48c79fb4c185122dae94d270a3247b8f8ab39093a7b645c1fb625d6bfd738b276f9dc4bcb8))) (N 15650455 (N 15650359 (L 0xf3c0bcbfe187545d5551b52b9e06c983b82499f44d14fea87f2739a664817d105468c3d717ecd038510566c88) (nl 15650360 0x29d935c1dbb481160ed0f366f122e9d90dd71001a13f59783dcc3c4c4410bed66b0407c767239cb8ba04e458 0x2a1314d7b06e60dfcd3d3b5bb1b81cb2c8431c0e5e7a80ddd85add753fd51a6ff42195859d90cc4aeaa932a8)) (N 15650456 (L 0x156042d364319fb5efe8ece6ad086373d3b90f83188f9f9bccda8f9639ebd26e9fa73664de8a31aa8686be458) (nl 15669259 0x155faeacc5e845d6f1ab1f8623807f6605675ddab111667f1d8e95efdc2345b8856f6eb55187cc4ed70b032a8 0x2a693edbbfa259ba9d0c847acb3856c9e465b954a05f1565d4966d88ff3b67a8e010d215870cc56ccd06fa58))))))) (N 16275320 (N 15975805 (N 15731547 (N 15689515 (N 15669356 (nl 15669355 0x6e2d8e5af2006bdaf6ff24766a36775a93bf70dfd70237ca12a34feb6dd0532c0c44a3efa580f7446b5f2c18 0x156042d36466e1da4fd2620e2679c87e1255db04ab1c008973b5f8b884b122bebb7ac202fbe6e6b02686be458) (N 15689503 (L 0x15a7c7cd4dd96a7a157d5e758ad068968732ee925cc06421457c6d82d75e04b1055a93494b83294be6cc62c18) (nl 15689504 0x264153dc1b73b2fca1b7653bede2e08a09108d5a57423629a91363759e895d77dd34af25515c544664b06fa58 0x274e9728dcd9d6991b6b94a7212f951c89f940cc381b6126ef268c58e5ae0365f25c6a8889d32e01edafa53d8))) (N 15731456 (nl 15689516 0x2a693edbb25ff552013355793d4c1d201bbfecd16be17d6c9837ac1c7d95cde20908e5ae8e895e473a6be458 0x17c3e9ee7742c0f7d2a682f6aab01490e1d864bb46ccbb0fd2a6b76df6cb8e88c47e1a352ee0718cf415555d8) (N 15731457 (L 0x55073f4f4079a37a4b570482e2708b56276f4091d17f12f90e2ab49c3060c7ff1d941058823cf0da88f7234a8) (nl 15731546 0x55358b60b77288a3a80d8a606c17d54e133e30912a9ceb764679df29f33e2bb9dbc4a6c3ceab7e40095fc6af0 0x55073f4f4079a37a4b5b60cc72d1e780cb419b4f9d17abc1b9ed5994e100a96222cad48b693de9f4b3a97b568)))) (N 15971755 (N 15954110 (nl 15954109 0x55358b60b77288a3a80f4f79715fe4ebda44a86de176a794db38158e5bb716971d0544625ebcefc9a3980f5f8 0x2a261d5c02faf3230704c9ad74dc1c90ab8a8c799dbb52988257d96c6c3d81d64cdc401fe4b87a941a0b02d8) (N 15971659 (L 0x2a1314d7ad1a5bb212ac355845947e0d3c34ce38c665d10ef5ecad6f21c63747f6b422d5fe6447bcfce6ea58) (nl 15971660 0x2a6e21e8f84bca554c469f402ad343fc20c61a70a708f710eddac13618777dff4794afd0d0f2622902261f58 0xb1feba17f270ab723766530940a4a79a89564e9488f52c7d229196ea7b34fbdab232b9ee1c9b51489cc14218))) (N 15973010 (N 15971756 (L 0x15609104382682759d35687682ab077d67b6f88433f6f67040383e34a886470a29e9f8e28221407be9d8b0958) (nl 15973009 0x15f01a8b1358efaabfdf15e5990672931f68ef9657e20815c49b58374c474e0a6d3254d3fe3f8b3eb45262c18 0x2a6e21e8ee59ff06d763bbff006dfc797c84102e67d7e904c215474d01bb620fbefec754a2aa7933b4970958)) (N 15974455 (L 0xb1feba17f270ab7236e955a97ad3af9362dac0438d2b3c762e5600a0b6e8c2d16048bb36c78804da71bf2c18) (nl 15974456 0x15609104382682759d35687682ab077d67b6f88433f6f67040383e34a886470a29e9f8e28221407be9d8b0958 0x15f01a8b1358efaabfdf15e5990672931f68ef9657e20815c49b58374c474e0a6d3254d3fe3f8b3eb45262c18))))) (N 15994705 (N 15991916 (N 15991903 (nl 15975806 0x17302e560bcd1829a463a368c4912ad03dd5f6896cd68c630eafe2f38f95e969dde745eb9139352eaefd882d8 0x1733447957fff419efd1af120d0c5f1613a3167885f55221ac1fde65457421fae6546bad8ed65b568ba06eff0) (N 15991904 (L 0x2641a20ceefe11738f30f67cd0a2bcadb03346f296da7060056d309f0f2fc1dfaad707f31106ae12280261f58) (nl 15991915 0x270b12e4ba04042ca88491b28b4518eb8c16b6a0cb3e23c5c087ae07dbba7c4ffa7ca7c4f694b6395f959c7b0 0x2a6e21e8ee59ff06d763bbff00600d1571d1ce6e189b144953495aa60e48c86331728a3d789efb036f8b0958))) (N 15993254 (nl 15993253 0x17c8b86819ec70e7e70e239878528e3860f7a98d1bee08ecc070421ded3935d63997566ff784475c13c39bdb0 0x2641a20ceefe11738f30f67cd0a2bcadb0333d4e77d037f0127fd9d77c5962db0966bf39481d3072288e2b310) (N 15994615 (L 0x274e9728dcd9d96d3e7ea880cbd8a940a52d72eca6e69532c5960b2648572710d4ac2312e4e940c73d63b04b0) (nl 15994616 0x17c0376971b7cb4c4ce3a06a575e733cb88a4d44cc980b2e069ab25e84e6de1a1b9e016809591dd4dc28b0958 0xb164eb503280181b6e4a5b662e719fa4f7298d136d197ed67acbecd1b3608e8e25b21b10784475c13c39bdb0)))) (N 16015047 (N 16014956 (nl 15994706 0x15609104382682759d35687682ab077d67b6f88433f6f67040383e35a76bad779a73af7b81c48b7649d8b0958 0x15f01a8b2620de8835d4aa720a91a501336eb3ccbc0cb2f1ed24e4a6f2419920c6d06d3ff784475c13c39bdb0) (N 16014957 (L 0x550778ec7df808051f34a2f45648d1d5f458a61266f04d52fbeba9e81ae28b9e776965344b6aa2260ebfc0fa8) (nl 16015046 0x557dde1e7cf20b002f5c5a97e7bdec81d6117b16188fe5fdbc9ce09a32c94bede6a6ba9fc1514772781040af0 0x550778ec7df808051f3661a9efb3b658438a1794df4b7540038bc2598c3286b0001a6d9365b0339c397219068))) (N 16056896 (N 16055456 (L 0x557dde1e7cf20b002f5b821cf60f8477487709b1d68f25af966bd54334d6082412ef8419dd15dbb19dc751abd) (nl 16055457 0x5597ab2d8dea4a79f67813a9c5462f5cf670acb003e5af22b019a3004d87b8c9fd1ec6f7a0f78765473d6ce18 0x557dde1e7cf20b002f5c5a97e7bdec81d6117b16188fe5fdbc9ce09a32c94bede6a6ba9fc1514772781040af0)) (N 16056897 (L 0x55893fc0a5ed43262232a1ff3142fe28993f69d2444946f7a2a828aafa2487e72b2e0318eb646fcda87ec4300) (nl 16275319 0x557dde1e82907150f46ea09d405c9a8ef917f948f3a1aaf96c41fb1d2b018f0c6946f2d8f1cc7bd80aab8f5f8 0xb20b9655c08644fcb21c1399089904f478a8bb27b0292ada295a3c1b559fd195b78736d84c6cb753e91bf440)))))) (N 16317446 (N 16295576 (N 16279555 (N 16276670 (nl 16276669 0xb1feba18030b08e2b4a2ea6ddf7216d77a0fbc869d1a9734f332d8d39238a21fba9aca6eb73a51ec6397d530 0xb20b9655b69479ae3cbc32f81863aa83e49f85fb4d08dbc19cf034c71b3dd5863b264868172b9bd183218f00) (N 16276855 (L 0xb1feba17f9193d943f4309ccef3cbc66e606875a39fa481c66c8d17f57d6a6103e39dbfe81f93669fd9d6ff0) (nl 16276856 0x15f0e84eef9b2c8e803c43ba82df32d8e3ceb12fa80c97fe3d092ec823523346af49e0c59734056cff84f0f00 0x15f01a8b13c378cce064b127d04cc3f713e5214596dbaec3e9a6b893a71bc04f4f7b19fefde0df16872caeff0))) (N 16295563 (nl 16279556 0x1734fccfad6c76b8f443a962be2b00629cd215f2d3a2b29316a7648b23d93988702a758f2439be40cabef0f00 0x1733447956f5963246d468df147472b77008a426d394cabb8fc1d20dbb3995cc342d5faf97412522b7a06eff0) (N 16295564 (L 0x279c86240f053f7131d8a194dd030789391c72d7759e68b2ea28babe227e3681be71fb60a5d2a7061cc3c2840) (nl 16295575 0x279bb860452154467e243bb9377b2ec927c4d319c55da6f9bc2c7eab698961a26d92e2dc231513915f33923d8 0x17c9862be38143b702b009db9d3067fcdb2490739680cc473f895c5efde28e4c4d83ac77b93f98e87eba11240)))) (N 16297105 (N 16296914 (nl 16296913 0x17c8b8681a643c6e7030e55805e0e0adc2c505750ce615ad319e20422c2b377d9fb029cccd80d7388875aa5d8 0x279805db3e156815a3da75af25d21e898e717711620e38315a5309de81bf6dd2a44e0340f9497e9f193a10238) (N 16297015 (L 0x2796e9e6a1d88a75a57c21d9e45bcbf770c10fb1020073fb2c0ddd8387b52ef386d15381c902f4298953923d8) (nl 16297016 0xb20b9655b69479ae3cbc32f81856036c4432c39a46398521706c69de8705e43bd5d1642272e9ee87eba11240 0xb1feba1923efdede8af782e93edcfcb29cd72eaaa313ecf0b9f22006983338d138fe030a3d6dd388875aa5d8))) (N 16298456 (N 16297106 (L 0x15f0e84eef9b2c8e803c43ba82df74bb46d11c9eae0c1df14af5af20fcf092ed7530334f637a34ae919a11240) (nl 16298455 0x15f01a8b268b67aa565a45b441d7f688b087c1bf5adaf4d538135bca3811321cb448f700a3d6dd388875aa5d8 0x15f0e84eef9b2c8e803c43ba82df74bb46d11c9eae0c1df14af5af20fcf092ed7530334f637a34ae919a11240)) (N 16317356 (L 0x15f01a8b268b67aa565a45b441d7f688b087c1bf5adaf4d538135bca3811321cb448f700a39255ab15ced25d8) (nl 16317357 0x550778ec7df808051f34a2f45648d1d5f458a61ab4e463067537d12730dca126053bdff5d4a4fa84fc4cbafa8 0x54f0d276cad8e1dd5887ceaa38aa6cc7aed61a6fa8d577a9c6bd911315cc73611095d339470232a824de773f0))))) (N 16600766 (N 16340397 (N 16338956 (nl 16317447 0x550778ec7df808051f38ff617423db760fa480fa54c4bee0c810eb95dd1d91871303329c276952c186731e4a1 0x54f0d276cad8e1dd588c33900c83cb6542157dc30e4c0ad520aa2bd4c5b4a2f719cbedd255b542008b5583845) (N 16338957 (L 0x55073f4f4079a37a4b570482e2708b56276f4091ed8bf996284ec5518353fe85bf7bb36ba7e2a2c3bf8ba34a8) (nl 16340396 0x557dde1e7cf20b002f5c5a97e7bdec81d6117b154c37a338071cdc1398ded540e23b7f1736ba626cc117c6460 0x54fda25bfb2649426868cfd9596c2cb27f32695e688de1f1574a808ba0cf9bbc3858b0feb155d5cd9253bb168))) (N 16380896 (nl 16360646 0x557dde1e82907150f5619ab6802a45e85db318d672367203f58d6bc8b657ecfe6025d0e6b61b95bcb5e5c4df8 0x55893fc0a5ed43262232a1ff3142fe28993f69d2283c605a888417f5a73151608905f74d7317b7cda87ec4300) (N 16380897 (L 0x55893fc0ab8ba976e886fa08b2fadd7a7e63d4b361d506a6bb7b2fae8e0bfec683ab1ba61e8a7ac09f2ec4300) (nl 16600765 0x557d3146c9e55824caebe748eb0a13d308f7fd5b41ea5e9bd7ac457fc1b089b8def6f1ae6fd5cd940f4ac4df8 0xb20b9656e16b1af88870ac14680806bd41c9200618d12c746a886f52897acf82acc60c051af86bf9ee3039a8)))) (N 16642616 (N 16602116 (nl 16602115 0xb1feba1923efdede8af782e93ee1188e4f01362556b019e2527ccc6467ad80cc995fa63775d83b4f415555d8 0xb17b8da850a29808fbfdb0c5cc090e4b4d8b29331d9ef6ee0af5f9e94febea0b80057f261af86bf9ee3039a8) (N 16621016 (L 0xb164eb5021da39a0de75f836a4f6f35de5deab3cfd6382155f55d6ed6085f143cf35d24875d83b4f415555d8) (nl 16621017 0x435bdb1760f0f35060c1682e7f94bae02ba64b33149307652c30f64d733065076d3baf7d37796e87c462603a8 0x4369db84d6ac483d08c100084ac46869661c4b3aeea7973679c50ecc86ead07e6d0e16ed3925727d6df41c7f0))) (N 16642797 (N 16642617 (L 0x5874f6c5064532f46b0ae739ec5767f4ac2708a2143ef5bc579c65dbd39501eb00b55a5c6885f1a387a1488a8) (nl 16642796 0x4be067289dd46ef172e438218b22bf0b629ddf0404854adbd52def15e17aa472e8a42d52ae9e0a4a97a7ebef0 0x55073f4f41695eaccd5ad0b32e025fb5253ee1567f2b9e3f1302fb020887499b8fdc4376a7701d53fa1335420)) (N 16663046 (L 0x557dde1e7de1c632b15af203b13ffcb9a938f7806fbcba8b7a46a89564f88a7cdf4568410dcbf0b4a4351c7f8) (nl 16663047 0x5597ab2d8eda05ac7876a4d5b064c1e0c277fb12197be8ab60c72934b1f227486b3b7ab3046c4bb2de3805420 0x557dde1e7de1c632b15af203b13ffcb9a938f78268f548b56bfc7ee7b443828a798d22672b9324fed2fd1c7f8))))))))

set_option maxRecDepth 200000 in
private def T_R2_S1_4 : WTree := N 19538365 (N 18906464 (N 18617576 (N 18345146 (N 18319304 (N 18278810 (N 18277549 (nl 18273506 0x8bfddbc4b209858290ec4d85f7f239988b5c850eab1a7088e39b1ad0c182869d090ce48dadb1cf00965bfb20 0x8c0f593765618b44c5ee14e04492174f21fa1c584f1a552279037de860a2d6b3a7ac6397a6c5e1cd2a0b3e80) (N 18277550 (L 0x1df8b504d7611a2d104f776cee895c34ba3f4e493cbb951a20ed8fcd29174b147cbf3a6e44758e0b2a6a39d60) (nl 18278809 0x227cc0cefc9eb436217c4bc3da6b1093c6422f35995aa63d3d0b7729498f981a196d5ac98bd02f7a9cf6860c0 0xa30f50ea2dac9137c47fce9f9dccc506d145e37dc38f9b781da9a83c6c376e85f775060752e3e086c62b4d60))) (N 18317959 (N 18313915 (L 0xb0897815963c416aaf52e2d2fc03ecc6776b62084ff349070e5710145c54fd25f39518de5f0f375985eb3e80) (nl 18313916 0x23e7480eff7aad31d5066023265eff2c3a2b14f93bb1898f13e1a9d80bcb6b4005944e73cc91faf18fb12c20 0x240a011c120f49f63c703e890872a800bb5135e53573d920e54a8f3e83385ed7d0d3ad8e78b73fd6600a3228)) (N 18317960 (L 0xa30f50ea2712715b2582cf2c480e58059308c8793ab2bda5ad7051c800c8a27a7ca99fd49c447bf4fe4f1ea0) (nl 18319303 0x230cf3100b92ff2d23012c1eb398faafac5c40ed9be0278643b97800c21484c27d204fbb130ee66bf1687fb28 0x1db530c0b60d8ee23fea3c083664dea9835da0c4e5b387f22ad969482837e0e3ae64b11d35cb06b42daddaf60)))) (N 18338120 (N 18336859 (N 18334075 (L 0x274a09b4b44ff273fbef79e776898a51ad1bc803bf665af01f4749468b43f80517a4259463f3fc415eecb4e28) (nl 18334076 0xa6ff909f68476c29cfc4919f80ef884d1d7fdbb208bf74f4ab6d43d968d0a2e580e26e4f40ca7abacb0e9660 0xa72392e5e2116d41aea89a0329617b9ad7d89a2df409051d9da90055b284bbdacb35975ec18448b88f99c8f0)) (N 18336860 (L 0x1db530c0b4ab17770f00d6754f3b9408c0aef417fa01dcbc1d37c505199e97531c017f3e42082628cc63b3220) (nl 18338119 0x231187ec708f8787c809d42d457bbb17d6e0e36bd56ac743ccb8f86a69e9d600964479ed2589e1f2421a7b9b0 0x1df8b504d780ecb7a4faed438fcee28033a4f89c4fa4264e38e75a29d5ea9f8e17f14e983ee2a44816b615160))) (N 18343705 (N 18339463 (L 0xacdff6febd5ab59cafbbcbd4ec0af1047db9b89b0dc7cb797a92ed9d16db6e60ab1c100e46b845625801c9b0) (nl 18339464 0x1df8b504d7eaffdae9f467816526a2e2d8cf41a2d9266558cf57264058eedc63ffcd884862325c247f7eb4660 0x1f1cc7ee65bcbca3a2708014779e005f9e07a35b31674f97ec188a9263364e7d86cd38005a7251617c64c3480)) (N 18343706 (L 0xa30f50ea32b0126285b27a7132edc472327f718aab5a0af241bf5d608b6c0952fa18a0829e4110e2d00c82e0) (nl 18345145 0xacdff6febb7d5f7dfa04c71768ca2a129794875d527e95223addc343976addcde0816c27923cb4815c6d7f00 0x89bdb75d2601f63e1bd601636a7b547352649ec668e037d565db63b2193b569071e9075739e224c460c98920))))) (N 18486897 (N 18424611 (N 18405805 (N 18404449 (L 0x15e1b29da3719ed198d3745d4dea73a0a890d13b9f5eea76fd1d8bb284fedd15e1eadd566d8c4b77e5c7c1f00) (nl 18404451 0x8ca7a0a7b52b0fb0fb8b261b6e82131882b6373f09ec62e6125223291d8dc1101e89a0786c21ec412df978b0d20 0x6ea3155a9c0eb98856df11751fc3d36184e55cf4562ce0dc2b81840a0f4a0aa5af398f94186d0685224d350e0)) (N 18405806 (L 0x8cb98fc9ce6c931456b906018bbb02639fd106ce8b0567623c0962bde74c3f2fccbd8843612b98a8656480c82e0) (nl 18424609 0x173347f25747d7a89d0ca2b4ffc3d62f6782f4c22f96da9c7624ae8c2c7d9671540b504efa93042589561bbf0 0x8c98d73884bd4837791a84bf013bcfe7fe2e234ee93dcf9ebbe0ccf83b5f779db3b1e39208084be26f4b99a6ea0))) (N 18486806 (N 18424705 (L 0x4be0a0c5e69c48b795e19c70d2be3b5f098cddfb75a0a265796f6a18339009f504c9cf895173a076f1ffbace8) (nl 18424706 0x8c9d0f7cc6eaf519dcedcb256004ad7eac4e9d853b53b4e84accb69575f532b51240ecca0829e4110e2d00c82e0 0xacdff7004ce915087719beb8a93ec9db62daf8a685ea94eed2ac11ddc2319e742360134abd95ea0893d889b0)) (N 18486807 (L 0x57e8e625df71c26b686664f929900098c86700c3dd9be4eaa8d5b8e00549bfa8b7faec29c6496b3dbb682cdf0) (nl 18486896 0x50f878a4ed09ee6f755d525501a2ad55a9d3eefa268f443ee7f469d1df71d1d88615d534a057d1b201fb06e18 0x55893fc0a5ed4326229b44654f31624ae1d60a760ad5b72b0ca77ed146a722acff74851b6e9034b752c27c608)))) (N 18582470 (N 18579949 (N 18575905 (L 0x50f878a4ed09ee6f75758f309e2c1af6de77957bf5ea2350268c5447f93727c359564abee9d5a6fafca1818b8) (nl 18575906 0x483b97bcd4b20fd64af7ca573f1cc5c783d103ce7d401af3f4f27120727d10db501e919857ecc8596dc89c20 0x8c0f97c4cc1d24a273c0863d56116064492215ea48768083cfbe281842eeb76277578bd1ec0a5b6bcc6cfaa8)) (N 18579950 (L 0x21f2437c845d78e9a85070fa4d5675d67055aabd4c7929c27bb179b57f6db023ee2799521e806660b7e103e60) (nl 18582469 0x896602476645dfddf556da2a75bc69791112ee2c41c73581fb88cc3348ead758457d2500d66736833a6b9ce8 0x2235c7c0a743e127c10d80ed1a72a0b2bded24cb09d99870d51252b56e9ed4a5bdfd1142c553bbddf9d97ee60))) (N 18616315 (N 18588055 (L 0xac040dabc758927bb6b93745a3d7ac7547ef75379109af0060390a8fdd52081bc5e746497976a17c96acfaa8) (nl 18588056 0x68487ce5e564d8c5e8105a621bbefb132e2b03b0f2d423f0fd9216725a7472e9acf3ceb4ce0048691f7923e0 0xac040dabd0ab4115444dec52bb964373575fbe43eb2771ea4a02472611495ebaadc6c446e548a33f387d85e0)) (N 18616316 (L 0x2cf1de552392248c35b395523717d24a121d7c5def29f2fcd0fba205c3ab98e57166f87eaba20c13a27b3760) (nl 18617575 0x2d14976231633fbf67784de5dc228fbe35dfe3b2052f2f047052c18adb99fbadfb47a7b7e4642f8a8e23cf80 0x286c73eb5ac732ac66b6405b46c6d6492bb805e99f9de07854ce681e5c1886ac50bb19004112765233670a60)))))) (N 18727010 (N 18640520 (N 18622964 (N 18621619 (N 18620359 (L 0x288f2cf869242f18510ea784d1bb64cf0da3cb973eff066c46cbb579cad5b9c2f9d25b9a0dc079da6c63cf80) (nl 18620360 0x21f2437c8448094fdcf32cc368b2ff2f09c7261b16fa28fe178c3162f65f1118ef71384152419d5da42cdf260 0x1dc69dbd52bf8f1982a54c49b744b745c526fbd7494d64eea589c623b10ee4da0cdc6ddb23ea00543968bd040)) (N 18621620 (L 0x2235c7c0a88366547ca348da4b3eb8e0aa424300b5282ba726cc2f3f36549e4c0ff57a10ac63047e59da7d320) (nl 18622963 0x1f18331200fd4c59f34a6421f181bd138696bf6cba0096ab00759b7ceb3c7af587565f3feb7469100cd31c040 0x2672de65505577f8135d6df7e95ee44d723784d17ad63879b07b702afc80d4a84c8196d64e1c43cd2a9ee5320))) (N 18628645 (N 18627205 (L 0x1f18331200933936ae6bc453afa9a91cd8159c25f7bd70e721cf2326efa2bf72ca438add221ed6d9cf622b728) (nl 18627206 0x68487ce5e54c1893028a1878991483d428bbd34b8aac0ddaf887b2fcfec2b3241f7166d6086d58f0f06e2a20 0x172eb315ec8379b1f8e00b7b1959c753091a0d7d2b4e68efa25d06e409d847cd7bba95ea677f0f82dd464db28)) (N 18628646 (L 0x46865ad47a59eb181a8af9874806ff0ba41fdb3a858814a24ed4568a9c3d639bcb4c6a4cae74be5982362a20) (nl 18640519 0x15561538f8aaa4eddf0965e8ba4cc94b2f0cc5f39cba5ef41ee750408352efd851ae4cae7390ee7ad5fea8d68 0x24c438c3041552defa48ea053ef27787b91f89f183394c26a7be768192668d3225310670dc10b54dd5bbbfa0)))) (N 18687950 (N 18646105 (N 18643207 (L 0x1f1cc7ee65ae4f03dff9f72c0a4274747ac1bdf13ec58d47fa7802c54edcaca76c71fed615ebb1cafd7fe80c0) (nl 18643208 0x2235c7c0a8ee2add7dd5ee307c39743faea9cbadda0ebf09a99f20b3fce1373e4cd2590ddaea6f09bb24a5060 0x22ce03a84e5be5ffd755a0532238211ad06905cb6a063745489fade46a389253178e1392e1fbe60ae92898480)) (N 18646106 (L 0x24c438c30faf6aba832dcc9a7e471160acbfbbde189a7405ad5ddaaac462365330ed955b636e5c29a77923e0) (nl 18687949 0x173347f250f90b2d6b19a7ddcdcc1017f6fc0b128ed7dfc2ee733114b259bae76bf34aee4a018c89f1680b0c0 0x8ca7a0a7b52ada72aded1cd5297d26794ec9e906bf41b37d9c3ce246aa54044a691268beca3c0a594741cfa2ae0))) (N 18706849 (N 18689305 (L 0x21fee1ff8700da87ad0b2c887a135c347e0a7dc47d2922c0a21aaa7ebe01343611e778d3a5adc2c8f249a70e8) (nl 18689306 0x8cb98fc9ce6c92dbc3fb89acce8104dcb9d1252bbf0ebfd05aae3e98e047069d0e6bedd460d6b33352f1f7923e0 0x172eb315f22c88460f371530827bd7d424f0b42c35d56ff064bca94d32e52bcf44b02b668c30a33501deb3658)) (N 18706850 (L 0x8cb98fc9ce6d219e0e1da9ccb90ddbe4b346cb81a33e42dc6b68261ff8ab633bdd1efe5dd074c676ab26ef7ae20) (nl 18727009 0x228a7f64312216844b38f687afac842eb30aece0d70043b4026864817f31326204d565fc648fc2b2240afde30 0x8cb947c54179d0e0590695f40f7ac93446ed03e3c673afd89e8895529bfdbef8fa4fb8978b88023b88ed7530be0))))) (N 18886130 (N 18770397 (N 18770306 (N 18727105 (L 0x231187ec8afd575c7130d66d848393b976d4923ba6cb94994d9cbd94355f55bb9e4e304385ee88c83c86d6fd8) (nl 18727106 0x8ca580054b45e507eaced7a332051537463945e2e73935b01548d27051a1aebdc99fa06017f28d92e3ba77923e0 0x173347f269a75a45499100301965a9279f71a4e2b54e876a87f3c99936012723db89f73b821700b541ef971d8)) (N 18770307 (L 0x57e451497a567308da90d774ac685e9afb722f4b9aca7a15f94768b9f6812a36c5277b508a708111eaaed4858) (nl 18770396 0x55358b60bd10eef46e1506e64b30419556a446055d093923a1e87d27495f2cfdaf6df4ec55bef62580d646640 0x54fda25bfb26494268d135f0bbb41452ddef6e4bbf212b7f904af8782fcb0a9f8c0343cd54819ab73c9f24070))) (N 18882349 (N 18878305 (L 0x55358b60bd10eef46e2fe10ec3bccbf3f0f5dcc655fff6faa727b9b30b83990069de21a43da5a6fafca0fe260) (nl 18878306 0x8c0cc379d525e8c34ffe4d76d7cb0e76276eb261812ba70a0a2ed65669390ea37309aab59fcb30848e8a5ce0 0x8c0f97c4daffc0a1a3b9dc1a8726aa40f3d0b8cd8886c54aa6b09f6cd3bbeb5a2bd6fd3aba0bd78a55a77f28)) (N 18882350 (L 0x21f711f6273c6c00bb6ed10443dfc481853757b7be2a9d9634e95c004a34161f8d01895b8e7ff80554333e160) (nl 18886129 0x21f5b846b5e6445dc6b8b108ea7a624ae6257d01e75c7c77fbee74260c31ab445433a45ff752ea2744b1103a8 0x227e1a7e6cf8a97f6a26216f1c26c76695a02db3a2be79dee6457af3572ed6bfff48a650295e6576c09db9220)))) (N 18901076 (N 18899815 (N 18891805 (L 0x227cc0cefba281dc75700173c2c1652ff68e52fdcbf058c0ad4a9319192c6be4c6767b787b026fe71d0f8b468) (nl 18891806 0xac19a8a2e60dbb448fafec0851ec66dd487d8365019456fcac5a4c6f117d7afbb130149ea653cc198e472ce0 0xac040dabd0ab4115444dec52bb964373575fd816dc14b5d7f9f82065c868586742b695b0bd22497f40d9ef28)) (N 18899816 (L 0x2cf6c1625f84de7d3e752d0adb513d5e63c62f2173dc891489b5bcd4a5ae285b14fa65e38237173b64fc0060) (nl 18901075 0x2d18313618ef7b17a3c0beac07e1478ab8053af271c7e6798a8103e72456bd3da5f8ed6133fe7345481c6a80 0x287156f8936d1a1b3e792aa4e224fe483add1272aec00cba6969444a27429080987a7bcc0450e7104a8f0c60))) (N 18905119 (N 18903859 (L 0x2892c6cc4b241660af5db7ca6946f0d6ea1bcfac66a0c8255b508578fb44a1afe22c29d120e4935b6b6cf180) (nl 18903860 0x8970cfc2ec4bab67e693406d49fc027cf78af56b270fd16bba2afbc04211ec5a6acda234e2d9dfb309644760 0x21fa4d231acc509955b7d49bbe8bc14013f8361892986c5e18e0f05022ec8f56bb5305cc19d4b5319e5d29b40)) (N 18905120 (L 0xac19a8a2f041fc8faaadee46e44d746de7d022619b1c2b6a19a917a90c8d5c3faecba12e5db8ae2c4183f820) (nl 18906463 0x22c4d9ef835e63589a68bed777a08a3a4a35bd202b97b3debe35c74eb7d47598b9866f9dd81283df8e7484d80 0x2511205d485d7b6903c159dc98402879391e7d057229630e3b86e28c6eb3f7f02fe35804f56727605f1dc820))))))) (N 19033555 (N 18949855 (N 18926623 (N 18921235 (N 18910706 (nl 18910705 0x2701f0942a90df744b1afcbe45b20c7050fd42e946f01697f1459640ba42793027901773c1e77fb5d1aeed928 0xac19a8a2e5bc685430193eab956b26a45e672701848c16f89877f83cbd8f944d5e290fc84bd0e9ad258d4f20) (N 18912145 (L 0x16e699f5648ecae05e9f7e8b1ca717f7f4b6627b438afaee2a51a35865ec523dedd0c91623c7310719f45b628) (nl 18912146 0x8a5786917ac67441522548766b5126ac4a82ac3ce7b6e329b88b8a0863c31a3d02a989f2941e804329554f20 0x1551805c938bcb5cdac2eccfb0ab6c3d48433d6c2ff8dda52d02d89157d2c49f257a74a5c5aa5fff12acb6868))) (N 18922760 (N 18921236 (L 0xd6fa21dd70c55b98bc8f0553fce93cf32a66d270c17c90b911a7bc2217864c8b7fc3b6bcbe4c70671946fe0) (nl 18922759 0x167abc14889e8f102e7023898036e21c9f477486ff452fca5b89e25fad8dac838c9e6afd713c0e296d7d8d68 0x21f711f6287bb4c3f7a7fc524c9b36e849bcb1e3f04704cc7287beefd51aab1551eeaa6285e3e9c62e2c930a0)) (N 18925279 (L 0x21fee1ff801ce322e263cc11e4b9fb96b939707f8e8b0dd0e64961a39960ac8b8c2790092fc506d077a85de28) (nl 18925280 0x227e1a7e6e34a1a98c3d3857223929e4224337858a1c1cb94977b30a7a37b5b35e3bc7bbf5984ad0cf4fa7fe0 0x230cf3100b84cb22bd0f9d6cd356aa7600941430c5b53c86c0ffe213a239cf11398d5b181ff2ef0351c639d68)))) (N 18944179 (N 18930956 (N 18926624 (L 0x26bb3123156a6e5e57311d4f79981435a7b3c9341808c10553396ccd9c0dbcea22be5858575683d2edf0230a0) (nl 18930955 0x274a09b4b2823daccb4fdbfaf1bc06adba98563bcde93bfd006d12111eb81e34ad4cc4b0f859381ee2d2b4e28 0xac19a8a2e727e0b3975cae4532de6986e35b9f08137661341662503930425ceaf6536af263155fea5d502da0)) (N 18942919 (L 0x172eb315ec8379b1f8e1cfd832d5cc3fdaffe935b9cc0e537efa0f6af35381be54744bdda762b331ca62a2b28) (nl 18942920 0x2511205d320484502c58946f3ecd0a3b69644ec345d6360413c095a9f4fe45b7d46020bda1b31b947997e4a0 0x22ce03a84d6032216ff3c950556ece5912472b8e92a36c6c46da3ae254fa664b63a2de9580f3279523c041480))) (N 18946868 (N 18944180 (L 0xad8d001a20416daaf2acf1a4233c7afba5abd27c3aec7a757e05e35782e5976f37d2780fe7a25e2afb48320) (nl 18946867 0x231187ec702c1596b778fd3b54d7fde026cb2c2804e45f8aa523a565fa99af2d732d0cbae2cfba625ddda2300 0x227e1a7e6e6de9a3847f29f677b6297622f0c8e58fd4a08f041aeb0a09cdc4513159bbb0dd103dbf5ecc3e4a0)) (N 18948505 (L 0x231187ec7135456ee3c0cf57076c399ab928640ca7c873b71f9ef75487ef6248a67a203f7fd21db8636498480) (nl 18948506 0x2511205d3a830ca3308f80d23312da8f744f50067b36b1e25dacc60af051012467a7442b20c92ce5dc9848e0 0x16efc3ae2ec252a1bc6debe4b7f7ef7357f184ccefd0c655b2ccb37d75a9d6614dcbd5793671f35ece036c8c0))))) (N 19010599 (N 18972805 (N 18952646 (N 18949856 (L 0x8a5786917b42ed8427b1b633106b5a3516699b3f7bb7e70ac95f06d846a72ca60ade6bce2d16e1a5dba230e0) (nl 18952645 0x173347f250f90b2d6b19d47ee5e572e827dc88f57eb4847b47777c7390a4a3fc9769de9d6d11282087f40b0c0 0x8a5786917b3799bc46461f5cdefae2c64defbfb1b96fab66d045a8397eeda0925bc4234e95b6804329554f20)) (N 18971449 (L 0x15e1b29da3719ed198d3745d4dea73a0a890d13b9f5eea76fd1d8bb284fedd15e1eadd566d8c4b77e5c7c1f00) (nl 18971450 0x8ca7a0a7b52b0fb8a90eebb3fad9081320c6cbbb017bc50009008bb3850aa87f73df16a5e0e5421253052194fe0 0x21fa4d2321e200f6a8c4b666bdf43d2e82bd8d5960e456eca549f0943d2bbde547bbd7eff50ac6752ef7b4be8))) (N 18991700 (N 18972806 (L 0x8cb98fc9ce6c8f529823eb43ab445e068155aaab9715bcc21fb1ededda53c252b439000073dfbdd636b549848e0) (nl 18991699 0x16e699f56a06207becaded2f27dbac4e825bebeed6a87b67ddded640b315bdf0fa959417594ed0b93e8cc1158 0x8ca7a0a7b52b0fb8a90eebb3fad90812d3d96d5cea42f4cc32c6baed5b809bdccde3d588cdfcc401b1a1b37cfe0)) (N 19009249 (L 0x21fee1ff8700da87ad0b2699df0f21744aa98f5c1647c2c22ea88c90502d38e1c32643b7db1a88b0e0b595898) (nl 19009250 0x8cb98fc9ce6d1e4d750382d9649afa8d154857e0b8ed093e34e8ab43615102cc6d4683ccd5a7e60476ea416d320 0x2246fb200eeb5df89c8d3a8e99d8a4feff0f6b90123226d08ce1de7f23c10fa2a43de0cc2b739e0842a8ea130)))) (N 19029505 (N 19013306 (N 19010600 (L 0x8cb98fc9ce6d219e0e1d8fc591bcd27b0ae6bf47f1c298fbed86d0346a20bdfe624d43075ff4a3ff29b8c89d320) (nl 19013305 0x228a7f64312216844b392328c7c5e6fee3eb6d1318f75b472da0375574209c5a4b4e8e063c87740ecd76fde30 0x8cb98fc9ce6c931456b9065acdeb35294032c7cb7e16cd7209efbf20c936361ae16e90872662cb3c225549848e0)) (N 19029409 (L 0x173347f25747d7a89d0ca2b4ffc3d62f6782f4c40423fac8a8a72852b14105c6b56a5a9ce3eb7b0eb6bc1bbf0) (nl 19029410 0x8cb947c5417a062654286238442d3673bbacc9f39e5a493e29b920002712270052f052627c7be3e894b0c7230e0 0x22ce03a86826ccdf5d202d127557086be304172eadd8152cbaccf21e383a251118e76356189d60c0062b67188))) (N 19030760 (N 19029506 (L 0x8ca580054b45e894ed685e13931b22f97af463a1c8f1c8042c87bae7bc24dd4ce8f8e7a9b0b2414bef7dc9848e0) (nl 19030759 0x16efc3ae46d0cfc83582f171b3ad36e546b4bb1fc029ba90ea72eb7793ba2ad34cc0cd0a80400dacb9a585988 0x8cb947c5417a06265428654fde36703d04797c757fcbfa3e4a61d01720d3f468b3105e42ed6054ff1c093a230e0)) (N 19032205 (L 0x231187ec8925ed33717d28de9ef8cab78fc699d157699c5a6ec1ef92c5d5d770b20ea6f303e31027bf3bcf608) (nl 19032206 0x8c9d0f7cc6eb2decdaa91b39cb08b0eed7d18c21f19bc40efbd8df9fd364f9cca901b9bbe2ded68e9ad258d4f20 0xacdff7004ce91508771a1da2598558a45b8dff80d3391c19b42b69f186dda9baccbadd3e41f858ca6fead988)))))) (N 19253515 (N 19227853 (N 19094306 (N 19053807 (N 19033556 (L 0x8ca580054b45f872ae6d13ec180cd6be433afb93f860e4fd4ecd10ab53c8bcea6822805b47d43657264737848e0) (nl 19053806 0x173347f26a10b82c105bcbc965abad426604f6cdf41d03e2fcc6cc15d394ebbcee31340f00a8b15cb9a585988 0x579c3828f2555537272216a18377a2bf2948b510bc1cff38be6f431151c24bd19225054d3f65dc35707772358)) (N 19053896 (L 0x557dde1e82907150f563d71dc6d658c8b6857ce519fb8af6b20e1599718558fda28b5ac72199b95a9dcebf920) (nl 19053897 0x54f90d7f95fb00b14b5cb5959dee2e74273ed970c7d6daa3c2ac05270b2ce977a9e2515d506945dac267c1b70 0x557dde1e82907150f57be734bdccb62442cf2c0d87c1ca5d2932a8ff8dc23615a3af68649aa50e4262a1818b8))) (N 19114647 (N 19094307 (L 0x57e8e625df71c26b686664f929900098c86700c3dd9be4eaa8d5b8e0054cbf12b571735ba665dedd21682cdf0) (nl 19114646 0x557dde1e82907150f563d71dc6d658c8b685842874cb8731e3a298f951c30fa83955b2c5988aa7796802bf920 0x55893fc0ab8ba976e8a15cfed94c23bbf7121999680fdae9426017b131fa43bae330a0c305f22b139002c5520)) (N 19115997 (L 0x557d3146c9e55824cb066044b34c3969a77b0eeabaff63b903623339bb6f6c33c1402aa92198b687001f070b8) (nl 19115998 0xf24fce94b578e1f48c79fb4c185122da865b1365cdb361fc1a9d1e21307d424aa94767f2e67a156b1e625f0b8 0xf3c0bcbfe187545d5551b52b9e06c9835532864fe880a7abee8b4e8d199a633b478a550a272e332c758b7a088)))) (N 19234795 (N 19229114 (N 19227854 (L 0x2638f71472c269f1dd6473ba17d3a77141d7d0bc5130291b8a568a17e06173f25db1b870f2b3cf04863b6fe88) (nl 19229113 0x1dc69dbd543478f76f5ac866e266740fb1079f00c53a68955dea1c34076b047cad2bb3df05f3998f737b25f68 0x270383e0db547cb1221657f090740997cb2567fd3fa663a21d567e85d7540c884c085659f675b70fff1deae88)) (N 19234615 (L 0x1f18331202723637e000da39dc2e1f79b3f0e97ef8ab543aeb6bf20c30ad3a530d240a1960437de3944071868) (nl 19234616 0x16e82d42138f96c750c99b5e1e98808090e861d31606de33004a30e9f80bc8bed1fdf15a2ca3ae03a97185d88 0x172eb315ec9c54c42b7cecb63caaacd523fa1455d6651f2d6259f91c2df6357f0784e5816b70044ccc7bc9e40))) (N 19248014 (N 19234796 (L 0x155313a9426ec1e1e18c4c3f8df55c0f9cde84b3b37761aef5ee7bd4f3fc62455a4f429f59e8574a3d781a488) (nl 19248013 0x15561538f8a5aa9e264586c96b73f80f16d97b1e037d67bea7ff9b8b25cf19ef635ba0c072be77081ae738540 0x255e07f772fb98e7d460af4441ebf5c54ecaa352c7c7a85db79f047df737e7de50025acd40951f1029760548)) (N 19249357 (L 0x1f1cc7ee65bd71e02087c525a69bfc871bdca4be62d4dd2f1526d11c2e8caefcf5ef0cffdc8e9303f58d095c0) (nl 19249358 0x22c66d3c33dfb0c8a4764a5ceac404689ed2fb43417c0559617b876c88715185180cc669f16e0e087ec0dd088 0x2246fb20099384a1758f883de3eb48f61d44f3b57683e55ebae3c72737d97b7155aa03304b1209bb816d095c0))))) (N 19334503 (N 19295455 (N 19253696 (N 19253516 (L 0x29e37261348dc90e57dd6c5d6a349c6035f2226afa91fbbb1063547dc7476a7065c1a38d9e4c8f56a9885548) (nl 19253695 0x173347f250ae744e8d25828e9add7df7ba2a72f26d5678ce6126ccd52b7cd865602cd236e4c2acd66487323d8 0x155313a942724b0db92d52f6c19391e204489ad35232d305e7d2648601b61891b1d879aaea4a693df57895548)) (N 19295359 (L 0x15e1b29da36ca481e00f6b94347a5cbc8dfb5d2572089dc0cfcd645e98dc6805aca0219f4c02aab496a8a0ad8) (nl 19295360 0x8ca9b7fb5c9efd44f896f9a1613c70a0a151fe247cf5c129134e8d24b8d467892491388baeb6f8c98c1c3b99188 0x230cf31012710a9c379068fc9fb12d70d28f1d5505f5efa15e9be1e713d0d7031815d8245d60730113fdffea8))) (N 19314260 (N 19295456 (L 0x8cb98afb54c9d2734b51e912aaa1e58d8a800fef633067072fe76f50ff45cacdae94eb30e0533c638cb8c209188) (nl 19314259 0x172eb315f1c41c0545c34382811e0ae022bfb6371a2114abeb6154971183754f0ec7526ec0d2328b3c5e6fea8 0x8ca9b7fb5c9efe5fd64a5bf9089794e2c699eb22555658bb02f65f4a93385d1e9aea8f4aea45c9a88d1769ce488)) (N 19314355 (L 0x231187ec76832a269938fed4fde3fe9368bf7bf19ce749ffb3eab30e4580a25ddded090afddf75b0ac095f818) (nl 19314356 0x8cb98afb54c9d5fc77298a1961d582fa1a1e5a6086006c64fac8d600a359d2504b2dc08a98acbb0c9258c9b9d88 0x173347f256df6b67d39b6ba3a7da63bb8b748ad65577d763635083ae088b6bb622f6dfbc161af9c2393fcf818)))) (N 19376546 (N 19334516 (N 19334504 (L 0x8cb942f6c7d8b171d580060cd738fc7f2ea2b9c1b34550df0e44c013c4cbdc349bfab795ef48f9df4ef54be1d10) (nl 19334515 0x274e9e9130eff32bd7a70b2c55c8734e9b1fb765999b08ae6b6ad099f557fcaf8da7e8a63a56a76e632991fd8 0x8cb942f6c7d7fb59839f0176a7059d3b1dc6b0b56da8e0aad8b5ecbf6603108f4124cfd56d391b82b74a49e1310)) (N 19376456 (L 0x173347f269f1f1242785cc2676b140606f521f97bd6808124f9655e3fba2e415e71aa8cdf3366af9698f421d8) (nl 19376457 0x55073f4f4079a2d9f31dcda7baac27cb5366212bac2226ee9f7cbcaa77b266cb1ef34fee59481ae658826c0a8 0x55358b60b77288034fd45385445371c33f35112b053fff6bd7cbe737ee89a2bffa9f3143c849eacb7e63772f0))) (N 19530254 (N 19376547 (L 0x55073f4f4079a2d9f33c36c01c27cf34b41d993894c6c2e47f670463397591f5b6614197c34dc6f82b9f24070) (nl 19530253 0x55358b60b77288034ff0919a11dda6f7a4be9a97351acd083f6cdb598cffff0243cf2dbc0b8f9351986c5e678 0x263dc58e156bdaa44f59b0772fbb06e4d42f2c90001ac3cf38b3a6f9825383378c3626072d3ac262c29552a48)) (N 19532773 (L 0x263bf8a428f91bece8e69d3c6e3bb4eb40dbf95cc07038018bfcdf713153cdc0cf39af37f8e8aff4a88d24600) (nl 19532774 0x274bd69ea0d0720b0fde8b865df43eccffc8940469225a54248411df2eb9eba75bd0903d0865179725e8d7988 0x274a09b4b45db353a96b784b9c74ecd36c7560d12977ce8677cd4a56ddba36309ece427cc5750cc76c36a9540)))))))) (N 19942016 (N 19660047 (N 19599110 (N 19556096 (N 19551674 (N 19550413 (nl 19538366 0x17307fffd8d9d328b646ef90c767c711cfa7d1ecf7667dd20107d1a840426a21d796bea51cfd995b905ff0288 0x172eb315ec6714714fd3dc5605e875183c549ebaac3219104225cf3998b3cd5d0c8094e2a1457ca1e1031be40) (N 19550414 (L 0x25aaef919d9a313edf5064234709e95adbacee0c01a876f2614445a2178232d25e873b5faf698ff9631d3e88) (nl 19551673 0x270b1a4cf4d6a3e9ca696796187260774d88c30e47a2de441d6e7007091646c86071dc86828fd5efa29f07c58 0x2172ab4f6f9dc080985e2e6e81b5f2c19e8fcd0898404fea81ae4b72371a7a3e9d8a3241836fb4c2a12cf588))) (N 19555915 (N 19553017 (L 0x274e9e9117ac792a606354ba8e6eab24643d55ffd989deef418c74222beaeeb951f770cbdad057dffdfe13ad8) (nl 19553018 0x230ebff9f96283be45e976437d5938389ebbac6cb38f4e78ed2f8d1e6e0a803841690691abd65c24654367988 0x228a7f642c695cb62e9c893c0491394d47a48696f9b01b0c74d2c0ed69330e8b45b6958fe0d4f3bb0e8f2c2d8)) (N 19555916 (L 0x2a3059fb5f2c616562ccf4cb973bc8c7c36b62f136a99426b63f2af300bba1091c4f0c5d5ba76012dea77a48) (nl 19556095 0x16efc3ae2dd8a1e21a3e55f03a5bc5524b86e7df4db0f9c8f364a2b5a98884343f5f3f9fcc9ef64af34c93bd8 0x1557e222e51f852c440341c964c758b4348aaf9fa8dd03afafa97d0a6a8359e426a3782cc81c1649b8ca87a48)))) (N 19560146 (N 19558795 (N 19557265 (L 0x159e2e598096d2156d28689f9e90a79053070a05ff7be9109fbdda8d06ec1c4534751a89654286e69b5f96c58) (nl 19557266 0x2172ab4f59dcd3c4f6a6767252d2c23ae05326cf34035049397a4ea23855fd06c49fc20cb5d1b86678e2ea48 0x173347f250ae7722b0309ce87e924626f235eb12ae4c94df252794b361e9d13236a5786fd9024a6390ed323d8)) (N 19558796 (L 0x1557e222e51f852c440341c964c75abfdbe327b6707879b2a578bd6a578834b34779d29f6397d7c9b8ca0c988) (nl 19560145 0x15e1b29da36ca75603227f6ddf2439f113763e35376f9931c965c62e518020b1e704ba45a0f96b5a274b392d8 0x1557e227f093e30cac9bb4d9c57083dbf2a33e0926ee8fe1f326653d787d037cbb2bc9bc7c4fb296193c87a48))) (N 19578955 (N 19578859 (L 0x15e1b2a2aee80eddf8672924d7cd6cd043e622a1c76ba0cc8820f8b975a919707f25a56e15ed6c1d845556c58) (nl 19578860 0x8ca9b7fb5c9f328af3b8c5e595eedddff328be44cfa3e56ea2e72a3639fa03175e7c3b9faf89f6d757df8d8b688 0x22c4d9ef8a7fe8cd36d3aed9c215a79d203344b6d9da9170d561082151ab044f36b20a24001d76ad50ac0d9a8)) (N 19578956 (L 0x8cb98afb54c9d2772213cbdef0cd5ffb822142a724c3f9006a24aca10a2cb47d9c7d11c24977729c987c13fb688) (nl 19599109 0x16e699f569d2fa364506895fa3826451fadc5c12bea63b333f0aa609a2912620c52c487ea228b637790c7d9a8 0x8ca9b7fb5c9f328af3b8c5e595eedd9e315050e3c5c1fe5f7d91a994b554d10ac09f841f4358c06038063c0b688))))) (N 19636904 (N 19618010 (N 19616755 (N 19616659 (L 0x230cf31011d138aad22907b079f94f52a07b654fe8fee6fa14ef772cb531c1838dc4d44ce965116a093114970) (nl 19616660 0x8ca9b7fb5c9f33a5d16c283a763c80950e0433266355f8fd696b46a2528836d1573dca27281ba25598dabbc0988 0x22ce03a853ac9fa985285579eeb89b2379df4ddddc43068a8827daafe833af2405e1e19cc765d08770cf80e18)) (N 19616756 (L 0x8cb98afb54c9d98979c30dec5f349ad4a15dd78b07754c60d2a3ddcfbcdd2b6865dc5cfacb4a2cb99e1c1bac288) (nl 19618009 0x16efc3ae3462611081a956e28c9fd2b67070b20067a266d5c9b80a0da35e4efc29eecc96500b94f584f5cf818 0x8ca9b7fb5c9f33a5d16c283a763c808eeb0e29bd84bd35f6dd17520f295c31b8850d2c5bd4fbe23313cbdef6d88))) (N 19620805 (N 19619455 (L 0x231187ec76ceb2ab749abd407bdecc2b9eea753c22e0da57eef6d5968a835db4a8d85fdf68c48c5e586f5f818) (nl 19619456 0x8cb98afb54c9d98979c30dec5f349ad4a15dd78b07754c60fb083dcf30bee0456cf239f696d1e8d19e1c13fb688 0xacdff6ff1f60f758eb93dd2f21be36bee5ae501f5d72d232ac6ee586d08397d5327692ce7a494f584f5cf818)) (N 19620806 (L 0xa9a8cefa73fa06a82359172c2fdd7dcc0ecf7e95d9c2b3dfb5356a00ce8499661a1e127550a03c018694288) (nl 19636903 0x173347f8d561333284dc9e010ba26285a1ca87f1bf663bd2de99b82170ec69f7c62c08ce635315ab277fd9b08 0x8cb942f6c7d8b175ac41e8d91d6476ef54d44ae2ac337522458607244b80f792eb3945c3ee7c196d1ab89dd4210)))) (N 19639616 (N 19638253 (N 19636915 (L 0x270b1a4d0eb93aa028fb4f333ff520aa666dc49b5196830fae3c0a03f77513464a878c5a261e172f81c5893b0) (nl 19636916 0x8cb942f6c7d7fb95ed1e5e5358a4519eadea6ca44c918eb20e340f4e47597ee21445fc29dff8cf3bc30d9bd3810 0x16efc3ae46c29bbdcf7258eee296a521de09e5b9e8bd93ecb383deff8dbcfad6f23bb233e4220a3a02a3889b0)) (N 19638254 (L 0x8cb942f6c7d8b175ac41e8d91d6476ef54d44ad908146ae9d59319cd83ee2133e9ac7b8363a277b529c80197f10) (nl 19639615 0x274e9e9130eff32bd7a737cd6de262aa4b49c61e585bb781426e7b19086ae6873a362c7c721659a092939d0b0 0x8cb942f6c7d7fb24c7a37737910d247b9ba49236d8bad525d8a200e2be1ad0d889a19609ef428ee59f6ccbd3810))) (N 19659956 (N 19639705 (L 0xb165616a1a0642aaaf503c980fc325a4477ef4147704e7bb159f256807df2ab627d05bb2ca6dff50ea3889b0) (nl 19639706 0x8ca57b36d1a33ee7d17713d0497bf558250b8da73bf17b67ea354ce09a1e51a5049d64a4118e9db4207c1bd3810 0xacdff7004afca489e9f872ae74a6f275c666c6b516d7c143680e26a2d014ecc98cced7c1c8b5f3de2a3889b0)) (N 19659957 (L 0x550778ec7df80764c6fb6c192e846e4b204f86ac419361488d3db1f662342a6a78c8a4ca2275cc31de4b09ba8) (nl 19660046 0x557dde1e7cf20a5fd72323bcbff989074421c778772b76ea9d440b1167b9c367afb1c7a18871dd62c55bf12f0 0x550778ec7df80764c719d23a427df88c5288a987188fe46e20333f5202dacfe7c96b4f27bf35721bb167c1b70)))))) (N 19900160 (N 19859576 (N 19703248 (N 19701896 (N 19700456 (L 0x557dde1e7cf20a5fd73c97c00bed91389ba3694c1bd5c617d2022b4e668ec32daeb77f4dce7b8b73286c5e678) (nl 19700457 0x5597ab2d8dea49d99e3edcce9d81cbd45dbc51495206290f0379e81f79bc75ae823221d86f0d46e6573435a18 0x557dde1e7cf20a5fd72323bcbff989074421c778772b76ea9d440b1167b9c367afb1c7a18871dd62c55bf12f0)) (N 19701897 (L 0x19a9303789ed51c60ec98082d7b1acef96cd07a516f94ec11e8c8baa1d32bde470692143fa0ca856b8c27c608) (nl 19703247 0x557dde1e829071f14db54a8d703162f9f83d14eff39bedaca053e038d2c7bdcc7b336b4191021a9a62a1818b8 0xf24fce94b578e1f48c79fb4c185122ee296e64b27e5fb56346cd2c02d6e92eb100137b6e5cb3a392d6a1818b8))) (N 19855417 (N 19854157 (L 0xf3c0bcbfe187545d5551b52b9e06ca002b08c20094c827973e4f148304b62fc5dd09632d4d9c164d88d3b0c88) (nl 19854158 0x22d00a2f7940c637ee70097d7c19fbf2d3013b3c21b83b895b8d6a3bfd5778601536d2b3c867b0bc575736730 0x22ce03a84f3fa7f5a03d62ffec71dd04bb96a2c43b6a30990cb9aa4729316b1937e3a11136f099be32c907c58)) (N 19855418 (L 0x23138e739c0ca9ad35f4c06b1bbd5a81e05ebd108df9fc8f3a11519d0fec234feaa1c22e841781c718f4405b0) (nl 19859575 0x231187ec720b8b6ae7c219ed8c153b93c8f42498a7abf19eeb3d91a83bc616090d472885ec9361b7491e11ad8 0x16f1ca3558e365fb7044c5e413f07ae7c3ca3a1f34ede441c9920ccc1ed441bb28760d1d0672c2597948d3730)))) (N 19863896 (N 19861195 (N 19860925 (L 0x16efc3ae2ee247b922121f6684485bf9ac5fa1a84316005d689311f0f41f4d263d0928872d95a10fbf65fec58) (nl 19860926 0x13408e7b70929fbe554188927cdb79dfa8f87ff41ee98e844d9b41112562ae394d0193849aa1a09b32f158eb0 0x133e87f44691817c070ee214ed335af1918de77d2d11aa9fec9c4635faadb9a46194aeeec1c47f51790e843d8)) (N 19861196 (L 0x15e3b924cd74dcc96149e44d1a6a31d42943a0348c927dff79203708c79389f0bd0bd47c102d8102008b755b0) (nl 19863895 0x15e1b29da373be8713173dcf8ac212e611d907bd9aba9a1b18213c2d9cde955bd19eefe637505fb846a8a0ad8 0x15e3b929d9522f18997ba9946bb5c763c15915e78d4ee1fbab210dc1b1a6e32da8824a6a95503ba834fe6b730))) (N 19881355 (N 19881259 (L 0x15e1b2a2af50f3f1c075a4160ab9cdb820f6399c4949edfc314439d4ea16ac1bf9238274b3698b4f505556c58) (nl 19881260 0x8cb82b48c4064745b53cb345860b67ff8848d0080719f32fbbe29b96e08d3914366122b6cc0bfcead7821ef42b0 0x21fa4d2321fea574f43541e10fca0cb048efd77549b1672a7a764e527bf7d7b8656c10edf2b5242c93562efa8)) (N 19881356 (L 0x8c9d01115a0329d32f25eade099257f394dacfee9c3abaa04770dc44e088620058893b2c31592845d0c3d5642b0) (nl 19900159 0x2544d32cce14683b49fd7c55b77a044050900a8d8f3814441e32bb4aa6b479165bd09f3e37207b13a2c7d9a8 0x8cb82b48c406469bfd0447b1a768b0694a2a88f8b893c7130ab022052e956a7b2b1bbf86e4398ecd35674ef42b0))))) (N 19921670 (N 19902956 (N 19901509 (N 19900255 (L 0x21fee1ff871a2e6cde54c1b70b85b4e46ff259c1e2bca7cd4e635aa8b544f257f15abc441ef5508056a8214a8) (nl 19900256 0x8c9d01115a028a0cc2062eab03fe1d3b9e4f9cbe30801fb80852ad01524993e837589b52c2b7c248358614c5ab0 0x258e20f3231d90d412ebc575d6ad8a45da68ef05592f6ae4044613f82f6ed36cbe64d7b21a93404fd7e6fea8)) (N 19901510 (L 0x8cb82b48c40692d9be5dc7d275b1a0197da8e51ce379c94aedd63610ec759ff5836d0598877a8f1db3a7fef42b0) (nl 19902955 0x1dc69dbd591dbdae9765269eefa65b1ab4426b89927921b59c13ced9261432f9cf88a653cf3a2fee01cf2fea8 0x8c9d01115a028a0cc2062eab03fe1d3b9e4f9cbe30801fb8204e4600ff17974b738d9688439059f675860e860f0))) (N 19920319 (N 19904305 (L 0x172eb315f22ea7fb895bc5fd4af462e71baa9a7b00cd251a8fda5f84cea2d2187751e4c1c65bc9cb105e6fea8) (nl 19904306 0x31effc641101ad4e75eaf8d3ce701ba90d33df05fa90f7102089791751d307a567dc9aab406df481d4fadab0 0x172eb31c70493194ee1b1f8fbc2e2a181f934fc09e1e16222352fe7efb5570be8dd69b4a87dcb80ba042864b0)) (N 19920320 (L 0x8cb4758cc14fe0cdfa03203716a056c0d436a5265a4d6cc79c2ca209ec80f852b3ca2c8e216c0d2d10fd2c24670) (nl 19921669 0x22ce03a854b6fd912e259bace74f1e0a4603af020aef28ac9fc5f2e88e28d7af10526044bd080008cc6db7dc8 0x8cb4758cc14fe0cdfa03203716a057a5ed6d59b051a17067cf7ef437a983fb1554e4ed4147dbe7924bdccd742b0)))) (N 19940564 (N 19924555 (N 19921855 (L 0x1f1cc7ee6c66375413225e5b5039db8d4022eefab7c8e219d886ec01846c2497e4b8455909e41419a13c7cf08) (nl 19921856 0x8c9cb90ccd113bbdca7977aa400442258d33acbc0479caf2fbad232fcd32ad316300e62c667556d24065c04c2b0 0x173347f25749f75e17368bb268a71fb273b7535956322939a9d27163b035627cccedc10a1ad21a652e1d19608)) (N 19924556 (L 0x31effc64070c58d429670edb706deaa389cb28a1b8b3204dcc04690a1885fb22ffb3dac5ce6294e1d4fadab0) (nl 19940563 0x173347f8d560f6c9057fc17faceeaf603da8e7d8837a5baee764a23c49bb662ea1767077e32c31dddbc9d9b08 0x8cb8b2514c4dc3751631083a3753a37700ceb7eddf64f5ab9c1e48f47589b9bc05637c6ef7259f084ead5f3ce38))) (N 19941913 (N 19940575 (L 0x270b1a4d0ed92fb78e9f82b50c450780d8139f4e46554e78b4f368383ba59327ccce62ffba5abc9cc94753fd8) (nl 19940576 0x8cb8b2514c4cfc91340fd2f8df456a093bf8b6981a742923716c7b7c46cc35844cdecd1693da84e4fb5564ed038 0x16efc3ae473c10faf7320970999e8a90c851c8119209c39e4ee8125810ef234184e45e7cf995c5d07e16941d8)) (N 19941914 (L 0x8cb8b2514c4bf2f03668c5652c2949313a0396fea37b04f679396ed76fcdfe57c8e3abf7ae9b2841d6b8ad7ce38) (nl 19942015 0x1f1cc7ee7f20e3cd207acc6a6b7da26027aebabc0a89059e96fe0c6576584f458cdcb3728c2e2abdf86753fd8 0x8c9d01115a02a8fd01a4e9a03cb9e080ada522dec199c6f442c0cdc0eae92a69e7c3e4107e8e51b4710f64ed038))))))) (N 20613057 (N 20225600 (N 19985397 (N 19962357 (N 19943455 (N 19942105 (L 0x173347f26a04a3d7248ef9c183ea533e4a6158b285391bb80baa5f4441dda7c91b421093d92e45c8d18c7c1d8) (nl 19942106 0x8c9d01115a0330e586d52d17e8d1ab9f896f44fe7f8a06e4953a0e64141f94fcd1a987c65970535d58c3e4ed038 0x173347f26a11e63b8d2c203eda32522087bd2f2b51b81425daa75b27a613fa2ce1a9b2806d5520d45e16941d8)) (N 19943456 (L 0x8c9d01115a0330e586d52d17e8d1ab9f896f44fe7f8a06e4953a0e64141f94fcd1a987c65970535d58c3e4ed038) (nl 19962356 0xacdff7004cfbf600441f060ff1ad280ec90a6aeb185430f8ae66c62e0c127793e91b280693d9b1917d71c1d8 0x550778ec7e0804d18b36b9c4ab081a2d80e16258f4b0042301a9fce0421daad3c6df4217e70a0e060c4383ba8))) (N 19983956 (N 19962446 (L 0x54f0d276cad8fc362a3090183d52860ae907262bb85c12575c80a45b832e823021f9697b0e22c898722a27bf0) (nl 19962447 0x550778ec7e0804d18b551fe5bf01a46eb31a8533cbac8748949f8a3be2c450511781ec75868db97a2867c1b70 0x54f0d276cad8fc362a4f12a25f1a1abcb8ea1c0a40b16e80e4aa604bc72ebdcf461684c1871af1c215fa948e8)) (N 19983957 (L 0x55073f4f4079a71827ba287c9683b15b97d42e6a3d9da5f15603f86953bd1e01c01e6bcc75f86244cf826c0a8) (nl 19985396 0x557dde1e7de1c6d309950159cab2c83f2bb530271f0f5eb8e338c0ec3d60bfd164f6b0260dccb9d50eb977678 0x197f4dcc89e4d7d98ba9011932003a1544cb7e980e8cb651cbe96872f09ec831a246bd75dffe0e56a29f24070)))) (N 20025899 (N 20005646 (N 19986747 (L 0x557dde1e83802dc427edf14f5325aac788d5128039a04aeed1a224984c1e6aa51e0ccd161dc21a9a62a0fe260) (nl 19986748 0xf24fce94b57901c7170ea4888921aa83ca98b8bd657474cf74e83261527dcf4233b96bec4873c9f8a0a0fe260 0xf3c0bcbfe1881eaa0f707b506b347112d028216a765e5634ac8d2ab71654becea55f25293a98781dc3d3aaa18)) (N 20005647 (L 0x19a930378ae97c77d1a5b72103cf3d2d5338fb3b690f28b0042f3c51e131e039c3f9dc82a27ca856b8c27c608) (nl 20025898 0x557dde1e838ebb443fe387ab0a6135f4654dc8d54b5bf0d9b853cf83057fb31a69e25fd61dc21a9a62a1818b8 0xf3c77d2d19258387aa2995959726199d1a65ec319d36127f57e53c8c86a7d9f13ea5c925f615208d380e7fa68))) (N 20206699 (N 20027247 (L 0xe12118a40cc777452e8c21afcfe00aa0ea85bc8905f0af712d163e99c3d214d2c855d9ece1c5abf08a9db9c18) (nl 20027248 0xf24fce94b578e1f48c79fb4c185122da865b1365cdb361fc1a9d1e21307d424aa94767f2e67a156b1e625f0b8 0xf3c0bcbfe187545d5551b52b9e06c9835532864fe880a7abee8b4e8d199a633b478a550a272e332c758b7a088)) (N 20206700 (L 0x8cb8faa40a189c02b01e04ec6358e331b18989145a59e3550db8c7f1421f94eede9126ae5e2d2d08a6df4ff5298) (nl 20225599 0x8cb8f9ad1f10cc514a2c162631e7db310541a7e54704c5274ec81ce3a0e646278a7b08b253a5adc2c8f249a70e8 0x8cb4bddf7f1c22e556d0492f5bf670d4d958504648940fc316bcfc31b08d558377b533efcd5735cfae55aff5298))))) (N 20532052 (N 20287707 (N 20287700 (N 20245759 (L 0x8cb8697ade00ea0803e4770fb1775f58d0a9d702eb608d0691d714e2bb8e58d5fbb0bb46c35a5fa33ea80b06a58) (nl 20245760 0x8cb8faa40a18ba10a4c6d2be088a050481355f50906cba061a8ef53baaf21217fe746f86513bdba7339223dc658 0x8c98c3b48afdcb423691e46cb3635f483d5a582451146a1233a85659273f60972892d4246646a5576e632991fd8)) (N 20287701 (L 0x7287802b38b395840628fbd2f518ee87d734f0240b97d838151d740d4062cbb9c1fdcc15167baa6dd467b28e8) (nl 20287706 0x7327211cc59369c7832e92734323fb998a5e7c64f8db1b9425e1bc15b4eb18df7a4e390d81286d0635f46f130 0x55073f4f4079a37a4b570482e2708b568a61542e0fd8edcdaf5372175da060e5efd1b4cdbe0a54e22c4bb68a8))) (N 20530699 (N 20527999 (L 0x55358b60b77288a3a80d8a606c17d54e7630442e1942227381ead22b534cddd23c74af185e5dea47acb459ef0) (nl 20528000 0x8cb4bddf7f1c26725969cd025955888e83394013224b9ea08aa89619884e21c24026cc5b0c46e0297a1901e7798 0x8cb8697ade00ea0ad8078a238b22086caa361db221b41b35030e765a2961b04598bcc18bea43be68e671f106a58)) (N 20530701 (L 0x8cb4bddf7f1c26725969cd025955888e8339401355b6eed70cfda5b601ca891b5ebbd4230696676272a2a1e7798) (nl 20532051 0x73287ad431953d0a2ec27df1b9645c5205bc2e61a8822ac9e596dcefa3f4c9741852727d27adf31c5c5d276e0 0x73287acc3c769e33ef266b42d1c66170e6e2e5f6c93d968de0f24316b2f596d7adf7318a317278a506f99f298)))) (N 20550953 (N 20550859 (N 20548159 (L 0x749968f76885109cb7fdd051d67ef12843296059730c7cca34d900396364d4519954c34904eeea32921928a80) (nl 20548160 0x8cb8faa40a18ba4d0e462f9aba28b94756e393ca10027d73c0bc7192e2fe23047f58a88869188600ff5575ceb58 0x8c98c3b48afdcb450ab4f756e3437116b9732a2cfd83cbba3c734db0b4b9c8dfe7bb5ac4c8b366dfa5d50f893b0)) (N 20550861 (L 0x8cb8faa40a18b9dbe8cb487ef2918b62615a490d36d74321a0f8fb369818dcc08e08b2a8b3a09279d3b445ad558) (nl 20550952 0x4be114084f42d0fac8fcd3c71c7cbb3a3aa6839db66f3b92b4f01853d129d7d34b41737e4d1abedb42bccaae8 0x4a5e10269cbba81d3ffdf1d99714802cfd1ef10c2e6ea9558745a9e80d7044f494a01cd58e433063be68bfb60))) (N 20571206 (N 20571200 (L 0x5ffc04ae328a166601c5c499ec6acc71f816a9824378e1f6cf3b889f8d731465fedf76a3fdd0017ed38dadc08) (nl 20571201 0x7282eb4ed3884cf2e8b47e6f24d52f9203bf5b4755a8ce3ce13312cc9e016773379ac4df637e9bb95a30503e8 0x72df07fc3da245245f5f1d955d987a3a5bae3a47da91f5f75926a6e08a51c1b1261cf91e9d1a57c5094eef130)) (N 20571207 (L 0x550778ec7df808051f34a2f45648d1d6574ab9bf198cc8f528f0707fead292f591c4d6d37de0062db214543a8) (nl 20613056 0x557dde1e7cf20b002f5c5a97e7bdec81d6117b16188fe5fdbc9ce09a32cc4b57e3e363eb6db89f27a8df53ef0 0x57e8e625df71c26b67f5a8a35b6db84c679aeffb144b716e79095e658ecd647f1de984f88b1cd5734931775f0)))))) (N 20937057 (N 20873601 (N 20851820 (N 20833099 (N 20613146 (L 0x557dde1e829071f14d9d0df8ee9abc53ed80b732f9f53a86851588e72a9c786bb0c16a05988aa77967fb06e18) (nl 20613147 0x55893fc0a5ed4326222ab38bec83644c4386d4bbdc194dbcc3b82ab6d3eac02330c8bc42cc9b76109ad4d7700 0x557dde1e829071f14c9fe6352d16877b769dfaee1c24c4d5e8f40f1479001c98430235c3ed16c60afb31a29f8)) (N 20833100 (L 0x8cb42d3a0391276da05b34f6243c89c7e7851bb8fa4af63af3f8a43994ac78d2916e839bb29748f51764633fd40) (nl 20851819 0x8cb42c682230ea20e3c68b59338052027f1acc2e811a895232e28877e0671d8bce32b3d4ebfdf5cec0ec0afde30 0x8cb869fe8e8dbb485537a44040c9d1b1e4f1ddbddde517e523f4ddc0e17303031b6e46ffe06eaf8d4282172f440))) (N 20853352 (N 20853259 (L 0x8cb869b47b5218444d609ba8d67565bb4f6bdf07bae19b39e09199383cb908b09683f51281dfe73cfdd4ad7efd8) (nl 20853260 0x8c98c3fe9e38e0355a0313918875a2ac2b889312ae304fa3a3820d78328ff61c403d693040002d811356d70de40 0x8c98c3b48afdd25c3bc4eb98478f49e7c893870d7d3ffeec10bab105fda0cfb1a7b6f7ee377ac674b7f886d6fd8)) (N 20853353 (L 0x4a5e10269cbba81d3ffdf1d99714802cfd1ef10c2e6ea9558745a9e80bda205d40324581b8672dd55a9b067f0) (nl 20873600 0x5ffc04ae328a166601c5c499ec6acc71f816a9824378e1f6cf3b889f8bdcefce16425fcec1f99eb4743239a98 0x7282eb4ed3884cf2e8b47e6f24d52f91a0cd47a2f100684e2d7a7373e40e750da8c8bdebefcb0f58c030503e8)))) (N 20896557 (N 20895200 (N 20873606 (L 0x729a4f1251089e5e0fdba630f0eec3bbea261074b13b3a08e1ee9c8aa7911116455c6e035766d46d966da5a30) (nl 20873607 0x550778ec7df808051f34a2f45648d1d5f458a61ab4e463067537d12730dfa09002f2cfe007687442cf0cce3a8 0x54f0d276cad8e1dd5887ceaa38aa6cc7aed61a6fa8d577a9c6bd911315cf72cb0e4f6ecd0842fd34f4260a7f0)) (N 20895201 (L 0x7287802b38b395840628fbd2f518ee877442dcfb9abf5ea5cd7be758be01f1490a70452c4164b20d3a67b28e8) (nl 20896556 0x7327211cc59369c7832ebf145b3d5e69bb3efb5a755e0fdce854a0589a29b1245ddc2304bbec7b759bf46eaa0 0x57e451497a567308da1e99b2c669a8187b75032d2e494382653e6bc88c2145aea7747dad829aaeee13781f058))) (N 20916806 (N 20896646 (L 0x557dde1e82907150f563d71dc6d658c9197790897ea3f0e565c6b4f22b7b4acd2ed3e8ec782dbee4e6d646640) (nl 20896647 0x54fda25bfb2649426860fb3eae3d1156fb696028797f8b8f8d5a066714f4547de2dd52fb524eff5faa7dce568 0x557dde1e82907150f5619ab6802a45e8c0a52c7ad6f2e6a7329176d79b83dbdc87d3b415b0b9c5a4a66bd81f8)) (N 20916807 (L 0x57e8e625df71c26b67f5a8a35b6db84cca8d039f78f3d75d2cc1fdbe48c3564eaa7221e5a969e2a869fef75f0) (nl 20937056 0x557dde1e82907150f563d71dc6d658c9197797ccd973ed20975b38520bb90177c59e40eaec5aa7796802c0640 0x57e8e625e51028bc2e53ed6381f2c919072d1c62fb651c66dd2475b1d42e151ae8b49ceb610e29cf73ece1388))))) (N 21177267 (N 21157004 (N 21155563 (N 20937146 (L 0x5806136b915fa1e10d3ad0e0018ed16fb75d8da7deaa3073e48dbd76a3109fe9da4ee809f317643a9dcebf920) (nl 20937147 0x55893fc0ab8ba976e886fa08b2fadd7ae155e857c6917b8792508346b716c7648a4ad78795a4c4f38fb4d7700 0x557d3146c9e55824caebe748eb0a13d36bea10ffa6a6d37cae819917eabb5256e596ad8fe6f017c6ffd0d81f8)) (N 21155564 (L 0x8caff02747d3f24d23ceac61d801b01e242c5036037e5b3f447b0befc26c3d5d2a027e6b80d29f0409b257403a8) (nl 21157003 0x8cafef8f03b1435e209d7f560bcc831417145170aa084527f33cf40b10c0ff4998cd550523f84d00ff078991fd8 0x8cafaca303b10543b3819fc4abc9e44ed536b923c57d30c01a492a8f3967ba113449cbadb2d6fce0a10df7403a8))) (N 21177260 (N 21157009 (L 0x8cafac0abf8e5654b05072b8df94b744c81eba5e6c071aa8c90b12aa87bc7bfda314a24755fcaadd96632991fd8) (nl 21157010 0x8c9833a75395824685e7803eccbb17b3079f34adf19708ab82e455daee18d04aee36b51ab2d6fce0a10df7403a8 0x8c98330f0f72d35782b653330085eaa8fa8735e89820f29431a63df63c6d92375d018bb455fcaadd96632991fd8)) (N 21177261 (L 0x435bdb176001377d8688c16c9c9fcc11315f7ad4aec3b978d7a097fe74214cde2186375274e2142c0ac3229a8) (nl 21177266 0x4369db84d5bc8c6a2e88594667cf7a334f35061f5615f7373ef1069d77b24bbaab9afd06f8435a635880a1be8 0x435bdb176001377d8688c16c9c9fd545a26d9653ce1656301202fd2bb797dc284e4fb513ae6185e40c54f37a8)))) (N 21199047 (N 21198956 (N 21198860 (L 0x4369db84d5bc8c6a2e88594667cf8c9c31513e04f7a426efbfd24827d701e89a7778155616c2b216316e2fbf0) (nl 21198861 0x4356d3007fd925d6c1660c3533f131a75cf937ea320702e076b58d33d3ec4e0bece8260d95111aa0849a638a8 0x4be067289ce4b31e98ab915fa82de34e6fec3d96917a58894b8b02dae925fc2221a6ab919dd9080d18a7200f0)) (N 21198957 (L 0x55073f4f4079a2d9f31dcda7baac27cb5366212bcd0aac303a9474bc647386fbd20f7a3b2bd4b3cebda3ffaa8) (nl 21199046 0x557dde1e7cf20a5fd72323bcbff988f702085baff80e9897cee2900513e8d463f90049988c2e07606c02d0af0 0x55073f4f4079a2d9f32229f14b0d83f5f7387be998a344bc2acb966c530307da37f2d5ecf8a2cbc9bd05c8820))) (N 21220557 (N 21219206 (L 0x557dde1e7cf20a5fd7224b41ce4b20ec746dea4bb60dbcb76ccf236daa10aa3f3f1d195c8a237905acecafbf8) (nl 21219207 0x5597ab2d8dea49d99e3edcce9d81cbd222678d49e36461bcc25f526b2ea741400f72fe9d4ed3e789142acf418 0x557dde1e7cf20a5fd72323bcbff988f702085baff80e9897cee2900513e8d463f90049988c2e07606c02d0af0)) (N 21220558 (L 0x557dde1e829071f14d9d0df8ee9abc545072c3fdfe5bc14bf77518379935dfa21bf4fd1377899716a1d33d240) (nl 21220647 0x56eecc49aeacd2bd0b2900262219ff6b4a3d62c99bc3707c9da13a885e6b976244337c96a4fb53b8c16de2318 0x557dde1e829071f14c9fe6352d16877bd9900e9280cd0f32621de47b86bf8ee259d4d606f0e5f13d7147bd727))))))))

set_option maxRecDepth 200000 in
private def T_R2_S1_5 : WTree := N 23890766 (N 23461555 (N 23176249 (N 22955300 (N 22890596 (N 22869806 (N 22833440 (N 22829396 (L 0x8bfddbc4e3fb517007646095406928678ca924ea2e03c38bcbff99a51553552a0cd5aa48f8448e4683a5686e) (nl 22833439 0x8c0f5937975357323c6627ef8d08c0e3b3b1dfd1fb07e399472e145d6107b3424b13eb5a9b31023d5afcdbce 0x8bb0bc32dd39c0d0415f4b428261b80e3115465c5f63ba8d27b26e77368fcc28e460b0685980f56283a5686e)) (N 22834784 (nl 22834783 0x8bc239a58d06073f7671d62fdf765df3ba25ff637442589f26c85bb0f332565eea1e246303a6124f9afcdbce 0x26b9f0f774fb592ca4ab12d247a7bea20327602c87a107887a98cfc08b8549e57fd69cf4312709ee5c3a5686e) (nl 22869805 0x26b9d00b510f171358cbb36d2e317d84f7438d2392de2567a5422fa8c4126be63ea6993bdeebc9d6e8aa7cb06 0x3cebc20a419be576a5ba12efb07c59c0f3c73a8955dd49a32b5310e59863d024c20370c23fa6ea735cead02e))) (N 22873934 (N 22873850 (nl 22873849 0x3d0e7b175430823b0d23f155928c7bdf988872ac3bb3649883180f4be9097699cce6982c00167aa8fcb41eb6 0x215899efe0d2e4527e0cefeefb76e1bc89f422525e8cf65511225a74132adb60b555771778f78d08c2405e8ee) (nl 22873933 0x215ac580b2d054654e3c74ed2c6efc461dabc61459fa09d06748dbdd2e7ce7b553e481e5ba504074a1d8ab876 0x294219ebf69832c8afb4aa8064da6139b900eb60b874e7beb2cf8f72e2fd80230872e00e08b98a9db8a98f02e)) (N 22889966 (nl 22889965 0x2944457cc75e0aa3e5a5d95d92b1c225e4ec1ea11edc22a31e15163b09f001db025f0a7b1dab2dd710a2779f6 0xc43c4edcd7c5f878001716b36ac97b73354ffe93bd0378f09be2bb4858832a5c311abe41dacfb614919c03ae) (nl 22890595 0xc4605123518ff98fdefb1f171344014a8d54676d26dd1ca705917e3a9834cd3516ef4102197b2e132c8ca398 0x8bfddbc4e79d000e6fa5856c8f640ce06bc623a2523c3f7c227eaa4fa635cd08843b27d14c18ca03180d736c)))) (N 22894556 (N 22892834 (N 22892750 (nl 22892749 0x1182c0f12657a0ee22895a85e0dd35d6e77dd9f51c2c22f09e6041a7e46a7df648ce42bfe828419c6b6076b8e 0x215d1a38b05c8284461c151d7fa4993db212f36555ebfb1045e3521dd2564f6c4bf1c7818768197e497c10f2e) (nl 22892833 0x215f5a5d17cdce65f0b88f013920e59c910b6c99121ca42078e6c73819bef27b2b2b43e65bd982f9cf1cf46fe 0x29469a34c5bb0e704d11d8631a42aa613cda57b719c387a8dc7ea62270a109ba0db2b11d328491ef8abbd83ae)) (N 22894178 (nl 22894177 0x2948da592c795a06737b66e20ff9c081277e684137882cf838398bf65ea02325297f0a11ac183d0192e1147b6 0x26e6f3cf8c04d6327f01374f38b2dcc5ba07651aa55e134fa2ad1a1345320810a6c23fa262026003f3eda77ae) (nl 22894555 0x26e933f3f3fd18f35c6bbfea58f8c9102d5c8241921137d222d66e3d1a5b469ac14c7fafc43b93fc509766b8e 0xa6b2710da0097ebc1c97db45f9745930c06d048e500c7b474c6b5935287704547602ed4fb0d1ff257af49754))) (N 22895996 (N 22895816 (nl 22895815 0xa6d673541225572f8c178210218d63b0d614e42e9e98ce8d58fbad80dc19f00772005421ba05dfb546efab8e 0xb35b3dd421e6952f3ca08bd36f652e788e8f46b0eae67a7cb7c89a67c674e30b09eb552bb5946b28e21cc5ae) (nl 22895995 0xb37f401aa420043a482d28e29e585d2c53c764583814722e5c17b45f0215cc5a3266fb77912464b352a2ef76 0x11417cd16b12b2223a6628607ce62acc53a076373b5a5075b995d77a9b41915b539193110799d97dbd8d35dae)) (N 22901396 (nl 22901395 0x15f4e904b3e1145e189d9d0523a414515c442171ef1e6f439c6338e910b0ed2f8c4f321b031f505e2eeb5f38e 0x89bdb75d57de8b248487ec277d36397d39df29eb31607a4e189827ab84414c630d0651915ddf3ce78bc7736c) (nl 22955299 0x15e1af1e293a5fee53551cb9930138d7e75453f1e2e9051a3e7b548ce0ff3bef1a0c852216229adf8b71c392c 0x1e32e7070e38046383b36ca9de3e06bd8d9db6e1a12245a9598491609a1b48897840987828c0178e7fa4c4b94))))) (N 22981045 (N 22962145 (N 22956655 (N 22956559 (L 0x1e35272b7caad51db64996de6c0a7e602f5aa1ff0a5a943750f9fa7a4c8ec4d812bd4795359af5c626227bebe) (nl 22956560 0xb35b3dd421ca89432f309ee7b2b4ac7f61d6b352bab4d2a2588f9556588087d98066b2c770e1a60598790f2e 0xb37f401b08039c153a04c9332fc21ed3254e97353c2f3a326b467b6dbccf37535f7f1049881f173732e90ea6)) (N 22962055 (nl 22956656 0xa30a35e55676a7a76f8d89ab7855fbdc1d918389c3dbe3400be6fc012d54305d4cd4292f811cc60c221cc5ae 0x15f4e904b98a22f22eda78e0bea75525a17c174967198695d2ef4e355a8fa5c39b02f7f9697644c69a50881be) (nl 22962056 0xa30a35e55676a7a76f8d89ab7855eec4bb5bedc4adce8b1189e102cae55b63ebbef3a187c48cc7e117532114 0x17334472dd1098c557746a9c70e64bc58062313201bec98c51364b0592109fc33dfce5bac5c815ac81dff947c))) (N 22976815 (N 22976803 (nl 22962146 0x89b89c584646af6f32cbfc221be6dfc612d445230c0f4f2f8c413698da430c274bfd919602d27568af5fa454 0x15e1af1e2ed2db84e6ce58c9771ec4dd76363a80f64586cd2a8bbdaf66f14666ba396a25dae53a962207c3fbc) (nl 22976804 0x265b6afe7767cc9927b6bd1d2cddd8d51395b77a932672310684a29bb58417af42b5b3b448b83b197b35fc5ae 0x274e9728dffdeda7ab94604b7eb61bc1812157e1f3079813e7fb81732ed13b98852e9b7ed669c16eb1a720d3e)) (N 22980955 (nl 22976816 0xb35b3dd421e69535cd94d06ead635fe3f1104043c28d8968bd0c70ba959b8f5df23445f7b5705950221cc5ae 0xb37f401c2ac5c82fc6d6db4ce96c5aef5528e75808b2bb46e9a814f5f4aaa16b7bd546cce32371c60f3ca03e) (nl 22980956 0x8a90a9ff1fb29e3ba081a4a8ec2e6b0bd62470b55757a022177edc3a9863f4dcc5b60a2f5e3b2124ba3a6976 0x116ab51194040bcfefdd5efb8cb16805c3f8bd090c65f8e14a1ec6ec19f9aa724027c1664661d57805bf9394c)))) (N 23138905 (N 23135839 (N 23131795 (nl 22981046 0x8a90a9ff1fb29e3ba06f6a6049ff49895ed02169d72e7e14e75d62897b2490c3b40e90063e50d340a9bc7f36 0x116ab51194040bcfefdd5efb8cb16805c3f8c7790423eb414dd515912c011cfe9aa18eb9aed5a49ac6813348c) (nl 23131796 0x36c040fab08ae57e2776b4a575b3b882c3de1c69083ba6e63e949304d28e19699eb232d8f91d6b9f5b12096e 0x8b75520b5d6b4a6fcebab9a90bb996622981667f8bdd11fe6bc2f6a6218a1833c5408dd33fd58c1d599817f6)) (N 23138527 (nl 23135840 0x36c040faa34881158b87a2eef2053939a2e4e6055d5b95754addaa7e2345dcf3a6beac5eae4d105b5b12096e 0x8b75520b625c1b208a04239ea51c78408687c0cde70f86c710818397d8e80d9946129d502640634cd99817f6) (nl 23138528 0x7a44851d86952fa5c410aeb7b0eea2f0524a53d5f54f76992480849363ea17b500ed3af90625b03e9b12096e 0x227cbd4f82006de2c8b8c353773eea48a0a033b25621a559b5bd51bdf074c16c8389239e341acb0a1f626132e))) (N 23173465 (N 23172205 (nl 23138906 0x47a1520366353f35486abf21f697e368c46643c25af57f98d2a6df416aa4b16beba6edbd73979e21b98966ae 0x8b75520b6cb7f99243c5d057dbf3ec99db011dec07d2c8bcc37ceb53c27586d2369e7bba636d0dff577ce8ae) (nl 23172206 0x3d38a9a46a559a7f0f2911db6bd38fec94dc8a3725800f899015c9d318cfb076045a4983f88f476d6908a4ae 0x3d5b62b17826b5b240edca6f10e0ddaec26a2483ff3acd43f2a08eba008f8d9ccbc54f45b3a1fdd612b6aa28)) (N 23174095 (nl 23173466 0x7ec4cdeca7ac41574fc37cceb82a90385635d1bb118f21b32c69caf9a852a4494be57f3f78c4629c53ea9eae 0x18e0a00912b41e104646094b9aca4ef43d949b84eaa0c4e42285301d42320cac1f7565422e8c11bb192b6aa28) (nl 23174096 0x48367622580aa56fb69bf5c7f35c90a0d1d1962658053ceb999ae9159c6a9dfeb97dfb9ac7e05958017cb6ae 0x1577ba8c6e6d7d704fafb2d69cb5edaec49b0d9d359ddf96a4ad6aa45e9d50b945e55f252a0125508e715d9f6)))))) (N 23245646 (N 23196410 (N 23178056 (N 23176334 (N 23176250 (L 0x2227f535ebfe4d99b0a57a65717c3c9e0e1bfec4ba102c0ef7481af8dc12c05d249edf34f255213c61b30f92e) (nl 23176333 0x222a20c6bddcba3b18aa6430a7adcdfe72be66b621f1d70aebaf23e1081f027b44ea82f623549e001d7f94d8e 0x266039781954879ddd3f150bbad3cb0bd48aa4089bdc17d7a3ccd53796d6bf2cfafba7903488c5d98164718ae)) (N 23177678 (nl 23177677 0x26626508ead69c5367baf434253f23cfae9476bf6c76acb2f3297e0bc85f2d9cf65a7ca9df78866993a84d9f6 0x298a6ca9bc4cfb2058d0b5f004f75d6490f060ff1ca71f855b17fc5eb1b98b67705463da6a011a451832a24ae) (nl 23178055 0x298c983a8de5cb329bae029a9a84d8ebec4b6592695bdc76068e57be08b61745213dd0a116444db02e69b4e46 0x281f54598adb1c9a43a3c5e1209022b7d562674f3f4232020a746f057bd5c96251fee727d721613bb98966ae))) (N 23179496 (N 23179316 (nl 23179315 0x28420d66a4681dbe717afb8bb11e33a5f441c3b872ff28c39ebbe7d9ebaf28bda11dba676fd540c377fe19f6 0x2c57989bb830e373b7a972fde194d275dfbf59098226d6fee3000b9842637bd142c8e5835a21e9b2b9827c2e) (nl 23179495 0x2c7a51a8d15b5ea48c3d9ef7adeca93202f9a8dc8317ce0e64a1fbcca115bcdad0408cba368f161a184beeb6 0x157e8f8d3b12d982998f1c717a483f52e7055ad1d4c536f8e72918df63c22865cfc7730e90319004ed4097eae)) (N 23184896 (nl 23184895 0x15694ba0091a1a7a5ed38e90900669fbe2c01629ec79e3c0be2cfd780def3c2319f056670fb7883f2636d61f6 0x46865ad4aca41c4d9fbcb47a9acc48fbdddff723d13dd563f5761eb5b3229d5783786b5703e787bfc3e1562c) (nl 23196409 0x155611b97e73660a998b646c549a898529997040c95f5d3c18ee69930bae543dbc4a794103ddedce4a2a6392c 0x259a2cf4802eb68173fd423d3d8f654bbfa6b39a22fcc58e74430844871787d38e01eb44ced7509e4fb7289ee)))) (N 23238800 (N 23196956 (N 23196578 (nl 23196577 0x259c6d18e77a242a25d289cb7352394a86d7d1d497faed1ef36a98c316383ba8665c8838a5afc65a93c013e0e 0x298eecf28b6fd6c7f62bc63370b11d03f5cdb5cdefb5bc0077549a0f0d4b30fe5a26a837a5ddaef346205912e) (nl 23196955 0x29912d16f2fa3fcd98ebae3ecae1e7acc503ff78b34152637c057a61f77acf95c4df7318c4c982c6ed9190b8e 0x6beb9d0952de17aa13803da249a17b8ff29957637252338fdb7b8213647b07cc28d7dd708417876de39c4cae)) (N 23199476 (nl 23199475 0x6c0f9f4fc196760b8f2e2a9435470d5eaea9074b28bc730fb28c287c7d1ecac6bebe53e9a2fb83d206efab8e 0x7023e14b7716397b9c39badb7d0dc0c8956d1376b6b7a7b4ba371f3174a0b8409e092f6257c5ee01b98966ae) (nl 23238799 0x7047e391effcf9ed1a87619a9421f85e43c1228a87efda2bef7137b4dea77067b4ff1cecb5096769ac08f50e 0x2227f535ec149f7edaeaded910320d45a67ff6f29bbb7b4116f800e0bd5135930cb0d62210989cd3451236a76))) (N 23240156 (N 23240060 (nl 23240059 0x222a20c6c4c0b19fe36fef2f27e336380c77d5a723cc50b384fd30f4db40fb98a1d84032c0ea88053d3362d26 0x2c57989ba8720c3e105186d4bd909fb21f23a0413235f2c605a7b374104d598430f1d48800d88ab3f9827c2e) (nl 23240155 0x2c7a51a9353ef67f7e153f483f566ad8d480dbb9873293f5aca8c7523e036c3131d9662d67e091ceec3c4536 0x684361e1094b4095677010342c349b7971b6307ed1f94c7d974098319ff1d2b0baedb8fcb7ca4b64f98966ae)) (N 23245556 (nl 23245555 0x15694ba00ec3290e750b88866d4f811fe0773670097cf5fd947ba44f5c9ccea5d422c085d3e9f6f88238a4b66 0x684361e1094b4095677010342c38a7df50cf3fd77c60a08b2f87aa2c3758bbd492691d2b470b65394f6d03d4) (nl 23245645 0x172eaf9677f54962c99edfebb3a6bd1cf4d4c5b1c8e597838ba6b103c5254934c0437310244bd6e6ee689947c 0x46813fcf9e60a04a6aa08d271be3fb31e6e6f955d41933b190840f368c35ded4f4b96aa44f8196c14d248714))))) (N 23442271 (N 23283355 (N 23280463 (N 23260219 (L 0x155611b9840be1a12d04a07c38b8158ab87b56cfdcbbdeef04fed2b591a05eb55ba1c56fadcfffc4064663fbc) (nl 23260220 0x7023e14b73ad5b0d5e096fbbc248a0b7c9becd13a586cd4505002b2d5e5769879b0009f70d74775e6fe5b02e 0x7047e39253e091c80c5f01eb258bba05154855678c0aa4b958768350feaef5b67fd510e0350cc0ea6daa01be)) (N 23280475 (nl 23280464 0x26a83e050c0a2a9d4c5f4d527201697a316d8d2f328a1abfe893b1995e5fd49ce6e5a1212e07feff3cf97576e 0x26aa7e298c34abdbdb604cce035674dc82597b6490a48cd37b04daed493684a2380e6777a3710c38da2554a26) (nl 23280476 0x7023e14b771639822d7e88fa68031e888f44a7ab51e8c09532760bd4e0f85b3590d74935375e3c28f98966ae 0x7047e3937f8b5958e1bd85442b61d8bc62285c8d151f4dcb513869b3631befa71e14f8a455c2b7460fb83866))) (N 23434195 (N 23283445 (nl 23283356 0x46c9445c8632017a49bbff241513f4d7b5e5b2fb764751ce24b439215e5060f38f08bbfb83eedffd91a70a76 0x15a7c7cd640b0cf5ad46cb949fa9b25490d58d629bd28280f16cbe01c70f14bda179ec0856ce4e834269e894c) (nl 23283446 0x46c9445c8632017a4a4dd1692687c0e00d761501cef2944c92456060ceb6f40bad9a901d45f12e19e6d42036 0x15a7c7cd640b0cf5ad493c877e86c72cb496029b410c7758b634c42304e252b74d47b575d92d310c1747b348c)) (N 23438239 (nl 23434196 0x370d2894db297dd53290134f12195fc20b60f031c09c8847bf0d458d7d666d79dd6e4b7c827758646976962e 0x370ffcdfe10355b3864ba1f2c174fb8cd7c2f69dc7f7a687e69d35a7edbd56ed9c89ba3e8c6716ea30938bee) (nl 23438240 0x370d2894d137b286bd6da38e5a9a23eaf0ff9bf6d0579186568d92c06dcec5024fdb5d000210f9e73091aeee 0x370ffcdfd7118a651129231e09c8c151ed47dc997d8762826cc76cdfac7dbcbb965ef5891c51a0ecf7aea4ae)))) (N 23457595 (N 23455705 (N 23442655 (nl 23442272 0xbe15b0da873e12246bb0405de71a23cd89ac5801d33e4e58e3622d2da27db4b5642b2c44ef8137d7ae80162e 0xbe1885258d17ea02bf6bbfed9648c13485f498a4806e1f5484aa2e50ec71355cc3ee1030144b0503f59d0bee) (nl 23442656 0x8b727dc066de21b3f00a50c82cc54f32deb8dd495aa2f7c12234ea307df2825be47a029fffdbe28a18bb71ae 0x8b75520b6cb7f99243c5d057dbf3ec99db011dec07d2c8bcc37ceb53c27586d2314bb76609cba10fdfd8676e)) (N 23456965 (nl 23455706 0x3d3d8cb1a648547017eaa994100f08d6cf5b97e75b5dc5b24f98f0d16cbcc74ac6886ad7fbf62fd76dacbdae 0x3d5efc855fb2f10a7d363b353c9d877f74ab691a41e44f759b9a6363a25911f82596bf914d6861e80ffd5528) (nl 23456966 0xc295f9a9a81c91187d28ccc645239f06e3c1ad2fd8663f53f3841d81c32adb96312d874bf3ab846b5b4749ae 0x18e0d9a650d41c84cc2afa4ff4431a1860eaa4643814b7373734168f81ca92ea0c4de525dfc9bc17fdd68d40e))) (N 23459833 (N 23459749 (nl 23457596 0x8c07a1df58772e98ee5d53e5047a15ee147db7dc7f2b5b314fba3e692cbb30235dc0aa0ec05dc794369bdbae 0x1577f429abf850fb3cbb588a24b2bcff616b7f7a0d16a353d899ae059fc9bd1aace17ad74a2e7e6ccb1f6b4f6) (nl 23459750 0x22284366bf88ac109e22c9b4de39288b69a30046fffe459a600139b508b57e64e304b679139ed6c0453e81e2e 0x222a5a63fb35d4cd7d6deec9e89f12aeb9fd0ee48aa2f33668184c82e547237c6ef38aee50383eacb22da288e)) (N 23461177 (nl 23459834 0x266087a8ece1fa446581c8e34d3933a003859badbff15efc3f0f6e0b411bda4fb9cd7b766e984fa544b663dae 0x26629ea628616fde54c6c09a2a513bc03a678959564aa90649729816890a3fa35bd57069b98ca9b9afd395f76) (nl 23461178 0x298abada8fd759974653b189f2f8374d8c5378380cc3c7fd35fc4e9b78628a41deaa2fef18608858db84949ae 0x298cd1d7cb709ebd88b97bad0a686626cdc2cfb92542bd0148e9f98df49225ac1a2180b2a4986f8eadf42288e))))))) (N 23584123 (N 23500706 (N 23478734 (N 23468396 (N 23462816 (N 23461556 (L 0x28243766c38104091b66b02abbee4ab6e4878254121c9876444bce784813603db41a277ac507f1f7eea88bae) (nl 23462815 0x2845a73a7d15566d4235274f58cb871ba89d001632cdcabc1902bdfb52aa15543a9550ed12aad28742def4f6 0x2c5c7ba8f0d3044a999e953191b59e373d448dccf8470e3f9249c14dcf626dc8d3aa4b5c889f57eeeea1a12e)) (N 23462996 (nl 23462995 0x2c7deb7caa3da0e4ff672f775bcf3b2aa42eecc41d459298190885ce906f3a379249d0db53c92e5de32cc9b6 0x15c6e24b0092234c6363dc3d82b460ee274f6d6af40306b613bc25719118a42260f9f6ac08a3db139103523ae) (nl 23468395 0x1564b6c3a3fb40e95a8d157786652dcbfa1ae9b54025e245602453ef7b646802a8ad7d8292513903431f73cf6 0x8a578691acdb9be534e79eadb7e111552871d71b7f2bad42db8e7890f7ded0719b3e4451e5fcf5f89b35478c))) (N 23477846 (N 23477126 (nl 23477125 0x15517cdd19548c799544c1a9806207ad3e921c442c45bd2a1d3f260a5880f1c919f0200e5fd1c6eabcb5247cc 0xc295f9a9a7aab3592e710772a150b5dd17c1ecf464572a9d78fbcb7d52d650b5a5964600b70b32c02644fc6e) (nl 23477845 0x184ffa8d884a4440d0863cd36c1b028de0de0c1fe177dff5f870ebf0afbcc63d11867eb955c63e4b1538079f6 0x8c07a1df587ab7c4c5fe5a9c381761a0543ac1cedf446e3dd4ef476723dcff9851e95af80f9f73717b66cc6e)) (N 23478650 (nl 23478649 0x15694ba0091a1a7a5ed105c221385fa3f843bd9ffa57ed23af5c00881894a540f6880325908a7f58cf0b329f6 0x3b8d7163eb6d34aa77854f6e8c3c9002432b93a6f361e2dbadd72e0bc55e10167acc9dccb65ede42e7dc9aee) (nl 23478733 0x336a542a4d1e22ad6c3c3101bfaf52ecceabda3f107d579fb57c38a014ee1a1c1fe0c33be68cc4d35d8ab876 0xd22828bf89fa1d4fe023c2611ce89f6c8329fcf424a0adb81e96d24a9081087f207d55017fa9cc7121ca6ee)))) (N 23498810 (N 23481806 (N 23481422 (nl 23481421 0x37a2986c744457a5c2cd05a4f33b0ecbd4ab4dbe5ca017b1acce081c792e2f2d9df59137213352df45932476 0x8bba824d59ed6edf53a0687a40262048c808f60c56be006ab07b1791c0b4edc52ff720b5fa3e5fe8e7dc9aee) (nl 23481805 0x184ffa8d884a4440d093ad11e080e740e3fb60845ca90b3b26113883f8d1f490da0321be332631e8d15181876 0x8bba824d587a2be3e280020c3ab55eb05f18bbaa2cb0f1bb865c21d709f2aa0a092174037c93e2b5fc14fc6e)) (N 23483066 (nl 23483065 0x15694ba0091a1a7a5ed38e909006314ab2ee02bfacbe464b4cfd92317d5f6a4848ab7465fa7e33f9077fe19f6 0xb094d66d28ed8146d056efd1e64db378fa17d1a8a91fa463a68d08781f577c8c5b4cba3a23b757eeeea1a12e) (nl 23498809 0x15694ba0091379482a85a1f90f3f861d6bf38b85894897fc8dd2f2e24e1620a2100508cba35e74bd8ea8abeb6 0x259efb6e230da998871ba2473418d074b3e83078273845dc2d7dd26bc6ba82dd9fe56ab105847a660362e9e2e))) (N 23499356 (N 23498978 (nl 23498977 0x25a13b928a240adb736c004cda1e64da48b5d0615c3ea288e7000ff7c597fa1254334b0d230eddcc9bc013e0e 0x2993bb6c2e1d10e6810c1959deb185bc776c624efd7b175e4624416bce5b4449545db494c9a0ddf63cd51b62e) (nl 23499355 0x2995fb9095a4267ee68795b3108ab2e74a14a35d6d4a8edaed2f0c94dfb16ebcf6d17ed719318a1dd1484b60e 0xafbcc8c65386fa28bb1fcf487fccdbb2b473beb48b1ab348495667612b1d8c53fa61925a82ab182a18bb71ae)) (N 23500322 (nl 23500321 0xafe0cb0ccbf853af1346fecd8b85559d3786ba450fa0691aaf9cf046d67328868c277a85cef40cf55286f29e 0x26f090c2d1c2bc60a53f6e5b4517397d83d85ce66223e8385a40677761e3e06619ba51575cd48b1ac362e9e2e) (nl 23500705 0x26f2d0e738aab5442374ad1a42b806e71d58bc177e11c2830822c5583145d0267553107ce6cb6b938b38e9e0e 0xafbcc8c65386fa28bb1fcf487fd0ffa71270fa661a8fd12c9e88ec7a702a7a044d999c324a0a993deea88bae))))) (N 23529055 (N 23508895 (N 23503225 (N 23503135 (L 0xafe0cb0cc20688609e66b6290a94caca19fe3c2459bb156d9b48fcc52337039cda92a1314b666bdf06efab8e) (nl 23503136 0xb3f50d0880d8fa6a3909c58eebb5db43eb4114f6b12091a6cc6af4660e2ccfff5ea75a38cbeb5c3deea88bae 0xb4190f4ef9bfbadbb7c9cfc64aa5c0616fbc54c2f6bfdb61d72f1dcdbe66ddbaddc8ea1ba9053183c6efab8e)) (N 23503495 (nl 23503226 0xb3f50d0877864bd0abcfa58e767a2c425ad9d52a80d046bf9307c43df0f763bee9c07b60f6ea1addd3c1d52e 0xb4190f4ef06d0c4229bfed2f697340dcac378d929161eb32d4cc97b7f1a5f3776faf1cecb5096769ac08f50e) (nl 23503496 0x15c6e24b009935a412a5e9abe9ef19300556e89b909083a2bfe0dbfdb88d7e76c483961e2d6534939103523ae 0x15f4e904b3e1145e189d9d0523a414515c442171ef1e6f439c6338e910b0ed2f8c4f321b031f505e2eeb5f38e))) (N 23523559 (N 23522299 (nl 23508896 0x8a578691ad142ea2aef80a20f1b5cc792442764180bcde087d834dbceb00d12c6139f8f8b0928de892b01d36 0x15e1af1e293a5fee53551cb9930138d7e754540d6d1e40879b859c9023f657d38dda8abcdf9db38cdf9f6cda8) (nl 23522300 0x22284366bfd4401a284de5112c629b477cdc9aef349962f0ab049d49fb8b3bfd6e251f40b5d705df086428f76 0x222a5a64024b852ad07b94e2afe02666a76ca533d4d10facc05f7aada1dd6176489cfabb4b77e12179e170826)) (N 23523655 (nl 23523560 0x2c5c7ba8e0df23834fad6b0cf812a236ec0e48a3d582ca7dd48e8268a6f641a292563e7254bf1b702ea1a12e 0x2c7deb7d0e2138bff13ecfc7ed3b0ab157fbfa9eba200d846b812210c309b2a0c976df36ac80cc92b71d2036) (nl 23523656 0xac148d9e09f423140ee5c89af2f87c93e1b7ab6f299a378d4d107ac55c9f4751cab70ae70bb0dc212ea88bae 0x1564b6c3a9729684e87ca0fd1dda4c75577fb11e3f7b8a581030564ffb027f58574a422d3cbf43bcbee6b2666)))) (N 23563879 (N 23542549 (N 23529145 (nl 23529056 0xac148d9e09f423140ee5c89af2fa7d526858887680ad8729c535ad4442df815253108dbc1086f5f226c0f534 0x16e69675efcee198a71346f77a299d9d2ca3f05b95c89bac720d85c38c157f6694aaa485eed9300360f35a31c) (nl 23529146 0x8a526b8c9f0982c91216458de2a5d0a4fe7041f4d8661a502632124e97bca452b560db04b29c337c20cf7874 0x15517cdd1ebb4f17a0731e563fce866009613d904569fdd668e1d62ad7ffee2390cce337c136a8e078d124e5c)) (N 23543809 (nl 23542550 0x227dc8ce1f275f49d5355749a050b8a2fd216f0fae13823c19e9ee759628ee14e08153c92e19a09cdcb0d8036 0x21fede800cc99ba4678a571e3589d67344b7bbaaad6b15df51dfcb1f38e9c98b74e02433280e6e580eb4b6d26) (nl 23543810 0xb094d66d192eaa1128d52a6952e2062fef6d9e8fe72b5e42d76dad3221bb563e0bd283ff7bdfd16a2ea1a12e 0x15e0765b7d66399536456c2ec8748f4664c2771ff58c6f924c942ccbde6835dc4ebe00fc4887f34eec2bcb66))) (N 23564155 (N 23563969 (nl 23563880 0xb3f50d087771cd148a060f26e651cc717815f3dd6779a8fe14c515a33ff45e569144000fd740541aa504d52e 0xb4190f4f5da352b6a9a17016dc0d971b5e52f244d91c0328cde80f8a8974d70aab26fc12d143324a89776ebe) (nl 23563970 0xb3f50d087771cd148a060f26e64c0baacf44717a66efe909ab131a6c084d800f78048a17c1b7a62513c1d52e 0xb4190f4f5450a41d1b978d7ffadd02837dbec06f957cb5c03dd1e35411ad78c63a8510e0350cc0ea6daa01be)) (N 23569555 (nl 23564156 0xac148d9e09f423140e151ec44e6eaa8918d5fa04fa67c6fde044de99b69ed36a07ed1f0aabb0dc212ea88bae 0x15f4e904b98a22f22eda78e0bea75525a17c174967198695d2ef4e355a8fa5c39b02f7f9697644c69a50881be) (nl 23569556 0xac148d9e09f423140e151ec44e6e9d71b6a0640552b66971724fac06b7ecf95d9b671d779206f5e21ec62f76 0x17334472dd1098c557746a9c70e64bc580623133d64be9b883b8c4cc16d40f189f5bf008af208c94aec6488e6)))))) (N 23803988 (N 23588456 (N 23584316 (N 23584136 (N 23584124 (L 0x26f090c2d157f4014b594dba35689e7ba21cde184e8937b2f00a1dfd2d5b25d68f69a0f46a1f28e3004b67c6e) (nl 23584135 0x26f2d0e752495921fb85f763719b60a80263673902a519bbdce30e7e94d84d00087d8b44521de3aa7bb5e19d6 0xb3f50d0880d8fa70ca4bc99c5512fe05072c9515a644ae2b2d5cd6cacd56a16b7f273db7f978da652ea88bae)) (N 23584214 (nl 23584213 0xb4190f507ffb6badf11fea18701a9bc014ad5bb881820617afe4f00133066ef18e9417e6648994460fa7be96 0x2c5c7ba8edbe872055e9de04e0b850973612c48ab7f49ade2603d6fd5cdab24623dc98a1e3404d9524ce3836) (nl 23584315 0x279bb8604791f2368b54dacfe87e7f32adadcaecefcfca8d19b09c551ef36f23ca27c262939dd088da15e19d6 0xb3f50d08771c38b3f7d84b1730e546ae9484e57324fbd6168a72bf2d81f40b912dfd0b63e79702162ea1a12e))) (N 23585756 (N 23584406 (nl 23584405 0xb4190f507ffb6badf11fea18701a9bc014ad5bb881820617afe4f00133066ef18e9417e6648994460fa7be96 0x15f2a8e04c52a85769c0dabcc690c88b0ef034b11b19074ea8123e07d86482ed0b11ae09002a0cd2c9ea88bae) (nl 23585755 0x15f4e90b817b0eb7a284fad937943adf9c4e4b3df38529b0532450989217f2bf033106a44d511870057415e96 0x8a9a70199093df1dce7b7a87c868f4885f402ca90bfa43d9e0dad12ec497379f5aa1aa10f01e7239c6c62f76)) (N 23585846 (nl 23585845 0x15f01a8b298a8f523492fe38245951dfff07eea65bce7f0cc505a920954a7d56fb7191844d87d30bb99ee81d6 0x8a9a70199093df1dce69403f263deeb1b998c6d9173bfc464ac55cee00a853048e43f6915bbfcc58184a4536) (nl 23588455 0x15f01a8b298a8f5234956f2b033666b822c86241d1f99fb89ddb516dbcec4a9feb7672d6e90a482639bf7d1d6 0x8a9a701990fdf241135a43ffd4dbeaba8857849f85d680308f92b22d7bc791f8b541eeadcbd86301ef30c836)))) (N 23785466 (N 23783744 (N 23589896 (nl 23589895 0x15f01a8b298a8f523492fe38245951dfff07eea65bce7f0cc505a920954a7d56fb7191844d434b7e46f8101d6 0x15c5a60835181c113f96d1efc66aa2fbf798ccb4d38f383ae6964826bbbecbd0a308aa151b08cf3b4884a4536) (nl 23783743 0x15e1af1e2ca8200a5e63a43153f98cf3ad3fd86cac538aea809278bdd7f4b77e5aa40a533223aad3a7bac929d 0x3c6a6217fa63f635748c712d2491db81c6893f2619617071c98012f9e11a09e1820643fb60105bb5a2cc24d6)) (N 23785088 (nl 23785087 0x3c74abe2f8650050765b8c52709aac7db4614aa37f732a651aacf1a61174c9af5929a9562ed8bb74d6b235b6 0x18dffb6c6382136a61a9644b57df9d28456c2cbb5a2b0b1707ccf75ef6718997168b4fb666d70dd9c22cc24d6) (nl 23785465 0x18e0a0091362240c11c6d5f4c3824e27b18730cdd87feb520274414b7f4b8ca8cf5a04bf4d8189ff12cb774ee 0x157243f69e8869c0d896992d8d55fd7abe707f1d3075404e9a585d85541c491b45a21a33c27fe3f6738988e70))) (N 23791046 (N 23785646 (nl 23785645 0x1572e8934e687a6288b3e12d2e618780f6585a0399779e93c1a9843669e5da213163df35365c8ebf7bfabef28 0x157243f69e8869c0d896992d8d561481d673889d640e4c082bab00072ba65eda5ec6dec8f79bf1481455581b0) (nl 23791045 0x1572e8934e687a6288b3e12d2e615cdc0791b223d20924a7ee3a51a31471da3fc58e0002f541ca14255601268 0x156042d86e59d7dc2f3bc2687729faef3b242c34a2a4f9fbdccce7128c1639df0ee3c726474165e78437e5894)) (N 23803904 (nl 23803903 0x155faeb1d01067c38b2075d324f7a13bb8ad8406750ce91498c6c76ec02a3f8c77b1b1bc01578b0c8fca520dc 0x299889e5d0a86fcd883a279edd6f5d588fae6b19d5208b2bfcafc7e229e2a2c154fd5eb5e9d60d414b933d2d6) (nl 23803987 0x299aca0a37642007129322c67bb4db72fa19a874cf0cfee21f67b8fbe308c01621a1bccddc88a1720b8cdfa86 0x25a3c9e7c65636ffe06aca877440b131a5421da000789ba3c6b2e4bab7b7a527bdcca051960f77a3e01c81430))))) (N 23847566 (N 23809946 (N 23804546 (N 23804366 (nl 23804365 0x25a60a0c2dc7fbb489bc8ca5ed820383398be056ce07641b9b37d023a07f6c17e242c1176f1e2d96365a3c74e 0x17ecec10b233a92c660958266297fba91d3956c23ff21e18c2fa03bafdc15f9e6f0adcce9b4ce161b0fec7196) (nl 23804545 0x17ef2c351a58aa9612e77443a8cea66159003aaca4ddee6de151b5f2a4e95d1c6b8da4c3579a9e0b1e7da1fc6 0x157243f69e8bf2ecb0379fe4c0f3603416309df30078ac8133ce9da19e300d718b22c21c260fd3025a39264d6)) (N 23805626 (nl 23805625 0x15bb01b3d6599f05ac83d8d3816b76dc67ff0153645575401c71e4981300c2baba39806f8dc73e4f0f5fe2400 0x17ecec10b2cc6118985a4185f8d9c7476a745d9679343f1c1434478538b2f9dfa3841955319dc0b99e54be9b0) (nl 23809945 0x17ef2c3519600dbb697d9f65e0d92ca74d6217b2796171a85de4891f8652014fe875566f24f82cd8209ca2580 0x156042d86e5d287549628f0a6cf62c3e5483325608a3e580917dd196452e5ed3bcc059e75b1d38e3c42b4785e))) (N 23846306 (N 23846210 (nl 23846209 0x15a7c7d25804dcffc90eea7451a29c6001e6d63bb5bb23a572f37fd8b6ae2961a48c2ad270298ba8718bb20dc 0x22289197932954bf3215f7ab5fea35b737f8994548afc9510a612198b449294b529f270b65c6ea52cbf620516) (nl 23846305 0x162d5df59ea72a0f3495178e56dbd0793b4587d2afad235c56b4809c04fdfcb205456978a3ec7c462c3c4536 0x28291a73fc2670a6479c8c263ec5df2e2f447b84ce26ef9e04afa894b2a1b4949a35133258f43e730433e056)) (N 23847554 (nl 23847553 0x1572e8935416834657afd4f414166ba5d022d5ec3399699dc611d6e5c927ecd83e468128ef003aba2238a4bd8 0x2660d5d9c124a6c903c2bbdd6474ec56083be8d5460724c4e387df969b6efb450c3c902074d69204e7745369e) (nl 23847565 0x274a024c67ebd3dded87dad17227a1d101583d958a6307f79b7628305b2c5c0e0a2a16129f0c15a0500e56b2e 0x2c615eb629677b50ea3328b401a04d28122cdc2520389df76e42adee99cfe39e881d1b1730cc9ef40bd88516)))) (N 23867714 (N 23851796 (N 23851706 (nl 23851705 0x17bf551202ed39bf57ccce8908fc975ffec5ee94c07b56aea3b57c52b4a0fc72b09cef4e33fdffe2b639ac536 0x156042d3620cabd5590745bada23890991053b85cdd96b03ead7e8ce201f5f526fbc8aec58e52da30f9cc72d4) (nl 23851795 0x155faeacc96fced6fee4021ba772b11676d1ebf66f1c96b5d490c58a4fbe0507d845415b963bd01860b45b37c 0x156042d3620cabd5590622165000a17180561af52c784b01430c62f91da5eb4b210e6217de81f8dc3725674d4)) (N 23866370 (nl 23866369 0x155faeacc95ec8aec38d480f4d395aea875d81e1c088783d307745f75eee40c0da2e4055676085b4fa44f2d7c 0x23009f3e691a79cf7b5dd32ca918da92a60ea5a9eeec1d43b0fef7ffeb7bf6a3d05015398aaabacacbf620516) (nl 23867713 0x2302df62d71bb0127cfed721e839603765f0a559506310e383922d174b198f20ae2f70fedfa8fdb3e6db23ea6 0x27bfec08dbec719fbb394b8055a1979a19aa9f3dd9a84d3edead977d72dc97a8eb64bbe205edbe58eaa8ee056))) (N 23870606 (N 23867726 (nl 23867725 0x27c22c2d49ba9b7a3024e3c8e569b5a57e429026875bcb9edcdef63e6afa51000eaa99244060f2c8778980186 0x17ecec10b2ca63f058234ddad51ec1a3e6b1db74201ce9f65134c89381130cc9435c7fd552f406ebb194be056) (nl 23870605 0x17ef2c352006b37a4e6654e9cf42648aaa8878f3ffb89ce77d047e0b5ac10eb0b1f8f70f9bf0219bc2510bea6 0x156042d362095b3c3ed60ea63e85edb9df1bd1c3b8270a0e8bdd96fb886b77c76997cf414dd28776ab6b3785e)) (N 23870696 (nl 23870695 0x15a7c7cd5150607c9ff0ce7863439ddb22a64b440050dfd12ead6998d840e7b224744c6b2b84974f5dc9a447c 0x156042d362095b3c3edf2bca8f9d2a7a6494d7e41db1becdeb1ea7620dd81dd37d7d9cbe0c12d018771a2a05e) (nl 23890765 0x15a7c7cd5150607c9ff0ce7863439ddb22a655b3f80ed21e4356b87f987b92a32029e512ade2c76ce707c3fbc 0x2a693f2c50f038bb0de5b046605449c8f9d411a886182d28353dfa1fbd3b74c56a7c61f7d1fbe008aed9ec1e)))))))) (N 24456505 (N 24171656 (N 24129709 (N 24107731 (N 24106303 (N 24088831 (N 24086143 (L 0x17c3e9ee7ab9b6f9f0a19e26dea30970b7f06778a32b1dce724b85476d662c7ff75b63da2c5432f6ae10c948c) (nl 24086144 0x3c2740984110b1e3dc75ba8eb8651149aa7da96767f2355bcecbba36955fe088ed785f4d97121a70ee843930 0x3c27c448cdc6c27dcdce52cf5a4272ab2bc4c499f2f888c09742de3543fe82d2e81b0a8168116d75536154e8)) (N 24089215 (nl 24088832 0x14a385123a5a818a461750eb2c43a3751fe6c132d8d07ea551071cdc061ead5e42779b1791a8e296d3e092d30 0x14a38d4d4325e293e52cda6f3661798b37fb32e60180e3db963f718c31dcc950c17a306251988b90862e648e8) (nl 24089216 0x1135cd9c7560d7e0bd045c239722dcce64b7f3a9cd1d4862b634d68b1f3750c81d1386e8adf3d0b97450eb370 0x1135d5d77e2c38ea5c19e5a7a140b2e47ccc655cf5cdad98fb6d2b3b4a7e7bb88d22935fb9feb761ba9ebcf28))) (N 24106765 (N 24106387 (nl 24106304 0x299d585f731d1357d71ce1af68d636e87e0b64c017668ea7bff40dbf65a33b56c24de4de5900c4de0b6e73930 0x299f9883da0dcff726f58b37a8ec3d1b35c7fa76e2cf060ee59aa07de87f059d77055d412dbd610ac1eea0756) (nl 24106388 0x25a89861690020855119c5d56492906afe10406d6146476c1f5d2a599885da289c7e801c89d6b93800c57ae1e 0x25aad885d071aba49e216609f996fd828cf3a87d680e637e2156bdfd8266d26aa9dd748dfcf5af10cefff6680)) (N 24106945 (nl 24106766 0x17f1ba8a54dd5648575b76f2f436282ce84a126651ed8f43a652d9f56ba02de4045e9bfd3b361a6d7450b9696 0x17f3faaebd025a86274c77517f7a252c1e730dd92aad4316a6e69e8f122937f14f2b09c20b0ca239379725596) (nl 24106946 0x157292277219da8f75523aa3e4d2130663bf20f249564ad5401168b8cea9a0ecd88e5429d98088eb3dfbe09d6 0x160354719bd9243656e2c905ce13a2a8ec33b6ba4b1dd57fdf8b3b8372bd653a70cefd6d1a40f75df307ada9e)))) (N 24109645 (N 24109285 (N 24108115 (nl 24107732 0x2959d41b5012ad589d763c4c3089db58f12d4aee1eaefa2f593a53c1fc9f791760496715c8c34cc87fa083370 0x295c143fb823552cd1cecefb4c400b2ec7bd89d5367a7dce5e2ae1a4ba71421388ada25871b926290cf094e80) (nl 24108116 0x13b976482780023ef7b76f7241890a9a769b909123cbda6b853450afbe158f4dbb95da26bc3f78d958cf7b370 0x13bbb66c8fa5067cc7ab0a6d7641614f7816463af12a09e518db8ebd9ca481fffbf96ca2d60de795e545c5d96)) (N 24109375 (nl 24109286 0x17f1ba8a55799b372330331fa98f3e32548b390b5020d07e024983b01b8d611f320851a898e0179d61a6b0eb0 0x17f3faaebc09bdab7de9f54c541c56f9414217392ff393df74427a5f1ee842be96ace31e62f763700e230dc00) (nl 24109376 0x17f1ba8a54e4704d8a56e7ced81354c2739420e52b72326954bcd5086bb89921a1c6221594b161eff34d1b51e 0x17f3faaebc09bdab7de2a273b7851870d600d6df277f8c654200542b97d121693ffed01a0d159e0c0874a2580))) (N 24112345 (N 24110997 (nl 24109646 0x157292277219da8f75523aa3e4d2130663bf210bff01af5e64cc413a0cdced8d628182236a3659a73dfc126b0 0x160354719bd9243656e2f2af98aae850ee95e01494df4641c07b7c5db0c80a86317f2ad8aba7775df307e2400) (nl 24110998 0x15e9c47f4a2863cb9a5931dd25a506c913b9f6112062407bd821e2a546c363fc3240a0f7d3d97e72543af73db 0xb08fb5d6b7620ce2ce7109a36cead0502a2365341189851e594da9dd80f79f3b19479c95214a2aeb81c1c71f508)) (N 24115045 (nl 24112346 0x1560910941e7831574f956fc71bdd643b5916c9a3f698eea470428e76f07e5506d18e7242ac68fc7877d39d5e 0x15f01a901d4f168d0b83c477db34783b3d49d30d5dd9d85d2edb60339db8a010e4c7965488d8cd753ae97d1d6) (nl 24115046 0x1560910941e4327c5ad2b4044688ea9c9e9486154e7d09d3768ac05ba230298f1a22dcd27a4dc8c0111d39d5e 0x15f01a901d4bc5f3f15d217fafff8c94264ce2b0e292e454166504670118d566ba8c26a87294983474f2fd1d6))))) (N 24151304 (N 24131066 (N 24129806 (N 24129710 (L 0x2228dfc866e8f55a7f78fde37c1ac3b90e553bc03cb4181c316ba8b47baf4bb2c799619b1e63a81e8f4812a16) (nl 24129805 0x11abcbed1f94dfdcf79b01d7542862a85f24ef09d413724be6eea672a1864e6c3eae873475cf5489f71d2036 0x282dfd8134cc58151f359d306aba5bc31e90f6867f3d68f2ac34d92139a61f3616c1b9be7cdacf2f39530556)) (N 24131054 (nl 24131053 0x15732230916f9dd8bc730c37563f6359cac54b1a22172587151f0e2f6beb0f01257b451e8a40877e5ee6b26d8 0x2661240a94af01692f5980d81bba583094c79d3263e5f94ba73c9bb965d65d58947616bf1a14fb10aac645b9e) (nl 24131065 0x2701e92bdffaaf3ac9b839527482bb72d4c43a3013b0c768323cb15585f244e7dd3b5bd455f6194c8cbc6462e 0x2c6641c36210ebeb996d407561323629b6bde26a3eb07e5e552234399069f1bc9e55ad0184b32fb040f7aa16))) (N 24135296 (N 24135206 (nl 24135205 0x17bf8eaf407b9778bb495fad900731de7235449d27f2723a4dd02ba0b6f4e6733b6b8cef22e9838ef2e7ba036 0x15609104359a93781e21dd82b07ffdd65188021844a32a9f04257bb81b97482a14dd9286f6e366ae9d1206434) (nl 24135295 0x155fe84a06c8e96963a7393b5c21da76fbd68351505cc366c982b8eba95903fd3e3e9bdfdf7bf19cd33f1c21c 0x15609104359a93781e20b9de265d163e40d8e16ded99ef5b31d227a65aea27935580d91de4b3a2a7e46016634)) (N 24149960 (nl 24149959 0x155fe84a06ed26682709d933d443f568faccd8059c44764b87060132e4cadda8620960abf979f7396ccfb3c1c 0x2c1e3d3666381d9027d0d28eaac09146e3fa5b93cb5306c3b9d1ce761fbb2029f718d167b37bb0c4f4812a16) (nl 24151303 0x162d5df59ea72a0f346b3e4ee77455f3f136f3cc958e7f054a0dd577d80a64fbb3d9532816577c462c2bcbd8 0x265ca3c1c58faeed699e29fd8ee3b51a9e4376879cea74b380ce6195f25916bc5b1eb79d48872e8751aa3ae1e)))) (N 24171374 (N 24170120 (N 24170030 (nl 24170029 0x274a024c67ebd3dded87dad17227a1d101583d958a6307e35257c78a540d670b8d7e5f7c4ed1d0382ee5dc0fe 0x2348f1fc2ecf4227246c8342173f2a3600e140914871506e1c11fe6e742d4b644a1e8b8cc6c1e4ae8f4812a16) (nl 24170119 0x234b32209d305d589d2481b7567dd147ad3e6bd6f9f3f5892ee31abac80d8b2f761c0397853914a7087b23ea6 0x1f5431fe2447c35e5acef0f7ca0e2748e5bcf11cc02b69fc4fd4d6bb1f9a6f36b19636b128bc48b42cb122f5e)) (N 24170306 (nl 24170305 0x1f5672229213b3a63a9c8d781fc5af0e216d3f4c26e24aba34e22c1dcf8652f4320482f99fa8fdb3e6db23ea6 0x176ab2020fcdf0b6604fcc518eca9601aaaa30058b01b15821717085446cabba20d9c8560cdb3e1a339530556) (nl 24171373 0x176cf2267d04b614a74de14c8e7a4a59f8070c14ea68897b1ae3c9065375600186ebb6e8a6dcfa6a3a5088230 0x27c4ba827e965b252bde800b7cfd6231d80f1168735d587b89a5dd7608972c3393d7782b928a7c24adfae0556))) (N 24171464 (N 24171386 (nl 24171385 0x27c6faa6ec6448962176ff9e2985c4dbd35e358716d9b4e1bf0999e827f0c19e5c85c82ec29479e6c294766e6 0x17f1ba8a55779e0ee2f93c7d3851fa86e54c15f9dddda7e4b3e1834f970f2b0a5c00a93df890c4b774e6b0556) (nl 24171463 0x17f3faaec2b060963fb870bf135e73c0ffa41e1d7acc0f4ceb6fac4b48c46dcaa723f70f9bf0219bc2510bea6 0x27c4ba827e965b252be843d6f8715985fc83a45e1e2903a76040db22a5e991282a2e8b6aed97c1e4f354cc11e)) (N 24171566 (nl 24171565 0x27c6faa6ec6448962176ff9e2985c4dbd35e358716d9b4df055eb484deebe7e2b1b189ff56150dec4e8105756 0x17f1ba8a5570fcdcaeab4fe5b78b0c98adc9a68a1eb20c786931d969f2dce65f1943a88c6d9291a6a40f7aa16) (nl 24171655 0x17f3fab53fb69a7780c1587f6b4d1df7b2bb3faa5dcfb0faf1350d8690ad61d61c27b2e5053bacfbc2dc39ea6 0x17302e4f8b34c344ac7cc3e1d28a611a7abb090e2a78783a920c1fb552a725c7f882004a976ffb6ff39530556)))))) (N 24432109 (N 24196045 (N 24177145 (N 24173095 (N 24173005 (L 0x173347f25a66f467e0d0b12682b321b8737d54402dab8049603b68c7ed467b53b4bf2ca62fb651b89a5088230) (nl 24173006 0x156091043593f245e9d3f0eb2fb930c57892f6f2cee9ee33d3bcfe6b032817731924dc056af6af5a6ebd29d5e 0x15f01a8b167662b36521071e9d75b156a377a376c88d0a0fbea5514e734d202e43f26350485c7307d4fe931d6)) (N 24175705 (nl 24173096 0x156091043593f245e9d2cd46a596492d67e3d62ec23897c1c5eedbdad61411e83ce7f5a54d6fb9fc5a318c55e 0x15f01a8b16cfe2d9273d011be7f33d6690d8b55a88fbfa7e56d7f728ce5605c4dbfb57dce3de35b7097f7d1d6) (nl 24175706 0x15609104359a93781e21dd82b0801eb3b0156965d7c8bb68f870d2eb95022423de60686fb6200bbb9cbd29d5e 0x15f01a8b16e075d6a9fc3bff40e493c9e72f3e805a5be0430af5ec3b057c15bbd60f335bf5daa207d4fe931d6))) (N 24193165 (N 24191815 (nl 24177146 0x15579072975bee8092a9e27f4218aabc0be43ac189c76194eb7bff6e396e434758580f3c6120536bf6a9625a8 0x15e1b29dac293727702c699f3d6b9908838923ec59f386f5ef066a61ef76e1299620975c2ae53a95217f6c6a6) (nl 24191816 0x17f1ba8f60bc401f03644b28e9e12a302f8ab696773553c046d868288a70d727da7ebd21102a5e893ee53ee9e 0x17f3faaed56b0d0ee09a7cf82ae4d81d5fc564a38eca112d579442c0b8bcc06816bf417e6648994460f3ca03e)) (N 24195865 (nl 24193166 0x2a6e22398995e2bdc7520e1c3322b2c3880c9d755064f271873adf3788f8f0108ad597e63616b0c4e3f9111e 0x17c8b8681d09e3f01fd35b167a4cf269f4419c60bb8e3aff586ad222e158ba4b1cc5e1166df1229c52a6fa596) (nl 24195866 0x17c0376e7a7014e6f70cb2d06ca79f5cd42f23790c053af3c0a5f221f8b1e0605c684587213bf6cc4d67e051e 0xb164eae5008a0bf632edb7135c157c8d1968078661f3267853e7a4cc0b43a0de356c757bc15f8575e97907fe)))) (N 24411685 (N 24410425 (N 24410047 (nl 24196046 0x1560910941e4327c5aab6b44ee8099adc5f85122bdeee94ac5e1d8dab2283eeecdf08fac4ccba2a6e3d18c55e 0x15f01a8b298a8f51c81d1a585eb61c1918b28f6b7026b9a1da94a24d4f672cdafbdf8eb9aed5a499c5f8fd1d6) (nl 24410048 0x18e9985fa8d5e29e81248ed14d37b63e467d0ffa5a3ccf771424192aae75466cbbf89cc9b374e13ca1fb5d158 0x18ea035f1b27995d8fa80ea777b67765139ca8b5a9bd5b36bc4dfb962a31634a5a2ea3bb1bf0c12cd2252e680)) (N 24411391 (nl 24410426 0xa24a9780962dd646284b9ff23c703bd136e50b9a9ffb6f6193e4da17b1c794d5da83f43ee1c6166968c9d37e 0xa2514777bb49423710839d54e45c4e3e08de974f98042b5c168300cf6d8962afbde463556984156c6b66bc1e) (nl 24411392 0xc40cb99201ec9cd7aefd2a80aa08cdb8b51c2789fa62da0702c772454dbbe61177855f71f655c55d7ebfb958 0xc4136989270808c8973527e351f4e0258715b33ef26b96011073c00118bf64b92cb3d616cf811767815cce80))) (N 24412045 (N 24411775 (nl 24411686 0x1602e972298e84a85854313b19cad33f4ad59937eeebff280d924b750ddbe77a61b38de7b4a46dfa383b3a6d8 0x160354719be03b6766d7b1114449946617f531f33e6c8ae7ae6d1050c9f54523d04e769cec1b3f6268650bc00) (nl 24411776 0xa24a9780962dd64627d90d051c74c51959e3c792913c4e42da88546f42297456889f114c564b158968ccf058 0xa2514777bb49423710110a67c460d7862bdd534789450a3ce834a22b03bf4eed724d9c9fcdb82c0c6b6a0580)) (N 24417445 (nl 24412046 0x1602e972298e84a85854313b19cac966a5da62f39a8a751766d674257846fa098b2312dff822b2d2257ff3ed8 0x160354719be03b6766d7b11144498aa0e62ccfde925f0a57c714acc4babb1d9715c1674e1a35c5a21f07e2400) (nl 24417446 0x15f0e853f926e7333626e63562bdb28408316521636897a0f99fa64ead8daa4eca7c573b7f1d6bc92ae653586 0x15f01a901d4f168d0b7bf4a1ded768bacae217250466d79ae1d71fabb53b318b09822391b8b6bba771037d1d6))))) (N 24453529 (N 24434725 (N 24433369 (N 24432205 (nl 24432110 0x23013ba01052c72fbe3005ea00c8cadeb8d1fea0a9a378ae12eb9247ede4417d075c0aea7f6584db2b2283846 0x2303529d52c6bba74c3936817d8b1585cd7bb380231af22d423aa44108d0070bbe777941a31cfafcb64c7def6) (nl 24432206 0x1722fba5f15c114280ef10467694f5d0360eecd0fb02a19c2480ff0e69d69ac56e3686020e754d56baa849d7e 0x172512a33237a27245ccd7506c2571c360297393673fd0e450f003da431dd8b8f44b2fb691afd3d91dfac7d76)) (N 24434713 (nl 24433370 0x23013ba00ff9f0c23481198a85d5d56826b5460a0a441be81d5937462d519326b65aab133c17b17d2583f66fe 0x2303529d52ca0c406653f80ee39d2444367ad93cf56c35c89917274ac794df746ec20486ccfff53f7041d2036) (nl 24434714 0x27c0886a8301634991c2dbb793161e301b799ad0b169a3b0e5f41a3519c3e55b0a5625213780f044b8b829886 0x27c29f67c4d71d579ad4e6c19c322961d10c69c216d6e30f49d1b9d14c0d7a29079e013d16cdea44f065de876))) (N 24437695 (N 24437605 (nl 24434726 0x17ed8872594d7b49afe99f0c2a1efb6e9954474098c33cbcfa11334548150ac9994e07476ab149cdfa4b5e6fe 0x17ef9f6f9aee2bc616a6f3267fd34a26730fc24940afd59d0b95c8382854ec5e107ffe6f22e9838ef2e7ba036) (nl 24437606 0x15a8e3c1fa7457ed89d1ef6c06ec619c9f0605d6dc273c1a836597d0efb2a201be3d91de534f935f8b074f534 0x155fe84a0693dfd7c1375781f6249a0d389c735d0b2cfe7698077c4ce66b54d042f7c0a12aff38738a2d87b3e)) (N 24452359 (nl 24437696 0x15a8e3c1fa7457ed89d04eca1d03a90c8730696ac8d200548dd8ebe6af8097360edc01e43ab9c018f1e857874 0x155fe84a06b8566be0e3ecc33a6ab6ab69e9f3de2117dd5a3ba2358f47ae1e71499f49d88f182dd6366471b3e) (nl 24452360 0x2349402d0247eeec19e57392ce33796dbc3ac2e7c0d7032f853e24bc83805875f3bac1d21cb6f36a9b7283846 0x234b6bbdda829d23714f7dd81b5b53ad6cfcf49a10a232f8db1133c70d86e057fbac7f6fbbcb5a802ec3c4536)))) (N 24454885 (N 24453805 (N 24453619 (nl 24453530 0x2349402d01e47cfb0953730db86882319cb7d8e7a4d968c337488b90ca3d87186a42e9f7c3afc55f4583f66fe 0x234b6bbddabebb12009484fee04fd3c492555041414e741df50db042a5c0c628d9d4cc33b3819f233393c4536) (nl 24453620 0x1f54802ef7d020d5dd1787a570751cc02e0d6d36201a6468a100e56be31bb2b54bd6dea010afc55f4583f66fe 0x1f56abbfcfa2115f9e13e398462e7558390932ac87746294b3c9214ffe255c12fc2a865725cd0c35629030536)) (N 24454873 (nl 24453806 0x176b0032e2b17291bcd5e430357d251140aa4b303b2441f6ddd49d7c3f5ef636c640df4cfb40aae1faa849d7e 0x176d2bc3ba9313ce0ac5376cb4e3c875d3837ebb781b906584c6ae1475b809ac7bce88fed4cc66482238a4bd8) (nl 24454874 0x27c508b35220b5c5577e32921fecc5c61bc0637e086610b596631172abc1dde5e60ba2af8266380d5eb723086 0x27c7344429f2a64f84eaa2efa9f32db687df2f9d4a79cd98331d335323e007f21afe995bdae26698b3b7d0d76))) (N 24455065 (N 24454963 (nl 24454886 0x17f208bb2901f8af0e7e149447c178d19fb8c49216494ff2bd26e409b58daee73de48f7804aa707adbf9c9d7e 0x17f4344c003ebe4fa32c141093cbdc9bb42525126d6513d5a38aabe0cea7229bec01773633fdffe2b639ac536) (nl 24454964 0x27c508b35220b5c5577e32921fecc5c61bc0637e086610b59663116efe7094802a7341340047287b8597b6b06 0x27c7344429f2a64f84f466bb2567250aac53c293cbf5703743d4be885b0ce373036eee5ae41973e155b81b3fe)) (N 24455155 (nl 24455066 0x17f208bb28fb577cda3027fcc6fa8ae3683655f31899e1d249b382b26f407d6c1b92df817176b2599efee6846 0x17f4344c0037a9f2b65400b2f6313eb5a6f6075d0a51410a62507911eec612903975ef4e33fdffe2b639ac536) (nl 24455156 0x1734fcc92dde70609dc1d4b92c8aac4e5c3299c1e77ba0c2f63982a86dad397f82eb6690be179bd3baa849d7e 0x172eb315f54ba50552fbfc6e3a78cebd61e4612e5b211c976a6617087a72595eef3419525a2a03ea8238a4bd8))))))) (N 25084249 (N 24499796 (N 24475406 (N 24460646 (N 24456596 (N 24456506 (L 0x15f0e84eed089c5eccd58b48e6fd045d2a6ef08fde27a609208b28e345989abec709701e9764ead0cfb643586) (nl 24456595 0x155faeacc905bbb3ba0538a39b03d232feaac4c7b5c02cc5dd0831b0617e1310d0b7ecf6947a60574d7f7a03e 0x15f0e84eed089c5eccd3eaa6fd144bcd1299540a152a4f14ef83ae7a98ffaafefa004c63e440547e88c015d86)) (N 24459206 (nl 24459205 0x155faeacc95f3bd97c2132a0e5815e42ec0bd6ab762f1d34753ad78abc86f8a768b2af77a46326f9f9b66403e 0x15f0e84eed0f3d9101113d97c59578ca56ff4d1dfce6d1f631db838d7c42b54aab16e05926da19d0cfb643586) (nl 24460645 0x155faeacc96fced6fee4021ba772b11676d1ebf843ad0018284579b97f1ede21cc2d043d392cf61d605f7a03e 0x15e367747fb1461dafefd2aed7574fcad971d5534732f303d0ceb0e87ace948f34e3b96df79438e88530325a8))) (N 24475208 (N 24475118 (nl 24475117 0x1556153901623d43b662b6f97f15c91b33d7ea66c23a1c117bd47904ca956f57426498647dcfffc305be0c6a6 0x26f17b554c5fcf18e7d3f2d141fc5edcc6dc0f87f51ecc49249116313b990f1b177bb82c1494d1e7273261d7e) (nl 24475207 0x279bb860356c70a7834eb77dc2016a1ec97b6531e9e18fbfa556052c8812a398db26765f261be6f8309776f30 0x279c86240b028075a81f04750ac2090b52c688792e91d115a409e80d5ed1afe00262bdd9393747b51a6c1eb06)) (N 24475226 (nl 24475225 0x279bb8603568e6790cddcbe93579f17b7b6303c92712d3335c99a767ae324cbe6b6cbfa0dcd9ba01b921bf756 0xb403b6302162cb1cb4a0185819d4863ee8cdc00c13cac23d3e361df15bd7292a5815b6e72ee372bf8f9de6fe) (nl 24475405 0x17c8b8680ab94a9ac3d5763fae61ead801ab4fa8271d09baaf99ab243553e879de6d9eaee1b9f7a5c25088230 0x1734fcc92dde70609dc1d4b92c8aac4e5c3299c1e77ba0c2f63982a86dad397f82eb6690be179bd3baa849d7e)))) (N 24495566 (N 24480896 (N 24478106 (nl 24478105 0x173347f25a66f467e0d0b12682b321b8737d54402dab8049603b68c7ed467b53b4bf2ca62fb651b89a5088230 0x15f0e84eec697fa9e5875d14d456b607f63435c7094139fe0ec61fda1d3f4bb37415a5747a006c49b0712b586) (nl 24480895 0x15f01a8b16cfe2d9273d011be7f33d6690d8ac87c049ad4d7f99ba1b4f3a7eb299ab6018e6add3c17dcfe51d6 0x15e367747fb1461dafefd2aed7574fcad971d553472fc3e112e91c4744df5d044bf9b1d84ff3dd923230325a8)) (N 24495476 (nl 24495475 0x15e1b29dac293727702c699f3d6b9908838923ec59f057d325976d4a4ac7518323ccd2a8abdc905f217f6c6a6 0x17f208c034e2d429b5352da72d588f2334597da69d1e3cacc73a7bd581a0d7a9e98c72b0e14921003f8e586c6) (nl 24495565 0x17c8b8681d73f71364b78278c5e84f3461cc962e3b1b0b9c75cfa2815a9e687e783c417e6648994460fb83866 0x17f208c0344da9401c5be2565bdca5b353626580786f9e9819adcd2dd1cc0fac1de460a769b6e79b5aae586c6))) (N 24498266 (N 24496826 (nl 24496825 0x17c8b8681d73f71364b78278c5e84f3461cc962e3b1b0b9c75cfa2815a9e687e783c417e6648994460fb83866 0x17c98630ec9c4a063f4c95e7d1dd1fe561d118fb884c602afa2e3e166b96895daead2c81e4802d834ee8aa946) (nl 24498265 0x17c8b8681d09e3f08c5014d17cc195c13eb1ca07d49b06f07b990c5ac90f9dd4602c62f7c5a1341cce124c596 0xb20b96a64e7bfdb30fa1997449ee8fee6d76e49ca9ebd0e1abe35b98196e764aaa23a00c65a28e023f949146)) (N 24498446 (nl 24498445 0xb1feba1954b67fa2f87c822ab94535162de91f6f12f30fa400c0bd5e8f8eee5bb352cb74b06c6152178d2d96 0x15f0e853f926e7333607c09f9c40fc65a6c13ecbbfd07384c0e870fd3269e1b3b10d3f6622d1c017f16015d86) (nl 24499795 0x15f01a8b298a8f5234956f2b033666b822c863dd2c7824a8d49e9adef7187a62b2dab575d92d310b16bf7d1d6 0x15f0e853f923969a1be0ca53dbdd856e8afffbbab1069df7e691937c19b4cc71bb725016c4be1c791f6015d86))))) (N 24781855 (N 24762949 (N 24757549 (N 24501146 (L 0x15f01a8b298a8f5234956f2b033666b822c863dd2c7824a8d49e9adef7187a62bf51220ecc09a8c3c5f8fd1d6) (nl 24501148 0x15e1b29da9fe7bac7b49603475c6167fb07ced6653acf0e9d94992840fba6b853c0b4a533223aad3a7bac929d 0xb08fca17ff0618acf90813bc50c75fb3a042532799e693f5d7347e30bc23696ea2548a4d2f58ac8e26526bcab00)) (N 24758809 (nl 24757550 0x2228919e160e68892554d817376ba5df3c649d7bd004ff5e221b1dc425b6f3836088e67335232575ec27660a6 0x222a20cd40f8b4047407da8af29b3567d0361f53fbbfcbada88bb73626b153a3f193a4ad1df6bd559c3962d26) (nl 24758810 0x2c615f1e4768e8ae5cbb98e85231a2d56966d4d8cf73c52e1780cecf960e5e27e05fbeaa92a7b42c06f336e6 0x2c7a5210efd681523ede097022898437f7ebc42d1fa333ad528cce389ac2fe4187f4510dd384078120131536))) (N 24778969 (N 24762955 (nl 24762950 0x21fb8ec5ffa955f9f5c10b1aaf17c0996cc504f07fb247132b069106817075c9aeab162ad6fb738c0494dd3e0 0x21fede86896a831cc0338b6a7b3111495e44a48def8960edc0e364fffde7749c35ada0a4224df266b1895a889) (nl 24762956 0x156042d9e4ef515128050532be7c46eec81e2e96a3f8a5cb9684a7019e405ff6b55a0ef5c79da4d11160af000 0x155faeb346a5e13883ec29904b26e138e8f75dcaf03c50223ae83bc44d4decd6aa2067833a1abc0a2fdfbf4a9)) (N 24781849 (nl 24778970 0x2c615f1e4a929ce63f034ee3d8cfde7782d82af7ac7ccf96ebc6e5a0cc0d7e27ad45be0c87c450214df336e6 0x7047e3fa20b700006811c141ebe27b9024ba2ff331a55e5fca46cc726aafc1896fd54269b5702ef12a290ea6) (nl 24781850 0x21fb8ec5ffaca6930fe7d7bca4e3f1e886240b11e5ade1bb8a53b9583ce48f1462e39290e4a3b63d856a51036 0x228a7beb3434cd99941c16d9e84cf0a7c2924b051304ab4fdc744e55de1501d0cc0bd21dfbba1f179f4abd09d)))) (N 25081549 (N 24802009 (N 24799213 (nl 24781856 0x156042d9e4f2a1ea422960e1d56b6365bdbcd32ca4e2094736909f20dd8e2cad3abeb54581617cad08fb3785e 0x15a7c7d3ce9a5674c1e1f10a14466eca9f6f8883abd36739b6d6a24da2126a939a450872b9fdaf5638c121cbd) (nl 24799214 0x27bfec0f5ef7c093b9940e75949ecfac4418ec708b2ae2342d072b1f2923dd70c880e76e7d556299b988b1b26 0x27c22c3411dcc764c0ef21182ba59e157e038af5fb7a968b91f83f70b7be7d4da608662bbdc23badd307a4a26)) (N 24802015 (nl 24802010 0x2a693f43ba47d00a97a7441925d6e24e583e7e8a0a58755853fd31e6c121aacb20c55021b29a6fea1bf7e01e 0x6e2d8ec7abe623825c7958682eb5a0ba72ea43811f6964fdcab1d0a5c581082ad6e72359138b982ce4ab1cbd) (nl 24802016 0x2a693f43ba47d00a97a7441925d6e24e583e4e556f255b28955a8002203e1dd64aa8ac1258a116568fd9ec1e 0x17c3e9f53033b25da4522afc65899902345e73bea688746c86c22f3f4d7ce18d9a391adb8f8fa6e1b50121cbd))) (N 25082809 (N 25082629 (nl 25081550 0x2228dfcee999a57446d3deeffb98f4cf3b92df87bb49ddcb987eaf77eb6c663152b9add82936cf69991dd85a6 0x22ba8cab8dff08a337d57a9a1a043bc20e8439ab3c125f3ace7a3127659ac6107db921981c4da0412e72bbebe) (nl 25082630 0x2c66422b833846e8f86fce04254870d1c3d79919def0b4914777e0c43dde5d8096793263cfffa34f83125be6 0xb4190fb71a7e52f13e3752b3ed3f4dd1038dc87925b33eeaf585621c680640381c7f5410946cfff3b4a90ea6)) (N 25082901 (nl 25082810 0x2c66422b801cb76074ac32e56d1f6cb2ead351e3ed414eff1cc586c71f565d33bb6b027e376c0d0135125be6 0xb4190fb71762c368b93608ec73a3289ffe0e643c213e955ab28101829faafd33c0da20deb3dcfff3b4a90ea6) (nl 25082902 0x22a0bf95fed8cbdf1652d06dbd224b07f8b1ae09dcf21b95892245b00266c62556b4dcf16c7c4d8e3fb5a567d 0xaa99cdb518969978f346cafe76d656ab5cdca1bf1e015f77dfa0a97762f35f6e8e05519d80deb9f0cdc743dce56)))))) (N 25406618 (N 25104409 (N 25088395 (N 25084256 (N 25084250 (L 0x22005d3fa25653af0139f68936821e4709be0f1874653ef72f4fd63cca11ee4726a707a633f3d7de68bc43536) (nl 25084255 0x2246f7a71129af89b94aa76bac9b9c9ef8f8604c6f189484fa0b84ee1a60306f3cf26816bbba586d09ab60ea6 0x1560910ab87cfc8a6dc028d3da32ec8b61ccc19f2ce05634ed23a6e68c493a79c00b572db2a89e4dec4d29d5e)) (N 25088305 (nl 25086949 0x15f01a9193e49002044a964f4386e269aa5ca553b5e74713bdca614baa45148fe4d71e67c9a6bbe750fe931d6 0x22005d3fa2530315e71353910b4d329ff2c128938378b9e05ed66db0fd3a3285d3b0fd54837b10d6f25c43536) (nl 25088306 0x17302e560e172c56fc254ffbd3469b8c4ba02a786f3dbf7e05c65d8dd2f22d5f1a0852c14c906a21d0412af76 0x173344795a14b2f11e3bea1008ced942e8520df87bd07a6c6c6a715f898933adc5d241b8f4a8b0d957e0488e6))) (N 25103053 (N 25102873 (nl 25088396 0x15579072952b0be4f4b3fce2c31e35e2ccc0dd6ec3f5b5d32623f4068525e15299b068a8cfeb2d38cda462536 0x15e1af1e270970576a83f044bfe8d998a9c13171201836e1898c63f9b16028d81531095dd2d1be44be31806a6) (nl 25102874 0x27c4ba8901a16dafaae62b2d7ea290af72db227a6fca638977d31cb74e775c57fb12b33d5d6a088cbca014026 0x27c6faadb41be88a6ea8e713be04cbcd706218276d948ea3aed37ad2a30b433478d3222006fd1f149e1760d3e)) (N 25103060 (nl 25103054 0x2781363e5afe8afcb443909e59be91f124d9938e7e024a48e744f3aab51e28932db93f0a7e420d8c28709479e 0x2783766991461349d8aed0457d713b78574b5c0efd3c53b7a4b0bb60acba6f296d1a13af5686e82c9e1760d3e) (nl 25103061 0xb4190fbbc92971346804630e87bef01ab120bc95352bc6858bdca9fba024a7e5ccb34e88c097a72b21727516 0xb2c58c910b6be91aad0fcaaf713f96ba92e63c31e297c253d4fb09d0e30258c16b95148cef75329b5df6ef26)))) (N 25107296 (N 25107109 (N 25104415 (nl 25104410 0x2a6e2250f2ed7a0d5113a1eef8a8bef34bc1b0c7aafc5b5ddd9659777a1b386114c44bd9f4baf7185117051e 0xb1feba84a5e6195a9940456f2b6f8fe10463ff56bba8d82b79f88f8847378b26c3855faf33a0d6aacab28d96) (nl 25104416 0x2a6e2250f2ed7a0d5113a1eef8a8bef34bc0e6511f25ba2ef01e3b1da32c4ec827443e6233c19d84c4f9111e 0x17c8b86ed2a816aa50c0b9735436201c330adc31ca1bc00ce405f3a6ab52d2d68fc4d122623fd020e140fa596)) (N 25107206 (nl 25107205 0x2a261dc3f1397b14bc654bede0c00da2eb69da7f90e0c90364462b52c6d35c8e26c9fb7ea07f6e838417051e 0x1560910ab879abf1534784821ad8c3361bdeebb04415f0bf83157c81f928c59655c6a1cc792db943ff2d29d5e) (nl 25107295 0x15f01a91decf41e636ee7eb7ee21c3de60242401ba95fc49950a14a43d0bba2a267f2a32cb8b7366813e931d6 0x156091043369f99e566fd6a740f4f70b0d50aab01e55753eb3a40a51fea657b7f7e290651ad11a8f6d108c55e))) (N 25389350 (N 25386470 (nl 25386469 0x15f01a8b14a4de9c5cb993393e1c2c37f54b631cb237b8019a9042236cdd77c33d68a416f96896f82bc9515d6 0xb403b6985202087d5762cd1a7037db14ee42f2399055bdc2e3fd13e401fc43678d7c734cced4e5bdb1af0ace) (nl 25389349 0xb4190fb7210ca42dbea9d43d52917173a90f1c73627b1b7f9294e5a0b7596b62dba3de788b91613aee83f3be 0x228c34418a766550fcac2ee79a88ab337ed1933ee13cf1f77dfb16af06f29d997fd84cd7c9e15287e015f2936)) (N 25392056 (nl 25392055 0x228a7beb33ff84ca4f3cee63f0d21d739fa7607c8601194717b4db43420083804bf83a945fc74f17cfbdb02a6 0x1734fccfb08b9377cbab2a93b285670c895481cb08ef2696d6a36062d0f47bc71b4d89138a530d6871028af76) (nl 25406617 0x173344795a14b2f11e3bea1008ced942e8520df87bd095fcd706b3233955954c63467f2c669763cee02a488e6 0x27c508b9d59648c1d476ad90286349094f502151e88726b13b8828860a2f6675647b967d225d83535826e490e))))) (N 25410956 (N 25408076 (N 25406721 (N 25406714 (nl 25406713 0x26f2d0ee06b19a870daeed793de7fef0948bea309bedfb5b4acd1b3612abec46925230b6f6e585f4b3307e826 0x27c508b9d59648c1d476a1106b9c2f0e806a14a5e716d1e54df7267946f0fcca404fecb4a2c35a9ef827e8486) (nl 25406720 0x279bb866fc8f5e8536571c368646e83c529e59b1b1f82e97b0326672d4e5214977ab8252712a850053307e826 0xb4190fbbcfd23098a18c8abb251f190c4b76578a5f55393d5484251f06cb5e652c9d79bcc35039c601c63bd6)) (N 25408070 (nl 25408069 0xb2c58c911214a87ee697f25c0e9fbfac2d3bd7270cc1350b9da284f449a90f40d4ccaddcf06af5be5dabe7e6 0xb20b96bdb19c75f19046878e267c498abc6bdc50fdf9f9f5139e6ea956193d693de4313abbbc74e25b2d9146) (nl 25408075 0xb1feba849faefa4980bc45de35bffdf845e199e2dbb1a35736aeeb003a7d8c0e038e88a12059230504915d96 0x17c986326331c37b37e8af24fe12d48d6009f5b2b7ad418d6221fc45c1784081d26c1f5fd622f8500818aa946))) (N 25409606 (N 25409510 (nl 25409509 0x17c8b86ed244a4b93f38797a44db26fda722b5404a2ba938a0a283f2a34a60eb5b9e6815e03a8e5f59eb4f596 0xb20b96bdb7d3950299632d470d45a2652a8dcb8a7b2d24cac7828ddf2e76046b4f0da04feb301f95ad2d9146) (nl 25409605 0xb1feba84a5e6195a89c17c15276e73320c733c1d1278238b62f5e97243f8f9a1e917331cad77b9534226dd96 0x15f0e8556fbc60a82ea3d9dcc87679d2fea57182b86c4fe00f819d155dcb7f5a1646907df910ac90081643586)) (N 25409696 (nl 25409695 0x15f01a91decf41e635f3a4320f3ecc4345be31104aeab78b4e0224c23f9d9fc39f78d9340328429f59e8e81d6 0x15f0e84eeadea3b7397176f3931ca895a68bdfa15fd6ac2f8acee362bdf226ca288148b0ec5ecebf31bb15d86) (nl 25410955 0x15f01a8b14a5275e3259f7b1204dba69c6e81add4cb43f5a324cb1475179b7436b2da208fac9c02a1949111d6 0x15f0e8556fb9100f147ce391081302dbe2e437aef20c45be7df8dd689fa86da4e581b85b355c42561af643586)))) (N 25713265 (N 25710463 (N 25412307 (nl 25412306 0x15f01a91decf41e635f446aea5598f1f4f09d1f28c80b8347bccb08ee564036ed77f235302e3bb11e742101d6 0x17334472dade3d84461651b4e79c4e9a42c27a185b9bad1d149ad993ed332c3a8ae2a938b0cc6a78579c140bd) (nl 25412396 0xaa810ef4d2ec08a50360a3905b99752c35aaac0bcfecede171de49950e9ce1f68d2fc27d65b7c0e56e33998c8a6 0x15e1af1e2ca8200a5e63a43153f98cf3ad3b90e7181635114a32034d1135fdff041766d1f80b0d27828cdd29d)) (N 25711813 (nl 25710464 0x27c508b35696b42085e1705568c53e4ea4b732d362a4e62fc87012fc1886b8e7f029e8e1d9ebc35625fc6b9f6 0x27c6faa6ea9c0077e97c56b2e6aa52aa460318d9a2569e7c2cf2ada9bf40a24cd8fd075fa148f8534510be826) (nl 25711814 0x279c862ad83a70829178267d6f0a8a3c2fb3dfb3937e66b783343f650a6816a2b3a95bc88666e9072a17dbb06 0x279bb866fc629fdc66cd34e9eb24407670185be724c03f5f80a4f4ebba9c1028b6123b7473f4e808c34a2b756))) (N 25714705 (N 25714615 (nl 25713266 0xb20b96c2667eb345c8bc9431a65b2a57ebd7538c6fafb965eb37d3511998ea66848bda3534857e04c4949146 0xb1feba84a901a8e31e0d7af967f68dfbf21f16c583cd43e5c2432bbc1cd882c6ab19d4f40d656e1e57b98d96) (nl 25714616 0xb17b8da8829463cd115ebdef5acc87bcb942a67583ab0277e077c525b77daca3da1ab877753e9b84c494051e 0xb164eb5053cc0564f3d7056033ba6bb20d5755c46949ace950abb2c445c8b026bb55711260b1349e57b907fe)) (N 25714795 (nl 25714706 0x15f0e855baa7128c6199704b72080da41fbfa7ce29543f3350e3056dfdc86406d71614cacd9af6090c5643586 0x15f01a91decf41e636ee7eb7ee21c3de60242401ba9617db4e53baf4adfc5d8cd97ef476bb28f50aa588931d6) (nl 25714796 0x15f0e84ef07cc1e6816b9a58e0d252db71476da3799b151755705afacca475d102cf2e49482521a2269b15d86 0x15f01a8b14a4de9c5cb993393e1c2c37f54b631cb237d39353d9e874dcd36ad25eb30e5267fa45fa9200d15d6))))))))

set_option maxRecDepth 200000 in
private def T_R2_S2 : WTree := N 125128194 (N 76415372 (N 63787471 (N 43618478 (N 37178979 (N 21618879 (N 21618873 (N 21618871 (L 0x138f7754c1261e6aba8c03f48a0978e40b78cb101786070d08c0807e6e40405a9b9d4164352f92f9657df808e) (nl 21618872 0x183ac0925235f60f15c620240da7b077b1f4426c097f2cf9d12e600e03db1f1526433cc259a2882f82a68f722 0x3059848a5b855adb7f09e25466cd6875093367e0c2039cade82d59524742723d75e19a8e58fb5cc07d44f997c)) (N 21618877 (nl 21618876 0xa2c9b8d080e3a3b95ac4c2d7fba0fb9f28fb615793188336a8d0739519e5864658a588a4cf81acda3179b0db2 0x14d5956387c1fc0a8e8bb72e6036193671b99881766c4cf2135974e019780a660f6a4e659a5a3d1aab6a0b211) (nl 21618878 0x161b1c3e5468ca8793df503427fa83d5a5c383bda6e81f59c9c6f7daf1a9d030abe437824a93fd17bfda80477 0x3084ba6fbecad2759cc6b2d9100311216290df96afe046b865cc258f0fb4ebfdba999cefb64cfd61c39986279))) (N 37178973 (N 37178971 (nl 37178970 0xa2f344c6db064e27a886172df1b7ef3361e9eed1526d2b1bea6f86cad621b5e169e832a8fe2b513206c6fafa7 0x176d0c7cf6da85164cbaa348dc2c0030314d63810936bd13065de7d340aac911667398ff197eaf5d31ccd33c) (nl 37178972 0x9e7ab9a82825b2d049ae5aeee3c588d58b2b9c11c4f7ed14f22f29689fc722e7a6df4e126451f20016cbce8a 0x15c6e284b6958f0ea0c977bb0771cf4869333d90e70395b4720ea840fe15d2832492075fd9992099c82f9d69c)) (N 37178977 (nl 37178976 0x165c4aba520c727d28887c9329f3c369624c2cd5ce2d7c1a4cb63473081deb1b0310f2861e438f0ce86ccb73c 0x1775cb364ec0fdf8e8eb60dd16d523a905a6e9110c58693ad37b68da4cec170ab18b4949218ee5b1c44ea864) (nl 37178978 0x9e7e9554476644440e460474f2710aac7933ae6ddebe50effe9b00c5ad45468cf1c6e0e3d093973d09cdbe6a 0x15c635acfdea86401caed917d0b639c77246983d2a35db653387d40e586f085813cbfa11eb5705a676f0d5bc4)))) (N 38272478 (N 38272472 (N 38272470 (L 0x165a4433280afc8a9b0bd4b9dae0b495e4b1eb065c0a6e1ab93845c9aee2da9ebfb7e343300192885c28b6c64) (nl 38272471 0x6f99ee85352094f1cb53f59b0719122f3c987288f2f9cddc03ed6ec647dd10aceada4a984722085492c7ecb 0x2f8009dc8e7527af495458def461611b17f3de0b2c735ee0b6f2afcbeb98b32d2b0c4391c966c628a5856d40)) (N 38272476 (nl 38272473 0x687b6e932c7067a46652cc462c8d91de30e9ce4e11c5516626fa295708dd8837ddcc4c5b86e562af3e352048 0x6b587efd0e26a071674ac2cac9fead4f01d0a45add226df0e59dea5c539dd0aaf10a976a75e5058de28b3784) (nl 38272477 0x3b8484e1ff0cfd44e4e6985bad3b4035199ab255ee8be0da507c43d05e226ad8075b60bc2d3ea1e667ef9941d 0x3cca0bbccbb1fb26695957556c373c069eb5e7536c632eb1cc2113c11af99cabeb7e53172c4cac58892c869c1))) (N 43618472 (N 43618470 (nl 38272479 0x68e86cdc52a42429b3126ce0a1b5dcf99dc42e00e9f842d8079276361914e2d3d669ad8fdf68a5733bf2fdf1 0x79035f5ef8927246d699afc50f3882e3c81942f768f144d2e631e14021ee47901bdffc498f1338c6c329024cb) (nl 43618471 0xb33c6c97e80925b6bbdb5268732bfea3d487707ca3c7fb37c78f813393b82eb57282614ca59410bd7fc93e5358 0x242ea9779c5f17f6c365ea7e1e20097ef57a70d7267a7327b22657683348b7a35569543b8a3e1393323a8c13d2)) (N 43618476 (nl 43618473 0x792662dfe4b154d3ce65050903c2ab2a185f1cb15befe9da9f160c1777474667e33dac6d4455f5139cc69e532 0x6b4f9f40919c2f30b0aae566b4b914e79f6dd2d0c775010ea1f5e9b727451761e9f27254a82ab68c0fad6d60) (nl 43618477 0xb33c77c79d14e09072bf810c7f8d7ba4986f8e1999ffa58c204b43b10f085766b2cebd2973badbfae1d909ca88 0x242eb4a7516ad2930e2bec5dc7c8e90f35d5ec425cb206eab61affc61cebd342c835094c687418e096415a7e6a))))) (N 47133871 (N 45319471 (N 45311371 (N 43618479 (L 0x7925a690ad2a537ab1415e56aba54c2a51246e9c1a292b68ee159dc8e2c3a95191469af51e9ffbdb77d88ab3a) (nl 45311370 0x19c7907db4e0c92957545c0bee33a37c126393743201593d515d5a521955d49bc3d7c8aaa0194ed684998a7f8 0x8cba1d038d9b4631a74fa7673da989cf237aeba00c3635ce29acfae371464b0ad3cc99a75bbbfc669b85ee4b244)) (N 45311373 (nl 45311372 0x81530c570f1d4eddb2acb5cd8f24a0b0b6e2f7a65feb4a6b5385d688db778a5dc68af1a369665da4e49c1a0a52 0x21f48a406e74cd4d1ad186dbac94be53895314902cfc23c8d94caac445ade57b63c388b50828d225a61da6e272) (nl 45319470 0xa1b399ea5d2312afb8757fd83ae8a4755b44823185df947398ed82d1f942a81ac209f41f69f9ad45cf5dd9a44 0xb33c838c8fbb89d62a547b1df2ae77dfc2e71d99f15697512db5337054fa962c67eafae4faa01ea0a2306fb258))) (N 45319477 (N 45319473 (nl 45319472 0x242ec06c44117c1631df13339da1c9cfa93a111ffbc0d1e8201d2a5016695e40c83e79e44806c24bb34f8c13d2 0x792662dfddd357e15a25b303bc883b5dcaacd2a4ac1cd23185eb43bcd17173c169a1fa2bfa7dfa676e26ee272) (nl 45319476 0x6b4f9f40ff7bfe57fe6efa1f29d420f6320af7e7d88661403608472e49a1aaff3d83105ecfef530925cd7f30 0xb33c61c9e06a4c4bd5a792c50a4dc2b0363fc7b5d7c319564fc8ff2640ea919384f65f911eaece17bf71d86b88)) (N 45319479 (nl 45319478 0x242e9ea994c03e4e7113fe165289e9060e4632b312bdb80dddc79a902cefce491cf01fa3aaab6a28152c5a7e6a 0x7925a690ba46b8cad14fcb657abe0b8a8cf1cd8d9bfe3af95a2190a43d278eccfa642fc025b14089525b516e2) (nl 47133870 0x19c7907da7c463d936a8ffb6df03a331d4252117988929aecb5ef0bcc8d7088649dcbfbbb807be3e81960b518 0x138e083f05cf749f53c38c759692b6c0ac3233d052540da515402ff8f4703c0fb683fc194cbbc2bb2e74605a2)))) (N 50900371 (N 47133877 (N 47133873 (nl 47133872 0x183a8622609343ab6c607db030fd5b11fdfc08295595b4713017fbeff89bb9de165775f1354a4245114bc8f0e 0x30594a1a69e2ab58e70e58f0fabe798b248c562ded90e14758ba99f9afba008ec96cc32225ad882fe55ace7fc) (nl 47133876 0xa2c849bac57c1214550256bd5c9b2cebc18585267f13dc6a536d116424b74b210dac011423ec563f898f85c32 0x14d4264dcc6b523f27c33faf6cd32ce4264162a76aecc4f4530c6c15157edfae3273bfa8e0f7eb8969461de05)) (N 47133879 (nl 47133878 0x1619ad28990248bd4b3ed0df6fe4549f3cd8d20d29787358ff09b96ec472c839c25a88910f6a79c76ea3f0241 0x306f0a125f575e4051770bd3240fa9d3d5c66d081d56dcc543494f464fe6adf583fe319a6978f6e94ed6d03e1) (nl 50900370 0xa2f344fb880b629d313b94485c8294396a0672a5635cd5ee1de84018a1cc8c563e410225114ff80c16b60fd13 0x14d4fb4e1765fb2dba2ce210431c83fbd60c1123e6a0106a2465ff70cd5af0a144845ced41f46a2daa0c04730))) (N 50900377 (N 50900373 (nl 50900372 0x161a8228e40ccbc9d9cea88078b8de3d264fc063e93c7af69e9d5a04acacab758ebd134ce4a45cd788208e8ec 0x3084ab3e82d3c270b1ecee174ea714facbadb9b0d1a18fdaa3bfa5e3be0bc6c42a3a00652c8dc4d4f6a5f4848) (nl 50900376 0x116d3969b9a290e2e32d93fcc7c387f920f2f48767f5d6e7d2f648e376764ef3b589af574b1c7bca80525d8548 0x14d5959834f3aad780276ca4839acdb8c2af58cb525518d401d39f881edd850e658f5a4aeb534df2992b667c5)) (N 50900379 (nl 50900378 0x161b1c73018aa155a3a2fdd486abf573d9461395157d790460e9342b3628652cfdc185bbfa0723e9c68c59c55 0x3084baa46bcfe5406c3eceb36c31afeac78f6daa86e8248cb6df30f96f57863f0b7f35fb54c5f60131b413c85) (nl 63787470 0xa2f344fb880b6447ea790bdff2e1b990b1df92c1073ae09a3d081ab3ab177d6cd735e0bb7f795abe217b00667 0x6f9a23323a350a7a80de72686ca7cadb847aa385dd421b8b70a184a5a8c785631b167294a1d488b5aa755b3)))))) (N 72648873 (N 72527370 (N 69133470 (N 63787476 (N 63787472 (L 0x2f7ff9694ede9ece810423bd232eb32b77c10e8ec4d87f9ddcabc20ff11969c367a2ab77ffab0aacb6c70570) (nl 63787473 0x687b8250e53dfa77bc97d9eab81b922dca00664eae4f32d5e2ccea476f45d98a73dbe3ecdc680f50168641a0 0x6b588247dcab9b23be6792f2426ae95a33af5369625c6cb190742316474cda74352503e61587d68418e02904)) (N 63787478 (nl 63787477 0x461d414c316fd7f36fb0905df9133c17c935ed6cfc9e1bab6554590fac5d8c71dab1781e0c7b046cc66f04fad 0x541ca3c6e2b2c08c262b96a57b14a649b98ff6ae3e639ea893827b1a3f34c7bc02694598b583726ba096cca9) (nl 63787479 0x48a84f01d21385a46aaffafbb20f8fefee3d73dae8a123d0551d638b15477add3fdce91a4e79e82b649c160d9 0x78f88f6b51b3e573a5c60aa1c80b7c70359d265f086b03675ab4a357dd04476034387d02dc1ef89cf405c785b))) (N 69133476 (N 69133472 (nl 69133471 0xb33b11921211ee7314642ac26a912606fdff63b4ef296114ccefa227f8fd1b2e9580c4f57b04d5ca2efa8cf228 0x242ec068f8158009390b47f1b2fdab94eed8835bc826d70f45c0847d78ae9461333adc78771170fd3540f6c3a4) (nl 69133473 0x7924f3ca294ad3a9ddfdbd7135cb3f657c421d7576e1418b4f240d3e782eeb4cb890375f430d3c9a55f3c2c44 0x6b38ade4db341e061405a0f571e86c5e0dc242cd6d4e2a689e9a7ad3043493d2503364a5de604b81a6f76d5a)) (N 69133478 (nl 69133477 0xb33c77cae7e531d77888aba87c602b4380a0c968af2f8f7c04e0d28aad5ed45ec403e3e31ba51c5ea6d2e76682 0x242eb4a406a9d24960016cd0b2aff562161d80234ae564cefe34b212eb39773fdeeb14fab5f2b5b6fff516323c) (nl 69133479 0x7925a6c55a2f67e5e1b12758748a4fa49bfe8fe53dc9c32d15e19e883c199bc01a6a21e3b12ae1c99408feedc 0x19c790b261e5dd7d412731bcfd2482e82fec6f091308fb73dc34c155ce56d95de3fcdf7a348323ac5632f7ff2)))) (N 72535473 (N 72527373 (N 72527371 (L 0x8cba1d038d9b10ef8059a9e453f90579c1792474c33bf3a081df11f6fa46661edcd24104570934d465113471a3e) (nl 72527372 0x81530c5a59fce33b1f96617c063d83f33dd5b553bc9ca5c3698a5dc538f6616125bc8e712716ff752544a3ef0c 0x21f48a3d23a47c05c2462e33dfbe5bfd034c69ef8dadcdc1d89d6980a31813b368a6d2571bc9fdaa8cad961d2c)) (N 72535471 (nl 72535470 0xa1b399b5b01dfe3a2fbff55b6d8315bccee79df91d737470028408643d2ed29cc138f4c3f195f98b92d1e9a3e 0xb33c838fda8bdb1d301da5b9ef81277eab1858e906868141124ac249f35113247920219ea28a5fb9ce42f67e52) (nl 72535472 0x242ec068f9507c09efd2c06aeb407d01ddadc2df14ecb29ffee9b874cdc3467d14ebf47f112d2c74d9c347d08c 0x792663148ad86c4c8a957c05856d3ed5b7161871da6af93666fec71e93ec8856334b7abc95eb0841be5761d2c))) (N 72535479 (N 72535477 (nl 72535476 0x6b4fa28bcfcd43969b9c553018e217b80a95228a5ee6ab5eb96f6586b8b12c8780d1c8e30c39c3f42ff3732a 0xb33b07baf57ae4e2ff91a58d0bf5aa5aebe7a5a9df1492a105b8755879067146557a23b1ca3cb3717feb37f0e8) (nl 72535478 0x242eb4a4056ed6861558211bdd25087a4a4dcc47b7203ef4c824189e2e19b5c275ad16f1e69b2bf21c95ca04cc 0x792446e9af5d354df6fc2aae50eec9e1c63ccfebcff0f0145ea717d78a1129fdcf323d2c8e2068c6e09aa9d6c)) (N 72648871 (nl 72648870 0x19c630d69cdae073a2f252506f029d21fe08d3b02df813542cc53a4f3473b0725efa0bf258b3f78ddb0aab512 0x8cba1d038d9b4631a4b995f6df296c84be76470876613e39fad2fdc077fb3db6fc86f7100eb9febf2b113471a3e) (nl 72648872 0x81530c5a59eda024e1d6f76f73f924f5ef78053a159d6db873d92464229ac25c0c48c01148bfdebf2b44a4724c 0x21f48a3d23a47c05c2462e33dfbe65680073bd831a09926e65af11e8fd273904fc7dfec8096e399a8ab19c1e6c))))) (N 72778472 (N 72770372 (N 72648878 (N 72648876 (L 0xa1b399b5b01dfe3a2fbff55b6d8315bccee79e1489e2807140f2c23eb296626258bbe49e45be18599e80ece3e) (nl 72648877 0x4572ae8dcd730219bed3b62fde0280be42ff9a7000964aaea866e94176b86a7f8a419057910d0afc8ad723026 0x49afc6a330682a61bb8158d848b85844c7e50728282218c64bd3badbdd588ff4ad7f9040ebab7b80b21879194)) (N 72770370 (nl 72648879 0x5592d7f86a19c80931196aa189c4882d159d52695215b8e1517d18308660b09aa453b0d5f51d1362a2f93dedc 0x56670a912bbeeeb0f60548a54cc9a93b8bccac17a24c50967f1759802b0ef945c4c2dcc736ea925ad2ad8b4d6) (nl 72770371 0x25e2b96dbf3a406f0741649c80f2097f85da4d92979580498118387255ccc5628961ea9d9a20621bc92fe653bd4 0x81530c5a59eda024e1d6f76f73f924f5ef7804ec262f4639dc09cf253342e6c1d5f7ead444cd0ebe9beabc418c))) (N 72770378 (N 72770376 (nl 72770373 0x21f48a3d23a47c05c2594d9762803d486a69cf719558d45ee640d56318f86b0985db1139360a5da4a2b3b0f22c 0x3232cd8ea7c455f4d8ce2bac8170dc0fe652c6baeb3d0497044f61387baa4343bf8cbe49e45c889a73fd26ce3e) (nl 72770377 0x4572ae8de0627bbaef3eac79a0c966cc03457ee85c6da134bb2b00d16f8db563582553b1113464b171f6df296 0x49afc6a34322d6be5619f2d8a5c16b740180c55fd4f27091b0fe90bf306e4a2ee3ab3badf98ff038843a8a32c)) (N 72778470 (nl 72770379 0x5592d7f880cbd5cfd51c35079ce633f833e4198338b45e4b10f3357c21150ea5b55dc85dbdc2be32a8e7dfbcc 0x56670a91330447f75eb055ad185a287864ae38de9f5f0987cd667e0a3e4269c0077aef2e96824ff26138c54d6) (nl 72778471 0xb33c838fda8bdb1d301da5b9ef81277eab188c815521d1a0a9fa1686aedc67fb41a144c4aeff51d208c9c51f10 0x242ec068f9412acf02b4d191b8cdfe75ab5eb108406c81e962e5bd33e871b1d93bffd7fed2870ad032ff4547cc)))) (N 74349872 (N 72778478 (N 72778476 (nl 72778473 0x79266314e7e89f8f143bac5e641f8fd0cc3ca285361b000f524c1d4784c2c939513d06d72a52f5a563eb1e52c 0x6b4fa28ee55eb4ce8f75d2122a1a70d41913915aa5ccb0fad24467f814df92c22739e1aa1c345ec736d1bb8a) (nl 72778477 0xb33c77cae7e531d77888aba87c602b4380a1030e7afdf87a9b862ff06fb6b59c6c3d0f4967a2a06089a73f3740 0x242eb4a4069a814bdf01aabbe2f51db537fa93544444ea348e7709ad57bd406d52744159024c6fa5993253b264)) (N 74349870 (nl 72778479 0x7925a6c5b73f985448447078c0acef9655bee923ed83a866c4f6560b6a22459390a6c4fe6a7342d0e886516dc 0x19c790b28d009a8b7e0ab118a659358e1afcfaf12ebda4e229f9727c7f02e8e69a4af941ac010d80383b86846) (nl 74349871 0x138e0873b2d48914dc7916f263fe2a6e2acc64fdc595162f5289d3ad9d00a81ed1f1c8e2fb9c053e601eda59c 0x2f13c33f9d2ef0158c71eb0360f293dd023bb4d7e7cf1b280e6d5c6caff3e13835d571044e4a0d5168e8c8f08))) (N 74349878 (N 74349876 (nl 74349873 0x19800d31da4b0889be48dc4f4c8d568a85e45613282cc612dedcd1e0fee2a7a55f1eb07d9d12a8c23cf7ce7fc 0x78da25074d75379ae9398bf6353b269f4f5da1710368bd49e306ef5f6fa34c48c22df42e3c1c400311b40bd9c) (nl 74349877 0x138eb22c80b29c144fa11d7778a2528f35f9d9a0536debcacf57dc88bff9ef9eb136c9dcc7dd953d2763d93cd 0x2f13e21436a817ff38e9134cfafc1ab949353088d7cf2e167dcd462363eed81393efa7df2963843db71c95633)) (N 76415370 (nl 74349879 0x1980b6eaa829174afcd487ff8559f51bf1045ca5a524d4bafe747680a5e46db8400366e87b2a75a2a3d87883b 0x78da7227f8665f0169b35f22341c87188abf4dbb1c0b72d17e34485479d73b11f27045de2d42649196e5fd505) (nl 76415371 0x138f77be1b304755cbf718ee24da7b4a19a0fec3d0b9ccd679841688361fcc5cf0d37f474e5c11e03e95e8088 0x2f13fde43bd6b6eebe8d17f40b03bd7008f674c50e18dc1d0463c33331cbc54009d1c41e04283878347e8971c))))))) (N 98293473 (N 92947470 (N 87479971 (N 78237871 (N 76415377 (N 76415373 (L 0x198047d678f3dd1e9337bc1bb2da1a14a64090a42ce782314e7fbf8abbf3f225ca99b6c9ad8c670192d4969a0) (nl 76415376 0x78da5fabec1e0c2fbe287900ce362b4443c8b21f5cfbfb1e0ad4afc3f4f35a5abee22c3c7ca9bbc6422d20cd8 0x14d595cceb86124c22044764767e266bb97caa0007ad0a6811fc08ff546f259939bfff5e59cab5fa684e79bcb)) (N 76415379 (nl 76415378 0x29645514337aa3c2147c24586d784c02ca0c1520c1a268233f63865e443f9235e388d8186b688a8770efc3e85 0x19ac08a0109e38619b6afecc2c057e33d02c711eb59a07c2c793321a9565de30dfb0ede5687efe7479fbed2b5) (nl 78237870 0x7905c3dd64c95eb7f744d15dd8e2c794df7b4e5b7759426750c2dcf90729c076c611783c308ce0c85257ed26d 0x14d4fb82c46b0fa342e26c8d106e3d8f7d472e0d9a313595b62711cb785848941074c352d8c5c0c79d9017b36))) (N 78237877 (N 78237873 (nl 78237872 0x296445ae4a61b94c11350257ae84368d2f6c3ee3a85d923efad59e6911840c87a440b0cc7f2301c3b8fd7b4f2 0x19ab6e55f33d2a7c1a910b40ec1b020c298811a15d9fb57d2b925778fa14b5995d5edb7b50c63bb28512d3c4e) (nl 78237876 0x7905862b6667598d45204d7d99434ba36d11e5bf9c4c104185f94c89f198354d891f830d97d2b7d23602c514e 0x14d595cceb86124c22044764767e266bb97cb143627d06a343908c5f34acdc43983556c72d5b15fa684e79bcb)) (N 78237879 (nl 78237878 0x29645514337aa3c2147c24586d784c02ca0c1520c1a268233f63865e443f92361bddd8ae0ec918a63b23c685b 0x19ac08a0109e38619b6afecc2c057e33d02c711eb59a07c2c793321a9565de30dfb0ede5687efe7479fbefc8b) (nl 87479970 0x7905c3dd64c95eb7f744d15dd8e2c794df7bfcabf96fdaed7eaa81803db1bb5ed945ff4794c638c85257ed26d 0x6f99852b579c8059c6da1bc337c89852f3bcf3f627a51f30a429877eafefd5f38b6c2d4e37213c395ffc80b)))) (N 91853970 (N 87479976 (N 87479972 (L 0x2f7ffffd87e770e5808d44b66d18cbf691aab5da5e527a32ba658b7a4e7f398b42de6f060ce6065895d4c360) (nl 87479973 0x687b7870744a559165e4e39cc7f5827cdd5f231f9da041feb42d4ff8538f936e8984705033b94083436efb1c 0x6b588247dbae272bb18eca1029af1786702f329c23090507851e0f3327479f2bab233b55e7d9c999f40e13c0)) (N 87479978 (nl 87479977 0x461d4e0e18aacbca336ee3acd1573ff3250693cb91f3c156eb49c97dc02ff58b52f3468eccdf308339d8018db 0x3ccda69805b13c274c580a6c12d18c4949b47bb2656538c171dd4e8ee5c88eacc43c7b8694fff86e147f25699) (nl 87479979 0x48a85bc3b94e78a71cd8500d602e477aefb0433b21f5cb35768c7086f9d6b5016589fc4f46019586bdc8b84a5 0x78f8a04abd549f947ddc0dafb0e48e46303ffd89957fddb48cf5dc645b3e562d9e31a7d8fff432280ef839af9))) (N 91853976 (N 91853972 (nl 91853971 0x176d1312977d14bfa9f6164663583fd76e67aba6b4476ee064d63b2f6c3879b9f7611327eb41e09ce0e60730 0x9e7ac388991989d2324275b9414ab405a79cf14a6299f955ee40580d520083eca7488f683615233fc5e5027e) (nl 91853973 0x15c6e21b5c8b662de7a4243aeb167632e068a1ec421b761d9f202b771ace197d8d1a9aff8f64124d705c90ea2 0x165c4a85a5075e079fd2f2165c8e34b0e44c3b0e9f850c5944a9cbdf39b12380a104db9ad06710036c0e57f30)) (N 91853978 (nl 91853977 0x1775d1cbef638da24626d3da9e01635042c13136b7691b0831f3bc367879c7b34278c371f35216f17367dc58 0x9e7e9f34b85a1b45f6da1f3f4ff635dc95a503a67c605d30faac2f6a5f7ea791f2302239a256c87cb8e6f25e) (nl 91853979 0x15c63543a3e05d5f63898597b45ae0b1e97bfc98854dbbce6099574475274f527c548db1a121f75a1f1dc93ca 0x165a43fe7b05e81512564a3d0d7b25dd66b1f93f2d61fe59b12bdd35e07613045dabcc57e225137edfca43458))))) (N 96349479 (N 92947479 (N 92947473 (N 92947471 (L 0x6f99852b579c8059c6da1bc337c898131dc0cbf42518390cc543ecab12890ca91f700b9146ed23f3350acbc) (nl 92947472 0x2f7ffffd87e770e5808d44b66d18cbf8905a971a6e67f5b6d6218a0be84b82ae6bc3bc0ac966c628a5856d4c 0x687b7870744a559165e4e39cc7f5827b2b49a3a929941359c26320c6db27351ca3996d39f3d21152fd77e2b2)) (N 92947477 (nl 92947476 0x6b588247de77e74dcf5e58e5b31a648d21f19a6decbcc9f17193773f4b2cccf9db6f307edec69df06edf011c 0x461d4e0e18aacbca336859b2a71767f79edcaba36f7d96da8f9e114af5059b129eeab869dc8089e737c756035) (nl 92947478 0x3cca0bbccbb254f09665c6fa9c4aa91e7e0dacb252efea37f27ce8616e675356f7b502903dcab77d4c919cdcd 0x48a85bc3b94ea5f63c5dfc1ad599cf716365bb0f9c5815894352742e031ac51c5f69eb0428f10aa6e7cba0bff))) (N 96349473 (N 96349471 (nl 96349470 0x78f8a04abd4476f7b4694c808f8916a0909843c20aa8e67b5910db6a0cafebb0917a90eb1cd0b3640ef846d35 0xb33b11955ce23fba438e6c644f65aa4c367ad38a9eadc88cf2fda3e4f888d18ec660d216318a9e7650c34b0528) (nl 96349472 0x242ec06c42e5d14ea1098c52abee8e3200fb4c6838d3aae5b9eaf705562717170249f4b9926e3277cb3ed73f9e 0x7924f3ca294acbfc5a3824e4de9cf6052d99635ffd962c229d555d02772cae52813c6f0ab4074f0a0cd542c62)) (N 96349477 (nl 96349476 0x6b38ade989df3c496a2124bc42b2c10e5737a9061750f10e92e991db1708ef0eb55dc5a51232d4da481ace1e 0xb33c61d0760aeeda0a9aff02ebf4f69456d2ff021c3fa65eb876023163f54bb2a1307a6f504ed1ff8de89e3240) (nl 96349478 0x242e9ea994cf8f4bf213c02b2244c0b2ec362cf174c2bb9763ab6717f96084e1b8c8d12f4ceb9ca305daccfe36 0x7925a6c5674bcd1ebb22a11689aeeaf6a8e15abf7eda400b2e4c7b34a9fce843783f39fb8898176fe486ab2fa)))) (N 98050479 (N 98050473 (N 98050471 (nl 98050470 0x19c790b254c978446718c8b8a7e93de1b9676d6b26dfde020d491fdcf8c01a3ee1300f329b00231a7750a43ce 0xb33c6c9e7da9c844f0cebea654d33287f51aa7c8e8448840303c843eb6c2e8d48ebc7c2ad734155ab558ad4a10) (nl 98050472 0x242ea9779c6e6931b083d9575092880b279688f3b377f984cebcffc7e8c5b27b273974b3a8261360dfa8fe9c86 0x7926631491b66927b837daba12b38a96344e892e5f8a44c7cb39b773f6da496d6675b0b19ceecd23ee0f0e14a)) (N 98050477 (nl 98050476 0x6b4fa28b61ed75e3b7a775834312c0699ceaaa875b67e90d0db4136a0e9df159feb2e6967aa0cb642dc10b06 0xb33b07be404b362a2ebbe72ef0ca2ea02463178adc8d14bb7646eb08b7664d0db51b6c951078313888cbe173e8) (nl 98050478 0x242eb4a7503f27cb7d56657cd615eb175c70975f75c12d6d86ceff194a665ddf737d6053134c3932fae65120c6 0x792446e9af5d3af63d21f96690c8196b61b106e111e5c1ed639b5bf7c85184f3144c7b3d2159989ba80629d8a))) (N 98163873 (N 98163871 (nl 98163870 0x19c630d6e7c59257d8540a8cdc0f4264c80aa8ebddafc591e7387844b72203fcdd4a3bbb797c6fed10f640d76 0x8cba65567ffb101bfb262dd591e0213f4bd8abf2340b1657794a3e2b6afbc3f3295eedc85988ce46d4c80d43638) (nl 98163872 0x81063a99b2b28f0c415148abeeedd40d926bbd6c3b73e6b1ca13421c2b243bd1d0b78d75d0990ae06399318e46 0x21f48a3d2278c166dd40f4c920cdd2bd82a4d77a2e1e7ef8960ebf6b596fd50869e3d460e880fd923ce4f6e28a)) (N 98293471 (nl 98293470 0xa1b399b59ea1a2337c543d1de029addec2b2df0dcc63b6e777d127f83f4964ae8461bf7ac127d8be958459a38 0xb33c6c9e7da9c844f0cebea654d33287f51aa7c8e8448840303c844450fa143c12ea131b1a2b93d2abbb93eb52) (nl 98293472 0x242ea9779c5f17f6c365ea7e1e20097ef5ad826dacdff35c4e62bedbefd408aa2e92c9010748636165a88413c6 0x7926631491b66927b837daba12b38a96344fd85a8f3a00728dafabdd8b21505a86af262bc8cceeecb3b83194a)))))) (N 103631371 (N 99994472 (N 99986372 (N 98293478 (N 98293476 (L 0x6b4fa28b61ed75e3b7a775834312c01dcecf3b08b119d12436a467b7334236220f721ad3a5595c7d0c956d36) (nl 98293477 0xb33c77ce32b5831ea7b2ed4a6134af88b902c565de7c329488f846c1cc4a3b613d8a52d3296b1692502b5f6240 0x242eb4a7516ad294d557e99eb3ac8ab75d4773c77eb7dbadc3475d7d5386d0b556a465c4960690a2a9af527e5e)) (N 99986370 (nl 98293479 0x7925a6c55a2f67e5e1b12758748ae6ddc5a890ddcc842ee77e292c2a4e52fd2c6eeb6d92bfe2d438d2a70ab52 0x19c790b261e5dd7d412731bcfd2482e81cc6435f32675dbf8b6a125088249df0e9a3861ce9bfdfbe8c790a7ce) (nl 99986371 0x8cba1d03c2484b4617ac3a10fd76b4c911fc66c84956086b83147503e9e9f43384ccbee0d11fc5cc3b68115e638 0x81530c570f1d4edf79d8b30e7b084258de547f2b81f2601d82e3ff840903a5469cc8587a820838a7723f5b3e46))) (N 99986378 (N 99986376 (nl 99986373 0x21f48a3d23a47c05c2462e33dfbe6568018c9e3efd39147ee329aba96e69013c9a1dbbc175a31f2b7bca8ee28a 0xa1b399b5b01dfe3a2fbff55b6d8315bccd4f116057932333e14fb3d7369c15a4fdf79606b3e1bede0e2c59a38) (nl 99986377 0x4572af2bd4823f7296c0048ac5db4db8d88ff3514538d39f0d6d999a574724d14f8f39f4216e9ef513510fc20 0x49afc639d65e015f6379508cefedb51b3fc36913849855a42d663ce161ee25693a15695f6c0d0f793a9265d8e)) (N 99994470 (nl 99986379 0x5592d896712905620905b8fc719d5527be5443bcfcdc647e700c31b1bcca7c74fc0899e2753d96322ea4aaafa 0x56670a912bbeeeb0f60548a54cc9a93b78a613a53c282de9c593dce250fdc3dcff487c68f3c33b1a2c27780d0) (nl 99994471 0xb33c8393255c2c645f47e75bd455abc3e37a54e635d3245996623681123c7a26f2a6908eb05059381082c54a10 0x242ec06c44117c17f90b107489856b77d0ab98a51dc6a6ab2d4988074d045bb356add65c75993a0dc6bd8413c6)))) (N 101679271 (N 99994477 (N 99994473 (L 0x792663148ad86c4c8a957c05856dd6113f30f4e65dff7c03435298a1a295bb415a02e93175fb9ac4c8f56e28a) (nl 99994476 0x6b4fa28bcfcd43969b9c553018e217b6d835f697dee6a963d6d3c715368e40519a3f3f05a9a3d03baf9d7f06 0xb33c61d0760aeeda0a9aff02ebf4f69456d2ff021c3fa65eb8760236fe2c771a255e115f9346512ceb642e0382)) (N 99994479 (nl 99994478 0x242e9ea994c03e4e7113fe165289e9060e794449992338427a040203e97b1f4ff619946927b5b9f6489a527e5e 0x7925a6c5674bcd1ebb22a11689aeeaf6a8e28936cf48519148bb306a510198bf9dd5a40686338377488f64afa) (nl 101679270 0x19c790b254c978446718c8b8a7e93de5371b379b172376b024a9d89cc996da724c34ba43a7daa89d91648b4ee 0x16f672117dc8e46f429f3c83429a5d84f6c3af7b83fd1848b42164785539bb7c12b9762d624f48e11663115a2))) (N 101679277 (N 101679273 (nl 101679272 0xa1852c2b84a33182149418b044f0977092cc08bc255a04ce5b33303e93510f866c23ea59968528f36d1dd3ee6 0x19817fc716f6d16b899d973f801f139bd5062d1c5ba1b3c6ff37c45f66b49e8fce306bcdeafb269a9057327bc) (nl 101679276 0x78d8b27214b85aede4bda8798817780c26f29f83bf66c3b91258bb448a3d16b6b356453fd512e0f4693a02a82 0x16f71bca4ba80077c2edda78693a7a7a47e877511b75eb338d35497e037a81979f6ccb16d8758e5eb88c744f3)) (N 101679279 (nl 101679278 0xa1854b001e1c596bc104cf3ce9387ff09a7aee63a9b3356e85d91dd108c9e77d2ac84c57946321db9818d1239 0x1982297fe4d5ed7409ec3fcccf4a97db52a8dd8ae5044e8a700e1ccc3c193a329c279f661dcc6435293e0b481) (nl 103631370 0x78d8ff92bfa9825465376ed3e44bda123cb711afd58103e3adf40b1b348e33ea775679643482359b3bdfcaf19 0x13790b1a56b04a3db596dceb89eb76028df12e634c41bed78f21a9b04cc451841fcc0f155850b9f61ed53cc46))))) (N 123670194 (N 105453870 (N 103631376 (N 103631372 (L 0xa184322a598726d58d263d91075eadc1083e7ea02782f668f53e6da2cc1521450387e0f764d1c393d27dcbf22) (nl 103631373 0x197f5120221802f4eb7a656f2b59afe707dfb493f51fac686df7e3360f8f80199e3d11ad5782ae4f6bd8a62ec 0x78d7b870e99d610c9ec7afacc1bae2f4119399a243ad168ae5d8e0e0ce0dd3b463a6ca064cf3e1384185d75b2)) (N 103631378 (nl 103631377 0x171e1fa07ad953a6c636edb56e0fa548a1ca87d014d47a58ddd3d24ddd34c9df9d880170f1680c26ab6a9c387 0x9bd5be001ad222d615676567c7cd95d28a497437a0afbb1d66127ff9c17bdb45b83fc50fcfcbb75fe383a6c77) (nl 103631379 0x19a92d56140740a30d349af244811c5d199e339b4c5e2d9786fa435418376024d88fe0fcc58d04260668c54e9 0x790172b357466b014258a738ad778baa320edb1c22e1e42b66d229042343c30a7b4b9f4e39274b9b6fd3217a7))) (N 105453876 (N 105453872 (nl 105453871 0x171e3544396f91d0724cfdcabab53038dee257cd510f4055f742cf7c31076185ac058cbcea8e26849e50bd4bc 0x9bd5ae9a31d5fab89952111d10b289be72aaf26e35f03dc146c6d196cbf1e3152874ff1f2b0af037c5628e8f8) (nl 105453873 0x19a942f9d29d7eccb94aab079126a74b77f1206ca9b56a4d29942abe7664baddf9039f4f74f76ef1cae808cc2 0x7901aa4a9a22dce46c367ae96a8c4336fff522148bd398e70f0219507d34688646b252e0dc03c893d8afe9f88)) (N 105453878 (nl 105453877 0x171e1fa07ad953a6c636edb56e0fa548a1ca87d014d47a58ddd3d24ddd34c9df9d880170f1684168842155787 0x9bd5be001ad222d615676567c7cd95d28a497437a0afbb1d66127ff9c17bdb45b83fc50fcfcbb75fe383a964d) (nl 105453879 0x19a92d56140740a30d349af244811c5d199e339b4c5e2d9786fa435418376024d88fe0fcc58d04260668c54e9 0x790172b357466b2fcf928ddb666e7f4639c323bc17fe83968d6f666a38ee3c4b7cef060e39274b9b6fd34901d)))) (N 125014794 (N 123670200 (N 123670196 (nl 123670195 0x8cba6ef3a7ed5e98f1f39d1424a82604fbc0029025b5e8fa0f05c57d70af189c23efec91f3812f6a3945c400710 0x81ac39f9958d972f1ee9468342f52885e6ea56e596594974a7b5afa619a85239441e6b522cdf682a7d6f73b778) (nl 123670198 0x224db2fc9cd2bfef73cbae23734bf7d62ba768fe78913910a09a19792196a088cddd6625889f26df5b535795d6 0x221596a7dc9a7b9c5b95f1bffc4ccb6e5da9119e1c203e775fc5f6bcbe5168b22a25fb4ddd5247294a839e310)) (N 123670202 (nl 123670201 0x474b4c6ac1377a743d05b36639b0454320c2524dbf71c5b6c240de8d5a67d85d9efb71ac08dcef820705ba658 0x4b886378c30cd79854cdef5241afd5cd2d966ca210beb3fc7459c6b3fb70c498ca7c62db2975186dc624daac0) (nl 123670204 0x731318d46572d6d1c33477154b8eed8f91b6596ab386f8750c3bb6f0d66c6a85b02ee3b440c233110916cc91e 0x73131d8feea0d4f577612974c5701847b83a37f6912fe73d43506e422fe977d704a732ae627044196c5098658))) (N 125014800 (N 125014796 (nl 125014795 0x24fc8cc7925548667b524f91581fb373a2738b221acca99a5cf5e28bb2c7493bb8e8f96c60f2efe884dd0c40 0xac0a3d3d93f1bd79039eaf0436145427ab8f0abc6f31ae05c19184aeef810ed22eb8b4678dec9cbe19595428) (nl 125014798 0x227dc801eb45ef77b2e8f5a3d0cda1b8eb38f74abefa13c78580883f555beb60baf48143e6e364e529d71ff06 0x23ec40b7273b86f89c46beb26ccf50ebe81d0167977980b7a17b9b6d1ded4d5e0ec5f0f011d62d36c0000e840)) (N 125014802 (nl 125014801 0x24fa7e055f8a2e867027d64c40c5b5e2f936c87ecabdabeb897df2db14311ecc30955b58e861cf4fa7f72d30 0xac034b6e2880bc2a20db21b0f2bcb49759b67a26dc66d1349d1376785f6c45853a017281a6b3f3b15cf386e8) (nl 125014804 0x227cbc834d7a281d2fef688dbc374623132aa0fb264b7984478a92850e9af5190566260c4d8f55d6389857ff6 0x23ea8860d0c46ba63a60dbd3d501ae18de1c2a17694d7ee000f4ee3323a2d0373ece93c3788234d4b1d66c930)))))))) (N 146488472 (N 139117477 (N 130968332 (N 126950164 (N 125128204 (N 125128198 (N 125128195 (L 0x696787b8eb60ce5ae9b6422552991fe710fd19facc9ba78023bdaa27714571daf5f4f06691f173a24f904c80) (nl 125128196 0xad38f89905d01aa584227e9d7b550046388a9c1ec9f718b06985e70e9816253b2bf8cb6a58961f74889ae620 0x228be14eabeb2b1311cba29c7f39fc363b8562d86a35c809447854975f5c97dc5b4cc5e35cec1bb901267bf46)) (N 125128201 (nl 125128200 0x2442186cde835c8303b102932eafdc675752d586002b759734c0b68015fffef25a0912927475e130df93dd8a0 0x695aab7c61097a825a8a7f7e3dbfafb9ecfd45fa747732a32985277f45fa291399d549cede9e48b74d0182c8) (nl 125128202 0xad2c1c5c7b78c86abfdcf6fa4854f3522229be598297c2451ae62f251915995bb6e01bede66f1d8da2c578e8 0x228a7b1213f41f78aec5cb7cc6ca2c149536c49e3faec7e4c3fc215ffb868fabdff50a21d567f14640d22698e))) (N 126950158 (N 126950155 (nl 126950154 0x22a74384938bf404efce1f326474f01ee1a066723d1df5311caf28f49c8c41df3ff315ec6e90fd6e97f37a6c8 0x6decf223f59f01b71b25c42c5a505cb9d6856e4ec7ef1ad77d58b079ee894b93e657c9c54ff5a88d17f87c68) (nl 126950156 0xa870ab3e30c63c3706e38a3ace408a8ad17bb6f120bb6afd66d947a85995ad93b1ab28ea53c0a00d5f747288 0x230e1b5d628613192edeb7f55d7ad12408364af48eb21467393e84d9ec7702da2bf1d293af313d2559144d32e)) (N 126950161 (nl 126950160 0x24878c6138aad031ceeff8912635f78c274706e9b3eccb8db0b8c6d92f8d0fbed5585a76bb40efae7bd5f7988 0x6de015e63823c59d1dac9b0131296d81925d7e32b1bcb49700eb9f61b73d4959ff15e4edc2946f3a4baaefb0) (nl 126950162 0xa85a08e601ffac179691c1b8bc6c19bd1b7e01d05df46f347f3c6495ea80e621e06c671b7a0b6cba9a66e5d0 0x230cead51d27bf7b63975d0fb1e94d6bf3fa77e79c79e8a0630bf4a5e5206b713807d49b87cfd173c84f74676)))) (N 129016232 (N 127323872 (N 127323870 (L 0x24897e54ccaff461781b52f525ade43a2c763e3da5f898960d2b206d5e007da2c56511697b9fb1780908495b8) (nl 127323871 0x8cba1d03f6f5505aa1e57b1e6d81fc931dfd1a36e45c8234b8ce594332f5baedba4efd16d273c11e39dd8b4b238 0x81530c570f1d4edf27168502ab04990c3d8cdaa2410ac2df1de1c49be713d8b8dd683d3298099b9ccd5a120a58)) (N 129016230 (nl 127323873 0x21f48a3d23a47c05c2462e33dfbe656801598ca876d2535b24bc06c14f4012047b42435dabe22f143fb776e27e 0xa1b399b5b01dfe3a2fbff55b6d8315bccd4f116056b67ecc5f13f51d70d7d453a05074c5194d82de0e2c59a38) (nl 129016231 0x16f672117dc8e46f429eccea4d9e8576a7d51bdd7fbc776fe7c071d2c54d6d02f9890023eb37602272f59ce78 0x192d957e130e216cd6d27e5e7184f76ac6d5fc05b005c286705641a2b83541f0794bbbb110d0c024c2adc6b0e))) (N 129016238 (N 129016236 (nl 129016233 0x19817fc716f6d16b899dbce4ee8a0660018fabab31d60e19801d761976792feacb2d0d6390dbd428a9d593e9c 0x7990708c11e8c8aafb5b5b0a2488fab3e2ab871c1926a2bbd63a704567ca864239d541a02060ecd29b6bf5f40) (nl 129016237 0x16f71bca4ba80077c2ed6adf743ea26d8fee0de7fcd523e44c53aa169725bff6b4016a3dd3d80ba800bd7a7d3 0x192e3f36e0ec346c49fa848dd11aa68421ec9b7fa65b88ead588551c1c415240e69541388771603baf128c70f)) (N 130968330 (nl 129016239 0x1982297fe4d5ed7409ec67cfe7d78c77fdfcb542410e58cab5c7a6635d1cc0f3644b2d151803883a968525f61 0x7990bdacbcd8ee9c15c5be70899db9a1c4d7afd757570d69cc18ab7e74644002f85a4d66620cce49eee9283cd) (nl 130968331 0x17e8497c94504272c89e1a7b851e8683418131eb587fd26cac6a2ed041bff1c705266ab17177ae8208acb15ae 0x192dd022b1b5e84608edab4f1b94db890a5c33d57cd79cada40ba6c81330a8bd8c2f348eeaa0000d3d7f2a7f8))))) (N 137416471 (N 132790831 (N 130968337 (N 130968333 (L 0x1a7357322d7e2f6f0f953cdb8b62c95e4d86fea62fff4aace87e277c615b8ebf418210ac09aab2a8bbeffd93c) (nl 130968336 0x7990ab30b64fe376201c6eae42a2ecc3a18c5806a933292e93fbb53ebc239b59ed64942b318d6b627853b64a0 0x17eb87b6e3e0b735125e6ce61b1e3eb58f519006e7148782c1a9701e74813459f2ebc4e2392e50b37bf560f31)) (N 130968339 (nl 130968338 0x19310e5d0146627cdf173e32eba1eb0e6832bfdf5ecafb38ee11e36b764ecb5171bb804d39f8c0a446b83254d 0x1a76956c7d0ea43159558f46215484df20694233aa52c97ac292e3f3ed26442f2597efaa3f0c52f8fd95d86bf) (nl 132790830 0x7990cd1b7515b2f1a6b4b1913477cb353e27db724a93afa452ffe35e165f99b75c66a31539504e2afc434e661 0x17eaed6cc67fa9765c614233db68da9ddd7d21e407441f166be1169b4edba10f768a920f478701cfc0dfd9694))) (N 132790837 (N 132790833 (nl 132790832 0x19307412e3e54f499c510cf269f00993fc559c694ad5752bc013b65e7239cf9b3c0c08db77c0df8895a2d31ce 0x1a75fb225fad9672a3586493e19f20c96549f5cb82311cccdce3bac17888d01a0c302b258dcf66545a8050e22) (nl 132790836 0x7990ab30b85064b8ca69e727a8d27ba574413bc0f1bdcefa080cdb749f53f55f986d7bc408f45958592dedd16 0x17eb87b6e3e0b735125e6ce61b1e3eb58f519006e7148782c1a9701e74813459f2ebc4e2392e50b37bf5396bb)) (N 132790839 (nl 132790838 0x19310e5d0146627cdf173e32eba1eb0e6832bfdf5ecafb3886431fe7bfb120e63400c0b1a2195aae46b834f23 0x1a76956c7d0ea43159558f46215484df20694233aa52c97a5ac42070368899c3e7dd300ea72ced02fd95b0e49) (nl 137416470 0x7990cd1b7515b2f1a6b4b1913477cb353e27db724a93afa452ffe35e165f99b75c66a31539504e2afc434e661 0xd4b7399fd406814f08ec986a783e85bfbcdfdf24b27668d6f37317935d8f09100a0a47b060c1b03173e630ae)))) (N 138258877 (N 137416477 (N 137416473 (nl 137416472 0x11888aa7fee75cd99a358d4e2a0f6cb7046b4dda90496439aeef01aa58ce4a095c4fb96ee739988d3ade3c954 0x15c5a14ca68428b332713c1c11cfd3a0edeca2b81099156970fcb3c2e63f3b8df19e1d80c0550ae3aca57c5d4) (nl 137416476 0x1141711bedb6ac00127a83558cef3fd9fad913834ff6338f58c47efe83850944f3e483a0aaeb8318ed1da8dee 0xd4bff8592becfa31a51d55feb67acdcc2fe72595226535b2db8e1193dd5cb4e8ea45b9ecc460fd47efedcb0c)) (N 137416479 (nl 137416478 0x118916939465c467c3f899276df659eea4043d4d2abf18a53d392a33e7390fa35a841f3225534bd17b7cffa36 0x15c62d383c0290415c3447f555b37741d9cc615a491a2b1b9a90b0566e013fc0215941a216f9d181299ef62dc) (nl 138258876 0x165a440386e4aa06d384509b46347ce3759913d4ba20cc48357d974a4a82e6cba9614dc5162e6bd2b480433ce 0x4d0f0d527b82ad4a532fadc458b7ded909d27c58f0445125b00a7700b150ecde2822a81f6de83c5c9f4836690))) (N 139117471 (N 138258879 (nl 138258878 0x514c24607d29a20efcd6718bdb01de91720324ad5960bac891f08c203ce696ca4548e90731a435fb94d153966 0x55893b0524c66de895122059c303a93e20a0744a0ea9a3489f53e1ee49c75abe23b9f5ee358d26d627ddadce4) (nl 139117470 0xaa6ac2e794492bc8cbc1232a9bf1e764e6926e7520ec4872f71301fee3d8913a22a707f15d871710bdd1552697e 0x5aa465bad5107f16d7a90a688b6788cb373e11b645cc3444d05b1f1a02030d7cdd6a430328eef40a9c7f7dae)) (N 139117473 (nl 139117472 0x9e75d69aef7fcb61721546e0b41fce7bc113103a97ec0f08cbd82359f00146a12b9f8e1320e4f9f3a1c466d4 0x157deaf08815d641ec942c8c1b6f5951e414982a6264bfe76aa01458c657c09c169c4915af23fa4f23a146a54) (nl 139117476 0x157e83d7bd5dc4602a80d379793047a6f217fcf47614fbe5c0e70f3c04d6daa9d8deba921c82736e7a9472eee 0x5aad24742cf6f7f973d9c7fcc6c9977eabad7ff015252d0e5d3efe2dda23c107c89a0b4fb17ef0fd2e6f94b4)))))) (N 142025379 (N 141547470 (N 140818470 (N 139959876 (N 139117478 (L 0x9e7e9554476644440e460474ef81dd2f35827e74674507d258bbff993525c6abfe1995c89752b142e07dd0c6) (nl 139117479 0x15c63121136314fa81ad8f389411fcdc9366c1c1e98fbafa458d3293de35b1e46e33cf4fb1dbf775b540d996c 0x1655af27216972e1ab8ed49e89d475e8f77f580308bb6876d794232e76766033649f671dfa0737e951cfdfd76)) (N 139959878 (nl 139959877 0x413106f598857ed149b77dea206e2cbd0439cb69cbaa976ad5981a389c902b7fa4be68feef0ccd83b85822120 0x50c555757417456f24782c7f9b373484a46895b2b5b5634e9bea15e4443e3828b29db7b8676897815a4dfa7f6) (nl 139959879 0x55026c1a1ca599c6793c2c55c6f975e787569c65af02c52a2c48377ea8c849e5a264c589ecb9861f22a9bef4c 0xaa733c99d16e1d0fcf947e2ca637e47cb30178cdb16de3eac2198b1ab142c3b61b307c39844f36734ad087be3e6))) (N 140818476 (N 140818472 (nl 140818471 0x5aa948c80db66685af421e76b765281ca383319787187a991481c8733a9ab8608623558d4d1d344fd6e38bd4 0x9e7ab9a82825b2d049ae5aeee01d6dcd2d58301bd938555d0ffeca37cc2e72a573eed9e18992f0e35972a2ae) (nl 140818473 0x15c63dae4d98e5a10d645e9dd74f878b1b7546b438c29e33f98183194477232d9bbedd1952180f686541c4b54 0x15c6d69582dd46bcb1cd32be15f94c337ffa163d93faca1812b5577a5506f8147cd6401a11bf313a3de6653ee)) (N 140818478 (nl 140818477 0x5ab0be4805dd00d1dcd15007380b354ee0821e2a45426e59edc67ff42ff74c3978ed9544e3328bea238aabc6 0x9e822f28204c4d1c773d8c7f60c37aff6a571cae9762491de943848d548739fe7f6eda3031ca8e20f9506fb4) (nl 140818479 0x157e18008b6e6628e76cd5a77f45e8805f535d1bb633b0c26fb44309f8b449e93148e9eefd514439f1eee746c 0x160d960699784e3e87bf06a2018fda30118457c8e1e14cba0295bb80fc16a64f612aa74197c535bab4b06fc76)))) (N 141547479 (N 141547473 (N 141547471 (L 0x176d0932587b09b1c90c4f9425909b07ba2d097a961f0509b3de3fc515762c704cba495cc996817f7181b080) (nl 141547472 0x9e7ab9a85a177ebe120481364c6fb1295dee9bc46c9dfb11039184fb954c7c83b38400e998d0d62e391052ae 0x15c63dae50b8025fe634d251872c4f4ca54f95aee2fee562ebb3f7e09fe4d8234567ac55796f57349879d2b54)) (N 141547477 (nl 141547476 0x165fec9489d7a708a83b28db36ad2ceb5aa7e1f327ab4d96448a0c1f13fd42788b145cd66903747be651a47ee 0x255745161e9585a24b5d50de9a2464e55b836846026fd8d8fc3d81a4b0f1d0a539a636e098e95d1f65eeb7dcb0c) (nl 141547478 0x789bc6e04fb4912926c6cfa3d711f493bb3b962e295e4cbe0272ec9393459e5505d0ae8aa8dcbb4d967d86063e 0x193d44c6646b9d1a5bd4bdc987596fc984488b247abc01324f49f9213c65da3e2d615f152fda5a19599414eee4))) (N 141660879 (N 141660877 (nl 141660876 0x165a43fe94976c040c3aa10b6afac86e426ef02842015d3cfceb0d014282a946781608a5c1594128379f6c77e 0x41314092d613df5ed046f66ac782469a07871e3bc190c4fb2554cdc331844a30f5c44ff6d0e0fc2f96fc082f6) (nl 141660878 0x50c58f12b1a5a5fcab07a500424b4e61a7b5df94842a17370b6efb5c19fd24024f78524b77e29a05f5062fc20 0x5502a5b75a378482763c906afa950636e9ed114329045156f5be33e55219a411303eee18b632bd43d129f9e4c)) (N 142025377 (nl 142025376 0xaa733c99d16e1985a11e0d149420bd4c85ca0416b06f25b28151cc4b86f8ed29c5f994da34b89c4b765bf34bee6 0x4572ae8de1578baa45c1f52f3b52288ba41d2cad345486aa9211afacd106b377b7efb9f4ec25d72b1ed30edd0) (nl 142025378 0x49afc59be2fe806eef68b8f6bd9b910af42f9df52b36d5259f0670e760197c6d496194963c5320f0d62290356 0x5592d7f85cfd62d055c656926700243b7c0b30f21ca89de45a38a9b1150dcf697825ef508d124d51cc52a13fc))))) (N 145070972 (N 144706472 (N 143596778 (N 143596776 (L 0xaa7dff0a25e026ae24198e222d832673f93d4cbaff81f300ee37a9c561047b9400b19dc690998f01fa2cfbb3096) (nl 143596777 0x413106f598857ed149b77dea206e2cbd0439cb69cbaa976ad5981a389c90fdeb283b8e8fe58399f1b20277120 0x50c086fbd16d985333260db30999082620ce9b5046083e8307ba43fce1517cf7e2273ebf168b974f5a4dfa7f6)) (N 144706470 (nl 143596779 0x55073e7c96b352c4c01a39cf73e841c2ce7525ecf33a3a56b73899933d7934c77db237b5e18607ca22a9d079c 0x192d3717ec7ba13145308ecdd89ee0711bcfffaf5d526c76f029cc0c4d62130b64a13bfbc91b7c0486887cfc36) (nl 144706471 0x176d093226893dbdc161fb7c02ef67bcd19eb3c6f110984c29d2be9ba542d1c6aed84988676b4f49319d23fc 0x9e7ab9a82825b2d049ae5aeee0d65907cd6e18c5a56fa1fecfc4b6a1500ff2a5a51b376d28d3ab7ab8ea2a56))) (N 144706478 (N 144706476 (nl 144706473 0x15c6e2165073b0b6d7cc4b6aa8acc682d2ded85b5002ad74f6cd3cb1a035d1a3bcf779eb3ebeca872b6bac2fc 0x16577c110e38a7385fd19b61585524e8607ad0c8427a2452bfc218829a0ed2a4599784a13a5e24f24fc4f4230) (nl 144706477 0x1775c7eb7e6fb6a05d92b910407c3820264fdbfe250f76faf607f26f07b1893e6c35b1b123d218d76fedcb0c 0x118916939465c467c3f899276df659eea4043d4d2abf18a53d392a33e7390fa35a841f3225534bd17b7cffa36)) (N 145070970 (nl 144706479 0x15c62d383c0290415c3447f555b37741d9cc615a491a2b1b9a90b0566e013fc0215941a216f9d181299ef62dc 0x165a440386e11d043a007dce271d533c26fa9f3bf8ebe0687117ff1d32c07745eeb76b45407e17b1ef6143440) (nl 145070971 0x176d0932587b09b1c90c4c90252492549fd5fd7eeca18ffb62516ff4c02f90d8920b2dcef2ed73eaf1b2d480 0x9e7ab9a85a177ebe120481364c0ca823d39cb7576ec2c8aa0013190895b2545986ac93b76327baebd887da56)))) (N 145297778 (N 145070978 (N 145070976 (nl 145070973 0x15c68fc7fba2e58ff927a9817eded949d8d28d749f69b5331a787b2ff291c2683d0f495d81040087c213836fc 0x165fec9489d7a708a83b29fcb6a9e3cc04d6f289f31edbbfef189ceb6e11cefe9b1e11332ce6a578d0bf618d6) (nl 145070977 0x25574081421dafa66fc222e5da4c1068300df31d3d74ce741a75f705952c4e9cdedbb5a7b2b2f335c6be77dcb0c 0x789b7d928837316b6d13f017d98cacc103e41c4a5871bad9eec07b04e4513c8f834f55e57f8b982bd424800de6)) (N 145297776 (nl 145070979 0x193d44c66300aeee38657e930e3c08a1d10887e067910aee817d6771a41458f0cf1b81300902b7c14669eef68c 0x165a43fe85d0f5d4287db854c64a5110b8295359c0be785578a8accb95b1cd915b4a7329579dfd1afdb0e97b6) (nl 145297777 0x41314092d613df5ed046f66ac782469a07871e3bc190c4fb2554cdc233ada6942c77b7ddebcba5d596fc082f6 0x50bbf21f6c524bc4c86367671f0ef5a4a081eacfa4cfcd9fe30f578f4fd1c745c4a1b61b96ca12c3eeb084c20))) (N 145548878 (N 145548876 (nl 145297779 0x55077819d43e264fad25dc8bae63129a0af64be4b3a81586abd716049178732fe0f916613a890806d12a0b69c 0x192d3ab1c0544e69f4014929111eaf97146c4040e5b657f35f2a2754f890fd06771ab6fccbc55ee9bf3f35d736) (nl 145548877 0x4572ae8dcd7302310570a9813a7dfa8c539e246169446d6f94be69293718739727218e5562b0e09bb691b6690 0x49afc59bd043d3f5e2104ae7a25867b97d638ad760bab071d27022f92eadd50b96ed32ee7c965c66e070fe966)) (N 146488470 (nl 145548879 0x5592d7f86a19c82077b65df2e64001fb27d4690eee03ec3942d01b8d8c4a2ca40221e75553bf42ce279e33adc 0x19368afbf8f34ebb7f060dd0e720f9c668384721a30e30bd8ef34fdbf1d482f10e79a2d3e7dee1c06fb19269f0) (nl 146488471 0x5ddecd25c3d407bfa943b6e101ae00524f0f1814a288c176ec74ea4608ffecd344ad91a4c864bf68c93c9ed8 0xa1b03e05e19063f8930538625a690adf6cd910d41ca157e47f07b8de6e30a2c21de9bb9a61ab427f30348c38))))))) (N 151015839 (N 147112176 (N 146771971 (N 146528971 (N 146488477 (N 146488473 (L 0x15fe163cfb6fc4841aed2aa3379e9a6bf6e8be791c65b34079596eee1e5c67f1eebf09815d6eccc5465fd7ed8) (nl 146488476 0x16d248d5b924b629ed7b691d71c545b25dd652667c8feff59c64e54c64f022cade945a54c5b272302157d057e 0x5de57d1ce8ee0327dc6f381b5c0ad4c4ebb63d602b69830a01332065937d75ab124bcbc494a4cd643919b400)) (N 146488479 (nl 146488478 0xa1b6edfd06aa21f4a803f83dfd27fcbb5c64c831a38b27930baa681bdd8a4af6c8ef12df46d85d3a4091bc18 0x15fe813c6dc17b432970ab3a621f9b919b3c7547bf22d92ab46a5ddcaf711626bb7c2bdeb086ee1d3fe7c6400) (nl 146528970 0x16d2b3d52b761538bcb4e919dcdd96ca8cc8d591543b8f76751f05b446d01df1fda78123200c39ed9887ef55e 0x176d093226893dbdc161fb7c05d314a751f6566e21edcad328ea7167fc96335ade014716c38eaf95555b60e4))) (N 146528977 (N 146528973 (nl 146528972 0x9e7ab9a82825b2d049ae5aeee3ec92d2e01714bc9be432f113db4b189934e9bbd80243ff57f885c990e2aa7e 0x15c6e21b5faa82e792e8c4af2031c8db0ebe1523010ec84b491018e1e8b07173e4103233d65f991ac6531884a) (nl 146528976 0x165c4a85a8267ac6773a1715102bbb6e62f45d1bd54d98f8b1724f10a524a1a121f75724ececc129221f57f18 0x1775c7eb7e6fb6a05d92b910407c3820264fdbfe250f76faf607f26f07b1893e6c35b1b123d218d76fedcb0c)) (N 146528979 (nl 146528978 0x9e7e9554476644440e460474f2981483e7116f5960838ad7072d3b10ae9bc6e34a75879d1a8a00b0cbf57a5e 0x15c63543a6ff7a190ece260be976335db570381333f4c78bb8c77b12a4f43b053c689beff03ad2cd69144c272) (nl 146771970 0x165a43fe7e2504d3e9bd701111f2bd5bb2331c1f995402717385d355f76dddcc79d18356feaac4a495db43440 0x176d0932587b09b1c90beda6738b93c55d02f2c646749f64198cc44dbc3ada20991296eb3adf3434e5315c80)))) (N 147014970 (N 146771976 (N 146771972 (L 0x11892709a91b368651a95b9e00b59fdfe4a436e32af4c95f0ad7d498e4a9c784899594cf6ef10760ce862a73e) (nl 146771973 0x15c63dae50b8025fe634d25187261ebc4cacb36a77c34037fd193a7d38df917ba5fa6b599a63bf8b60bd97be4 0x165fec9489d7a708a83b29fcb6a9e3a8fd80e0572535b4bcde89464f1971b3d0e5e36481f1efdad01d93c55be)) (N 146771978 (nl 146771977 0x2556f8682195be81cc9e53445b4e3d49326951febe895676f5fc5ab679483ae52082220073f67f3dbe0eb5f94b4 0x789bc6e04e79956414f186ae159f1b2e3185c53dfaa1d5a89a13f6774a91819c68138b1d9b9e86778cb4556476) (nl 146771979 0x193cfb789caefa5293ea82d386696e129032675524c6c5d94de04e053b48e6f21d833e1c2be890a865f865ad1c 0x1655af2220b5a6719aa82da4090ac2682c9be7d987e52c26406e245c0439e69bcb50b4e2486b8015f7578d49e))) (N 147014976 (N 147014972 (nl 147014971 0x176d0932587b09acb04c1c3f7e1e8ddcf016e43d0b03d270a17c2f14615bc083c9729f313b86490efa519080 0x9e7ab9a85a177ebe120481364cda42575901c27e90691173f91b859d5b8362fa759c7f1b2bac07d064e81e7e) (nl 147014973 0x15c63dae50b8025fe634d251872c4f4c86fff194939c8fe34ba37fad3010d7994d52a45583c5b6b22e57f7fe4 0x165fec9489d7a708aa63eb6b066c5b9137a6b854fdd9be8a0226d5472b6ae60d02eace4ffed5408263f9f212e)) (N 147014978 (nl 147014977 0x255745161e9585a24b5d50de9a2464e55b836846026fd8d8fc3d81a4b0f1d0a539a636e098e95d1f65eeb7dcb0c 0x789bc6e04fa5402ba5c70d8f075663fba2ab8f1b4f110bdb846040b1052e0255313782eab6f4942b77f9058e0e) (nl 147014979 0x193d44c6646b9d1a5bd4bdc9875966560eb46a22548e82a3eced10753075e8ff6f1d9457aa4c5e474bd00efd1c 0x165a43fe7e2504d3eb2661d92645d6f82a9bb36de7c6e82db806266b5207286163a8de6001fd39addaf461ad0))))) (N 149063739 (N 147249879 (N 147112179 (N 147112177 (L 0x41314092d5ded5cd2dd791aec14ab66dd5ec093700e2fb4b07222333b41b14bd7e2ae498a0e0fc2f96fc082f6) (nl 147112178 0x50c58f12b18b2133d9cff2a23f2f864b8ee8551223d3325f2a57d408b21711b5dd76f813614c3787794f2ba10 0x5502a5b75a30a6e6c291c7521b1a63879876228fd4c565538bfaf5dbf3b2025976ad08954bc799b75d638b69c)) (N 147249877 (nl 147249876 0x192d3ab1c054196321d161289aae280c2b8939691504d9328a10f2c8b39a33f0b94ce8d98adf697ee3cf35d736 0x4135d56f3afa5ec517f7147c0a889c5f597d8e3b2869fc0d1ce4b250fdf9b7e7cdb4d75e5b7dfc8f8557c2120) (nl 147249878 0x50c555757417456f24782c7f9b373484a46895b2b5b562a7e9047dc2167411c3bd6d9a3a059ab3795a4dfa7f6 0x55026c1a1ca926c912bfff22e6109f944bf6899dcd66f13769163f5f5c4972625351244df752388a6e09f896c))) (N 147371379 (N 147371377 (nl 147371376 0x192d843e141c444e43db212e6c09d26a9125b54f8ed74e78d3d54d5969c414aae3e4a340b093317b65cd1be458 0x4572ae8dcd7302310570a9813a7e91c8e96de3cbb481bab1ce25a5b403f9bb0bd774fb9538919307023344d68) (nl 147371378 0x49afc59bcf4ec41dd229f583644bb70105465c3e4c8fb14824b6919ebd4d1b3083c6a5fa7742074964710758e 0x5592d7f85cfd69097044baab99b7f0a9597fad8d93b7f2dba01126af400cfbe9aa4389077e096450abde94054)) (N 149063737 (nl 149063736 0x19368afbf8f34ebe3e7895352cb6a9eeba73cef94d14530a1b01ed42dd0f5f53daa8d7ffb214a3b38c719269f0 0x4fb27199156b5f899271a01852977ef65e14d184f091b6d47b387e2d088f2f0d5d4c4225f059eb08c9c1ca120) (nl 149063738 0x53ef88a71712544e3c1863dfd523035166b22a59dfeba03663f18b040ffa27478d37d782870395eb44de14550 0x582c9f4bbeaf2027d45412adbcd05dc6b3046f653984fea4657b3bb8ff38e1d30abdfc98f4d2390bac384079c)))) (N 150642664 (N 150521704 (N 150521701 (nl 150521700 0xaa7407269dd697ee332af56a8542a23fafc7c6d2162aa919e6defbef89caf9e3f1eec22f8d6a74b0da896545c36 0x695aab7b2a91311a65a9d007fabbd253b6a6262da850581155dedc39c6dcd42f4bff52e55f4ede21f16486a6) (nl 150521702 0xad2c1c5b4e38bdd6d50a48f3cccb86d84064c8a44532673918840b201cbf40ef0fee9de6c6aef70b75f0e6c0 0x228a772928fca22a7d376e86f1388014ce1e9044524d7ab3644771fc14759b8a282cb26936bfda7d9b4dce10c)) (N 150642661 (nl 150642660 0x24414aaf7e6c54b81ae602374e22026022857042e71785ff52b23f67859c480e5682c098566120107c928ea46 0x6de015e6242985fc0744eedf7904b1140a03fb287d333f1b859776a059a33941626f9d2676aa301195407ffe) (nl 150642662 0xb1b193f18929106cecb0d7cc35493be636ebb848e0148996c7c4d24c4d361561febdfc520072cf6bac4301be 0xb164eae524f30b420ab60b6be763c53904864c3ef695c6c7eae104acfa0fac129277ea35313258bada407a64))) (N 150764739 (N 150764737 (nl 150764736 0x2489a14fb319cfb22980fcd1a597af1f7bc91ee668bff1b205db0e76531fe6119e9f77c33846955e59e11139e 0x4fb2ab3652f633147f7d45cbda946cf5c9144cb5bb899d426e25f375a54fb4c85ac3e52f3199b84b818c22050) (nl 150764738 0x53efc244549d27d9292409935d1ff150d1b1a5a61f28693b4c841f30523521348c3a3edf09f98001066fd7c20 0x582cd8e8fc39f3b2c15fb86144cd4bc61e03ea95ee8c8c3bf10389c10f7948c07df6f127be553a6921f4e369c)) (N 151015837 (nl 151015836 0xaa7407269dd697b49dceab756003f7eb55844c4adf00a8c628234f8f411604654d1760989c5a4a70e26700d3736 0x4fbbd4ef1d305c0811994c69617da9b024410c7f2e8d66788154fd68c3477fababb133b72a6f81dde4350da50) (nl 151015838 0x53f8ebfd1ed750ccbb401030e3d71d4787468c80a1a133ff8bfa023682fa21c36a536c3b1587424361925a6c0 0x583602a1c6741ca6537bbefecbc974153b0f048685614534a03fa941284540fa34913c800add53a7fc892ffe4)))))) (N 152838337 (N 152440862 (N 152319902 (N 152319896 (N 152319894 (L 0xaa6bd0f8a4ee511368ab4fb2d8c8b4c03e7a9657b04904284460cca98fb083f39e5e2284f324d50a95b1317407e) (nl 152319895 0x6b5fa79385af12ebcd1fe6d816fe22741e29f2c5b34644518367a06f796c26e53d999863519d9e09532475ce 0xaf311873a36b6f24b6e168596fbb3b4ca441b37a7b0d55cf174eb0275b74098b9b3b494de5da8e909935b608)) (N 152319900 (nl 152319898 0x22b463ddf723f1913a20efe402e2b621158fa7d09c4704433dffc98a609b19a635cd77dd67ba1e9ac8ff466f4 0x24619a6a8b78f7e4a91d97080030dce543507f16c65078feb8ee71f19a99ab874ab7295a83b56987672ff6088) (nl 152319901 0x6b7500b254ba0c5c2c905714ce5f369ca69ad3efaa16a8722849ab36a86fc62bc564bc2ed171d7f6f63e96be 0xaf46719272762b28f82517376f7e6c76c3dd65b8437beab1f9665c70528e57dc57d4273901eb6ceadccfe8c8))) (N 152440856 (N 152440854 (nl 152319904 0x22b5b96fe414b830cb68bf6b5333fb42189ffa5d25e3245653892ee02c17cb731e124c510fc048db557daf7e4 0x2462effc786966d3fb1b65f4911971f8d0ff9dff84db12a86aaacfa3f6f450d5aeffc8fff5fc3d3d0b6999348) (nl 152440855 0x1aca3f452ec2d47731fcad48de0dee7714ccfc0642fce3abd65150ea96e49cf02f32207fb354f9a1d7ef73cce 0x1f075653330e033f48c0cf7ec330c493cb5ca4c3e4ee343c6c81eeb1eea804876f6dba1fb24a9fb7bb895d90e)) (N 152440860 (nl 152440858 0x23446cf7d806951573df1fde4859b8dc2b9aeb0739f0bb6c4329202a1221d3b069c704ea84d53f8adb4fcb1b4 0x24a94ca9257f9e2c6401984d4f1e34f6c117625f1f8227e6bf10bb256ac72b2c6c0da37e986d61287cc73eaee) (nl 152440861 0x6ffa6b1d4e78232d6836f1e3161bee492f99260d9c00158d50f06773ca658e02beb78a3620ec49d06c171d16 0xb3cbe928be0c5c399fa1b45afaa754e88d0969bf0d716ca9271ccff893fb7e903e5398163b2d74acb0b88aae)))) (N 152579137 (N 152474371 (N 152440864 (L 0xb4190f50a49580b144f7455bf4678d1697cc74e51b827a95130ec4eedb464dd43c57f250bb537e5b0dd75354) (nl 152474370 0x24ab46a325bd88a19face7427356fa3615254fb977e1e414617f7fda547749feccf547410d418190930069c8e 0x5cbebaf263e7ed7f48632eda0bc0c98f16d242369ae28e273bf249c4906f676bb0b19354a9a7d0abeb05e536)) (N 152474373 (nl 152474372 0xa0902bd27e5739c9e2cf6b5234ab5699f54a814d40b4ea98cc69dd1caccb772d077c8d56cc8b7ad023e092ce 0x15ec1519c2b0b408c3163ba603ae0a01250a8d471051267801db3c8c4e010c002aabe6f5207b0abbe9a55fe2c) (nl 152579136 0x16c047b284540e6d186c0046dcb3cf9ade477272aeb111503e67652adc188d1f9bfeee825968847f4b3d44f06 0x4309de6fc9d22f5a18e4c00bfe4c893f8da98ecd9e4307fc09e3cd40c602bc1aa8ca603864ac2514e98c22050))) (N 152716837 (N 152579139 (nl 152579138 0x50c58f12b18b2133d9cff2a23f2f864b8ee8551239c38b3591bcf96a2d99d532efbd774ace057b59d50896fe0 0x5502a5b75a30a6e6c291c7521b1a63877d54ca98702e4774e1280cb3ac52539854342e3851b2b7cdd0318b69c) (nl 152716836 0xaa744aaae20cfd57b8a80671572582aabc4b26224ae3cb5affb95ceff87d9cbbe7417594afa258a9af04b0d3736 0x4fb27199156b6531d8976e8977b6e10914e133301d0b1a3f3d2d4c9398398ad23e7c14ed2bb171af52fa314e0)) (N 152716839 (nl 152716838 0x53ef88a7171259f6823e3250fa4265641d7e8c1ec20d1ee72ef7f9475ea0e111a273d9fc18225f8cacde14550 0x582c9f4bbeaf25d01a79e11ee1efbfd969d0d10e917141e2ddec7904e1c248a9212ae18acab741ee53bfb318c) (nl 152838336 0xaa80f377a8951c317079048318b95b8f0191068ab277d8f33a84b8191a653381d9ee4a165de333f75734b110a26 0x4fbbd4ef1f259bc6b607effb7072c35bfc1dc06c86ee7cd3c68de96e71bdf2d00e1116b72a79fe81f7109ce40))))) (N 154279524 (N 154263324 (N 154263318 (N 152838338 (L 0x53f8ebfd21015db382c13bfd9a4ff3af8d7977ff0cf00a82f217b2edfe014773b567100864ed7e3fe9dc632e8) (nl 152838339 0x583602a2040d28ea1e32d2ca7c5988806983672a24349ab05c0167a6f68e1c00f641b3752598f07b55cc17fe4 0xaa6bd0f8a4ee511368ab4fbbbeb13b17b70611575b26d13f77171dd9720eed4ac0bc059b4b64d50a95b1317407e)) (N 154263321 (nl 154263319 0xf77da35e1254e98b1a9e939f9770daaf436d3576895985db7d2576e88985f2e61b8d8e1395c15ac72d92f1f6 0x13b4f21696e0952925e1157ab126d930ace4467945dbf0d519ace1e147479ed7548ffccad8e9e5d1f293295b6) (nl 154263322 0x278183d7f5fc219f79c9146bc58f273c9edccc1b3b17cf7cce34359bc71ce2e9777530dc34d70f59c1a84e1f0 0x28e6634ddfa520ebdefdec186d40d766555a5e049db0a0eaab55a978b243e3463a08cfd8a3436c5ea52dcf9f6))) (N 154279518 (N 154263327 (nl 154263325 0xf79cc29752aca789a1f4377b8556ab12728b252f7b62bb571e79b768f8a41b5340afcd7f0a1fe83401c5653e 0x13b6e40a2ae611090e566fb870053636dfd62574d4fc842cd24beccc8e4c27ed508fe782532ecbc0bfd6511e6) (nl 154263328 0x278375cb8a018ff5def640ad102b90691d52d4736fc5ddb9eab2302ea8e33e71bd53f6cfc08063e402eb75538 0x28e8554173aa9ccbc77346562c1f346c884c3d002cd1344263f4b463f9486c5c3608ba901d88524d7270f6d3e)) (N 154279521 (nl 154279519 0xf4ad75dca4c371aeec72381377caf1cee7a057d5d07e441374e8651d7c381c2b46cbed461c3211a09732060d 0x1387ef3e80077dab62fe4fc1ef2bd202a326a4821d43390f64fecdce8f2ceb25b747d526831a3df611040c1b6) (nl 154279522 0x275000b058bddf92ee359ae3443c7f1951044b4b0a2a6e3fc8473e53e5655091d6fb7ec88e764f18564bedef6 0x283baacd78ea13680b7bb426b41a7f9e1481154db2cb4b40fd6356df76d84889da6ccc9b4ff326ee4fba7fb96)))) (N 154531236 (N 154401096 (N 154279527 (nl 154279525 0xf49bb691aea28b92358cbf3cda4d43c89bbee3fbda0d1946bddc18293bc8505a11ff2dacbfc345940bb0bf31 0x1386d349d0a56f49978ff8348553f6ec2205cf5b82936e1577cd719b1f82233eb75191190693bceca653f7de6) (nl 154279528 0x274e968ad5d17690f7307e5b231f383b76b49b6e5b206f15bf454f2d27d10b63cd9f186bb4244c0dab7e3fb26 0x283add099d1207f62c5a210d92f7318318cb19fab4337df43f91a80d8b5ede7aa07a0b4d75a123e3a4ecd17c6)) (N 154401098 (nl 154401097 0x4352351666b2363ea26033374b2f2632daf2da5a5dafd6417d4963037ea3d686a8bddd09b52f7a5e81d5285b6 0x50c58f12b18b2133d9cff2a23f2f864b8ee8551239c38b3591bcf988131bf5d4637369c236ed0196b9b2ebfe0) (nl 154401099 0x5502a5b75a30a4129f7ee01988a2535f4d472930624da0e8a37028198de774b80b0975e8e38e38708db9f2a5c 0x192d3ab1c0541960625ed9c4551877e3d94db1916afeb6e5fe025561c85f578ded1db3adc0aaec7f3ef8f4daf6))) (N 154652736 (N 154531238 (nl 154531237 0x430e734c2ffd108964c56e1a29ff12622dc5892784af1807841efa479113ccf0a4530be19fe022c67d0277120 0x53ef88a71712544e3c1863dfd5230354e465f4a55a647451d6350f30fb5ca1fa8d010c0ab410c5eb44de14550) (nl 154531239 0x582c9f4bbeaf2027d45412adbce7fea7de5cfeb9f67f7ea26bf6a14e482e43b069d310818090b5afbf145379c 0x19537ea467b4222cb5805d99b4ed04ba46f31c1f04c4b783222aae748efddc14f5f09be6aae5090e776afb1036)) (N 154652738 (nl 154652737 0x474b4c6ac275b3f5523f031f59f4625f5e3dcd3f760b7abb56f4ad8e81438c0250c3936b05e52e4f876b61690 0x4b886378c41ca8b9fbe5c6e6dc424306811ace3ee6ab255319f2c136439490c1bcce133cd8806940e24e0c4ce) (nl 154652739 0x5597aa5ae423f9c46b3664194bb4d8b6f7dd511691a1a84fc0f78c4b7b9da88a7efa437ead1fd19303b07490c 0x195414d9c83071f49d5eab3bf3f7484277628938d5ff1de06b5b0292a653994cf587eb522f9e3afa1571fe89a6))))))))

set_option maxRecDepth 200000 in
private def T_R2_S3 : WTree := N 884228244 (N 861580650 (N 849965240 (N 839759229 (N 829553245 (N 829553238 (N 829553234 (nl 829553233 0x87999cdb2ee7b2921eb2e23719ad3a782aa 0x889895a50bf981a0977309ad27db8ab5dc4) (nl 829553235 0x306066cff4eaa52fbb7349ff4ef83756bef6 0x2fbf0fd20b7884fb14890eaa526fb6688604)) (N 829553240 (nl 829553239 0x2e8f247b642239eb1ad88650c076c9e6aaa 0x2f8e1d45413408f99398adc6cea51a245c4) (N 829553241 (L 0x19629ba0048470f56e85b021638257255dc4) (nl 829553244 0x25f824917e53ece46951beeb4ad5c248b96b6 0x1232af60bea2e2ba110494b40a8f3f8b7c4)))) (N 829553252 (N 829553247 (nl 829553246 0x1331a82a9bb4b1c889c55980a19c3528644 0x1430a0dbb76bbf137e92fbb5d1f848b5c84) (N 829553250 (L 0x6db106a5f877c40a08611413f491c1ffd4c) (nl 829553251 0x149d21bed26b1992a2daa8eb56ab7471c6 0x248cae5ca3880a7a2edd204c3990784ce0))) (N 839759226 (nl 829553253 0x5400d772979052a3925ace587453f4f300 0x5ec073416a850a20c2f3b3c67a331dee6c0) (N 839759227 (L 0x1ee2767521c194d7356cf01cdcac0ba383aa) (nl 839759228 0x35fa9df9b2f7d8a646b8cadf2053cd0c17f6 0x1ef26601bf92b1c81cf8f2943d8c396cdac4))))) (N 839759250 (N 839759241 (N 839759239 (nl 839759238 0x355946fbe613422e6d9f738338f534c4b304 0x2da13da18274cc992707250ab0171e25a6a) (nl 839759240 0x2f9bef895b0dc9d9146951a792fe40291c4 0x1961be7bc2e6d690da48c60658fb1428a9c4)) (N 839759245 (nl 839759244 0x249196c707784028f927bf9bf809d89cd2ade 0x12429f2a79cb386cce2dcdf725e4c65f7aa) (N 839759246 (L 0x134197f456dd077b46edf56d3413169d2c4) (nl 839759247 0x144090a5729414c63c9ac584ed2f6395944 0x1d43ed11cd4249a106f63a2df1f4794c4234)))) (N 849965221 (N 839759252 (nl 839759251 0x5beb420b6be315198c150226f07ef8e26 0x25370e17202cd232aac8c076d3ecf36940) (N 839759253 (L 0x54ffd40e4a15adcf72cc4c0162387b9508) (nl 849965220 0x5eb007b0e9a052fac422e61f11ba86bfae8 0xa606ed3edd1a434cc8d375a2949db44d6b54))) (N 849965223 (nl 849965222 0x8eeec5ba4be3ff7db93ce0be53891dbc9876 0x8efeb546e9b51c6ea083a1d2cb0e39b4bd1c) (N 849965238 (L 0xa56596411035acd4f11c61c6f0dc2df31b04) (nl 849965239 0x2da1500103cfc61b99f200a0ff419045a6a 0x2f9c01e8dc68c35b87539336a91d4083584)))))) (N 852152245 (N 849965253 (N 849965246 (N 849965244 (nl 849965241 0x19629cc5fc9a2dd8b4354dfab84154f39a84 0x232b08fc909cac27ea7cc2548be1927b663c6) (nl 849965245 0x1242b189fb2631ef41180f863c03c65f7aa 0x1341aa53d83800fdb9d836fc4a32169d2c4)) (N 849965250 (nl 849965247 0x1440a304f3ef0e48af8469c962008044a04 0x8d503c56f1e467475c181aad0d6669957b1c) (N 849965251 (L 0x5bfda18cc886e249a162651396f8f8e26) (nl 849965252 0x2538340f35f70f05ac1d96a59e54936940 0x5500fa065fc545f6a17a3a52401f59dd30)))) (N 852152238 (N 852152221 (nl 852152220 0x5ec1063d756ff3fe0dd0d79145258b533d0 0x16f94d6b764d94599e23f6aada18ea44d6b54) (N 852152222 (L 0x8eeec5ba4cfcfd597ccc7a44a31234f82476) (nl 852152223 0x8efeb546ebead62a95389594a32d150a3d1c 0xc383fdfdd7c13e6ffdfbaa083b0ae9304386))) (N 852152240 (nl 852152239 0x2ea1442a41f4e55a5290ed39be6ec9e6aaa 0x2fa03cf41f06b468cb5114afcc9d1a245c4) (N 852152241 (L 0x1962e076b0c40147cdc44c943cc378255dc4) (nl 852152244 0x232b15adb264833a84f8050d713ee61051b06 0x1244cf0f9c758e2948bcfc441d6154abb04))))) (N 861580628 (N 852152251 (N 852152247 (nl 852152246 0x1343c7d979875d37c17dc110b46e4a48984 0x1442c08a953e6a82b64b629ecff048b5c84) (nl 852152250 0xa9be8f0181a99055498315166234a639819c 0x15bf1cacaf95d0861f884b2b11c1080126)) (N 852152253 (nl 852152252 0x25aea94a80b2c16dab8ac28bf4a60bdc40 0x5522d26074bb09970de13ce853d3f4f300) (N 861580626 (L 0x5eca8b16cb5134a6cbc1e1253d31bf86b10) (nl 861580627 0x1ee2767521c198feaef541ed05599a6743ea 0x35eaae7d540bdb7181b345e2df9e9c89b01e)))) (N 861580635 (N 861580632 (nl 861580629 0x1ef26601bf92b5ef968144646639c8309b04 0x3558f25f04deff14e597267efc9607038304) (N 861580633 (L 0x869ab774c16b7abca358f8a3009e72582aa) (nl 861580634 0x8895695c9a0477fc90bb253fe385945ba04 0x3050775393b30af29e97c123a3bf7b38531e))) (N 861580645 (nl 861580644 0x2fbf0fd20b7877a18737618222792acbd204 0x12429f2a7e345d4f25e573dc8c077011fea) (N 861580646 (L 0x134197f45b462c5d9ea59b529a35c04fb04) (nl 861580647 0x144090a5886e55fad9c814acfc805ff6a74 0x6db106a5f8843b5d8e5fbf25c7c794c4234))))))) (N 882673022 (N 871786653 (N 871786633 (N 871786620 (N 861580652 (nl 861580651 0x5c10010e17753804bcb6aafdf7196d486 0x451606d4fb486365bb160c8a5f0a7318e0) (nl 861580653 0x550591e6b6b9381514b2392d1d695a7018 0x5ec073416a9185f6ea275af4852fa0e6cb8)) (N 871786622 (nl 871786621 0xa5f6fdc27e2e461803dbce9766d0f1817a54 0x8eeec5ba4be403a532c5321ae879a55c555e) (N 871786623 (L 0x8efeb546e9b520961a0bf32f5ffec1547a04) (nl 871786632 0xa56541a42f0169bb6914156a7ebe2deade1c 0x8689cb47b6f7a9bb8ebb48a7ded75e782aa)))) (N 871786646 (N 871786635 (nl 871786634 0x88847d2f8f90a6fb7c1cdb3d88b30eb5dc4 0x30603531627c88dbef512d8f36410fe18c06) (N 871786644 (L 0x2fbebb352a443f71e59930fc8ac5c4d6c2c4) (nl 871786645 0x1242b189ff902c6a6dea85f96300ea11fea 0x1341aa53dca1fb78e6aaad6f712f3a4fb04))) (N 871786650 (nl 871786647 0x1440a30561cef51904096f9d9aaf2a8a35c 0x6da01a78ee106a5c79c1752ec3669957b1c) (N 871786651 (L 0x5c22608f7344534caf58d03f7a8b91486) (nl 871786652 0x45172ccd1112a038bc6ae2b929639759c0 0x5506b7decc8374e81610e4bb63c75d2900))))) (N 873293244 (N 873293223 (N 873293221 (nl 873293220 0x5eaf8714601db4f5d58910fd80cea57a5a0 0xa5f6fdc27e2e4399ee239d3e7fb5dca4db74) (nl 873293222 0x8eded763e50cf6e24face689a3e31d49461e 0x8efe82826295c0f8e87ea734ecfc39bb7044)) (N 873293233 (nl 873293232 0xa56596411035aa56db64306e09c111d2de1c 0x87999cdb2ee8965cff594bc0e70ffe782aa) (N 873293234 (L 0x889895a50bfa656b78197336f53e4eb5dc4) (nl 873293235 0x30509b77dcd9c35a0dc97fe0bdef95304346 0x2fbf0fd20b787967c8a8d4c0f7f318088604)))) (N 873293251 (N 873293246 (nl 873293245 0x1244cf0fa0c5d4647a1792863bdfd4dac04 0x1343c7d97dd7a372f37fff0805f1171f15c) (N 873293247 (L 0x1442c08b031d2cde6bb966baaccecb0485c) (nl 873293250 0x6db106a5f88456dab86c5d2fb5d0639819c 0x359e156a89206ca93bfce8c07c38959486))) (N 873293253 (nl 873293252 0x458da2085a3d5d90c808fdbf5372112f80 0x557d2d1a15ae324021aeffc18dc7ecb700) (N 882673020 (L 0x5ec073416a91e3ebacb90ec7c240eab44e0) (nl 882673021 0xa606ff51023b3d2f01857ae0ed73024d8954 0x8eedc7e3a8473a589aac4d05921fa55ce186)))))) (N 883499227 (N 882673047 (N 882673028 (N 882673026 (nl 882673023 0x8efdb7704618574981f30e1a09a4c155062c 0xa56596411034e56e278d206b03c2c18ba72c) (nl 882673027 0x1ed1795bea434f1d4bc25ec76239745463aa 0x35fa6c5b23eeffee179a3c37a8ca2c91dd06)) (N 882673044 (nl 882673029 0x1ef1247a67cc1933e4d96a8aead99be2bac4 0x3558f25f04de345b5467ae895bac84f59fc4) (N 882673045 (L 0xf492d9f290ee35c593f8b5975eba9014ea) (nl 882673046 0x17ace6d7be593220128f648958aca94f745c 0x179cf74cac9bfb7c9b8ca9e7803daa8e111c)))) (N 883499220 (N 882673051 (nl 882673050 0x1d42de4efdb4a8399bdbbdfec03182e474dc 0x358e4f359463bb986116892f0cbf44ab8e) (N 882673052 (L 0x457ddbd36580ac7fed19008fefa44886a8) (nl 882673053 0x556d66e520f1812f47dc2d616c8ae2fde8 0x5eb9b14942396b892d57218d75370a27a88))) (N 883499222 (nl 883499221 0xc20cfceeb4134944b687ca6b8018cf1f6a74 0x8eddc8a11465b9c3cf92589503831d494f06) (N 883499223 (L 0x8efd73bf91ee83da686419404c9c39bb792c) (nl 883499226 0x11571e58634d6ffb3463e15f6509d31d51a86 0x1ee2767521c194d7356cf0cfcda1f35f63aa))))) (N 883499252 (N 883499245 (N 883499229 (nl 883499228 0x35ead2a19e4c3dbefdb36299748e9b945446 0x1ef26601bf92b1c81cf8f3472e822128bac4) (nl 883499244 0x355946fbe613422e6d9f72f1bc1d7af8e304 0xf481edc5867b388f7a4c92047c63105104)) (N 883499247 (nl 883499246 0x1132f359f7333a02658b25b56edb7a9995c 0x144090a59a2fe67a923423765c50010945c) (N 883499250 (L 0x1d43ed11cd4249a106f62f0bd39289f4659c) (nl 883499251 0x359f3b629ede330fa4681b337d739b014e 0x458ec8006ffb23f7306a929460589edc68)))) (N 884228223 (N 884228220 (nl 883499253 0x557e53122b6bf8a68a1067fbc7c687f328 0x5eca9d764cad4abc4d810532f16bef47dc8) (N 884228221 (L 0xa5f721e6c86ddcd73cdfa02a603a6370ea74) (nl 884228222 0x8eded763e50cf6e24face689a3e31d49d246 0x8efe82826295c0f8e87ea734ecfc39b3452c))) (N 884228227 (nl 884228226 0xa56596411035aa56db64306e09c111d3f66c 0x1ed2881ebaea8c3bcbdcecc673e715a5e3aa) (N 884228228 (L 0x35ead2a19e4b7230ba9bd9df61d00a8c2046) (nl 884228229 0x1ef2333d3873565264f3f7d8765f86cabac4 0x355946fbe6133fb057e7423fe9dc73f0af04)))))))) (N 916300986 (N 904588412 (N 894382401 (N 894382387 (N 884228250 (N 884228246 (nl 884228245 0x1244cf0fa0c5d4647a1792863c030a994ea 0x1343c7d97dd7a372fb7cb1964573ba1655c) (nl 884228247 0x1442c08aab185bf49c7288aa90dd8b0485c 0x1d43ed11cd424b58d997040e90d50639819c)) (N 884228252 (nl 884228251 0x15c28e94f0ccfc3c8473b1d431739b014e 0x25b21b32c1e9ed241076293514589edc68) (N 884228253 (L 0x5529b630f728df1e81c40b89a9c687f328) (nl 894382386 0x5eca9d764cad0844b4fbddca6f633b415c8 0x1ee3aa91addd4f897f2c13699acc4b2441aa)))) (N 894382394 (N 894382389 (nl 894382388 0x3ba7d05362e65388350faab5f5300299119e 0x1ef39a1e4badbed52842d39ba98e33174344) (N 894382392 (L 0x355e727300a3b03807e14a4674715d750c34) (nl 894382393 0x86adf93d7ecd98ba0ea339b15200d81f46a 0x88a68d9fb6159cb4cab9bc87fe71cdde244))) (N 894382398 (nl 894382395 0x39c9bdf034d715c3ab1a4ab1f00ec57f655e 0x2fc43b4925c1beb3059201ae2eab1930cb34) (N 894382399 (L 0x2d2a41743e8c78cc1ef0c5b943b6f8d91aa) (nl 894382400 0x2f24f35c17191a35b0605d8d504009d2344 0x195b5ea1b76157334e8ba447bc440b300c34))))) (N 904588392 (N 894382413 (N 894382411 (nl 894382410 0xcf7f3b50fe2f74e43381b695ccc701c3d1e 0x8f0e683820e7ae8ea054039de2ff871c6) (nl 894382412 0x4845ed479bdf8ace594fe2145dc8d4b620 0x5835785957505f7db411c1718d9dd81018)) (N 904588381 (nl 904588380 0x5f37c99b0510c0472e69fa981f8a9849138 0xabb41f988d08be2eb73834a3c37b3f0e7a54) (N 904588382 (L 0x8eeff9d6d7ffba3002ff659b6cfec18912b8) (nl 904588383 0x8effe96375d0297babd0f8a6d74731ac9884 0xa56ac1b82ac61ade8b61b77ccfa5082abb04)))) (N 904588399 (N 904588394 (nl 904588393 0x86ae0b9d002967d556a84931d591fdbf46a 0x88b78c2c41e61269fc77e934f1184838604) (N 904588395 (L 0x39c9ae29fec8b5d21c9766da14399a289e46) (nl 904588398 0x2fc409aa96b81db0ec553155ab43a033841c 0x2d2a53d3bfe847e766f5d7d61ab072d91aa))) (N 904588401 (nl 904588400 0x2f2505bb9874e950f8656faa273983d2344 0x447d902f24051865f8b4a11e89e1d60e545c) (N 904588410 (L 0xcf7f4db07f8b43ff7b86c8bdfa320657606) (nl 904588411 0x8f20c7b97cb6c9d6a5664dcea2a3d31c6 0x4847133fb1a9c7a15aa4b843283074d9c0)))))) (N 915474781 (N 906094995 (N 906094982 (N 906094980 (nl 904588413 0x58369e516d1a9c50b5706cffd3fbdac900 0x5f37dbfa866c8f62766f0cc04cf59cdca20) (nl 906094981 0xabb41f988d08bd5a0550245e0c17f7f85b74 0x8eefa539f6cb73c3b356d81dac05e6760378)) (N 906094992 (nl 906094983 0x8eff94c6949be23aaa405aedd038aa128844 0xa56ac1b82ac616b711d966203ab480933b04) (N 906094993 (L 0x87b8936264d622de46c18683bbea9dbf46a) (nl 906094994 0x88b78c2c41e61269fc77e934f1184838604 0x39c9bdf033bd6cc0bee967ec0b82da120f46)))) (N 906095010 (N 906094999 (nl 906094998 0x2fc43b4925c1beb305920b838e271014b71c 0x2e2a47fcfe002952bd12131acb8e67621ea) (N 906095000 (L 0x2f2940c6db11f86135d1b228d3b18d73384) (nl 906095001 0x195a1e405d30c4697f87ea44c9e19ba8649c 0xcf816b3620d9d8d2b8bded5e275bd097c86))) (N 906095012 (nl 906095011 0x38cdfbdd29b79411da405be86f4b7471c6 0x48bd887afad484f96642d3495230784ce0) (N 906095013 (L 0x58ad138cb64559a8c10e8805fdfc59dd30) (nl 915474780 0x5f3f434e3aff3b37f728ee70af959a028e0 0xabb431aab228efc705a23eeb47ba8fda8954))))) (N 915474800 (N 915474787 (N 915474783 (nl 915474782 0x8ef109bfa0bcb431c8c99b5d601b81899ee0 0x8f00f94c3e8d237d719b2e68ca63f1b4d56c) (nl 915474786 0xa56ad3ca4fe713dda35b032040fe732df72c 0x1ed3bd613f1c007e93ab764130de9211616a)) (N 915474789 (nl 915474788 0x3ba7c08d2df19bd34f8a713ddc302ca8ef46 0x1ef4556a33367195ec7c6c4c5fdd993e6304) (N 915474798 (L 0x355e40d4719ad5c8064b97506148a5c1911c) (nl 915474799 0x2d2a53d3bfc2e4a19cfab9dcc80ef8486aa 0x4a17c758f9f669d319ea71c47719a05ba55c)))) (N 915474813 (N 915474810 (nl 915474801 0x195b2d032857b47962bbe03523f9c573215c 0x2360d18276cc55d3cbf81337b39e39b46fc6) (N 915474811 (L 0x38be35a834fae30100776107ff4f44ab8e) (nl 915474812 0x48adc2460617d3e88c79d868e2344886a8 0x589d4d57c188a897e73bb710aaf0a295e8))) (N 916300981 (nl 916300980 0x5f3e46eaebb3f5161a967fb69f3f50d0cc8 0xbc6f9847bbcb8b1604f0dd3f69af9a72ea74) (N 916300982 (L 0x8ef0b522bf886dc579210ddf9f22a6760c60) (nl 916300983 0x8f00a4af5d58dc3c700a90afc3556a1ac52c 0xbc000b7bcc06a8d0743c91424740c651a7e0))))))) (N 926406554 (N 917029989 (N 916301011 (N 916300998 (N 916300988 (nl 916300987 0x1ee465dd9566031ef54dbbed2a29111c616a 0x3ba7d05362e652c1f1dd059cc46f278c2046) (nl 916300989 0x1ef4556a33367195ec7c6c4c5fdd993e6304 0x355e727300a4745a78a0ea3f8b1fb18e141c)) (N 916301000 (nl 916300999 0x2d2b6296906a2f0b3b964cd3f37df2a16ea 0x2f14198e8e0116821333ce23d120e26b59c) (N 916301001 (L 0x195b70b3dc8187e87c3cfec9b882c208b09c) (nl 916301010 0xcf7f3b50fe2f74e433810473e6a80c56706 0x38cf21d53f755a7843c8f30c70039b014e)))) (N 917029982 (N 916301013 (nl 916301012 0x48beae7310924b5fcfcb6a6d52e89edc68 0x58ae3984cc03200f296fe5198340f9dd30) (N 917029980 (L 0x5f3f55adbc5b24e97c30094fc96a6bb0988) (nl 917029981 0xabb41f988d07f5101b083171d30bf430ea74 0x8ef0b522bf886dc579210ddf9f22a6768fa0))) (N 917029986 (nl 917029983 0x8f00a4af5d58dc3c700a90afc3556a1ac52c 0xa56ac1b82ac6df00fc2161170f4b2b95eb04) (N 917029987 (L 0x1ee465dd9566031ef54db21880143362e16a) (nl 917029988 0x3ba7d05362e58a6998c46b26d4a19b4c2046 0x1ef4556a33367195ec7c6c4c5fdd993e6304))))) (N 926406540 (N 917030001 (N 917029999 (nl 917029998 0x355e727300a4745a78a0ea3f8b1fb18e141c 0x2e2a47fcfe002952bdef8893646c59e06aa) (nl 917030000 0x2f2940c6db11f8613f5381f0c683fbe819c 0x195a1e4057b0775ae2937c63c82287a8649c)) (N 917030011 (nl 917030010 0xcf816b3620d9d8d2b8bded5e275bd097c86 0x18f27507916423a523d489ad24039b014e) (N 917030012 (L 0x28e201a56281148cafd7010e06e89edc68) (nl 917030013 0x58599ca397c00687212388a76540f9dd30 0x5f3f55adbc5b24e97c30094fc96a6bb0988)))) (N 926406547 (N 926406542 (nl 926406541 0x954b5503446ef7361da14fc99472c2428954 0x8ef20796445c1664d413c915550039f76186) (N 926406543 (L 0x8f01f722e22d3355bb23736bb0c253fd562c) (nl 926406546 0xa569d5f3ad60d26b8bdc76c0814ba6c6466c 0x1ed5b90e86582da79a998452b3d72b4a7a6a))) (N 926406549 (nl 926406548 0x253ee3e5c037a3426789821c28e85f10ef46 0x1ef5642d03e0f7be33b090163c749df2321c) (N 926406552 (L 0x355d3211a20a208406cb616a42b5c4cac41c) (nl 926406553 0x86cdc671782288523baf7839cce652babaa 0x4fb1fe82d67e9450d1e488a4778d0e40465c)))))) (N 927187411 (N 927187383 (N 926406572 (N 926406570 (nl 926406555 0x39c9ae29e5a004c1e647085596768ec61806 0x2fc409aa972b63677d0ad55306d1fd8d041c) (nl 926406571 0x39ce2d23bff1c0e041a860cbd947c4ab8e 0x46b214fecc9f0b74bc15bae261fcc049c0)) (N 927187380 (nl 926406573 0x59ad44d34c7f8677286e04fe391362fde8 0x26757e78fe2356f162437d4a10d6a8d0cc8) (N 927187381 (L 0xabb40fd2592dbcd7040efcabd665ce4c0954) (nl 927187382 0x8ee00ca66a5aaeb7dab11df285e3bcec0c60 0xc19c602b54dacaa7740f1676195d7d13c246)))) (N 927187392 (N 927187387 (nl 927187386 0xa56a90199cd71152d17ff1e2b98e935a6a2c 0x1ee4ba7a77b68b74a4134ed0f51d948efa6a) (N 927187388 (L 0x3ba7e2658806843d62a529e33b9f01775446) (nl 927187389 0x1ef4aa0725edd04572c1ce33ce9e2592e51c 0x355e848525c4a9371fda8c1fad038c8b545c))) (N 927187394 (nl 927187393 0x86bef7ca0a9d4708787c4c6d2b340e13bea 0x88b78c2c41e6126a0a3994c36f16a53569c) (N 927187395 (L 0x39c9d00258dd9d75ec9ab897f2de8168df46) (nl 927187410 0x2fc44d5b4ae1f04b53fc15bfebb254af135c 0x38cf21d53f7c00078323f4b3601f44ab8e))))) (N 927916388 (N 927916381 (N 927187413 (nl 927187412 0x48beae731098f0ef0f266c1443044886a8 0x58ae3984cc09c59e69f21f66209ed7a528) (nl 927916380 0x5f3f55adbc5b3f7fb9321206b5d435f1008 0xabb431aab7a779a10c5ba10e3a73a7a17928)) (N 927916383 (nl 927916382 0x8ee11b693b01ed7fbeb430c0ae9d1bba2d86 0xc19c8203a429680aabc26548051576226e86) (N 927916386 (L 0xa56ad3ca5100e243d556bfab17e6cb15f72c) (nl 927916387 0x1ed4cc2410df82d93a834ac79b646bc465c4 0x3ba7e26591ebb3063ae4711b197877312c46)))) (N 927916395 (N 927916392 (nl 927916389 0x519032be7f32caf1e51424082d59fd370fdc 0x355e848526de779d51d6495198c5f983205c) (N 927916393 (L 0x87bddd30781a5476c8f06c87cc11de13bea) (nl 927916394 0x88bcd5fa552a867a23437053dfff1ead69c 0x39c9d00258dda76e437b7b74d3e4f8cca4c6))) (N 927916411 (nl 927916410 0x2fc44d5b4ae1f04b53fc15f422367b4ec75c 0x18f275078fda523d82890490901fd76ba8) (N 927916412 (L 0x28e201a560f743250e95515a00ef20d228) (nl 927916413 0x58ad138cb64cd3e9e9a0fd98b10737a528 0x5f3f55adbc5b3e98cc274a7dc50e61415c8))))))))

private def tS1Of (k0 : ℕ) : WTree :=
  match k0 with
  | 0 => T_R2_S1_0 | 1 => T_R2_S1_1 | 2 => T_R2_S1_2
  | 3 => T_R2_S1_3 | 4 => T_R2_S1_4 | _ => T_R2_S1_5

private def chkA2R1Tuple (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  let u0 := u1Of k0; let u1 := u2Of k1; let u2 := u2Of k2
  let u3 := u2Of k3; let u4 := u2Of k4; let u5 := u2Of k5
  let tid := ((((k0 * 15 + k1) * 15 + k2) * 15 + k3) * 15 + k4) * 15 + k5
  let raw := T_R1.get tid
  if Nat.beq (raw % 2) 0 then
    chkR1Entry u0 u1 u2 u3 u4 u5 1 10935000000 bon0 (raw / 2)
  else
    allLt 6 fun c2 => skipIf (bitAt u2 c2) (
      allLt 6 fun c3 => skipIf (bitAt u3 c3) (
        chkR1Entry u0 u1 u2 u3 u4 u5 1 10935000000 (bon23 c2 c3) (T_R1_FB.get (tid * 36 + c2 * 6 + c3))))

private def chkA2R2Tuple (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  let u0 := u1Of k0; let u1 := u2Of k1; let u2 := u2Of k2
  let u3 := u2Of k3; let u4 := u2Of k4; let u5 := u2Of k5
  let tid := ((((k0 * 15 + k1) * 15 + k2) * 15 + k3) * 15 + k4) * 15 + k5
  let h := T_R2_HDR.get tid
  let h0 := h % 648; let h1 := h / 648
  let tS1 := tS1Of k0
  !Nat.beq (h0 % 6) (h1 % 6) &&
  chkR2Slot1 u0 u1 u2 u3 u4 u5 k0 k1 k2 k3 k4 k5 1 1 87480000000 5123230218137569996800000000000000000000000000000000000 tid h0 tS1 T_R2_S2 T_R2_S3 &&
  chkR2Slot1 u0 u1 u2 u3 u4 u5 k0 k1 k2 k3 k4 k5 1 1 87480000000 5123230218137569996800000000000000000000000000000000000 tid h1 tS1 T_R2_S2 T_R2_S3

private def chkA2At (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (k0 : ℕ) : Bool :=
  let cw0 := cw1Of k0
  allLt 15 fun k1 =>
    let cw1 := cw0 + cw2Of k1
    allLt (15 - k1) fun d2 =>
      let k2 := k1 + d2; let cw2 := cw1 + cw2Of k2
      allLt (15 - k2) fun d3 =>
        let k3 := k2 + d3; let cw3 := cw2 + cw2Of k3
        allLt (15 - k3) fun d4 =>
          let k4 := k3 + d4; let cw4 := cw3 + cw2Of k4
          allLt (15 - k4) fun d5 =>
            let k5 := k4 + d5; let cw5 := cw4 + cw2Of k5
            skipIf (!cwValidH4 cw5 4) (f k0 k1 k2 k3 k4 k5)

/-! The twelve checks below are cut by `k1`: one kernel check for each value, so that no check needs much memory. -/

private def chkA2K1 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (k0 k1 : ℕ) : Bool :=
  let cw0 := cw1Of k0
    let cw1 := cw0 + cw2Of k1
    allLt (15 - k1) fun d2 =>
      let k2 := k1 + d2; let cw2 := cw1 + cw2Of k2
      allLt (15 - k2) fun d3 =>
        let k3 := k2 + d3; let cw3 := cw2 + cw2Of k3
        allLt (15 - k3) fun d4 =>
          let k4 := k3 + d4; let cw4 := cw3 + cw2Of k4
          allLt (15 - k4) fun d5 =>
            let k5 := k4 + d5; let cw5 := cw4 + cw2Of k5
            skipIf (!cwValidH4 cw5 4) (f k0 k1 k2 k3 k4 k5)

private lemma allLt_of : ∀ n (p : ℕ → Bool), (∀ k, k < n → p k = true) → allLt n p = true
  | 0, _, _ => rfl
  | n + 1, p, h => by
      simp only [allLt, Bool.and_eq_true]
      exact ⟨h n (by omega), allLt_of n p fun k hk => h k (by omega)⟩

private lemma chkA2At_of (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (k0 : ℕ)
    (h0 : chkA2K1 f k0 0 = true)
    (h1 : chkA2K1 f k0 1 = true)
    (h2 : chkA2K1 f k0 2 = true)
    (h3 : chkA2K1 f k0 3 = true)
    (h4 : chkA2K1 f k0 4 = true)
    (h5 : chkA2K1 f k0 5 = true)
    (h6 : chkA2K1 f k0 6 = true)
    (h7 : chkA2K1 f k0 7 = true)
    (h8 : chkA2K1 f k0 8 = true)
    (h9 : chkA2K1 f k0 9 = true)
    (h10 : chkA2K1 f k0 10 = true)
    (h11 : chkA2K1 f k0 11 = true)
    (h12 : chkA2K1 f k0 12 = true)
    (h13 : chkA2K1 f k0 13 = true)
    (h14 : chkA2K1 f k0 14 = true)
    : chkA2At f k0 = true := by
  have h : ∀ k, k < 15 → chkA2K1 f k0 k = true := fun k hk =>
    match k, hk with
    | 0, _ => h0
    | 1, _ => h1
    | 2, _ => h2
    | 3, _ => h3
    | 4, _ => h4
    | 5, _ => h5
    | 6, _ => h6
    | 7, _ => h7
    | 8, _ => h8
    | 9, _ => h9
    | 10, _ => h10
    | 11, _ => h11
    | 12, _ => h12
    | 13, _ => h13
    | 14, _ => h14
    | n + 15, hk => absurd hk (by omega)
  exact allLt_of 15 (chkA2K1 f k0) h

set_option maxHeartbeats 1600000 in
private theorem a2_r1_0_ok : chkA2At chkA2R1Tuple 0 = true := by
  have h0 : chkA2K1 chkA2R1Tuple 0 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R1Tuple 0 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R1Tuple 0 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R1Tuple 0 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R1Tuple 0 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R1Tuple 0 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R1Tuple 0 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R1Tuple 0 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R1Tuple 0 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R1Tuple 0 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R1Tuple 0 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R1Tuple 0 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R1Tuple 0 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R1Tuple 0 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R1Tuple 0 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r1_1_ok : chkA2At chkA2R1Tuple 1 = true := by
  have h0 : chkA2K1 chkA2R1Tuple 1 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R1Tuple 1 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R1Tuple 1 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R1Tuple 1 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R1Tuple 1 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R1Tuple 1 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R1Tuple 1 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R1Tuple 1 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R1Tuple 1 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R1Tuple 1 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R1Tuple 1 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R1Tuple 1 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R1Tuple 1 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R1Tuple 1 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R1Tuple 1 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r1_2_ok : chkA2At chkA2R1Tuple 2 = true := by
  have h0 : chkA2K1 chkA2R1Tuple 2 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R1Tuple 2 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R1Tuple 2 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R1Tuple 2 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R1Tuple 2 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R1Tuple 2 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R1Tuple 2 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R1Tuple 2 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R1Tuple 2 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R1Tuple 2 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R1Tuple 2 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R1Tuple 2 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R1Tuple 2 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R1Tuple 2 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R1Tuple 2 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r1_3_ok : chkA2At chkA2R1Tuple 3 = true := by
  have h0 : chkA2K1 chkA2R1Tuple 3 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R1Tuple 3 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R1Tuple 3 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R1Tuple 3 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R1Tuple 3 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R1Tuple 3 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R1Tuple 3 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R1Tuple 3 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R1Tuple 3 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R1Tuple 3 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R1Tuple 3 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R1Tuple 3 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R1Tuple 3 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R1Tuple 3 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R1Tuple 3 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r1_4_ok : chkA2At chkA2R1Tuple 4 = true := by
  have h0 : chkA2K1 chkA2R1Tuple 4 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R1Tuple 4 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R1Tuple 4 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R1Tuple 4 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R1Tuple 4 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R1Tuple 4 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R1Tuple 4 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R1Tuple 4 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R1Tuple 4 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R1Tuple 4 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R1Tuple 4 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R1Tuple 4 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R1Tuple 4 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R1Tuple 4 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R1Tuple 4 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r1_5_ok : chkA2At chkA2R1Tuple 5 = true := by
  have h0 : chkA2K1 chkA2R1Tuple 5 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R1Tuple 5 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R1Tuple 5 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R1Tuple 5 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R1Tuple 5 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R1Tuple 5 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R1Tuple 5 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R1Tuple 5 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R1Tuple 5 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R1Tuple 5 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R1Tuple 5 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R1Tuple 5 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R1Tuple 5 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R1Tuple 5 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R1Tuple 5 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r2_0_ok : chkA2At chkA2R2Tuple 0 = true := by
  have h0 : chkA2K1 chkA2R2Tuple 0 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R2Tuple 0 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R2Tuple 0 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R2Tuple 0 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R2Tuple 0 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R2Tuple 0 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R2Tuple 0 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R2Tuple 0 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R2Tuple 0 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R2Tuple 0 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R2Tuple 0 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R2Tuple 0 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R2Tuple 0 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R2Tuple 0 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R2Tuple 0 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r2_1_ok : chkA2At chkA2R2Tuple 1 = true := by
  have h0 : chkA2K1 chkA2R2Tuple 1 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R2Tuple 1 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R2Tuple 1 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R2Tuple 1 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R2Tuple 1 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R2Tuple 1 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R2Tuple 1 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R2Tuple 1 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R2Tuple 1 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R2Tuple 1 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R2Tuple 1 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R2Tuple 1 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R2Tuple 1 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R2Tuple 1 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R2Tuple 1 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r2_2_ok : chkA2At chkA2R2Tuple 2 = true := by
  have h0 : chkA2K1 chkA2R2Tuple 2 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R2Tuple 2 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R2Tuple 2 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R2Tuple 2 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R2Tuple 2 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R2Tuple 2 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R2Tuple 2 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R2Tuple 2 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R2Tuple 2 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R2Tuple 2 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R2Tuple 2 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R2Tuple 2 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R2Tuple 2 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R2Tuple 2 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R2Tuple 2 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r2_3_ok : chkA2At chkA2R2Tuple 3 = true := by
  have h0 : chkA2K1 chkA2R2Tuple 3 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R2Tuple 3 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R2Tuple 3 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R2Tuple 3 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R2Tuple 3 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R2Tuple 3 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R2Tuple 3 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R2Tuple 3 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R2Tuple 3 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R2Tuple 3 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R2Tuple 3 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R2Tuple 3 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R2Tuple 3 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R2Tuple 3 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R2Tuple 3 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r2_4_ok : chkA2At chkA2R2Tuple 4 = true := by
  have h0 : chkA2K1 chkA2R2Tuple 4 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R2Tuple 4 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R2Tuple 4 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R2Tuple 4 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R2Tuple 4 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R2Tuple 4 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R2Tuple 4 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R2Tuple 4 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R2Tuple 4 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R2Tuple 4 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R2Tuple 4 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R2Tuple 4 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R2Tuple 4 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R2Tuple 4 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R2Tuple 4 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

set_option maxHeartbeats 1600000 in
private theorem a2_r2_5_ok : chkA2At chkA2R2Tuple 5 = true := by
  have h0 : chkA2K1 chkA2R2Tuple 5 0 = true := by decide +kernel
  have h1 : chkA2K1 chkA2R2Tuple 5 1 = true := by decide +kernel
  have h2 : chkA2K1 chkA2R2Tuple 5 2 = true := by decide +kernel
  have h3 : chkA2K1 chkA2R2Tuple 5 3 = true := by decide +kernel
  have h4 : chkA2K1 chkA2R2Tuple 5 4 = true := by decide +kernel
  have h5 : chkA2K1 chkA2R2Tuple 5 5 = true := by decide +kernel
  have h6 : chkA2K1 chkA2R2Tuple 5 6 = true := by decide +kernel
  have h7 : chkA2K1 chkA2R2Tuple 5 7 = true := by decide +kernel
  have h8 : chkA2K1 chkA2R2Tuple 5 8 = true := by decide +kernel
  have h9 : chkA2K1 chkA2R2Tuple 5 9 = true := by decide +kernel
  have h10 : chkA2K1 chkA2R2Tuple 5 10 = true := by decide +kernel
  have h11 : chkA2K1 chkA2R2Tuple 5 11 = true := by decide +kernel
  have h12 : chkA2K1 chkA2R2Tuple 5 12 = true := by decide +kernel
  have h13 : chkA2K1 chkA2R2Tuple 5 13 = true := by decide +kernel
  have h14 : chkA2K1 chkA2R2Tuple 5 14 = true := by decide +kernel
  exact chkA2At_of _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

open scoped Classical

private abbrev MCore (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1


-- ============================================================================
-- Shared bridge lemmas from checkSchedH4 to close_of_k7_exact_sched
-- ============================================================================

private lemma allLt_spec : ∀ n (p : ℕ → Bool), allLt n p = true → ∀ k, k < n → p k = true
  | 0, _, _, _, hk => by omega
  | n + 1, p, h, k, hk => by
      simp only [allLt, Bool.and_eq_true] at h
      by_cases heq : k = n
      · exact heq ▸ h.1
      · exact allLt_spec n p h.2 k (by omega)

private lemma nat_ble_eq_true (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
private lemma nat_blt_eq_true (a b : ℕ) : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
private lemma nat_beq_eq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b := by simp [Nat.beq_eq]
private lemma nat_beq_eq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private lemma pop6_eq_card (a : ℕ) (ha : a < 64) :
    pop6 a = (univ.filter fun t : Fin 6 => bitAt a t.1 = true).card := by
  have h : ∀ x : Fin 64, pop6 x.1 = (univ.filter fun t : Fin 6 => bitAt x.1 t.1 = true).card := by decide
  exact h ⟨a, ha⟩

private lemma fut6_eq_card (a : ℕ) (ha : a < 64) (t : Fin 6) :
    fut6 a t.1 = (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ bitAt a t'.1 = true).card := by
  have h : ∀ (x : Fin 64) (s : Fin 6),
      fut6 x.1 s.1 = (univ.filter fun t' : Fin 6 => s.1 < t'.1 ∧ bitAt x.1 t'.1 = true).card := by decide
  exact h ⟨a, ha⟩ t

private lemma perm720_lt6 (pid : ℕ) (hpid : pid < 720) (t : Fin 6) : perm720 pid t.1 < 6 := by
  have h := allLt_spec 720 perm720OkOne perm720_ok pid hpid
  unfold perm720OkOne at h
  simp only [Bool.and_eq_true, nat_blt_eq_true] at h
  fin_cases t
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private lemma perm720_inj (pid : ℕ) (hpid : pid < 720) {t1 t2 : Fin 6}
    (heq : perm720 pid t1.1 = perm720 pid t2.1) : t1 = t2 := by
  have h := allLt_spec 720 perm720OkOne perm720_ok pid hpid
  unfold perm720OkOne at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false] at h
  by_contra hne
  fin_cases t1 <;> fin_cases t2 <;> simp_all

private lemma stairOk6_spec (b : Fin 6 → Bool) (s : Fin 6 → ℕ)
    (h : stairOk6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) = true) :
    ∀ k : ℕ, (univ.filter fun i : Fin 6 => b i = true ∧ s i ≤ k).card ≤ k := by
  unfold stairOk6 at h
  simp only [Bool.and_eq_true, nat_beq_eq_true, nat_ble_eq_true] at h
  have hcnt : ∀ k : ℕ,
      (univ.filter fun i : Fin 6 => b i = true ∧ s i ≤ k).card =
      (if b 0 = true ∧ s 0 ≤ k then 1 else 0) + (if b 1 = true ∧ s 1 ≤ k then 1 else 0) +
      (if b 2 = true ∧ s 2 ≤ k then 1 else 0) + (if b 3 = true ∧ s 3 ≤ k then 1 else 0) +
      (if b 4 = true ∧ s 4 ≤ k then 1 else 0) + (if b 5 = true ∧ s 5 ≤ k then 1 else 0) := by
    intro k
    rw [card_filter, Fin.sum_univ_six]
  intro k
  by_cases hk : k ≤ 5
  · rw [hcnt k]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · have h6 : (univ.filter fun i : Fin 6 => b i = true ∧ s i ≤ k).card ≤ 6 := by
      calc (univ.filter fun i : Fin 6 => b i = true ∧ s i ≤ k).card ≤ (univ : Finset (Fin 6)).card := card_filter_le _ _
        _ = 6 := Fintype.card_fin 6
    omega

private lemma pf_eq_need_sub_one_sub_fut (A : Fin 7 → Finset (Fin 13)) (need : Fin 13 → ℕ)
    (v : Fin 13) (hneed : (univ.filter fun t : Fin 7 => v ∈ A t).card = need v)
    (t : Fin 7) (hvt : v ∈ A t) :
    (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card + 1 +
      (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t').card = need v := by
  have hu : (univ.filter fun t' : Fin 7 => v ∈ A t') =
      ((univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ∪ {t}) ∪
      (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t') := by
    ext t'; simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
    constructor
    · intro hv
      rcases lt_trichotomy t'.1 t.1 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h1, hv⟩)
      · exact Or.inl (Or.inr (Fin.ext h2))
      · exact Or.inr ⟨h3, hv⟩
    · rintro ((⟨_, hv⟩ | rfl) | ⟨_, hv⟩)
      · exact hv
      · exact hvt
      · exact hv
  have hd1 : Disjoint (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') {t} :=
    disjoint_left.mpr fun t' h1 h2 => by
      have := (mem_filter.mp h1).2.1; rw [mem_singleton.mp h2] at this; omega
  have hd2 : Disjoint ((univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ∪ {t})
      (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t') :=
    disjoint_left.mpr fun t' h1 h2 => by
      have hgt := (mem_filter.mp h2).2.1
      rcases mem_union.mp h1 with h1a | h1b
      · have := (mem_filter.mp h1a).2.1; omega
      · rw [mem_singleton.mp h1b] at hgt; omega
  rw [← hneed, hu, card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton]

private lemma avail_lb_hit (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (v : Fin 13) (Sc : Finset (Fin 13)) (hv_not : v ∉ Sc) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let N3 := ((L3.filter fun b => v ∈ b).biUnion id).erase v
    12 + (N3 ∩ Sc).card ≤
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc).card +
        Sc.card + 2 * (L3.filter fun b => v ∈ b).card := by
  intro L3 N3
  let T3 := L3.filter fun b => v ∈ b
  let G2 := L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc
  have hc3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have := hb3 b (mem_filter.mp hb).1; have := (mem_filter.mp hb).2; omega
  have hN3_card : N3.card = 2 * T3.card := by
    have heq : N3 = T3.biUnion fun b => b.erase v := by
      ext x; simp only [N3, T3, mem_erase, mem_biUnion, id_eq, mem_filter]
      constructor
      · rintro ⟨hxv, b, hb, hxb⟩; exact ⟨b, hb, hxv, hxb⟩
      · rintro ⟨b, hb, hxv, hxb⟩; exact ⟨hxv, b, hb, hxb⟩
    rw [heq, card_biUnion]
    · rw [sum_congr rfl (fun b hb => by
        rw [card_erase_of_mem (mem_filter.mp hb).2, hc3 b (mem_filter.mp hb).1]),
        sum_const, smul_eq_mul, mul_comm]
    · intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro x hxa hxb
      have hxv := (mem_erase.mp hxa).1
      have h2 : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
      have hc2 := card_le_card h2; rw [card_pair hxv.symm] at hc2
      have := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hab
      omega
  have hU_sub : (univ.erase v) \ (N3 ∪ Sc) ⊆ G2.biUnion (fun e => e.erase v) := by
    intro w hw
    have hwv : w ≠ v := (mem_erase.mp (mem_sdiff.mp hw).1).1
    have hw_notN : w ∉ N3 := fun h => (mem_sdiff.mp hw).2 (mem_union_left _ h)
    have hw_notS : w ∉ Sc := fun h => (mem_sdiff.mp hw).2 (mem_union_right _ h)
    obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwv.symm
    have he2 : e.card = 2 := by
      have hle := hb3 e heL
      by_contra hne2
      have hge3 : 3 ≤ e.card := by
        have h2 : ({v, w} : Finset (Fin 13)) ⊆ e := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl; exact hve; exact hwe
        have := card_le_card h2; rw [card_pair hwv.symm] at this; omega
      exact hw_notN (mem_erase.mpr ⟨hwv, mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, hge3⟩, hve⟩, hwe⟩⟩)
    have he_pair : e = {v, w} := by
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ e := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl; exact hve; exact hwe
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hwv.symm, he2])).symm
    have hdisj_e : Disjoint e Sc := by
      rw [he_pair, disjoint_left]; intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl; exact hv_not; exact hw_notS
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heL, he2, hve, hdisj_e⟩, mem_erase.mpr ⟨hwv, hwe⟩⟩
  have hG2_le : (G2.biUnion (fun e => e.erase v)).card ≤ G2.card := by
    calc (G2.biUnion fun e => e.erase v).card
        ≤ ∑ e ∈ G2, (e.erase v).card := card_biUnion_le
      _ = ∑ _e ∈ G2, 1 := sum_congr rfl fun e he => by
          have h := (mem_filter.mp he).2; rw [card_erase_of_mem h.2.1, h.1]
      _ = G2.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hsub_u : N3 ∪ Sc ⊆ univ.erase v := by
    intro x hx; refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rcases mem_union.mp hx with h1 | h2
    · exact (mem_erase.mp h1).1
    · exact fun heq => hv_not (heq ▸ h2)
  have hdiff : ((univ.erase v) \ (N3 ∪ Sc)).card = 12 - (N3 ∪ Sc).card := by
    rw [card_sdiff_of_subset hsub_u, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hle12 : (N3 ∪ Sc).card ≤ 12 := by
    calc (N3 ∪ Sc).card ≤ (univ.erase v).card := card_le_card hsub_u
      _ = 12 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hunion : (N3 ∪ Sc).card + (N3 ∩ Sc).card = N3.card + Sc.card := card_union_add_card_inter N3 Sc
  have hle2 : 12 - (N3 ∪ Sc).card ≤ G2.card := by rw [← hdiff]; exact (card_le_card hU_sub).trans hG2_le
  change 12 + (N3 ∩ Sc).card ≤ G2.card + Sc.card + 2 * T3.card
  omega

set_option maxHeartbeats 800000 in
private lemma close_of_k7_checkSchedH4 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : MCore L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Fin 6 ≃ Fin 6) (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 6, slotV i = v)
    (A6 : Finset (Fin 13))
    (hA6_sub : A6 ⊆ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2))
    (hdisj_A6 : Disjoint (S 6) A6)
    (vs : Fin 13)
    (hA6_stair : ∀ k : ℕ, (A6.filter fun v =>
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
        (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
          (if v = vs then 1 else 0) - 1) ≤ k).card ≤ k)
    (u need base : Fin 6 → ℕ)
    (hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc)
    (hneed : ∀ i : Fin 6, need i + (if slotV i ∈ A6 then 1 else 0) =
      7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card -
        (if slotV i = vs then 1 else 0))
    (hbase : ∀ i : Fin 6, base i = (if slotV i = vs then 1 else 0) + (if slotV i ∈ A6 then 1 else 0))
    (bon : ℕ → ℕ → ℕ) (wit : ℕ)
    (hbon : ∀ i c : Fin 6, slotV i ∉ S (σ c).castSucc →
      bon i.1 c.1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).biUnion id).erase (slotV i) ∩
        S (σ c).castSucc).card)
    (hchk : checkSchedH4 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (need 0) (need 1) (need 2) (need 3) (need 4) (need 5)
      (base 0) (base 1) (base 2) (base 3) (base 4) (base 5) bon wit = true) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  unfold checkSchedH4 at hchk
  simp only [Bool.and_eq_true, nat_beq_eq_true, nat_blt_eq_true] at hchk
  set pid := wit / 68719476736
  have hpid : pid < 720 := hchk.1.1.1.1.1.1.1.1.1.1.1.1
  let a : Fin 6 → ℕ := fun i =>
    match i.1 with
    | 0 => wit % 64 | 1 => (wit / 64) % 64 | 2 => (wit / 4096) % 64
    | 3 => (wit / 262144) % 64 | 4 => (wit / 16777216) % 64 | _ => (wit / 1073741824) % 64
  have ha_lt : ∀ i : Fin 6, a i < 64 := fun i => by fin_cases i <;> exact Nat.mod_lt _ (by omega)
  have hpop : ∀ i : Fin 6, pop6 (a i) = need i := fun i => by
    fin_cases i
    · exact hchk.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.1.2
  have hround : ∀ t : Fin 6,
      roundOkH4 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
        (base 0) (base 1) (base 2) (base 3) (base 4) (base 5)
        (perm720 pid) bon t.1 = true := fun t => by
    fin_cases t
    · exact hchk.1.1.1.1.1.2
    · exact hchk.1.1.1.1.2
    · exact hchk.1.1.1.2
    · exact hchk.1.1.2
    · exact hchk.1.2
    · exact hchk.2
  let perm := perm720 pid
  let cols : Fin 7 → Fin 7 := fun t =>
    if ht : t.1 < 6 then (σ ⟨perm t.1, perm720_lt6 pid hpid ⟨t.1, ht⟩⟩).castSucc else 6
  have hcols_inj : Function.Injective cols := by
    intro t1 t2 heq
    by_cases h1 : t1.1 < 6 <;> by_cases h2 : t2.1 < 6
    · simp only [cols, h1, h2, ↓reduceDIte] at heq
      have hσ := σ.injective (Fin.castSucc_inj.mp heq)
      have hp := perm720_inj pid hpid (t1 := ⟨t1.1, h1⟩) (t2 := ⟨t2.1, h2⟩) (congrArg Fin.val hσ)
      exact Fin.ext (Fin.mk.inj hp)
    · simp only [cols, h1, h2, ↓reduceDIte] at heq
      have := congrArg Fin.val heq; simp at this; omega
    · simp only [cols, h1, h2, ↓reduceDIte] at heq
      have := congrArg Fin.val heq; simp at this; omega
    · exact Fin.ext (by omega)
  let A : Fin 7 → Finset (Fin 13) := fun t =>
    if ht : t.1 < 6 then
      univ.filter fun v => ∃ i : Fin 6, slotV i = v ∧ bitAt (a i) t.1 = true
    else A6
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    if ht : t.1 < 6 then
      if hv : ∃ i : Fin 6, slotV i = v then
        base hv.choose + fut6 (a hv.choose) t.1 + bon hv.choose.1 (perm t.1)
      else 0
    else
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
        (7 - 2 * d3 v - (if v = vs then 1 else 0) - 1)
  have hmemA_big : ∀ (t : Fin 7) (ht : t.1 < 6) (i : Fin 6), slotV i ∈ A t ↔ bitAt (a i) t.1 = true := by
    intro t ht i
    simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hb⟩; rw [← hslot_inj hj]; exact hb
    · intro hb; exact ⟨i, rfl, hb⟩
  have hneed_eq : ∀ v : Fin 13, (univ.filter fun t : Fin 7 => v ∈ A t).card =
      if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = vs then 1 else 0) else 0 := by
    intro v
    by_cases hvP : v ∈ P
    · have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
      obtain ⟨i, rfl⟩ := (hslot_mem v).mp hvP
      have hsplit : (univ.filter fun t : Fin 7 => slotV i ∈ A t) =
          (univ.filter fun t : Fin 7 => t.1 < 6 ∧ slotV i ∈ A t) ∪
          (univ.filter fun t : Fin 7 => t = 6 ∧ slotV i ∈ A t) := by
        ext t; simp only [mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h; by_cases ht : t.1 < 6
          · exact Or.inl ⟨ht, h⟩
          · exact Or.inr ⟨Fin.ext (by omega), h⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      have hdisj : Disjoint (univ.filter fun t : Fin 7 => t.1 < 6 ∧ slotV i ∈ A t)
          (univ.filter fun t : Fin 7 => t = 6 ∧ slotV i ∈ A t) := disjoint_left.mpr fun t h1 h2 => by
        have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; subst this; simp at *
      have hbig : (univ.filter fun t : Fin 7 => t.1 < 6 ∧ slotV i ∈ A t).card = need i := by
        rw [← hpop i, pop6_eq_card (a i) (ha_lt i)]
        refine card_bij (fun t ht => ⟨t.1, (mem_filter.mp ht).2.1⟩) ?_ ?_ ?_
        · intro t ht; exact mem_filter.mpr ⟨mem_univ _, (hmemA_big t (mem_filter.mp ht).2.1 i).mp (mem_filter.mp ht).2.2⟩
        · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
        · intro t ht; exact ⟨t.castSucc, mem_filter.mpr ⟨mem_univ _, t.2, (hmemA_big t.castSucc t.2 i).mpr (mem_filter.mp ht).2⟩, Fin.ext rfl⟩
      have hlast : (univ.filter fun t : Fin 7 => t = 6 ∧ slotV i ∈ A t).card = if slotV i ∈ A6 then 1 else 0 := by
        by_cases h6 : slotV i ∈ A6
        · rw [if_pos h6]
          have : (univ.filter fun t : Fin 7 => t = 6 ∧ slotV i ∈ A t) = {6} := by
            ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp [A, h6]⟩⟩
          rw [this, card_singleton]
        · rw [if_neg h6]
          have : (univ.filter fun t : Fin 7 => t = 6 ∧ slotV i ∈ A t) = ∅ := by
            ext t; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            rintro ⟨rfl, h⟩; exact h6 (by simpa [A] using h)
          rw [this, card_empty]
      rw [hsplit, card_union_of_disjoint hdisj, hbig, hlast, if_pos hd3v, hneed i]
    · have hgt : ¬ d3 v ≤ 2 := fun h => hvP (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [if_neg hgt, card_eq_zero, filter_eq_empty_iff]
      intro t _ hvt
      by_cases ht : t.1 < 6
      · simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hvt
        obtain ⟨i, hiv, _⟩ := hvt; exact hvP ((hslot_mem v).mpr ⟨i, hiv⟩)
      · simp only [A, ht, ↓reduceDIte] at hvt; exact hvP (hA6_sub hvt)
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S
    (fun B v hv => (hS (c3 B) v).mpr ⟨B, rfl, hv⟩) cols hcols_inj vs A hneed_eq score ?_ ?_
  · intro t v hvt
    by_cases ht : t.1 < 6
    · simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hvt
      obtain ⟨i, rfl, hbit⟩ := hvt
      have hvP : slotV i ∈ P := (hslot_mem (slotV i)).mpr ⟨i, rfl⟩
      have hd3v : d3 (slotV i) ≤ 2 := (mem_filter.mp hvP).2
      have hhex : ∃ j : Fin 6, slotV j = slotV i := ⟨i, rfl⟩
      have hch : hhex.choose = i := hslot_inj hhex.choose_spec
      have hsc_eq : score t (slotV i) = base i + fut6 (a i) t.1 + bon i.1 (perm t.1) := by
        simp only [score, ht, ↓reduceDIte, hhex, hch]
      have hvt' : slotV i ∈ A t := (hmemA_big t ht i).mpr hbit
      have hpf := pf_eq_need_sub_one_sub_fut A
        (fun x => if d3 x ≤ 2 then 7 - 2 * d3 x - (if x = vs then 1 else 0) else 0) (slotV i) (hneed_eq (slotV i)) t hvt'
      rw [if_pos hd3v] at hpf
      have hfut_lt : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t').card <
          7 - 2 * d3 (slotV i) - (if slotV i = vs then 1 else 0) := by
        have hEq := hneed_eq (slotV i); rw [if_pos hd3v] at hEq; rw [← hEq]
        refine card_lt_card (ssubset_iff_of_subset ?_ |>.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, hvt'⟩, ?_⟩)
        · intro t' ht'; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩
        · intro ht'; have := (mem_filter.mp ht').2.1; omega
      have hfut_eq : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t').card =
          fut6 (a i) t.1 + if slotV i ∈ A6 then 1 else 0 := by
        rw [fut6_eq_card (a i) (ha_lt i) ⟨t.1, ht⟩]
        have hu : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t') =
            (univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t') ∪
            (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t') := by
          ext t'; simp only [mem_union, mem_filter, mem_univ, true_and]
          constructor
          · intro h; by_cases ht' : t'.1 < 6
            · exact Or.inl ⟨ht', h⟩
            · exact Or.inr ⟨Fin.ext (by omega), h⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        have hdisj : Disjoint (univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t')
            (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t') := disjoint_left.mpr fun t' h1 h2 => by
          have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; subst this; simp at *
        rw [hu, card_union_of_disjoint hdisj]; congr 1
        · refine card_bij (fun t' ht' => ⟨t'.1, (mem_filter.mp ht').2.1⟩) ?_ ?_ ?_
          · intro t' ht'; have h := (mem_filter.mp ht').2
            exact mem_filter.mpr ⟨mem_univ _, h.2.1, (hmemA_big t' h.1 i).mp h.2.2⟩
          · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
          · intro t' ht'; have h := (mem_filter.mp ht').2
            exact ⟨t'.castSucc, mem_filter.mpr ⟨mem_univ _, t'.2, h.1, (hmemA_big t'.castSucc t'.2 i).mpr h.2⟩, Fin.ext rfl⟩
        · by_cases h6 : slotV i ∈ A6
          · rw [if_pos h6]
            have h1 : (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t') = {6} := by
              ext t'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
              exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp; omega, by subst h; simp [A, h6]⟩⟩
            rw [h1, card_singleton]
          · rw [if_neg h6]
            have h0 : (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t') = ∅ := by
              ext t'; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
              rintro ⟨rfl, _, h⟩; exact h6 (by simpa [A] using h)
            rw [h0, card_empty]
      let cf : Fin 6 := ⟨perm t.1, perm720_lt6 pid hpid ⟨t.1, ht⟩⟩
      have hcols_eq : cols t = (σ cf).castSucc := by simp only [cols, ht, ↓reduceDIte, cf]
      have hrt := hround ⟨t.1, ht⟩
      unfold roundOkH4 at hrt
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrt
      have hnot_u : bitAt (u i) cf.1 = false := by
        have hbi : bitAt (a i) t.1 = false ∨ bitAt (u i) (perm t.1) = false := by
          fin_cases i
          · exact hrt.1.1.1.1.1.1
          · exact hrt.1.1.1.1.1.2
          · exact hrt.1.1.1.1.2
          · exact hrt.1.1.1.2
          · exact hrt.1.1.2
          · exact hrt.1.2
        rcases hbi with hf | hu'
        · rw [hbit] at hf; exact absurd hf (by decide)
        · exact hu'
      have hv_notS : slotV i ∉ S (σ cf).castSucc := fun h => by
        have := (hu_bit i cf).mpr h; rw [hnot_u] at this; exact absurd this (by decide)
      have hSc_card : (S (σ cf).castSucc).card = 6 := by
        have := hScard (σ cf).castSucc; simp [(σ cf).2] at this; exact this
      have hav := avail_lb_hit L hlin hcov hb3 (slotV i) (S (σ cf).castSucc) hv_notS
      have hbon_le := hbon i cf hv_notS
      rw [hcols_eq, filter_filter]
      rw [hsc_eq, hbase i]
      rw [hSc_card] at hav
      rw [hfut_eq] at hpf hfut_lt
      have hfilt_eq : (L.filter fun e => (e.card = 2 ∧ slotV i ∈ e) ∧ Disjoint e (S (σ cf).castSucc)) =
          L.filter (fun e => e.card = 2 ∧ slotV i ∈ e ∧ Disjoint e (S (σ cf).castSucc)) := by
        ext e; simp [and_assoc]
      rw [hfilt_eq]
      dsimp only [L3, d3, cf] at hav hbon_le hpf hfut_lt hd3v ⊢
      by_cases hvs_eq : slotV i = vs <;> by_cases h6_eq : slotV i ∈ A6
      · rw [if_pos hvs_eq, if_pos h6_eq] at hpf hfut_lt ⊢; omega
      · rw [if_pos hvs_eq, if_neg h6_eq] at hpf hfut_lt ⊢; omega
      · rw [if_neg hvs_eq, if_pos h6_eq] at hpf hfut_lt ⊢; omega
      · rw [if_neg hvs_eq, if_neg h6_eq] at hpf hfut_lt ⊢; omega
    · have ht6 : t = 6 := Fin.ext (by omega)
      subst ht6
      simp only [A, ht, ↓reduceDIte] at hvt
      have hcols6 : cols 6 = 6 := by simp [cols]
      rw [hcols6, filter_filter]
      have hfilt_eq : (L.filter fun e => (e.card = 2 ∧ v ∈ e) ∧ Disjoint e (S 6)) =
          L.filter (fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)) := by
        ext e; simp [and_assoc]
      rw [hfilt_eq]
      have hvP : v ∈ P := hA6_sub hvt
      have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hpf := pf_eq_need_sub_one_sub_fut A
        (fun x => if d3 x ≤ 2 then 7 - 2 * d3 x - (if x = vs then 1 else 0) else 0) v (hneed_eq v) 6 (by simp only [A, ht, ↓reduceDIte]; exact hvt)
      rw [if_pos hd3v] at hpf
      have hfut0 : (univ.filter fun t' : Fin 7 => (6 : Fin 7).1 < t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro t' _ h; have := t'.2; simp at h; omega
      rw [hfut0] at hpf
      have hav6 := avail_lb_hit L hlin hcov hb3 v (S 6) (fun h => disjoint_left.mp hdisj_A6 h hvt)
      have hS6c : (S 6).card = 3 := by rw [hScard]; simp
      rw [hS6c] at hav6
      simp only [score, ht, ↓reduceDIte]
      dsimp only [L3, d3] at hpf hav6 hd3v ⊢
      split_ifs at hpf ⊢ <;> omega
  · intro t k
    by_cases ht : t.1 < 6
    · have hrt := hround ⟨t.1, ht⟩
      unfold roundOkH4 at hrt
      simp only [Bool.and_eq_true] at hrt
      have hst := stairOk6_spec (fun i => bitAt (a i) t.1)
        (fun i => base i + fut6 (a i) t.1 + bon i.1 (perm t.1)) hrt.2 k
      have hmem_ex : ∀ v ∈ (A t).filter (fun v => score t v ≤ k), ∃ i : Fin 6, slotV i = v ∧ bitAt (a i) t.1 = true := by
        intro v hv
        have hvA := (mem_filter.mp hv).1
        simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hvA
        exact hvA
      calc ((A t).filter fun v => score t v ≤ k).card
          = (univ.filter fun i : Fin 6 => bitAt (a i) t.1 = true ∧
              base i + fut6 (a i) t.1 + bon i.1 (perm t.1) ≤ k).card := by
            refine card_bij (fun v hv => (hmem_ex v hv).choose) ?_ ?_ ?_
            · intro v hv
              have hvsc := (mem_filter.mp hv).2
              have hch := (hmem_ex v hv).choose_spec
              have hhex : ∃ i : Fin 6, slotV i = v := ⟨(hmem_ex v hv).choose, hch.1⟩
              have hch2 : hhex.choose = (hmem_ex v hv).choose := hslot_inj (hhex.choose_spec.trans hch.1.symm)
              simp only [score, ht, ↓reduceDIte, hhex, hch2] at hvsc
              exact mem_filter.mpr ⟨mem_univ _, hch.2, hvsc⟩
            · intro v1 hv1 v2 hv2 heq
              rw [← (hmem_ex v1 hv1).choose_spec.1, ← (hmem_ex v2 hv2).choose_spec.1, heq]
            · intro i hi
              have hbi := (mem_filter.mp hi).2.1; have hsi := (mem_filter.mp hi).2.2
              have hmem : slotV i ∈ A t := (hmemA_big t ht i).mpr hbi
              have hhex : ∃ j : Fin 6, slotV j = slotV i := ⟨i, rfl⟩
              have hch : hhex.choose = i := hslot_inj hhex.choose_spec
              have hsc_le : score t (slotV i) ≤ k := by simp only [score, ht, ↓reduceDIte, hhex, hch]; exact hsi
              refine ⟨slotV i, mem_filter.mpr ⟨hmem, hsc_le⟩, ?_⟩
              exact hslot_inj (hmem_ex (slotV i) (mem_filter.mpr ⟨hmem, hsc_le⟩)).choose_spec.1
        _ ≤ k := hst
    · have ht6 : t = 6 := Fin.ext (by omega)
      subst ht6
      simp only [A, score, ht, ↓reduceDIte]
      exact hA6_stair k

private lemma exists_monotone_perm {n : ℕ} (f : Fin n → ℕ) :
    ∃ σ : Fin n ≃ Fin n, ∀ i j : Fin n, i ≤ j → f (σ i) ≤ f (σ j) := by
  let g : Fin n → ℕ := fun i => f i * n + i.1
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hi : i.1 < n := i.2; have hj : j.1 < n := j.2
    have hmod : i.1 = j.1 := by
      have h1 := congrArg (· % n) hij
      dsimp only [g] at h1
      rw [Nat.mul_comm (f i) n, Nat.mul_comm (f j) n, Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
      exact h1
    exact Fin.ext hmod
  let e := (univ.image g).orderIsoOfFin (by rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_fin])
  have hex : ∀ k : Fin n, ∃ i : Fin n, g i = (e k).1 := fun k => by
    have hm := (e k).2; rw [mem_image] at hm; obtain ⟨i, _, hi⟩ := hm; exact ⟨i, hi⟩
  let toF : Fin n → Fin n := fun k => (hex k).choose
  have htoF_spec : ∀ k : Fin n, g (toF k) = (e k).1 := fun k => (hex k).choose_spec
  have htoF_inj : Function.Injective toF := fun k1 k2 hk => by
    have h1 : (e k1).1 = (e k2).1 := by rw [← htoF_spec k1, ← htoF_spec k2, hk]
    exact e.injective (Subtype.ext h1)
  refine ⟨Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj), ?_⟩
  intro i j hij
  have hle : (e i).1 ≤ (e j).1 := e.monotone hij
  rw [← htoF_spec i, ← htoF_spec j] at hle
  change f (toF i) * n + (toF i).1 ≤ f (toF j) * n + (toF j).1 at hle
  have hti : (toF i).1 < n := (toF i).2; have htj : (toF j).1 < n := (toF j).2
  by_contra hgt; push Not at hgt
  have : (f (toF j) + 1) * n ≤ f (toF i) * n := Nat.mul_le_mul_right n hgt
  nlinarith

private lemma cwValidH4_pack (c0 c1 c2 c3 c4 c5 maxEpp : ℕ)
    (s01 : c0 ≤ c1) (s12 : c1 ≤ c2) (s23 : c2 ≤ c3) (s34 : c3 ≤ c4) (s45 : c4 ≤ c5) (h5 : c5 ≤ 5)
    (hepp : eppLb c0 + eppLb c1 + eppLb c2 + eppLb c3 + eppLb c4 + eppLb c5 ≤ maxEpp) :
    cwValidH4 (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) maxEpp = true := by
  unfold cwValidH4
  have e0 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) % 16 = c0 := by omega
  have e1 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 16 % 16 = c1 := by omega
  have e2 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 256 % 16 = c2 := by omega
  have e3 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 4096 % 16 = c3 := by omega
  have e4 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 65536 % 16 = c4 := by omega
  have e5 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 1048576 = c5 := by omega
  dsimp only; rw [e0, e1, e2, e3, e4, e5]
  simp only [Bool.and_eq_true, nat_ble_eq_true]
  exact ⟨⟨⟨⟨⟨⟨s01, s12⟩, s23⟩, s34⟩, s45⟩, h5⟩, hepp⟩

private lemma eppLb_eq_if (k : ℕ) :
    eppLb k = (if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4) := by
  unfold eppLb
  by_cases h2 : k ≤ 2
  · have hb : Nat.ble k 2 = true := (nat_ble_eq_true _ _).mpr h2
    simp [h2, hb]
  · have hb : Nat.ble k 2 = false := by
      cases h : Nat.ble k 2; rfl; exact absurd ((nat_ble_eq_true _ _).mp h) h2
    simp only [h2, hb, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : k = 3
    · subst h3; simp
    · have hb3 : Nat.beq k 3 = false := (nat_beq_eq_false _ _).mpr h3
      simp only [h3, hb3, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : k = 4
      · subst h4; simp
      · have hb4 : Nat.beq k 4 = false := (nat_beq_eq_false _ _).mpr h4
        simp [h4, hb4]

private lemma u1_of_singleton (m : ℕ) (hm : m < 64) (hp : pop6 m = 1) :
    ∃ k < 6, u1Of k = m := by
  have h : ∀ x : Fin 64, pop6 x.1 = 1 → ∃ k : Fin 6, u1Of k.1 = x.1 := by decide
  obtain ⟨k, hk⟩ := h ⟨m, hm⟩ hp
  exact ⟨k.1, k.2, hk⟩

private lemma u2_of_pair (m : ℕ) (hm : m < 64) (hp : pop6 m = 2) :
    ∃ k < 15, u2Of k = m := by
  have h : ∀ x : Fin 64, pop6 x.1 = 2 → ∃ k : Fin 15, u2Of k.1 = x.1 := by decide
  obtain ⟨k, hk⟩ := h ⟨m, hm⟩ hp
  exact ⟨k.1, k.2, hk⟩

private lemma u2Of_mono {k1 k2 : ℕ} (h1 : k1 < 15) (h2 : k2 < 15) (hle : u2Of k1 ≤ u2Of k2) : k1 ≤ k2 := by
  have h : ∀ a b : Fin 15, u2Of a.1 ≤ u2Of b.1 → a.1 ≤ b.1 := by decide
  exact h ⟨k1, h1⟩ ⟨k2, h2⟩ hle

private lemma cw1Of_eq_sum (k : ℕ) (hk : k < 6) :
    cw1Of k = ∑ c : Fin 6, (if bitAt (u1Of k) c.1 then 1 else 0) * (16 ^ c.1) := by
  have h : ∀ x : Fin 6, cw1Of x.1 = ∑ c : Fin 6, (if bitAt (u1Of x.1) c.1 then 1 else 0) * (16 ^ c.1) := by decide
  exact h ⟨k, hk⟩

private lemma cw2Of_eq_sum (k : ℕ) (hk : k < 15) :
    cw2Of k = ∑ c : Fin 6, (if bitAt (u2Of k) c.1 then 1 else 0) * (16 ^ c.1) := by
  have h : ∀ x : Fin 15, cw2Of x.1 = ∑ c : Fin 6, (if bitAt (u2Of x.1) c.1 then 1 else 0) * (16 ^ c.1) := by decide
  exact h ⟨k, hk⟩

private lemma hit_exists_ge1 (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (v : Fin 13) (N3v : Finset (Fin 13))
    (hge2 : 2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3v ∩ S c.castSucc).card) :
    ∃ c : Fin 6, v ∉ S (σ c).castSucc ∧ 1 ≤ (N3v ∩ S (σ c).castSucc).card := by
  by_contra hno; push Not at hno
  have h0 : ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3v ∩ S c.castSucc).card = 0 := by
    refine sum_eq_zero fun c hc => ?_
    have h1 := hno (σ.symm c)
    rw [σ.apply_symm_apply] at h1
    have := h1 (mem_filter.mp hc).2
    omega
  omega

private lemma hit_exists_sum2 (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (v : Fin 13) (N3v : Finset (Fin 13))
    (hge2 : 2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3v ∩ S c.castSucc).card) :
    ∃ ca : Fin 6, v ∉ S (σ ca).castSucc ∧
      (2 ≤ (N3v ∩ S (σ ca).castSucc).card ∨
       ∃ cb : Fin 6, ca.1 < cb.1 ∧ v ∉ S (σ cb).castSucc ∧
         1 ≤ (N3v ∩ S (σ ca).castSucc).card ∧ 1 ≤ (N3v ∩ S (σ cb).castSucc).card) := by
  have hreidx : ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S (σ c).castSucc), (N3v ∩ S (σ c).castSucc).card =
      ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3v ∩ S c.castSucc).card := by
    refine sum_bij (fun c _ => σ c) ?_ ?_ ?_ ?_
    · intro c hc; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
    · intro c1 _ c2 _ h; exact σ.injective h
    · intro c hc; exact ⟨σ.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hc).2⟩, σ.apply_symm_apply c⟩
    · intro _ _; rfl
  rw [← hreidx] at hge2
  by_cases hex2 : ∃ ca : Fin 6, v ∉ S (σ ca).castSucc ∧ 2 ≤ (N3v ∩ S (σ ca).castSucc).card
  · obtain ⟨ca, hca, h2⟩ := hex2; exact ⟨ca, hca, Or.inl h2⟩
  · push Not at hex2
    let F := univ.filter fun c : Fin 6 => v ∉ S (σ c).castSucc ∧ 1 ≤ (N3v ∩ S (σ c).castSucc).card
    have hF_card : 2 ≤ F.card := by
      have hle : ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S (σ c).castSucc), (N3v ∩ S (σ c).castSucc).card ≤ F.card := by
        calc ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S (σ c).castSucc), (N3v ∩ S (σ c).castSucc).card
            = ∑ c ∈ F, (N3v ∩ S (σ c).castSucc).card := by
              symm; refine sum_subset (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.1⟩) ?_
              intro c hc hnot
              have hnot1 : ¬ 1 ≤ (N3v ∩ S (σ c).castSucc).card := fun h1 => hnot (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2, h1⟩)
              omega
          _ ≤ ∑ _c ∈ F, 1 := sum_le_sum fun c hc => by have := hex2 c (mem_filter.mp hc).2.1; omega
          _ = F.card := by rw [sum_const, smul_eq_mul, mul_one]
      omega
    obtain ⟨c1, hc1, c2, hc2, hne⟩ := one_lt_card.mp (by omega : 1 < F.card)
    have h1 := (mem_filter.mp hc1).2; have h2 := (mem_filter.mp hc2).2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨c1, h1.1, Or.inr ⟨c2, hlt, h2.1, h1.2, h2.2⟩⟩
    · exact ⟨c2, h2.1, Or.inr ⟨c1, hgt, h1.1, h2.2, h1.2⟩⟩

-- Staircase-at-t=6 helpers (from avail_lb_hit with |S 6| = 3!)
private lemma avail_t6_ge (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (S6 : Finset (Fin 13)) (hS6 : S6.card = 3)
    (v vs : Fin 13) (hv_not : v ∉ S6)
    (hd3 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let d3v := (L3.filter fun b => v ∈ b).card
    let hv := (((L3.filter fun b => v ∈ b).biUnion id).erase v ∩ S6).card
    3 + (if v = vs then 1 else 0) + hv ≤
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e S6).card -
        (7 - 2 * d3v - (if v = vs then 1 else 0) - 1) := by
  have hav := avail_lb_hit L hlin hcov hb3 v S6 hv_not
  rw [hS6] at hav
  dsimp only at hav ⊢
  split_ifs <;> omega

private lemma stair_A6_R1 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (S6 : Finset (Fin 13)) (hS6 : S6.card = 3)
    (P : Finset (Fin 13)) (hP6 : P.card = 6) (hdisj : Disjoint S6 P)
    (hP_d3 : ∀ v ∈ P, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2)
    (vs v4 v3 : Fin 13) (hvsP : vs ∈ P) (hv4P : v4 ∈ P) (hv3P : v3 ∈ P)
    (hne_s4 : vs ≠ v4) (hne_s3 : vs ≠ v3) (hne_43 : v4 ≠ v3)
    (hvs2 : ((((L.filter fun b => 3 ≤ b.card).filter fun b => vs ∈ b).biUnion id).erase vs ∩ S6).card = 2)
    (hv42 : ((((L.filter fun b => 3 ≤ b.card).filter fun b => v4 ∈ b).biUnion id).erase v4 ∩ S6).card = 2)
    (hv31 : 1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => v3 ∈ b).biUnion id).erase v3 ∩ S6).card) :
    ∀ k : ℕ, (P.filter fun v =>
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e S6).card -
        (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
          (if v = vs then 1 else 0) - 1) ≤ k).card ≤ k := by
  intro k
  let sc : Fin 13 → ℕ := fun v =>
    (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e S6).card -
      (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
        (if v = vs then 1 else 0) - 1)
  change (P.filter fun v => sc v ≤ k).card ≤ k
  have hge : ∀ v ∈ P, 3 + (if v = vs then 1 else 0) +
      ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S6).card ≤ sc v :=
    fun v hv => avail_t6_ge L hlin hcov hb3 S6 hS6 v vs (fun h => disjoint_left.mp hdisj h hv) (hP_d3 v hv)
  by_cases hk2 : k ≤ 2
  · have h0 : (P.filter fun v => sc v ≤ k).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro v hv hle
      have := hge v hv; omega
    omega
  · by_cases hk3 : k = 3
    · subst hk3
      have hsub : P.filter (fun v => sc v ≤ 3) ⊆ P \ {vs, v4, v3} := by
        intro v hv; refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1, ?_⟩
        intro hm; simp only [mem_insert, mem_singleton] at hm
        have hle := (mem_filter.mp hv).2
        rcases hm with h | h | h
        · rw [h] at hle; have := hge vs hvsP; rw [if_pos rfl, hvs2] at this; omega
        · rw [h] at hle; have := hge v4 hv4P; rw [if_neg hne_s4.symm, hv42] at this; omega
        · rw [h] at hle; have := hge v3 hv3P; rw [if_neg hne_s3.symm] at this; omega
      have h3sub : ({vs, v4, v3} : Finset (Fin 13)) ⊆ P := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl; exact hvsP; exact hv4P; exact hv3P
      have h3c : ({vs, v4, v3} : Finset (Fin 13)).card = 3 := by
        rw [card_insert_of_notMem, card_pair hne_43]; simp [hne_s4, hne_s3]
      calc (P.filter fun v => sc v ≤ 3).card ≤ (P \ {vs, v4, v3}).card := card_le_card hsub
        _ = 3 := by rw [card_sdiff_of_subset h3sub, hP6, h3c]
    · by_cases hk4 : k = 4
      · subst hk4
        have hsub : P.filter (fun v => sc v ≤ 4) ⊆ P \ {vs, v4} := by
          intro v hv; refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1, ?_⟩
          intro hm; simp only [mem_insert, mem_singleton] at hm
          have hle := (mem_filter.mp hv).2
          rcases hm with h | h
          · rw [h] at hle; have := hge vs hvsP; rw [if_pos rfl, hvs2] at this; omega
          · rw [h] at hle; have := hge v4 hv4P; rw [if_neg hne_s4.symm, hv42] at this; omega
        have h2sub : ({vs, v4} : Finset (Fin 13)) ⊆ P := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl; exact hvsP; exact hv4P
        calc (P.filter fun v => sc v ≤ 4).card ≤ (P \ {vs, v4}).card := card_le_card hsub
          _ = 4 := by rw [card_sdiff_of_subset h2sub, hP6, card_pair hne_s4]
      · by_cases hk5 : k = 5
        · subst hk5
          have hsub : P.filter (fun v => sc v ≤ 5) ⊆ P.erase vs := by
            intro v hv; refine mem_erase.mpr ⟨?_, (mem_filter.mp hv).1⟩
            intro h; have hle := (mem_filter.mp hv).2; rw [h] at hle; have := hge vs hvsP; rw [if_pos rfl, hvs2] at this; omega
          calc (P.filter fun v => sc v ≤ 5).card ≤ (P.erase vs).card := card_le_card hsub
            _ = 5 := by rw [card_erase_of_mem hvsP, hP6]
        · calc (P.filter fun v => sc v ≤ k).card ≤ P.card := card_filter_le _ _
            _ = 6 := hP6
            _ ≤ k := by omega

private lemma stair_A6_erase (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (S6 : Finset (Fin 13)) (hS6 : S6.card = 3)
    (P : Finset (Fin 13)) (hP6 : P.card = 6) (hdisj : Disjoint S6 P)
    (hP_d3 : ∀ v ∈ P, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2)
    (w vs u : Fin 13) (hwP : w ∈ P) (hvsA : vs ∈ P.erase w) (huA : u ∈ P.erase w) (hne_su : vs ≠ u)
    (hcond :
      (2 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).biUnion id).erase u ∩ S6).card) ∨
      (1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => vs ∈ b).biUnion id).erase vs ∩ S6).card ∧
       1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).biUnion id).erase u ∩ S6).card)) :
    ∀ k : ℕ, ((P.erase w).filter fun v =>
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e S6).card -
        (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
          (if v = vs then 1 else 0) - 1) ≤ k).card ≤ k := by
  intro k
  let A6 := P.erase w
  let sc : Fin 13 → ℕ := fun v =>
    (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e S6).card -
      (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
        (if v = vs then 1 else 0) - 1)
  change (A6.filter fun v => sc v ≤ k).card ≤ k
  have hA6_card : A6.card = 5 := by rw [card_erase_of_mem hwP, hP6]
  have hge : ∀ v ∈ A6, 3 + (if v = vs then 1 else 0) +
      ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S6).card ≤ sc v :=
    fun v hv => avail_t6_ge L hlin hcov hb3 S6 hS6 v vs
      (fun h => disjoint_left.mp hdisj h (mem_erase.mp hv).2) (hP_d3 v (mem_erase.mp hv).2)
  by_cases hk2 : k ≤ 2
  · have h0 : (A6.filter fun v => sc v ≤ k).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro v hv hle
      have := hge v hv; omega
    omega
  · by_cases hk3 : k = 3
    · subst hk3
      have hsub : A6.filter (fun v => sc v ≤ 3) ⊆ A6 \ {vs, u} := by
        intro v hv; refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1, ?_⟩
        intro hm; simp only [mem_insert, mem_singleton] at hm
        have hle := (mem_filter.mp hv).2
        rcases hm with h | h
        · rw [h] at hle; have := hge vs hvsA; simp at this; omega
        · rw [h] at hle; have := hge u huA; rcases hcond with h2 | ⟨_, h1⟩ <;> omega
      have h2sub : ({vs, u} : Finset (Fin 13)) ⊆ A6 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hvsA; exact huA
      calc (A6.filter fun v => sc v ≤ 3).card ≤ (A6 \ {vs, u}).card := card_le_card hsub
        _ = 3 := by rw [card_sdiff_of_subset h2sub, hA6_card, card_pair hne_su]
    · by_cases hk4 : k = 4
      · subst hk4
        rcases hcond with hu2 | ⟨hvs1, _⟩
        · have hsub : A6.filter (fun v => sc v ≤ 4) ⊆ A6.erase u := by
            intro v hv; refine mem_erase.mpr ⟨?_, (mem_filter.mp hv).1⟩
            intro h; have hle := (mem_filter.mp hv).2; rw [h] at hle; have := hge u huA; omega
          calc (A6.filter fun v => sc v ≤ 4).card ≤ (A6.erase u).card := card_le_card hsub
            _ = 4 := by rw [card_erase_of_mem huA, hA6_card]
        · have hsub : A6.filter (fun v => sc v ≤ 4) ⊆ A6.erase vs := by
            intro v hv; refine mem_erase.mpr ⟨?_, (mem_filter.mp hv).1⟩
            intro h; have hle := (mem_filter.mp hv).2; rw [h] at hle; have := hge vs hvsA; rw [if_pos rfl] at this; omega
          calc (A6.filter fun v => sc v ≤ 4).card ≤ (A6.erase vs).card := card_le_card hsub
            _ = 4 := by rw [card_erase_of_mem hvsA, hA6_card]
      · calc (A6.filter fun v => sc v ≤ k).card ≤ A6.card := card_filter_le _ _
          _ = 5 := hA6_card
          _ ≤ k := by omega

-- ============================================================================
-- Spec lemmas for nonBits4, chkR1Entry, chkPairs5/Hi, chkS3Row, and master closers
-- ============================================================================

private lemma nonBits4_mem (k : ℕ) (hk : k < 15) (c : Fin 6) (h0 : bitAt (u2Of k) c.1 = false) :
    let p := nonBits4 k
    c.1 = p.1 ∨ c.1 = p.2.1 ∨ c.1 = p.2.2.1 ∨ c.1 = p.2.2.2 := by
  have h : ∀ (x : Fin 15) (y : Fin 6), bitAt (u2Of x.1) y.1 = false →
      let p := nonBits4 x.1
      y.1 = p.1 ∨ y.1 = p.2.1 ∨ y.1 = p.2.2.1 ∨ y.1 = p.2.2.2 := by decide
  exact h ⟨k, hk⟩ c h0

private lemma nonBits4_lt (k : ℕ) (hk : k < 15) :
    let p := nonBits4 k
    p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 := by
  have h : ∀ (x : Fin 15),
      let p := nonBits4 x.1
      p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 := by decide
  exact h ⟨k, hk⟩

private lemma chkR1Entry_spec (u0 u1 u2 u3 u4 u5 d0 baseR1 : ℕ) (bon : ℕ → ℕ → ℕ) (raw : ℕ)
    (h : chkR1Entry u0 u1 u2 u3 u4 u5 d0 baseR1 bon raw = true)
    (vs : Fin 6) (hne : vs.1 ≠ raw % 6) :
    ∃ code, chkR1One u0 u1 u2 u3 u4 u5 d0 vs.1 bon code = true := by
  unfold chkR1Entry at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  have h0 := h.1.1.1.1.1.2
  have h1 := h.1.1.1.1.2
  have h2 := h.1.1.1.2
  have h3 := h.1.1.2
  have h4 := h.1.2
  have h5 := h.2
  fin_cases vs
  · have hb : Nat.beq (raw % 6) 0 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h0; exact ⟨_, h0⟩
  · have hb : Nat.beq (raw % 6) 1 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1; exact ⟨_, h1⟩
  · have hb : Nat.beq (raw % 6) 2 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2; exact ⟨_, h2⟩
  · have hb : Nat.beq (raw % 6) 3 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h3; exact ⟨_, h3⟩
  · have hb : Nat.beq (raw % 6) 4 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h4; exact ⟨_, h4⟩
  · have hb : Nat.beq (raw % 6) 5 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h5; exact ⟨_, h5⟩

private lemma chkPairs5_and_hi_eq_spec (kw : ℕ) (hkw : kw < 15) (f : ℕ → ℕ → ℕ → Bool) (bU lo hi : ℕ)
    (hlo : chkPairs5 (nonBits4 kw).1 (nonBits4 kw).2.1 (nonBits4 kw).2.2.1 (nonBits4 kw).2.2.2 f bU lo = true)
    (hhi : chkPairs5Hi (nonBits4 kw).1 (nonBits4 kw).2.1 (nonBits4 kw).2.2.1 (nonBits4 kw).2.2.2 f bU hi = true)
    (ca : Fin 6) (hca : bitAt (u2Of kw) ca.1 = false) :
    ∃ e, f ca.1 ca.1 e = true := by
  unfold chkPairs5 at hlo; unfold chkPairs5Hi at hhi
  simp only [Bool.and_eq_true] at hlo hhi
  rcases nonBits4_mem kw hkw ca hca with h | h | h | h
  · rw [h]; exact ⟨_, hlo.1.1.1.1⟩
  · rw [h]; exact ⟨_, hlo.2⟩
  · rw [h]; exact ⟨_, hhi.1.1.2⟩
  · rw [h]; exact ⟨_, hhi.2⟩

private lemma chkPairs5_and_hi_lt_spec (kw : ℕ) (hkw : kw < 15) (f : ℕ → ℕ → ℕ → Bool) (bU lo hi : ℕ)
    (hlo : chkPairs5 (nonBits4 kw).1 (nonBits4 kw).2.1 (nonBits4 kw).2.2.1 (nonBits4 kw).2.2.2 f bU lo = true)
    (hhi : chkPairs5Hi (nonBits4 kw).1 (nonBits4 kw).2.1 (nonBits4 kw).2.2.1 (nonBits4 kw).2.2.2 f bU hi = true)
    (ca cb : Fin 6) (hlt : ca.1 < cb.1)
    (hca : bitAt (u2Of kw) ca.1 = false) (hcb : bitAt (u2Of kw) cb.1 = false) :
    ∃ e, f ca.1 cb.1 e = true := by
  unfold chkPairs5 at hlo; unfold chkPairs5Hi at hhi
  simp only [Bool.and_eq_true] at hlo hhi
  have hltp := nonBits4_lt kw hkw
  rcases nonBits4_mem kw hkw ca hca with ha | ha | ha | ha <;>
  rcases nonBits4_mem kw hkw cb hcb with hb | hb | hb | hb <;> try omega
  · rw [ha, hb]; exact ⟨_, hlo.1.1.1.2⟩
  · rw [ha, hb]; exact ⟨_, hlo.1.1.2⟩
  · rw [ha, hb]; exact ⟨_, hlo.1.2⟩
  · rw [ha, hb]; exact ⟨_, hhi.1.1.1.1⟩
  · rw [ha, hb]; exact ⟨_, hhi.1.1.1.2⟩
  · rw [ha, hb]; exact ⟨_, hhi.1.2⟩

private lemma chkS3Row_spec (uC baseU : ℕ) (f : ℕ → ℕ → Bool) (raw : ℕ)
    (h : chkS3Row uC baseU f raw = true) (cC : Fin 6) (h0 : bitAt uC cC.1 = false) :
    ∃ e, f cC.1 e = true := by
  unfold chkS3Row at h; dsimp only at h; simp only [Bool.and_eq_true] at h
  fin_cases cC
  · have hb : bitAt uC 0 = false := h0; have hx := h.1.1.1.1.1; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩
  · have hb : bitAt uC 1 = false := h0; have hx := h.1.1.1.1.2; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩
  · have hb : bitAt uC 2 = false := h0; have hx := h.1.1.1.2; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩
  · have hb : bitAt uC 3 = false := h0; have hx := h.1.1.2; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩
  · have hb : bitAt uC 4 = false := h0; have hx := h.1.2; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩
  · have hb : bitAt uC 5 = false := h0; have hx := h.2; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩

private lemma bitAt_sum_pow2 (f : Fin 6 → Bool) (c : Fin 6) :
    bitAt (∑ j : Fin 6, if f j then pow2 j.1 else 0) c.1 = f c := by
  have hsum : ∑ j : Fin 6, (if f j then pow2 j.1 else 0) =
      (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
      (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) := by
    simp only [Fin.sum_univ_six, pow2]; rfl
  rw [hsum]
  have hdec : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (x : Fin 6),
      bitAt ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) x.1 =
      match x.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by decide
  rw [hdec (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) c]
  fin_cases c <;> rfl

private lemma sum_pow2_lt64 (f : Fin 6 → Bool) :
    (∑ j : Fin 6, if f j then pow2 j.1 else 0) < 64 := by
  have hsum : ∑ j : Fin 6, (if f j then pow2 j.1 else 0) =
      (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
      (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) := by
    simp only [Fin.sum_univ_six, pow2]; rfl
  rw [hsum]
  split_ifs <;> omega

private lemma pop6_uOf_eq_d3 (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (σ : Fin 6 ≃ Fin 6) (v : Fin 13) (hv6 : v ∉ S 6) :
    pop6 (∑ j : Fin 6, if v ∈ S (σ j).castSucc then pow2 j.1 else 0) =
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
  let f : Fin 6 → Bool := fun j => decide (v ∈ S (σ j).castSucc)
  have heq : (∑ j : Fin 6, if v ∈ S (σ j).castSucc then pow2 j.1 else 0) =
      ∑ j : Fin 6, if f j then pow2 j.1 else 0 := by
    refine sum_congr rfl fun j _ => ?_; simp [f]
  rw [heq, pop6_eq_card _ (sum_pow2_lt64 f)]
  have hflt : (univ.filter fun t : Fin 6 => bitAt (∑ j : Fin 6, if f j then pow2 j.1 else 0) t.1 = true) =
      univ.filter fun t : Fin 6 => v ∈ S (σ t).castSucc := by
    ext t; simp only [mem_filter, mem_univ, true_and, bitAt_sum_pow2]; simp [f]
  rw [hflt]
  let L3 := L.filter fun b => 3 ≤ b.card
  symm
  refine card_bij (fun b hb => σ.symm ⟨(c3 ⟨b, (mem_filter.mp hb).1⟩).1, ?_⟩) ?_ ?_ ?_
  · have hlt := (c3 ⟨b, (mem_filter.mp hb).1⟩).2
    by_contra hge
    have h6 : c3 ⟨b, (mem_filter.mp hb).1⟩ = 6 := Fin.ext (by omega)
    exact hv6 ((hS 6 v).mpr ⟨⟨b, (mem_filter.mp hb).1⟩, h6, (mem_filter.mp hb).2⟩)
  · intro b hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [σ.apply_symm_apply]
    refine (hS _ v).mpr ⟨⟨b, (mem_filter.mp hb).1⟩, Fin.ext rfl, (mem_filter.mp hb).2⟩
  · intro b1 hb1 b2 hb2 heq_c
    have hc_eq : c3 ⟨b1, (mem_filter.mp hb1).1⟩ = c3 ⟨b2, (mem_filter.mp hb2).1⟩ :=
      Fin.ext (congrArg (fun x : Fin 6 => x.1) (σ.symm.injective heq_c))
    by_contra hne
    exact hc3 ⟨b1, (mem_filter.mp hb1).1⟩ ⟨b2, (mem_filter.mp hb2).1⟩
      (fun h => hne (congrArg Subtype.val h))
      ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩⟩ hc_eq
  · intro c hc
    obtain ⟨A, hAc, hvA⟩ := (hS (σ c).castSucc v).mp (mem_filter.mp hc).2
    refine ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, ?_⟩
    have h1 : (⟨(c3 ⟨A.1, A.2⟩).1, by rw [hAc]; exact (σ c).2⟩ : Fin 6) = σ c := by
      apply Fin.ext; change (c3 A).1 = (σ c).1; rw [hAc]; rfl
    simp [h1]

private lemma card_inter_le_five (P : Finset (Fin 13)) (S : Fin 7 → Finset (Fin 13))
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (hmeet : ∀ c : Fin 6, (S 6 ∩ S c.castSucc).Nonempty) (hdisj : Disjoint (S 6) P) (c : Fin 6) :
    (P ∩ S c.castSucc).card ≤ 5 := by
  obtain ⟨x, hx⟩ := hmeet c
  have hx6 : x ∈ S 6 := (mem_inter.mp hx).1
  have hxS : x ∈ S c.castSucc := (mem_inter.mp hx).2
  have hxnotP : x ∉ P := fun hp => disjoint_left.mp hdisj hx6 hp
  have hsub : P ∩ S c.castSucc ⊆ (S c.castSucc).erase x := by
    intro y hy; exact mem_erase.mpr ⟨fun h => hxnotP (h ▸ (mem_inter.mp hy).1), (mem_inter.mp hy).2⟩
  calc (P ∩ S c.castSucc).card ≤ ((S c.castSucc).erase x).card := card_le_card hsub
    _ = (S c.castSucc).card - 1 := card_erase_of_mem hxS
    _ = 5 := by rw [hScard]; simp

private lemma stairOk6Fast_imp (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ)
    (h : stairOk6Fast b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 = true) :
    stairOk6 b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 = true := by
  have hd_pos : ∀ (b : Bool) (s : ℕ), 1 ≤ s →
      (if b then dSc s else 0) =
      (if b && Nat.ble s 1 then 1 else 0) + 8 * (if b && Nat.ble s 2 then 1 else 0) +
      64 * (if b && Nat.ble s 3 then 1 else 0) + 512 * (if b && Nat.ble s 4 then 1 else 0) +
      4096 * (if b && Nat.ble s 5 then 1 else 0) := by
    intro b s hs; cases b
    · rfl
    · match s with
      | 0 => omega
      | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
      | n + 6 =>
        have b1 : Nat.ble (n + 6) 1 = false := rfl
        have b2 : Nat.ble (n + 6) 2 = false := rfl
        have b3 : Nat.ble (n + 6) 3 = false := rfl
        have b4 : Nat.ble (n + 6) 4 = false := rfl
        have b5 : Nat.ble (n + 6) 5 = false := rfl
        simp [dSc, b1, b2, b3, b4, b5]
  unfold stairOk6Fast at h; dsimp only at h
  simp only [Bool.and_eq_true, nat_blt_eq_true, nat_ble_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hlt, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have hnz : ∀ (b : Bool) (s : ℕ), (if b then dSc s else 0) < 65536 → b = true → 1 ≤ s := by
    intro b s hlt' hb; subst hb; by_contra h0; have : s = 0 := by omega
    subst this; simp [dSc] at hlt'
  have hpos0 : b0 = true → 1 ≤ s0 := hnz b0 s0 (by omega)
  have hpos1 : b1 = true → 1 ≤ s1 := hnz b1 s1 (by omega)
  have hpos2 : b2 = true → 1 ≤ s2 := hnz b2 s2 (by omega)
  have hpos3 : b3 = true → 1 ≤ s3 := hnz b3 s3 (by omega)
  have hpos4 : b4 = true → 1 ≤ s4 := hnz b4 s4 (by omega)
  have hpos5 : b5 = true → 1 ≤ s5 := hnz b5 s5 (by omega)
  have heq_t : ∀ (b : Bool) (s : ℕ), (b = true → 1 ≤ s) →
      (if b then dSc s else 0) =
      (if b && Nat.ble s 1 then 1 else 0) + 8 * (if b && Nat.ble s 2 then 1 else 0) +
      64 * (if b && Nat.ble s 3 then 1 else 0) + 512 * (if b && Nat.ble s 4 then 1 else 0) +
      4096 * (if b && Nat.ble s 5 then 1 else 0) := by
    intro b s hp; cases b
    · rfl
    · exact hd_pos true s (hp rfl)
  have h0_eq : ∀ (b : Bool) (s : ℕ), (b = true → 1 ≤ s) → (if b = true ∧ s ≤ 0 then 1 else 0) = 0 := by
    intro b s hp; split_ifs with h0
    · have := hp h0.1; omega
    · rfl
  rw [heq_t b0 s0 hpos0, heq_t b1 s1 hpos1, heq_t b2 s2 hpos2,
      heq_t b3 s3 hpos3, heq_t b4 s4 hpos4, heq_t b5 s5 hpos5] at h1 h2 h3 h4 h5
  simp only [Bool.and_eq_true, nat_ble_eq_true] at h1 h2 h3 h4 h5
  have hite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun _ _ => by split_ifs <;> omega
  have hadd6 : ∀ a0 a1 a2 a3 a4 a5 : ℕ, a0 ≤ 1 → a1 ≤ 1 → a2 ≤ 1 → a3 ≤ 1 → a4 ≤ 1 → a5 ≤ 1 →
      a0 + a1 + a2 + a3 + a4 + a5 ≤ 6 := by omega
  have hdec5 : ∀ c1 c2 c3 c4 c5 : ℕ, c1 ≤ 6 → c2 ≤ 6 → c3 ≤ 6 → c4 ≤ 6 → c5 ≤ 6 →
      (c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) % 8 ≤ 1 →
      ((c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 8) % 8 ≤ 2 →
      ((c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 64) % 8 ≤ 3 →
      ((c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 512) % 8 ≤ 4 →
      (c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 4096 ≤ 5 →
      c1 ≤ 1 ∧ c2 ≤ 2 ∧ c3 ≤ 3 ∧ c4 ≤ 4 ∧ c5 ≤ 5 := by omega
  let c1 := (if b0 = true ∧ s0 ≤ 1 then 1 else 0) + (if b1 = true ∧ s1 ≤ 1 then 1 else 0) +
            (if b2 = true ∧ s2 ≤ 1 then 1 else 0) + (if b3 = true ∧ s3 ≤ 1 then 1 else 0) +
            (if b4 = true ∧ s4 ≤ 1 then 1 else 0) + (if b5 = true ∧ s5 ≤ 1 then 1 else 0)
  let c2 := (if b0 = true ∧ s0 ≤ 2 then 1 else 0) + (if b1 = true ∧ s1 ≤ 2 then 1 else 0) +
            (if b2 = true ∧ s2 ≤ 2 then 1 else 0) + (if b3 = true ∧ s3 ≤ 2 then 1 else 0) +
            (if b4 = true ∧ s4 ≤ 2 then 1 else 0) + (if b5 = true ∧ s5 ≤ 2 then 1 else 0)
  let c3 := (if b0 = true ∧ s0 ≤ 3 then 1 else 0) + (if b1 = true ∧ s1 ≤ 3 then 1 else 0) +
            (if b2 = true ∧ s2 ≤ 3 then 1 else 0) + (if b3 = true ∧ s3 ≤ 3 then 1 else 0) +
            (if b4 = true ∧ s4 ≤ 3 then 1 else 0) + (if b5 = true ∧ s5 ≤ 3 then 1 else 0)
  let c4 := (if b0 = true ∧ s0 ≤ 4 then 1 else 0) + (if b1 = true ∧ s1 ≤ 4 then 1 else 0) +
            (if b2 = true ∧ s2 ≤ 4 then 1 else 0) + (if b3 = true ∧ s3 ≤ 4 then 1 else 0) +
            (if b4 = true ∧ s4 ≤ 4 then 1 else 0) + (if b5 = true ∧ s5 ≤ 4 then 1 else 0)
  let c5 := (if b0 = true ∧ s0 ≤ 5 then 1 else 0) + (if b1 = true ∧ s1 ≤ 5 then 1 else 0) +
            (if b2 = true ∧ s2 ≤ 5 then 1 else 0) + (if b3 = true ∧ s3 ≤ 5 then 1 else 0) +
            (if b4 = true ∧ s4 ≤ 5 then 1 else 0) + (if b5 = true ∧ s5 ≤ 5 then 1 else 0)
  have hc1 : c1 ≤ 6 := hadd6 _ _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _) (hite _)
  have hc2 : c2 ≤ 6 := hadd6 _ _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _) (hite _)
  have hc3 : c3 ≤ 6 := hadd6 _ _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _) (hite _)
  have hc4 : c4 ≤ 6 := hadd6 _ _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _) (hite _)
  have hc5 : c5 ≤ 6 := hadd6 _ _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _) (hite _)
  have hsum :
      (((((if b0 = true ∧ s0 ≤ 1 then 1 else 0) + 8 * if b0 = true ∧ s0 ≤ 2 then 1 else 0) +
            64 * if b0 = true ∧ s0 ≤ 3 then 1 else 0) + 512 * if b0 = true ∧ s0 ≤ 4 then 1 else 0) +
          4096 * if b0 = true ∧ s0 ≤ 5 then 1 else 0) +
      (((((if b1 = true ∧ s1 ≤ 1 then 1 else 0) + 8 * if b1 = true ∧ s1 ≤ 2 then 1 else 0) +
            64 * if b1 = true ∧ s1 ≤ 3 then 1 else 0) + 512 * if b1 = true ∧ s1 ≤ 4 then 1 else 0) +
          4096 * if b1 = true ∧ s1 ≤ 5 then 1 else 0) +
      (((((if b2 = true ∧ s2 ≤ 1 then 1 else 0) + 8 * if b2 = true ∧ s2 ≤ 2 then 1 else 0) +
            64 * if b2 = true ∧ s2 ≤ 3 then 1 else 0) + 512 * if b2 = true ∧ s2 ≤ 4 then 1 else 0) +
          4096 * if b2 = true ∧ s2 ≤ 5 then 1 else 0) +
      (((((if b3 = true ∧ s3 ≤ 1 then 1 else 0) + 8 * if b3 = true ∧ s3 ≤ 2 then 1 else 0) +
            64 * if b3 = true ∧ s3 ≤ 3 then 1 else 0) + 512 * if b3 = true ∧ s3 ≤ 4 then 1 else 0) +
          4096 * if b3 = true ∧ s3 ≤ 5 then 1 else 0) +
      (((((if b4 = true ∧ s4 ≤ 1 then 1 else 0) + 8 * if b4 = true ∧ s4 ≤ 2 then 1 else 0) +
            64 * if b4 = true ∧ s4 ≤ 3 then 1 else 0) + 512 * if b4 = true ∧ s4 ≤ 4 then 1 else 0) +
          4096 * if b4 = true ∧ s4 ≤ 5 then 1 else 0) +
      (((((if b5 = true ∧ s5 ≤ 1 then 1 else 0) + 8 * if b5 = true ∧ s5 ≤ 2 then 1 else 0) +
            64 * if b5 = true ∧ s5 ≤ 3 then 1 else 0) + 512 * if b5 = true ∧ s5 ≤ 4 then 1 else 0) +
          4096 * if b5 = true ∧ s5 ≤ 5 then 1 else 0) =
      c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5 := by dsimp only [c1, c2, c3, c4, c5]; ring
  rw [hsum] at h1 h2 h3 h4 h5
  obtain ⟨o1, o2, o3, o4, o5⟩ := hdec5 c1 c2 c3 c4 c5 hc1 hc2 hc3 hc4 hc5 h1 h2 h3 h4 h5
  unfold stairOk6; dsimp only
  simp only [Bool.and_eq_true, nat_beq_eq_true, nat_ble_eq_true]
  rw [h0_eq b0 s0 hpos0, h0_eq b1 s1 hpos1, h0_eq b2 s2 hpos2,
      h0_eq b3 s3 hpos3, h0_eq b4 s4 hpos4, h0_eq b5 s5 hpos5]
  exact ⟨⟨⟨⟨⟨by omega, o1⟩, o2⟩, o3⟩, o4⟩, o5⟩

private lemma maskOf_lt64_and_pop (n idx : ℕ) (h1 : 1 ≤ n) (h4 : n ≤ 4) (hidx : idx < radOf n) :
    maskOf n idx < 64 ∧ pop6 (maskOf n idx) = n := by
  have hdec : ∀ (a : Fin 4) (i : Fin 20), i.1 < radOf (a.1 + 1) →
      maskOf (a.1 + 1) i.1 < 64 ∧ pop6 (maskOf (a.1 + 1) i.1) = a.1 + 1 := by decide
  have hi20 : idx < 20 := by
    have : radOf n ≤ 20 := by unfold radOf; split <;> omega
    omega
  have := hdec ⟨n - 1, by omega⟩ ⟨idx, hi20⟩ (by simpa [show n - 1 + 1 = n by omega] using hidx)
  simpa [show n - 1 + 1 = n by omega] using this

private lemma roundOkH4Fast_imp (u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (perm : ℕ → ℕ) (bon : ℕ → ℕ → ℕ) (t : ℕ)
    (h : roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon t (perm t) = true) :
    roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon t = true := by
  unfold roundOkH4Fast at h; unfold roundOkH4
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, stairOk6Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ h.2⟩

private lemma checkSchedH4Code_imp (u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (hn0 : 1 ≤ n0 ∧ n0 ≤ 4) (hn1 : 1 ≤ n1 ∧ n1 ≤ 4) (hn2 : 1 ≤ n2 ∧ n2 ≤ 4)
    (hn3 : 1 ≤ n3 ∧ n3 ≤ 4) (hn4 : 1 ≤ n4 ∧ n4 ≤ 4) (hn5 : 1 ≤ n5 ∧ n5 ≤ 4)
    (bon : ℕ → ℕ → ℕ) (code : ℕ)
    (h : checkSchedH4Code u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 bon code = true) :
    checkSchedH4 u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 bon
      (unpackWit n0 n1 n2 n3 n4 n5 code) = true := by
  have hrad : ∀ n, 0 < radOf n := fun n => by unfold radOf; split <;> omega
  unfold checkSchedH4Code at h; dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hpid, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩
  set r0 := radOf n0; set a0 := maskOf n0 (code % r0); set c1 := code / r0
  set r1 := radOf n1; set a1 := maskOf n1 (c1 % r1); set c2 := c1 / r1
  set r2 := radOf n2; set a2 := maskOf n2 (c2 % r2); set c3 := c2 / r2
  set r3 := radOf n3; set a3 := maskOf n3 (c3 % r3); set c4 := c3 / r3
  set r4 := radOf n4; set a4 := maskOf n4 (c4 % r4); set c5 := c4 / r4
  set r5 := radOf n5; set a5 := maskOf n5 (c5 % r5); set pid := c5 / r5
  have m0 := maskOf_lt64_and_pop n0 (code % r0) hn0.1 hn0.2 (Nat.mod_lt _ (hrad n0))
  have m1 := maskOf_lt64_and_pop n1 (c1 % r1) hn1.1 hn1.2 (Nat.mod_lt _ (hrad n1))
  have m2 := maskOf_lt64_and_pop n2 (c2 % r2) hn2.1 hn2.2 (Nat.mod_lt _ (hrad n2))
  have m3 := maskOf_lt64_and_pop n3 (c3 % r3) hn3.1 hn3.2 (Nat.mod_lt _ (hrad n3))
  have m4 := maskOf_lt64_and_pop n4 (c4 % r4) hn4.1 hn4.2 (Nat.mod_lt _ (hrad n4))
  have m5 := maskOf_lt64_and_pop n5 (c5 % r5) hn5.1 hn5.2 (Nat.mod_lt _ (hrad n5))
  have hwit : unpackWit n0 n1 n2 n3 n4 n5 code =
      a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736 := rfl
  unfold checkSchedH4; rw [hwit]
  have e0 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) % 64 = a0 := by omega
  have e1 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 64 % 64 = a1 := by omega
  have e2 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 4096 % 64 = a2 := by omega
  have e3 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 262144 % 64 = a3 := by omega
  have e4 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 16777216 % 64 = a4 := by omega
  have e5 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 1073741824 % 64 = a5 := by omega
  have ep : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 68719476736 = pid := by omega
  dsimp only; rw [e0, e1, e2, e3, e4, e5, ep]
  simp only [Bool.and_eq_true, nat_beq_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpid, m0.2⟩, m1.2⟩, m2.2⟩, m3.2⟩, m4.2⟩, m5.2⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 0 hr0⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 1 hr1⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 2 hr2⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 3 hr3⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 4 hr4⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 5 hr5⟩

private lemma close_of_chkR1One (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : MCore L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Fin 6 ≃ Fin 6) (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 6, slotV i = v)
    (hdisj : Disjoint (S 6) (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2))
    (u : Fin 6 → ℕ) (hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc)
    (d0 : ℕ) (hd0_pos : 1 ≤ d0) (hd_eq : ∀ i : Fin 6, ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card = if i.1 = 0 then d0 else 2)
    (vs : Fin 6)
    (hA6_stair : ∀ k : ℕ, ((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).filter fun v =>
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
        (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
          (if v = slotV vs then 1 else 0) - 1) ≤ k).card ≤ k)
    (bon : ℕ → ℕ → ℕ)
    (hbon : ∀ i c : Fin 6, slotV i ∉ S (σ c).castSucc →
      bon i.1 c.1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).biUnion id).erase (slotV i) ∩
        S (σ c).castSucc).card)
    (code : ℕ) (hchk : chkR1One (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) d0 vs.1 bon code = true) :
    False := by
  let need : Fin 6 → ℕ := fun i => 6 - 2 * (if i.1 = 0 then d0 else 2) - (if Nat.beq vs.1 i.1 then 1 else 0)
  let base : Fin 6 → ℕ := fun i => 1 + (if Nat.beq vs.1 i.1 then 1 else 0)
  have hneed : ∀ i : Fin 6, need i + (if slotV i ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) then 1 else 0) =
      7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card - (if slotV i = slotV vs then 1 else 0) := by
    intro i
    have hm : slotV i ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) := (hslot_mem _).mpr ⟨i, rfl⟩
    have hd_le : (if i.1 = 0 then d0 else 2) ≤ 2 := by rw [← hd_eq i]; exact (mem_filter.mp hm).2
    rw [if_pos hm, hd_eq i]; dsimp only [need]
    by_cases he : i = vs
    · subst he; simp only [Nat.beq_refl, ↓reduceIte]; omega
    · have hne : vs.1 ≠ i.1 := fun h => he (Fin.ext h.symm)
      have hb : Nat.beq vs.1 i.1 = false := (nat_beq_eq_false _ _).mpr hne
      rw [if_neg (fun h => he (hslot_inj h)), hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hbase : ∀ i : Fin 6, base i = (if slotV i = slotV vs then 1 else 0) +
      (if slotV i ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) then 1 else 0) := by
    intro i
    have hm : slotV i ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) := (hslot_mem _).mpr ⟨i, rfl⟩
    rw [if_pos hm]; dsimp only [base]
    by_cases he : i = vs
    · subst he; simp only [Nat.beq_refl, ↓reduceIte]
    · have hb : Nat.beq vs.1 i.1 = false := (nat_beq_eq_false _ _).mpr (fun h => he (Fin.ext h.symm))
      rw [if_neg (fun h => he (hslot_inj h)), hb]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  have hd0_le : d0 ≤ 2 := by
    have hm : slotV 0 ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) := (hslot_mem _).mpr ⟨0, rfl⟩
    have := (mem_filter.mp hm).2; rw [hd_eq 0] at this; exact this
  have hchk' := checkSchedH4Code_imp (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (need 0) (need 1) (need 2) (need 3) (need 4) (need 5)
    (base 0) (base 1) (base 2) (base 3) (base 4) (base 5)
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    bon code hchk
  exact close_of_k7_checkSchedH4 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
    _ (Subset.refl _) hdisj (slotV vs) hA6_stair u need base hu_bit hneed hbase bon _ hbon hchk'

private lemma close_of_chkR2One (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : MCore L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Fin 6 ≃ Fin 6) (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 6, slotV i = v)
    (hdisj : Disjoint (S 6) (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2))
    (u : Fin 6 → ℕ) (hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc)
    (d0 : ℕ) (hd0_pos : 1 ≤ d0) (hd_eq : ∀ i : Fin 6, ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card = if i.1 = 0 then d0 else 2)
    (w : Fin 6) (hw0_or : d0 = 2 ∨ w.1 ≠ 0) (enc : ℕ) (bon : ℕ → ℕ → ℕ)
    (hbon : ∀ i c : Fin 6, slotV i ∉ S (σ c).castSucc →
      bon i.1 c.1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).biUnion id).erase (slotV i) ∩
        S (σ c).castSucc).card)
    (hchk : chkR2One (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) d0 w.1 bon enc = true)
    (hA6_stair : ∀ (vs : Fin 6), vs.1 = enc % 6 → vs ≠ w →
      ∀ k : ℕ, (((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).erase (slotV w)).filter fun v =>
        (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
          (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
            (if v = slotV vs then 1 else 0) - 1) ≤ k).card ≤ k) :
    False := by
  unfold chkR2One at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, nat_blt_eq_true, Bool.not_eq_true', nat_beq_eq_false] at hchk
  let vs : Fin 6 := ⟨enc % 6, hchk.1.1⟩
  have hne : vs ≠ w := fun h => hchk.1.2 (congrArg Fin.val h)
  let P := univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2
  let need : Fin 6 → ℕ := fun i =>
    7 - 2 * (if i.1 = 0 then d0 else 2) - (if Nat.beq w.1 i.1 then 0 else if Nat.beq vs.1 i.1 then 2 else 1)
  let base : Fin 6 → ℕ := fun i =>
    if Nat.beq w.1 i.1 then 0 else if Nat.beq vs.1 i.1 then 2 else 1
  have hneed : ∀ i : Fin 6, need i + (if slotV i ∈ P.erase (slotV w) then 1 else 0) =
      7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card - (if slotV i = slotV vs then 1 else 0) := by
    intro i
    have hm : slotV i ∈ P := (hslot_mem _).mpr ⟨i, rfl⟩
    have hd_le : (if i.1 = 0 then d0 else 2) ≤ 2 := by rw [← hd_eq i]; exact (mem_filter.mp hm).2
    rw [hd_eq i]; dsimp only [need]
    by_cases hiw : i = w
    · subst hiw
      have hnv : slotV i ≠ slotV vs := fun h => hne (hslot_inj h).symm
      rw [if_neg (notMem_erase _ _), if_neg hnv]; simp only [Nat.beq_refl, ↓reduceIte, add_zero, Nat.sub_zero]
    · have hmemE : slotV i ∈ P.erase (slotV w) := mem_erase.mpr ⟨fun h => hiw (hslot_inj h), hm⟩
      have hbw : Nat.beq w.1 i.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiw (Fin.ext h.symm))
      rw [if_pos hmemE, hbw]
      by_cases hiv : i = vs
      · subst hiv; simp only [Bool.false_eq_true, Nat.beq_refl, ↓reduceIte]; omega
      · have hbv : Nat.beq vs.1 i.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiv (Fin.ext h.symm))
        rw [if_neg (fun h => hiv (hslot_inj h)), hbv]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hbase : ∀ i : Fin 6, base i = (if slotV i = slotV vs then 1 else 0) +
      (if slotV i ∈ P.erase (slotV w) then 1 else 0) := by
    intro i
    have hm : slotV i ∈ P := (hslot_mem _).mpr ⟨i, rfl⟩
    dsimp only [base]
    by_cases hiw : i = w
    · subst hiw
      have hnv : slotV i ≠ slotV vs := fun h => hne (hslot_inj h).symm
      rw [if_neg (notMem_erase _ _), if_neg hnv]; simp only [Nat.beq_refl, ↓reduceIte, add_zero]
    · have hmemE : slotV i ∈ P.erase (slotV w) := mem_erase.mpr ⟨fun h => hiw (hslot_inj h), hm⟩
      have hbw : Nat.beq w.1 i.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiw (Fin.ext h.symm))
      rw [if_pos hmemE, hbw]
      by_cases hiv : i = vs
      · subst hiv; simp only [Bool.false_eq_true, Nat.beq_refl, ↓reduceIte]
      · have hbv : Nat.beq vs.1 i.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiv (Fin.ext h.symm))
        rw [if_neg (fun h => hiv (hslot_inj h)), hbv]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  have hd0_le : d0 ≤ 2 := by
    have hm : slotV 0 ∈ P := (hslot_mem _).mpr ⟨0, rfl⟩
    have := (mem_filter.mp hm).2; rw [hd_eq 0] at this; exact this
  have hchk' := checkSchedH4Code_imp (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (need 0) (need 1) (need 2) (need 3) (need 4) (need 5)
    (base 0) (base 1) (base 2) (base 3) (base 4) (base 5)
    ⟨by dsimp only [need]; split_ifs <;> omega, by
      dsimp only [need, Fin.val_zero]
      by_cases hbw0 : Nat.beq w.1 0 = true
      · have hw0 : w.1 = 0 := (nat_beq_eq_true _ _).mp hbw0
        have hd2 : d0 = 2 := by rcases hw0_or with h | h; exact h; omega
        simp only [hbw0, ↓reduceIte]; omega
      · simp only [Bool.eq_false_iff.mpr hbw0, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    bon (enc / 6) hchk.2
  exact close_of_k7_checkSchedH4 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
    (P.erase (slotV w)) (erase_subset _ _) (hdisj.mono_right (erase_subset _ _)) (slotV vs)
    (hA6_stair vs rfl hne) u need base hu_bit hneed hbase bon _ hbon hchk'

private lemma bonS1_le_hit_eq (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (slotV : Fin 6 → Fin 13) (N3 : Fin 13 → Finset (Fin 13)) (w ca : Fin 6)
    (h2 : 2 ≤ (N3 (slotV w) ∩ S (σ ca).castSucc).card) :
    ∀ i c : Fin 6, bonS1 w.1 ca.1 ca.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card := by
  intro i c; unfold bonS1
  by_cases hi : i = w
  · subst hi; simp only [Nat.beq_refl, ↓reduceIte]
    by_cases hc : c = ca
    · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact h2
    · have hb : Nat.beq c.1 ca.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
      simp [hb]
  · have hb : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hi (Fin.ext h))
    simp [hb]

private lemma bonS1_le_hit_lt (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (slotV : Fin 6 → Fin 13) (N3 : Fin 13 → Finset (Fin 13)) (w ca cb : Fin 6) (hlt : ca.1 < cb.1)
    (ha : 1 ≤ (N3 (slotV w) ∩ S (σ ca).castSucc).card)
    (hb : 1 ≤ (N3 (slotV w) ∩ S (σ cb).castSucc).card) :
    ∀ i c : Fin 6, bonS1 w.1 ca.1 cb.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card := by
  intro i c; unfold bonS1
  by_cases hi : i = w
  · subst hi
    have hneq : Nat.beq ca.1 cb.1 = false := (nat_beq_eq_false _ _).mpr (by omega)
    simp only [Nat.beq_refl, hneq, Bool.false_eq_true, ↓reduceIte]
    by_cases hca : c = ca
    · subst hca; simp only [Nat.beq_refl, Bool.true_or, ↓reduceIte]; exact ha
    · by_cases hcb : c = cb
      · subst hcb; simp only [Nat.beq_refl, Bool.or_true, ↓reduceIte]; exact hb
      · have b1 : Nat.beq c.1 ca.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hca (Fin.ext h))
        have b2 : Nat.beq c.1 cb.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hcb (Fin.ext h))
        simp [b1, b2]
  · have hbi : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hi (Fin.ext h))
    simp [hbi]

private lemma bonS2_le_hit (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (slotV : Fin 6 → Fin 13) (N3 : Fin 13 → Finset (Fin 13)) (w ca cb vB cB : Fin 6) (hne : vB ≠ w)
    (h1 : ∀ i c : Fin 6, bonS1 w.1 ca.1 cb.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card)
    (hB : 1 ≤ (N3 (slotV vB) ∩ S (σ cB).castSucc).card) :
    ∀ i c : Fin 6, bonS2 w.1 ca.1 cb.1 vB.1 cB.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card := by
  intro i c; unfold bonS2
  by_cases hi : i = vB
  · subst hi
    have hbw : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hne (Fin.ext h))
    have hs1 : bonS1 w.1 ca.1 cb.1 i.1 c.1 = 0 := by unfold bonS1; simp [hbw]
    rw [hs1, zero_add]
    by_cases hc : c = cB
    · subst hc; simp only [Nat.beq_refl, Bool.and_self, ↓reduceIte]; exact hB
    · have hbc : Nat.beq c.1 cB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
      simp [hbc]
  · have hbi : Nat.beq i.1 vB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hi (Fin.ext h))
    simp only [hbi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact h1 i c

private lemma bonS3_le_hit (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (slotV : Fin 6 → Fin 13) (N3 : Fin 13 → Finset (Fin 13)) (w cw vB cB vC cC : Fin 6)
    (hneBw : vB ≠ w) (hneCw : vC ≠ w) (hneBC : vB ≠ vC)
    (hw : 1 ≤ (N3 (slotV w) ∩ S (σ cw).castSucc).card)
    (hB : 1 ≤ (N3 (slotV vB) ∩ S (σ cB).castSucc).card)
    (hC : 1 ≤ (N3 (slotV vC) ∩ S (σ cC).castSucc).card) :
    ∀ i c : Fin 6, bonS3 w.1 cw.1 vB.1 cB.1 vC.1 cC.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card := by
  intro i c; unfold bonS3
  by_cases hiw : i = w
  · subst hiw
    have bB : Nat.beq i.1 vB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hneBw (Fin.ext h.symm))
    have bC : Nat.beq i.1 vC.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hneCw (Fin.ext h.symm))
    simp only [Nat.beq_refl, Bool.true_and, bB, bC, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
    by_cases hc : c = cw
    · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact hw
    · have hbc : Nat.beq c.1 cw.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
      simp [hbc]
  · by_cases hiB : i = vB
    · subst hiB
      have bw : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiw (Fin.ext h))
      have bC : Nat.beq i.1 vC.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hneBC (Fin.ext h))
      simp only [bw, Nat.beq_refl, Bool.true_and, bC, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
      by_cases hc : c = cB
      · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact hB
      · have hbc : Nat.beq c.1 cB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
        simp [hbc]
    · by_cases hiC : i = vC
      · subst hiC
        have bw : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiw (Fin.ext h))
        have bB : Nat.beq i.1 vB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiB (Fin.ext h))
        simp only [bw, bB, Nat.beq_refl, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add]
        by_cases hc : c = cC
        · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact hC
        · have hbc : Nat.beq c.1 cC.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
          simp [hbc]
      · have bw : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiw (Fin.ext h))
        have bB : Nat.beq i.1 vB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiB (Fin.ext h))
        have bC : Nat.beq i.1 vC.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiC (Fin.ext h))
        simp [bw, bB, bC]

private lemma pick6_fin (f : Fin 6 → ℕ) (i : Fin 6) :
    pick6 i.1 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) = f i := by
  fin_cases i <;> rfl

private lemma close_of_chkR2Slot1 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : MCore L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Fin 6 ≃ Fin 6) (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 6, slotV i = v)
    (hdisj : Disjoint (S 6) (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2))
    (hhit2 : ∀ v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2),
      2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc),
        ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S c.castSucc).card)
    (u k : Fin 6 → ℕ) (hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc)
    (d0 minW baseR2 baseR2_5 tid hdr : ℕ) (hd0_pos : 1 ≤ d0) (hminW_ok : d0 = 2 ∨ 1 ≤ minW) (tS1 tS2 tS3 : WTree)
    (hd_eq : ∀ i : Fin 6, ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card = if i.1 = 0 then d0 else 2)
    (hk_u2 : ∀ i : Fin 6, minW ≤ i.1 → k i < 15 ∧ u i = u2Of (k i))
    (hslot : chkR2Slot1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)
      d0 minW baseR2 baseR2_5 tid hdr tS1 tS2 tS3 = true)
    (hA6_all : ∀ (w : Fin 6), w.1 = hdr % 6 → ∀ (vs : Fin 6), vs ≠ w →
      ∀ m : ℕ, (((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).erase (slotV w)).filter fun v =>
        (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
          (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
            (if v = slotV vs then 1 else 0) - 1) ≤ m).card ≤ m) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let N3 : Fin 13 → Finset (Fin 13) := fun v => ((L3.filter fun b => v ∈ b).biUnion id).erase v
  have hbitF : ∀ (i c : Fin 6), slotV i ∉ S (σ c).castSucc → bitAt (u i) c.1 = false := by
    intro i c hnot; cases hb : bitAt (u i) c.1; rfl; exact absurd ((hu_bit i c).mp hb) hnot
  unfold chkR2Slot1 at hslot; dsimp only at hslot
  simp only [Bool.and_eq_true, nat_ble_eq_true, nat_blt_eq_true] at hslot
  let w : Fin 6 := ⟨hdr % 6, hslot.1.2⟩
  have hminW : minW ≤ w.1 := hslot.1.1
  have hkw : k w < 15 := (hk_u2 w hminW).1
  have huw_u2 : u w = u2Of (k w) := (hk_u2 w hminW).2
  have hpick_k : pick6 w.1 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) = k w := pick6_fin k w
  have hpick_u : pick6 w.1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = u w := pick6_fin u w
  have hbody := hslot.2
  rw [hpick_k, hpick_u] at hbody
  set mode := (hdr / 6) % 3
  set vBn := (hdr / 6 / 3) % 6
  set vCn := hdr / 6 / 3 / 6
  by_cases hm0 : mode = 0
  · have hb0 : Nat.beq mode 0 = true := (nat_beq_eq_true _ _).mpr hm0
    simp only [hb0, ↓reduceIte, Bool.and_eq_true] at hbody
    obtain ⟨ca, hca_not, hca_or⟩ := hit_exists_sum2 S σ (slotV w) (N3 (slotV w)) (hhit2 (slotV w) ((hslot_mem _).mpr ⟨w, rfl⟩))
    have hca_b : bitAt (u2Of (k w)) ca.1 = false := huw_u2 ▸ hbitF w ca hca_not
    rcases hca_or with h2 | ⟨cb, hlt, hcb_not, ha1, hb1⟩
    · obtain ⟨e, he⟩ := chkPairs5_and_hi_eq_spec (k w) hkw _ baseR2 _ _ hbody.1 hbody.2 ca hca_b
      exact close_of_chkR2One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
        hdisj u hu_bit d0 hd0_pos hd_eq w (by rcases hminW_ok with h | h; exact Or.inl h; exact Or.inr (by omega)) e (bonS1 w.1 ca.1 ca.1) (fun i c _ => bonS1_le_hit_eq S σ slotV N3 w ca h2 i c)
        he (fun vs _ hne => hA6_all w rfl vs hne)
    · have hcb_b : bitAt (u2Of (k w)) cb.1 = false := huw_u2 ▸ hbitF w cb hcb_not
      obtain ⟨e, he⟩ := chkPairs5_and_hi_lt_spec (k w) hkw _ baseR2 _ _ hbody.1 hbody.2 ca cb hlt hca_b hcb_b
      exact close_of_chkR2One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
        hdisj u hu_bit d0 hd0_pos hd_eq w (by rcases hminW_ok with h | h; exact Or.inl h; exact Or.inr (by omega)) e (bonS1 w.1 ca.1 cb.1) (fun i c _ => bonS1_le_hit_lt S σ slotV N3 w ca cb hlt ha1 hb1 i c)
        he (fun vs _ hne => hA6_all w rfl vs hne)
  · have hb0 : Nat.beq mode 0 = false := (nat_beq_eq_false _ _).mpr hm0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hbody
    by_cases hm1 : mode = 1
    · have hb1 : Nat.beq mode 1 = true := (nat_beq_eq_true _ _).mpr hm1
      simp only [hb1, ↓reduceIte, Bool.and_eq_true, nat_blt_eq_true, Bool.not_eq_true', nat_beq_eq_false] at hbody
      let vB : Fin 6 := ⟨vBn, hbody.1.1⟩
      have hneBw : vB ≠ w := fun h => hbody.1.2 (congrArg Fin.val h)
      have hpick_uB : pick6 vB.1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = u vB := pick6_fin u vB
      obtain ⟨cB, hcB_not, hcB1⟩ := hit_exists_ge1 S σ (slotV vB) (N3 (slotV vB)) (hhit2 (slotV vB) ((hslot_mem _).mpr ⟨vB, rfl⟩))
      have hrow := allLt_spec 6 _ hbody.2 cB.1 cB.2
      rw [hpick_uB] at hrow
      unfold skipIf at hrow
      rw [hbitF vB cB hcB_not] at hrow
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrow
      obtain ⟨ca, hca_not, hca_or⟩ := hit_exists_sum2 S σ (slotV w) (N3 (slotV w)) (hhit2 (slotV w) ((hslot_mem _).mpr ⟨w, rfl⟩))
      have hca_b : bitAt (u2Of (k w)) ca.1 = false := huw_u2 ▸ hbitF w ca hca_not
      rcases hca_or with h2 | ⟨cb, hlt, hcb_not, ha1, hb1'⟩
      · obtain ⟨e, he⟩ := chkPairs5_and_hi_eq_spec (k w) hkw _ baseR2 _ _ hrow.1 hrow.2 ca hca_b
        exact close_of_chkR2One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
          hdisj u hu_bit d0 hd0_pos hd_eq w (by rcases hminW_ok with h | h; exact Or.inl h; exact Or.inr (by omega)) e (bonS2 w.1 ca.1 ca.1 vB.1 cB.1)
          (fun i c _ => bonS2_le_hit S σ slotV N3 w ca ca vB cB hneBw (bonS1_le_hit_eq S σ slotV N3 w ca h2) hcB1 i c)
          he (fun vs _ hne => hA6_all w rfl vs hne)
      · have hcb_b : bitAt (u2Of (k w)) cb.1 = false := huw_u2 ▸ hbitF w cb hcb_not
        obtain ⟨e, he⟩ := chkPairs5_and_hi_lt_spec (k w) hkw _ baseR2 _ _ hrow.1 hrow.2 ca cb hlt hca_b hcb_b
        exact close_of_chkR2One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
          hdisj u hu_bit d0 hd0_pos hd_eq w (by rcases hminW_ok with h | h; exact Or.inl h; exact Or.inr (by omega)) e (bonS2 w.1 ca.1 cb.1 vB.1 cB.1)
          (fun i c _ => bonS2_le_hit S σ slotV N3 w ca cb vB cB hneBw (bonS1_le_hit_lt S σ slotV N3 w ca cb hlt ha1 hb1') hcB1 i c)
          he (fun vs _ hne => hA6_all w rfl vs hne)
    · have hb1 : Nat.beq mode 1 = false := (nat_beq_eq_false _ _).mpr hm1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, nat_beq_eq_true, nat_blt_eq_true, Bool.not_eq_true', nat_beq_eq_false] at hbody
      rcases hbody with ⟨⟨⟨⟨⟨⟨_, hvB⟩, hvC⟩, hneBw'⟩, hneCw'⟩, hneBC'⟩, hall⟩
      let vB : Fin 6 := ⟨vBn, hvB⟩
      let vC : Fin 6 := ⟨vCn, hvC⟩
      have hneBw : vB ≠ w := fun h => hneBw' (congrArg Fin.val h)
      have hneCw : vC ≠ w := fun h => hneCw' (congrArg Fin.val h)
      have hneBC : vB ≠ vC := fun h => hneBC' (congrArg Fin.val h)
      have hpick_uB : pick6 vBn (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = u vB := pick6_fin u vB
      have hpick_uC : pick6 vCn (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = u vC := pick6_fin u vC
      obtain ⟨cw, hcw_not, hcw1⟩ := hit_exists_ge1 S σ (slotV w) (N3 (slotV w)) (hhit2 (slotV w) ((hslot_mem _).mpr ⟨w, rfl⟩))
      obtain ⟨cB, hcB_not, hcB1⟩ := hit_exists_ge1 S σ (slotV vB) (N3 (slotV vB)) (hhit2 (slotV vB) ((hslot_mem _).mpr ⟨vB, rfl⟩))
      obtain ⟨cC, hcC_not, hcC1⟩ := hit_exists_ge1 S σ (slotV vC) (N3 (slotV vC)) (hhit2 (slotV vC) ((hslot_mem _).mpr ⟨vC, rfl⟩))
      have hrow1 := allLt_spec 6 _ hall cw.1 cw.2
      unfold skipIf at hrow1; rw [hbitF w cw hcw_not] at hrow1; simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      have hrow2 := allLt_spec 6 _ hrow1 cB.1 cB.2
      simp only [hpick_uB, skipIf, hbitF vB cB hcB_not, Bool.false_eq_true, ↓reduceIte] at hrow2
      rw [hpick_uC] at hrow2
      obtain ⟨e, he⟩ := chkS3Row_spec (u vC) baseR2 _ _ hrow2 cC (hbitF vC cC hcC_not)
      exact close_of_chkR2One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
        hdisj u hu_bit d0 hd0_pos hd_eq w (by rcases hminW_ok with h | h; exact Or.inl h; exact Or.inr (by omega)) e (bonS3 w.1 cw.1 vB.1 cB.1 vC.1 cC.1)
        (fun i c _ => bonS3_le_hit S σ slotV N3 w cw vB cB vC cC hneBw hneCw hneBC hcw1 hcB1 hcC1 i c)
        he (fun vs _ hne => hA6_all w rfl vs hne)

private lemma close_of_chkR1Tuple (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : MCore L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Fin 6 ≃ Fin 6) (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 6, slotV i = v)
    (hdisj : Disjoint (S 6) (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2))
    (hhit2 : ∀ v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2),
      2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc),
        ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S c.castSucc).card)
    (u : Fin 6 → ℕ) (hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc)
    (d0 baseR1 tid : ℕ) (hd0_pos : 1 ≤ d0) (tR1 tFB : WTree)
    (hd_eq : ∀ i : Fin 6, ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card = if i.1 = 0 then d0 else 2)
    (hH2_ge2 : 2 ≤ ((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).filter
      fun v => ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S 6).card = 2).card)
    (hH12_ge3 : 3 ≤ ((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).filter
      fun v => 1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S 6).card).card)
    (hr1 : (let raw := tR1.get tid
      if Nat.beq (raw % 2) 0 then chkR1Entry (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) d0 baseR1 bon0 (raw / 2)
      else allLt 6 fun c2 => skipIf (bitAt (u 2) c2) (allLt 6 fun c3 => skipIf (bitAt (u 3) c3)
        (chkR1Entry (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) d0 baseR1 (bon23 c2 c3) (tFB.get (tid * 36 + c2 * 6 + c3))))) = true) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let P := univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2
  let N3 : Fin 13 → Finset (Fin 13) := fun v => ((L3.filter fun b => v ∈ b).biUnion id).erase v
  let H2 := P.filter fun v => (N3 v ∩ S 6).card = 2
  let H12 := P.filter fun v => 1 ≤ (N3 v ∩ S 6).card
  have hP6 : P.card = 6 := by
    have heq : P = univ.image slotV := by ext v; simp only [mem_image, mem_univ, true_and]; exact hslot_mem v
    rw [heq, card_image_of_injective _ hslot_inj, card_univ, Fintype.card_fin]
  have hS6c : (S 6).card = 3 := by rw [hScard]; simp
  have hPd3 : ∀ v ∈ P, (L3.filter fun b => v ∈ b).card ≤ 2 := fun v hv => (mem_filter.mp hv).2
  have hpick_vs : ∀ (skip : ℕ), ∃ vs : Fin 6, vs.1 ≠ skip ∧
      ∀ k : ℕ, (P.filter fun v =>
        (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
          (7 - 2 * (L3.filter fun b => v ∈ b).card - (if v = slotV vs then 1 else 0) - 1) ≤ k).card ≤ k := by
    intro skip
    have hex_vs : ∃ v ∈ H2, ∀ (sk : Fin 6), sk.1 = skip → v ≠ slotV sk := by
      by_cases hlt : skip < 6
      · have hne : (H2.erase (slotV ⟨skip, hlt⟩)).Nonempty := card_pos.mp (by
          by_cases hm : slotV ⟨skip, hlt⟩ ∈ H2
          · rw [card_erase_of_mem hm]; change 2 ≤ H2.card at hH2_ge2; omega
          · rw [erase_eq_of_notMem hm]; change 2 ≤ H2.card at hH2_ge2; omega)
        obtain ⟨v, hv⟩ := hne
        exact ⟨v, (mem_erase.mp hv).2, fun sk hsk => by
          have : sk = ⟨skip, hlt⟩ := Fin.ext hsk
          rw [this]; exact (mem_erase.mp hv).1⟩
      · obtain ⟨v, hv⟩ := card_pos.mp (by change 2 ≤ H2.card at hH2_ge2; omega : 0 < H2.card)
        exact ⟨v, hv, fun sk hsk => by have := sk.2; omega⟩
    obtain ⟨v_s, hv_sH2, hv_s_ne⟩ := hex_vs
    obtain ⟨vs, rfl⟩ := (hslot_mem v_s).mp (mem_filter.mp hv_sH2).1
    have hvs_skip : vs.1 ≠ skip := fun h => hv_s_ne vs h rfl
    have hne4 : (H2.erase (slotV vs)).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem hv_sH2]; change 2 ≤ H2.card at hH2_ge2; omega)
    obtain ⟨v4, hv4⟩ := hne4
    have hv4_ne : v4 ≠ slotV vs := (mem_erase.mp hv4).1
    have hv4H2 : v4 ∈ H2 := (mem_erase.mp hv4).2
    have hne3 : ((H12.erase (slotV vs)).erase v4).Nonempty := card_pos.mp (by
      have h1 : 2 ≤ (H12.erase (slotV vs)).card := by
        by_cases hm : slotV vs ∈ H12
        · rw [card_erase_of_mem hm]; change 3 ≤ H12.card at hH12_ge3; omega
        · rw [erase_eq_of_notMem hm]; change 3 ≤ H12.card at hH12_ge3; omega
      by_cases hm2 : v4 ∈ H12.erase (slotV vs)
      · rw [card_erase_of_mem hm2]; omega
      · rw [erase_eq_of_notMem hm2]; omega)
    obtain ⟨v3, hv3⟩ := hne3
    have hv3_ne4 : v3 ≠ v4 := (mem_erase.mp hv3).1
    have hv3_nes : v3 ≠ slotV vs := (mem_erase.mp (mem_erase.mp hv3).2).1
    have hv3H12 : v3 ∈ H12 := (mem_erase.mp (mem_erase.mp hv3).2).2
    refine ⟨vs, hvs_skip, stair_A6_R1 L hlin hcov hb3 (S 6) hS6c P hP6 hdisj hPd3
      (slotV vs) v4 v3 (mem_filter.mp hv_sH2).1 (mem_filter.mp hv4H2).1 (mem_filter.mp hv3H12).1
      hv4_ne.symm hv3_nes.symm hv3_ne4.symm
      (mem_filter.mp hv_sH2).2 (mem_filter.mp hv4H2).2 (mem_filter.mp hv3H12).2⟩
  dsimp only at hr1
  set raw := tR1.get tid
  by_cases hmod : raw % 2 = 0
  · have hb : Nat.beq (raw % 2) 0 = true := (nat_beq_eq_true _ _).mpr hmod
    simp only [hb, ↓reduceIte] at hr1
    obtain ⟨vs, hvs_skip, hst⟩ := hpick_vs ((raw / 2) % 6)
    obtain ⟨code, hcode⟩ := chkR1Entry_spec _ _ _ _ _ _ d0 baseR1 bon0 (raw / 2) hr1 vs hvs_skip
    exact close_of_chkR1One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
      hdisj u hu_bit d0 hd0_pos hd_eq vs hst bon0 (fun _ _ _ => Nat.zero_le _) code hcode
  · have hb : Nat.beq (raw % 2) 0 = false := (nat_beq_eq_false _ _).mpr hmod
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr1
    have hbitF : ∀ (i c : Fin 6), slotV i ∉ S (σ c).castSucc → bitAt (u i) c.1 = false := by
      intro i c hnot; cases hx : bitAt (u i) c.1; rfl; exact absurd ((hu_bit i c).mp hx) hnot
    obtain ⟨c2, hc2_not, hc2_1⟩ := hit_exists_ge1 S σ (slotV 2) (N3 (slotV 2)) (hhit2 (slotV 2) ((hslot_mem _).mpr ⟨2, rfl⟩))
    obtain ⟨c3', hc3_not, hc3_1⟩ := hit_exists_ge1 S σ (slotV 3) (N3 (slotV 3)) (hhit2 (slotV 3) ((hslot_mem _).mpr ⟨3, rfl⟩))
    have hr2 := allLt_spec 6 _ hr1 c2.1 c2.2
    unfold skipIf at hr2; rw [hbitF 2 c2 hc2_not] at hr2; simp only [Bool.false_eq_true, ↓reduceIte] at hr2
    have hr3 := allLt_spec 6 _ hr2 c3'.1 c3'.2
    unfold skipIf at hr3; rw [hbitF 3 c3' hc3_not] at hr3; simp only [Bool.false_eq_true, ↓reduceIte] at hr3
    obtain ⟨vs, hvs_skip, hst⟩ := hpick_vs ((tFB.get (tid * 36 + c2.1 * 6 + c3'.1)) % 6)
    obtain ⟨code, hcode⟩ := chkR1Entry_spec _ _ _ _ _ _ d0 baseR1 (bon23 c2.1 c3'.1) _ hr3 vs hvs_skip
    have hbon23 : ∀ i c : Fin 6, slotV i ∉ S (σ c).castSucc →
        bon23 c2.1 c3'.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card := by
      intro i c _; unfold bon23
      by_cases hi2 : i = 2
      · subst hi2
        have b3 : Nat.beq (2 : Fin 6).1 3 = false := rfl
        simp only [Nat.beq_refl, Bool.true_and, b3, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
        by_cases hc : c = c2
        · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact hc2_1
        · have b : Nat.beq c.1 c2.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
          simp [b]
      · by_cases hi3 : i = 3
        · subst hi3
          have b2 : Nat.beq (3 : Fin 6).1 2 = false := rfl
          simp only [b2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add, Nat.beq_refl, Bool.true_and]
          by_cases hc : c = c3'
          · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact hc3_1
          · have b : Nat.beq c.1 c3'.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
            simp [b]
        · have b2 : Nat.beq i.1 2 = false := (nat_beq_eq_false _ _).mpr (fun h => hi2 (Fin.ext h))
          have b3 : Nat.beq i.1 3 = false := (nat_beq_eq_false _ _).mpr (fun h => hi3 (Fin.ext h))
          simp [b2, b3]
    exact close_of_chkR1One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
      hdisj u hu_bit d0 hd0_pos hd_eq vs hst (bon23 c2.1 c3'.1) hbon23 code hcode

private lemma chkA2At_spec (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (k0 : ℕ)
    (h : chkA2At f k0 = true)
    (k1 k2 k3 k4 k5 : ℕ) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (h5 : k5 < 15)
    (hcw : cwValidH4 (cw1Of k0 + cw2Of k1 + cw2Of k2 + cw2Of k3 + cw2Of k4 + cw2Of k5) 4 = true) :
    f k0 k1 k2 k3 k4 k5 = true := by
  unfold chkA2At at h
  have h1 := allLt_spec 15 _ h k1 (by omega)
  have h2 := allLt_spec (15 - k1) _ h1 (k2 - k1) (by omega)
  have e2 : k1 + (k2 - k1) = k2 := by omega
  rw [e2] at h2
  have h3 := allLt_spec (15 - k2) _ h2 (k3 - k2) (by omega)
  have e3 : k2 + (k3 - k2) = k3 := by omega
  rw [e3] at h3
  have h4 := allLt_spec (15 - k3) _ h3 (k4 - k3) (by omega)
  have e4 : k3 + (k4 - k3) = k4 := by omega
  rw [e4] at h4
  have h5' := allLt_spec (15 - k4) _ h4 (k5 - k4) (by omega)
  have e5 : k4 + (k5 - k4) = k5 := by omega
  dsimp only at h5'; rw [e5] at h5'
  unfold skipIf at h5'
  rw [hcw] at h5'
  simpa using h5'

private theorem h1_solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro L L3 d3 P N3 hsize hlin hcov hb3 hMcore hL3card hmax4 hle4 hn0 hcore
  obtain ⟨c3, S, hc3, hS, hScard, hP6, hmeet, hdisj, ⟨v0, hv0P, hd3_v0, hd3_oth⟩, hepp, hsumH, hH_le_d3, hhit2⟩ := hcore
  obtain ⟨σ, hσ_mono⟩ := exists_monotone_perm (fun c : Fin 6 => (P ∩ S c.castSucc).card)
  let uOf : Fin 13 → ℕ := fun v => ∑ j : Fin 6, if v ∈ S (σ j).castSucc then pow2 j.1 else 0
  have huOf_bit : ∀ (v : Fin 13) (c : Fin 6), bitAt (uOf v) c.1 = true ↔ v ∈ S (σ c).castSucc := by
    intro v c
    let f : Fin 6 → Bool := fun j => decide (v ∈ S (σ j).castSucc)
    have heq : uOf v = ∑ j : Fin 6, if f j then pow2 j.1 else 0 := by
      refine sum_congr rfl fun j _ => ?_; simp [f]
    rw [heq, bitAt_sum_pow2]; simp [f]
  have huOf_lt : ∀ v : Fin 13, uOf v < 64 := by
    intro v
    let f : Fin 6 → Bool := fun j => decide (v ∈ S (σ j).castSucc)
    have heq : uOf v = ∑ j : Fin 6, if f j then pow2 j.1 else 0 := by
      refine sum_congr rfl fun j _ => ?_; simp [f]
    rw [heq]; exact sum_pow2_lt64 f
  have hpop_uOf : ∀ v ∈ P, pop6 (uOf v) = d3 v := fun v hv =>
    pop6_uOf_eq_d3 L c3 S hc3 hS σ v (fun h => disjoint_left.mp hdisj h hv)
  have hPe_card : (P.erase v0).card = 5 := by rw [card_erase_of_mem hv0P, hP6]
  let e5 := (P.erase v0).equivFinOfCardEq hPe_card
  obtain ⟨τ, hτ_mono⟩ := exists_monotone_perm (fun i : Fin 5 => uOf (e5.symm i).1)
  let slotV : Fin 6 → Fin 13 := fun i =>
    if hi : i.1 = 0 then v0 else (e5.symm (τ ⟨i.1 - 1, by omega⟩)).1
  have hslot_inj : Function.Injective slotV := by
    intro i j hij
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (by omega)
    · simp only [slotV, hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm (mem_erase.mp (e5.symm (τ ⟨j.1 - 1, by omega⟩)).2).1
    · simp only [slotV, hi, hj, ↓reduceDIte] at hij
      exact absurd hij (mem_erase.mp (e5.symm (τ ⟨i.1 - 1, by omega⟩)).2).1
    · simp only [slotV, hi, hj, ↓reduceDIte] at hij
      have h1 := τ.injective (e5.symm.injective (Subtype.ext hij))
      have h2 := congrArg Fin.val h1; dsimp only at h2
      exact Fin.ext (by omega)
  have hslot_mem : ∀ v, v ∈ P ↔ ∃ i : Fin 6, slotV i = v := by
    intro v; constructor
    · intro hv
      by_cases hv0 : v = v0
      · exact ⟨0, by simp [slotV, hv0]⟩
      · let j := τ.symm (e5 ⟨v, mem_erase.mpr ⟨hv0, hv⟩⟩)
        have hj5 : j.1 < 5 := j.2
        refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
        simp only [slotV, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        have heq : (⟨j.1 + 1 - 1, by omega⟩ : Fin 5) = j := Fin.ext (Nat.add_sub_cancel _ 1)
        rw [heq]; simp [j]
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 = 0
      · simp only [slotV, hi, ↓reduceDIte]; exact hv0P
      · simp only [slotV, hi, ↓reduceDIte]; exact (mem_erase.mp (e5.symm _).2).2
  have hd_eq : ∀ i : Fin 6, d3 (slotV i) = if i.1 = 0 then 1 else 2 := by
    intro i
    by_cases hi : i.1 = 0
    · simp only [slotV, hi, ↓reduceDIte, ↓reduceIte]; exact hd3_v0
    · simp only [slotV, hi, ↓reduceDIte, ↓reduceIte]
      have hm := mem_erase.mp (e5.symm (τ ⟨i.1 - 1, by omega⟩)).2
      exact hd3_oth _ hm.2 hm.1
  let u : Fin 6 → ℕ := fun i => uOf (slotV i)
  have hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc := fun i c => huOf_bit (slotV i) c
  have hk0_ex : ∃ k < 6, u1Of k = u 0 :=
    u1_of_singleton (u 0) (huOf_lt _) (by rw [hpop_uOf _ ((hslot_mem _).mpr ⟨0, rfl⟩), hd_eq 0]; rfl)
  have hki_ex : ∀ i : Fin 5, ∃ k < 15, u2Of k = u ⟨i.1 + 1, by omega⟩ := fun i =>
    u2_of_pair (u ⟨i.1 + 1, by omega⟩) (huOf_lt _) (by
      rw [hpop_uOf _ ((hslot_mem _).mpr ⟨⟨i.1 + 1, by omega⟩, rfl⟩), hd_eq ⟨i.1 + 1, by omega⟩]; simp)
  let k : Fin 6 → ℕ := fun i => if hi : i.1 = 0 then hk0_ex.choose else (hki_ex ⟨i.1 - 1, by omega⟩).choose
  have hk0_lt : k 0 < 6 := by simp only [k, ↓reduceDIte]; exact hk0_ex.choose_spec.1
  have hu0_eq : u 0 = u1Of (k 0) := by simp only [k, ↓reduceDIte]; exact hk0_ex.choose_spec.2.symm
  have hki_lt : ∀ i : Fin 6, 1 ≤ i.1 → k i < 15 := fun i hi => by
    have h0 : i.1 ≠ 0 := by omega
    simp only [k, h0, ↓reduceDIte]; exact (hki_ex ⟨i.1 - 1, by omega⟩).choose_spec.1
  have hui_eq : ∀ i : Fin 6, 1 ≤ i.1 → u i = u2Of (k i) := fun i hi => by
    have hi6 : i.1 < 6 := i.2
    have h0 : i.1 ≠ 0 := by omega
    simp only [k, h0, ↓reduceDIte]
    have hfin : (⟨(⟨i.1 - 1, by omega⟩ : Fin 5).1 + 1, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
    simpa [hfin] using (hki_ex ⟨i.1 - 1, by omega⟩).choose_spec.2.symm
  have hk_mono : ∀ i j : Fin 6, 1 ≤ i.1 → i ≤ j → k i ≤ k j := by
    intro i j hi hij
    have hi6 : i.1 < 6 := i.2
    have hj6 : j.1 < 6 := j.2
    have hj : 1 ≤ j.1 := by omega
    refine u2Of_mono (hki_lt i hi) (hki_lt j hj) ?_
    rw [← hui_eq i hi, ← hui_eq j hj]
    have h0i : i.1 ≠ 0 := by omega
    have h0j : j.1 ≠ 0 := by omega
    change uOf (slotV i) ≤ uOf (slotV j)
    simp only [slotV, h0i, h0j, ↓reduceDIte]
    exact hτ_mono ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
  have hcw_eq : cw1Of (k 0) + cw2Of (k 1) + cw2Of (k 2) + cw2Of (k 3) + cw2Of (k 4) + cw2Of (k 5) =
      (P ∩ S (σ 0).castSucc).card + 16 * (P ∩ S (σ 1).castSucc).card + 256 * (P ∩ S (σ 2).castSucc).card +
      4096 * (P ∩ S (σ 3).castSucc).card + 65536 * (P ∩ S (σ 4).castSucc).card + 1048576 * (P ∩ S (σ 5).castSucc).card := by
    have hsum_c : ∀ c : Fin 6, (∑ i : Fin 6, if bitAt (u i) c.1 = true then 1 else 0) = (P ∩ S (σ c).castSucc).card := by
      intro c
      have hflt : (univ.filter fun i : Fin 6 => bitAt (u i) c.1 = true).card = (P ∩ S (σ c).castSucc).card := by
        refine card_bij (fun i _ => slotV i) ?_ ?_ ?_
        · intro i hi; exact mem_inter.mpr ⟨(hslot_mem _).mpr ⟨i, rfl⟩, (hu_bit i c).mp (mem_filter.mp hi).2⟩
        · intro i1 _ i2 _ h; exact hslot_inj h
        · intro v hv
          obtain ⟨i, rfl⟩ := (hslot_mem v).mp (mem_inter.mp hv).1
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, (hu_bit i c).mpr (mem_inter.mp hv).2⟩, rfl⟩
      rw [← hflt, card_filter]
    rw [cw1Of_eq_sum _ hk0_lt, cw2Of_eq_sum _ (hki_lt 1 (by decide)), cw2Of_eq_sum _ (hki_lt 2 (by decide)),
        cw2Of_eq_sum _ (hki_lt 3 (by decide)), cw2Of_eq_sum _ (hki_lt 4 (by decide)), cw2Of_eq_sum _ (hki_lt 5 (by decide)),
        ← hu0_eq, ← hui_eq 1 (by decide), ← hui_eq 2 (by decide), ← hui_eq 3 (by decide), ← hui_eq 4 (by decide), ← hui_eq 5 (by decide)]
    have hrearr : ∑ c : Fin 6, (∑ i : Fin 6, if bitAt (u i) c.1 = true then 1 else 0) * 16 ^ c.1 =
        ∑ i : Fin 6, ∑ c : Fin 6, (if bitAt (u i) c.1 = true then 1 else 0) * 16 ^ c.1 := by
      simp_rw [sum_mul]; exact sum_comm
    have hL : (∑ c : Fin 6, (if bitAt (u 0) c.1 = true then 1 else 0) * 16 ^ c.1) +
        (∑ c : Fin 6, (if bitAt (u 1) c.1 = true then 1 else 0) * 16 ^ c.1) +
        (∑ c : Fin 6, (if bitAt (u 2) c.1 = true then 1 else 0) * 16 ^ c.1) +
        (∑ c : Fin 6, (if bitAt (u 3) c.1 = true then 1 else 0) * 16 ^ c.1) +
        (∑ c : Fin 6, (if bitAt (u 4) c.1 = true then 1 else 0) * 16 ^ c.1) +
        (∑ c : Fin 6, (if bitAt (u 5) c.1 = true then 1 else 0) * 16 ^ c.1) =
        ∑ i : Fin 6, ∑ c : Fin 6, (if bitAt (u i) c.1 = true then 1 else 0) * 16 ^ c.1 := by
      simp only [Fin.sum_univ_six]
    rw [hL, ← hrearr]
    simp_rw [hsum_c]
    simp [Fin.sum_univ_six]; ring
  have hcw_valid : cwValidH4 (cw1Of (k 0) + cw2Of (k 1) + cw2Of (k 2) + cw2Of (k 3) + cw2Of (k 4) + cw2Of (k 5)) 4 = true := by
    rw [hcw_eq]
    have hepp_reidx : (∑ c : Fin 6, eppLb (P ∩ S (σ c).castSucc).card) ≤ 4 := by
      have h1 : ∑ c : Fin 6, eppLb (P ∩ S (σ c).castSucc).card = ∑ c : Fin 6, eppLb (P ∩ S c.castSucc).card :=
        Equiv.sum_comp σ (fun c : Fin 6 => eppLb (P ∩ S c.castSucc).card)
      rw [h1]
      have h2 : ∑ c : Fin 6, eppLb (P ∩ S c.castSucc).card =
          ∑ c : Fin 6, (let m := (P ∩ S c.castSucc).card; if m ≤ 2 then 0 else if m = 3 then 1 else if m = 4 then 2 else 4) :=
        sum_congr rfl fun c _ => eppLb_eq_if _
      rw [h2]; exact hepp
    simp only [Fin.sum_univ_six] at hepp_reidx
    exact cwValidH4_pack _ _ _ _ _ _ 4
      (hσ_mono 0 1 (by decide)) (hσ_mono 1 2 (by decide)) (hσ_mono 2 3 (by decide))
      (hσ_mono 3 4 (by decide)) (hσ_mono 4 5 (by decide))
      (card_inter_le_five P S hScard hmeet hdisj (σ 5)) hepp_reidx
  have hr1_all : chkA2R1Tuple (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) = true := by
    have hk0f : k 0 = 0 ∨ k 0 = 1 ∨ k 0 = 2 ∨ k 0 = 3 ∨ k 0 = 4 ∨ k 0 = 5 := by omega
    rcases hk0f with h | h | h | h | h | h <;> rw [h] at hcw_valid ⊢
    · exact chkA2At_spec _ 0 a2_r1_0_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
    · exact chkA2At_spec _ 1 a2_r1_1_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
    · exact chkA2At_spec _ 2 a2_r1_2_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
    · exact chkA2At_spec _ 3 a2_r1_3_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
    · exact chkA2At_spec _ 4 a2_r1_4_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
    · exact chkA2At_spec _ 5 a2_r1_5_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
  have hr2_all : chkA2R2Tuple (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) = true := by
    have hk0f : k 0 = 0 ∨ k 0 = 1 ∨ k 0 = 2 ∨ k 0 = 3 ∨ k 0 = 4 ∨ k 0 = 5 := by omega
    rcases hk0f with h | h | h | h | h | h <;> rw [h] at hcw_valid ⊢
    · exact chkA2At_spec _ 0 a2_r2_0_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
    · exact chkA2At_spec _ 1 a2_r2_1_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
    · exact chkA2At_spec _ 2 a2_r2_2_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
    · exact chkA2At_spec _ 3 a2_r2_3_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
    · exact chkA2At_spec _ 4 a2_r2_4_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
    · exact chkA2At_spec _ 5 a2_r2_5_ok _ _ _ _ _ (hk_mono 1 2 (by decide) (by decide)) (hk_mono 2 3 (by decide) (by decide)) (hk_mono 3 4 (by decide) (by decide)) (hk_mono 4 5 (by decide) (by decide)) (hki_lt 5 (by decide)) hcw_valid
  let H2 := P.filter fun v => (N3 v ∩ S 6).card = 2
  let H12 := P.filter fun v => 1 ≤ (N3 v ∩ S 6).card
  by_cases hR1 : 2 ≤ H2.card ∧ 3 ≤ H12.card
  · unfold chkA2R1Tuple at hr1_all; dsimp only at hr1_all
    rw [← hu0_eq, ← hui_eq 1 (by decide), ← hui_eq 2 (by decide), ← hui_eq 3 (by decide), ← hui_eq 4 (by decide), ← hui_eq 5 (by decide)] at hr1_all
    exact close_of_chkR1Tuple L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
      hdisj hhit2 u hu_bit 1 10935000000 _ (by omega) T_R1 T_R1_FB hd_eq hR1.1 hR1.2 hr1_all
  · have hH_le2 : ∀ v ∈ P, (N3 v ∩ S 6).card ≤ 2 := fun v hv => le_trans (hH_le_d3 v hv) (mem_filter.mp hv).2
    have hH2_le1 : H2.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h12_le2 : H12.card ≤ 2 := by by_contra h3; exact hR1 ⟨hgt, by omega⟩
      have hsum_le : ∑ v ∈ P, (N3 v ∩ S 6).card ≤ 4 := by
        calc ∑ v ∈ P, (N3 v ∩ S 6).card = ∑ v ∈ H12, (N3 v ∩ S 6).card := by
              symm; refine sum_subset (filter_subset _ _) fun v hv hnot => ?_
              have h0 : ¬ 1 ≤ (N3 v ∩ S 6).card := fun h => hnot (mem_filter.mpr ⟨hv, h⟩)
              omega
          _ ≤ ∑ _v ∈ H12, 2 := sum_le_sum fun v hv => hH_le2 v (mem_filter.mp hv).1
          _ = 2 * H12.card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 4 := by omega
      omega
    unfold chkA2R2Tuple at hr2_all; dsimp only at hr2_all
    rw [← hu0_eq, ← hui_eq 1 (by decide), ← hui_eq 2 (by decide), ← hui_eq 3 (by decide), ← hui_eq 4 (by decide), ← hui_eq 5 (by decide)] at hr2_all
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false] at hr2_all
    rcases hr2_all with ⟨⟨hne_w, hslot0⟩, hslot1⟩
    set tid := ((((k 0 * 15 + k 1) * 15 + k 2) * 15 + k 3) * 15 + k 4) * 15 + k 5
    set h0 := T_R2_HDR.get tid % 648
    set h1 := T_R2_HDR.get tid / 648
    have hS6c : (S 6).card = 3 := by rw [hScard]; simp
    have hPd3 : ∀ v ∈ P, d3 v ≤ 2 := fun v hv => (mem_filter.mp hv).2
    have hstair_of_le1 : ∀ (w : Fin 6), (N3 (slotV w) ∩ S 6).card ≤ 1 →
        ∀ (vs : Fin 6), vs ≠ w → ∀ m : ℕ, ((P.erase (slotV w)).filter fun v =>
          (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
            (7 - 2 * d3 v - (if v = slotV vs then 1 else 0) - 1) ≤ m).card ≤ m := by
      intro w hw_le1 vs hne
      have hwP : slotV w ∈ P := (hslot_mem _).mpr ⟨w, rfl⟩
      have hvsA : slotV vs ∈ P.erase (slotV w) := mem_erase.mpr ⟨fun h => hne (hslot_inj h), (hslot_mem _).mpr ⟨vs, rfl⟩⟩
      by_cases hH2_pos : 0 < H2.card
      · obtain ⟨u2, hu2H2⟩ := card_pos.mp hH2_pos
        have hu2P : u2 ∈ P := (mem_filter.mp hu2H2).1
        have hu2_eq2 : (N3 u2 ∩ S 6).card = 2 := (mem_filter.mp hu2H2).2
        have hu2_ne_w : u2 ≠ slotV w := fun h => by rw [h] at hu2_eq2; omega
        have hu2A : u2 ∈ P.erase (slotV w) := mem_erase.mpr ⟨hu2_ne_w, hu2P⟩
        by_cases hvs_u2 : slotV vs = u2
        · have hsum_rem : 1 ≤ ∑ v ∈ (P.erase (slotV w)).erase u2, (N3 v ∩ S 6).card := by
            have h1 := sum_erase_add P (fun v => (N3 v ∩ S 6).card) hwP
            have h2 := sum_erase_add (P.erase (slotV w)) (fun v => (N3 v ∩ S 6).card) hu2A
            omega
          have hex : ∃ u ∈ (P.erase (slotV w)).erase u2, 1 ≤ (N3 u ∩ S 6).card := by
            by_contra hno; push Not at hno
            have h0 : ∑ v ∈ (P.erase (slotV w)).erase u2, (N3 v ∩ S 6).card = 0 :=
              sum_eq_zero fun v hv => by have := hno v hv; omega
            omega
          obtain ⟨u, huA, hu1⟩ := hex
          exact stair_A6_erase L hlin hcov hb3 (S 6) hS6c P hP6 hdisj hPd3 (slotV w) (slotV vs) u
            hwP hvsA (mem_erase.mp huA).2 (by rw [hvs_u2]; exact (mem_erase.mp huA).1.symm)
            (Or.inr ⟨by rw [hvs_u2, hu2_eq2]; omega, hu1⟩)
        · exact stair_A6_erase L hlin hcov hb3 (S 6) hS6c P hP6 hdisj hPd3 (slotV w) (slotV vs) u2
            hwP hvsA hu2A hvs_u2 (Or.inl (le_of_eq hu2_eq2.symm))
      · have hall_le1 : ∀ v ∈ P, (N3 v ∩ S 6).card ≤ 1 := by
          intro v hv
          have hle2 := hH_le2 v hv
          have hne2 : (N3 v ∩ S 6).card ≠ 2 := fun h2 => hH2_pos (card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h2⟩⟩)
          omega
        have hall_eq1 : ∀ v ∈ P, (N3 v ∩ S 6).card = 1 := by
          intro v hv
          by_contra hne1
          have h0 : (N3 v ∩ S 6).card = 0 := by have := hall_le1 v hv; omega
          have hsum_le : ∑ x ∈ P, (N3 x ∩ S 6).card ≤ 5 := by
            have h1 := sum_erase_add P (fun x => (N3 x ∩ S 6).card) hv
            have h2 : ∑ x ∈ P.erase v, (N3 x ∩ S 6).card ≤ (P.erase v).card := by
              calc ∑ x ∈ P.erase v, (N3 x ∩ S 6).card ≤ ∑ _x ∈ P.erase v, 1 := sum_le_sum fun x hx => hall_le1 x (mem_erase.mp hx).2
                _ = (P.erase v).card := by rw [sum_const, smul_eq_mul, mul_one]
            rw [card_erase_of_mem hv, hP6] at h2; omega
          omega
        have hrem_ne : ((P.erase (slotV w)).erase (slotV vs)).Nonempty :=
          card_pos.mp (by rw [card_erase_of_mem hvsA, card_erase_of_mem hwP, hP6]; omega)
        obtain ⟨u, hu⟩ := hrem_ne
        exact stair_A6_erase L hlin hcov hb3 (S 6) hS6c P hP6 hdisj hPd3 (slotV w) (slotV vs) u
          hwP hvsA (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm
          (Or.inr ⟨by rw [hall_eq1 _ ((hslot_mem _).mpr ⟨vs, rfl⟩)], by rw [hall_eq1 _ (mem_erase.mp (mem_erase.mp hu).2).2]⟩)
    have hlt0 : h0 % 6 < 6 := by
      unfold chkR2Slot1 at hslot0; dsimp only at hslot0; simp only [Bool.and_eq_true, nat_blt_eq_true] at hslot0; exact hslot0.1.2
    have hlt1 : h1 % 6 < 6 := by
      unfold chkR2Slot1 at hslot1; dsimp only at hslot1; simp only [Bool.and_eq_true, nat_blt_eq_true] at hslot1; exact hslot1.1.2
    let w0 : Fin 6 := ⟨h0 % 6, hlt0⟩
    let w1 : Fin 6 := ⟨h1 % 6, hlt1⟩
    by_cases hw0 : (N3 (slotV w0) ∩ S 6).card ≤ 1
    · exact close_of_chkR2Slot1 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
        hdisj hhit2 u k hu_bit 1 1 87480000000 5123230218137569996800000000000000000000000000000000000 tid h0 (by omega) (Or.inr (by omega)) (tS1Of (k 0)) T_R2_S2 T_R2_S3 hd_eq
        (fun i hi => ⟨hki_lt i hi, hui_eq i hi⟩) hslot0 (fun w hw => by
          have : w = w0 := Fin.ext hw; rw [this]; exact hstair_of_le1 w0 hw0)
    · have hw1 : (N3 (slotV w1) ∩ S 6).card ≤ 1 := by
        by_contra h1gt
        have h0eq : (N3 (slotV w0) ∩ S 6).card = 2 := by have := hH_le2 _ ((hslot_mem _).mpr ⟨w0, rfl⟩); omega
        have h1eq : (N3 (slotV w1) ∩ S 6).card = 2 := by have := hH_le2 _ ((hslot_mem _).mpr ⟨w1, rfl⟩); omega
        have hsub : ({slotV w0, slotV w1} : Finset (Fin 13)) ⊆ H2 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨(hslot_mem _).mpr ⟨w0, rfl⟩, h0eq⟩
          · exact mem_filter.mpr ⟨(hslot_mem _).mpr ⟨w1, rfl⟩, h1eq⟩
        have hne_sv : slotV w0 ≠ slotV w1 := fun h => hne_w (congrArg Fin.val (hslot_inj h))
        have h2le := card_le_card hsub; rw [card_pair hne_sv] at h2le; omega
      exact close_of_chkR2Slot1 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
        hdisj hhit2 u k hu_bit 1 1 87480000000 5123230218137569996800000000000000000000000000000000000 tid h1 (by omega) (Or.inr (by omega)) (tS1Of (k 0)) T_R2_S2 T_R2_S3 hd_eq
        (fun i hi => ⟨hki_lt i hi, hui_eq i hi⟩) hslot1 (fun w hw => by
          have : w = w1 := Fin.ext hw; rw [this]; exact hstair_of_le1 w1 hw1)

end E19H4R1H1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  exact E19H4R1H1.h1_solution
