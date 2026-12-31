import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
/-! Thin definitions-only reduction for Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H3.R1 (B1_4). -/

open private QuadFrame QuadCore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V S I Assign Paint Proper Valid rdeg ac td phi csz balScore pd
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace B14Decide

private def c2 (n : Nat) : Nat := n * (n - 1) / 2
private def b2n (b : Bool) : Nat := if b then 1 else 0
private def bit (m : Nat) : Nat → Bool
 | 0 => m % 2 == 1
 | 1 => (m / 2) % 2 == 1
 | 2 => (m / 4) % 2 == 1
 | 3 => (m / 8) % 2 == 1
 | 4 => (m / 16) % 2 == 1
 | 5 => (m / 32) % 2 == 1
 | 6 => (m / 64) % 2 == 1
 | 7 => (m / 128) % 2 == 1
 | 8 => (m / 256) % 2 == 1
 | 9 => (m / 512) % 2 == 1
 | k => (m / (2 ^ k)) % 2 == 1
private def pop3 (m : Nat) : Nat :=
  b2n (bit m 0) + b2n (bit m 1) + b2n (bit m 2)
private def pop5 (m : Nat) : Nat :=
  b2n (bit m 0) + b2n (bit m 1) + b2n (bit m 2) + b2n (bit m 3) + b2n (bit m 4)
private def minC2 (k s : Nat) : Nat :=
  if k == 0 || 4 * k < s then 999
  else
    let q := s / k
    let r := s % k
    r * c2 (q + 1) + (k - r) * c2 q
private def colCost (mc p q k : Nat) : Nat :=
  if 5 < p || 1 < q || 6 < p + 2 * q || k == 0 || mc < k || 11 < 2 * p + 2 * q + 3 * k then 999
  else minC2 k (6 - p - 2 * q)
private def X := 999
private def g13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : Nat → Nat
 | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
 | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | 12 => a12 | _ => 999
private def dp3_0 : Nat → Nat → Nat
 | 0, R => g13 0 X X X X X X X X X X X X R
 | _, _ => 999
private def dp3_1 : Nat → Nat → Nat
 | 0, R => g13 X X 6 3 X X X X X X X X X R
 | 1, R => g13 X X 4 2 X X X X X X X X X R
 | 2, R => g13 X 6 2 X X X X X X X X X X R
 | 3, R => g13 X 3 X X X X X X X X X X X R
 | 4, R => g13 X 1 X X X X X X X X X X X R
 | _, _ => 999
private def dp3_2 : Nat → Nat → Nat
 | 0, R => g13 X X X X 12 9 6 X X X X X X R
 | 1, R => g13 X X X X 10 7 5 X X X X X X R
 | 2, R => g13 X X X 12 8 5 4 X X X X X X R
 | 3, R => g13 X X X 9 6 4 X X X X X X X R
 | 4, R => g13 X X 12 7 4 X X X X X X X X R
 | 5, R => g13 X X 9 5 3 X X X X X X X X R
 | 6, R => g13 X X 6 3 X X X X X X X X X R
 | 7, R => g13 X X 4 X X X X X X X X X X R
 | 8, R => g13 X X 2 X X X X X X X X X X R
 | _, _ => 999
private def dp3_3 : Nat → Nat → Nat
 | 0, R => g13 X X X X X X 18 15 12 9 X X X R
 | 1, R => g13 X X X X X X 16 13 10 8 X X X R
 | 2, R => g13 X X X X X 18 14 11 8 7 X X X R
 | 3, R => g13 X X X X X 15 12 9 7 6 X X X R
 | 4, R => g13 X X X X 18 13 10 7 6 X X X X R
 | 5, R => g13 X X X X 15 11 8 6 X X X X X R
 | 6, R => g13 X X X 18 12 9 6 5 X X X X X R
 | 7, R => g13 X X X 15 10 7 5 X X X X X X R
 | 8, R => g13 X X X 12 8 5 X X X X X X X R
 | 9, R => g13 X X X 9 6 4 X X X X X X X R
 | 10, R => g13 X X X 7 4 X X X X X X X X R
 | 11, R => g13 X X X 5 X X X X X X X X X R
 | 12, R => g13 X X X 3 X X X X X X X X X R
 | _, _ => 999
private def dp3_4 : Nat → Nat → Nat
 | 0, R => g13 X X X X X X X X 24 21 18 15 12 R
 | 1, R => g13 X X X X X X X X 22 19 16 13 11 R
 | 2, R => g13 X X X X X X X 24 20 17 14 11 10 R
 | 3, R => g13 X X X X X X X 21 18 15 12 10 9 R
 | 4, R => g13 X X X X X X 24 19 16 13 10 9 8 R
 | 5, R => g13 X X X X X X 21 17 14 11 9 8 X R
 | 6, R => g13 X X X X X 24 18 15 12 9 8 X X R
 | 7, R => g13 X X X X X 21 16 13 10 8 7 X X R
 | 8, R => g13 X X X X 24 18 14 11 8 7 X X X R
 | 9, R => g13 X X X X 21 15 12 9 7 X X X X R
 | 10, R => g13 X X X X 18 13 10 7 6 X X X X R
 | 11, R => g13 X X X X 15 11 8 6 X X X X X R
 | 12, R => g13 X X X X 12 9 6 X X X X X X R
 | 13, R => g13 X X X X 10 7 5 X X X X X X R
 | 14, R => g13 X X X X 8 5 X X X X X X X R
 | 15, R => g13 X X X X 6 X X X X X X X X R
 | 16, R => g13 X X X X 4 X X X X X X X X R
 | _, _ => 999
private def tbl4_3 : Nat → Nat → Nat
 | 0, R => g13 X X X X X X X X 24 21 18 15 12 R
 | 1, R => g13 X X X X X X X X 22 19 16 13 11 R
 | 2, R => g13 X X X X X X X 24 20 17 14 11 10 R
 | 3, R => g13 X X X X X X X 21 18 15 12 10 9 R
 | 4, R => g13 X X X X X X 24 19 16 13 10 9 8 R
 | 5, R => g13 X X X X X X 21 17 14 11 9 8 8 R
 | 6, R => g13 X X X X X 24 18 15 12 9 8 8 8 R
 | 7, R => g13 X X X X X 21 16 13 10 8 7 7 7 R
 | 8, R => g13 X X X X 24 18 14 11 8 7 7 7 7 R
 | 9, R => g13 X X X X 21 15 12 9 7 7 7 7 7 R
 | 10, R => g13 X X X X 18 13 10 7 6 6 6 6 6 R
 | 11, R => g13 X X X X 15 11 8 6 6 6 6 6 6 R
 | 12, R => g13 X X X X 12 9 6 6 6 6 6 6 6 R
 | 13, R => g13 X X X X 10 7 5 5 5 5 5 5 5 R
 | 14, R => g13 X X X X 8 5 5 5 5 5 5 5 5 R
 | 15, R => g13 X X X X 6 6 6 6 6 6 6 6 6 R
 | 16, R => g13 X X X X 4 4 4 4 4 4 4 4 4 R
 | _, _ => X
private def dp2_0 : Nat → Nat → Nat
 | 0, R => g13 0 X X X X X X X X X X X X R
 | _, _ => 999
private def dp2_1 : Nat → Nat → Nat
 | 0, R => g13 X X 6 X X X X X X X X X X R
 | 1, R => g13 X X 4 X X X X X X X X X X R
 | 2, R => g13 X 6 2 X X X X X X X X X X R
 | 3, R => g13 X 3 X X X X X X X X X X X R
 | 4, R => g13 X 1 X X X X X X X X X X X R
 | _, _ => 999
private def dp2_2 : Nat → Nat → Nat
 | 0, R => g13 X X X X 12 X X X X X X X X R
 | 1, R => g13 X X X X 10 X X X X X X X X R
 | 2, R => g13 X X X 12 8 X X X X X X X X R
 | 3, R => g13 X X X 9 6 X X X X X X X X R
 | 4, R => g13 X X 12 7 4 X X X X X X X X R
 | 5, R => g13 X X 9 5 X X X X X X X X X R
 | 6, R => g13 X X 6 3 X X X X X X X X X R
 | 7, R => g13 X X 4 X X X X X X X X X X R
 | 8, R => g13 X X 2 X X X X X X X X X X R
 | _, _ => 999
private def dp2_3 : Nat → Nat → Nat
 | 0, R => g13 X X X X X X 18 X X X X X X R
 | 1, R => g13 X X X X X X 16 X X X X X X R
 | 2, R => g13 X X X X X 18 14 X X X X X X R
 | 3, R => g13 X X X X X 15 12 X X X X X X R
 | 4, R => g13 X X X X 18 13 10 X X X X X X R
 | 5, R => g13 X X X X 15 11 8 X X X X X X R
 | 6, R => g13 X X X 18 12 9 6 X X X X X X R
 | 7, R => g13 X X X 15 10 7 X X X X X X X R
 | 8, R => g13 X X X 12 8 5 X X X X X X X R
 | 9, R => g13 X X X 9 6 X X X X X X X X R
 | 10, R => g13 X X X 7 4 X X X X X X X X R
 | 11, R => g13 X X X 5 X X X X X X X X X R
 | 12, R => g13 X X X 3 X X X X X X X X X R
 | _, _ => 999
private def dp2_4 : Nat → Nat → Nat
 | 0, R => g13 X X X X X X X X 24 X X X X R
 | 1, R => g13 X X X X X X X X 22 X X X X R
 | 2, R => g13 X X X X X X X 24 20 X X X X R
 | 3, R => g13 X X X X X X X 21 18 X X X X R
 | 4, R => g13 X X X X X X 24 19 16 X X X X R
 | 5, R => g13 X X X X X X 21 17 14 X X X X R
 | 6, R => g13 X X X X X 24 18 15 12 X X X X R
 | 7, R => g13 X X X X X 21 16 13 10 X X X X R
 | 8, R => g13 X X X X 24 18 14 11 8 X X X X R
 | 9, R => g13 X X X X 21 15 12 9 X X X X X R
 | 10, R => g13 X X X X 18 13 10 7 X X X X X R
 | 11, R => g13 X X X X 15 11 8 X X X X X X R
 | 12, R => g13 X X X X 12 9 6 X X X X X X R
 | 13, R => g13 X X X X 10 7 X X X X X X X R
 | 14, R => g13 X X X X 8 5 X X X X X X X R
 | 15, R => g13 X X X X 6 X X X X X X X X R
 | 16, R => g13 X X X X 4 X X X X X X X X R
 | _, _ => 999
private def tbl4_2 : Nat → Nat → Nat
 | 0, R => g13 X X X X X X X X 24 24 24 24 24 R
 | 1, R => g13 X X X X X X X X 22 22 22 22 22 R
 | 2, R => g13 X X X X X X X 24 20 20 20 20 20 R
 | 3, R => g13 X X X X X X X 21 18 18 18 18 18 R
 | 4, R => g13 X X X X X X 24 19 16 16 16 16 16 R
 | 5, R => g13 X X X X X X 21 17 14 14 14 14 14 R
 | 6, R => g13 X X X X X 24 18 15 12 12 12 12 12 R
 | 7, R => g13 X X X X X 21 16 13 10 10 10 10 10 R
 | 8, R => g13 X X X X 24 18 14 11 8 8 8 8 8 R
 | 9, R => g13 X X X X 21 15 12 9 9 9 9 9 9 R
 | 10, R => g13 X X X X 18 13 10 7 7 7 7 7 7 R
 | 11, R => g13 X X X X 15 11 8 8 8 8 8 8 8 R
 | 12, R => g13 X X X X 12 9 6 6 6 6 6 6 6 R
 | 13, R => g13 X X X X 10 7 7 7 7 7 7 7 7 R
 | 14, R => g13 X X X X 8 5 5 5 5 5 5 5 5 R
 | 15, R => g13 X X X X 6 6 6 6 6 6 6 6 6 R
 | 16, R => g13 X X X X 4 4 4 4 4 4 4 4 4 R
 | _, _ => X
private def dpe_0 : Nat → Nat → Nat → Nat
 | 0,0,R=>g13 0 X X X X X X X X X X X X R
 | _, _, _ => 999
private def dpe_1 : Nat → Nat → Nat → Nat
 | 0,0,R=>g13 X X 6 3 X X X X X X X X X R
 | 0,1,R=>g13 X 6 2 1 X X X X X X X X X R
 | 1,0,R=>g13 X X 4 2 X X X X X X X X X R
 | 1,1,R=>g13 X 3 1 X X X X X X X X X X R
 | 2,0,R=>g13 X 6 2 X X X X X X X X X X R
 | 2,1,R=>g13 X 1 X X X X X X X X X X X R
 | 3,0,R=>g13 X 3 X X X X X X X X X X X R
 | 3,1,R=>g13 X 0 X X X X X X X X X X X R
 | 4,0,R=>g13 X 1 X X X X X X X X X X X R
 | _, _, _ => 999
private def dpe_2 : Nat → Nat → Nat → Nat
 | 0,0,R=>g13 X X X X 12 9 6 X X X X X X R
 | 0,1,R=>g13 X X X 12 8 5 4 X X X X X X R
 | 1,0,R=>g13 X X X X 10 7 5 X X X X X X R
 | 1,1,R=>g13 X X X 9 6 4 3 X X X X X X R
 | 2,0,R=>g13 X X X 12 8 5 4 X X X X X X R
 | 2,1,R=>g13 X X 12 7 4 3 X X X X X X X R
 | 3,0,R=>g13 X X X 9 6 4 X X X X X X X R
 | 3,1,R=>g13 X X 9 5 3 X X X X X X X X R
 | 4,0,R=>g13 X X 12 7 4 X X X X X X X X R
 | 4,1,R=>g13 X X 6 3 2 X X X X X X X X R
 | 5,0,R=>g13 X X 9 5 3 X X X X X X X X R
 | 5,1,R=>g13 X X 4 2 X X X X X X X X X R
 | 6,0,R=>g13 X X 6 3 X X X X X X X X X R
 | 6,1,R=>g13 X X 2 X X X X X X X X X X R
 | 7,0,R=>g13 X X 4 X X X X X X X X X X R
 | 7,1,R=>g13 X X 1 X X X X X X X X X X R
 | 8,0,R=>g13 X X 2 X X X X X X X X X X R
 | _, _, _ => 999
private def dpe_3 : Nat → Nat → Nat → Nat
 | 0,0,R=>g13 X X X X X X 18 15 12 9 X X X R
 | 0,1,R=>g13 X X X X X 18 14 11 8 7 X X X R
 | 1,0,R=>g13 X X X X X X 16 13 10 8 X X X R
 | 1,1,R=>g13 X X X X X 15 12 9 7 6 X X X R
 | 2,0,R=>g13 X X X X X 18 14 11 8 7 X X X R
 | 2,1,R=>g13 X X X X 18 13 10 7 6 5 X X X R
 | 3,0,R=>g13 X X X X X 15 12 9 7 6 X X X R
 | 3,1,R=>g13 X X X X 15 11 8 6 5 X X X X R
 | 4,0,R=>g13 X X X X 18 13 10 7 6 X X X X R
 | 4,1,R=>g13 X X X 18 12 9 6 5 X X X X X R
 | 5,0,R=>g13 X X X X 15 11 8 6 X X X X X R
 | 5,1,R=>g13 X X X 15 10 7 5 4 X X X X X R
 | 6,0,R=>g13 X X X 18 12 9 6 5 X X X X X R
 | 6,1,R=>g13 X X X 12 8 5 4 X X X X X X R
 | 7,0,R=>g13 X X X 15 10 7 5 X X X X X X R
 | 7,1,R=>g13 X X X 9 6 4 X X X X X X X R
 | 8,0,R=>g13 X X X 12 8 5 X X X X X X X R
 | 8,1,R=>g13 X X X 7 4 3 X X X X X X X R
 | 9,0,R=>g13 X X X 9 6 4 X X X X X X X R
 | 9,1,R=>g13 X X X 5 3 X X X X X X X X R
 | 10,0,R=>g13 X X X 7 4 X X X X X X X X R
 | 10,1,R=>g13 X X X 3 X X X X X X X X X R
 | 11,0,R=>g13 X X X 5 X X X X X X X X X R
 | 11,1,R=>g13 X X X 2 X X X X X X X X X R
 | 12,0,R=>g13 X X X 3 X X X X X X X X X R
 | _, _, _ => 999
private def dpe_4 : Nat → Nat → Nat → Nat
 | 0,0,R=>g13 X X X X X X X X 24 21 18 15 12 R
 | 0,1,R=>g13 X X X X X X X 24 20 17 14 11 10 R
 | 1,0,R=>g13 X X X X X X X X 22 19 16 13 11 R
 | 1,1,R=>g13 X X X X X X X 21 18 15 12 10 9 R
 | 2,0,R=>g13 X X X X X X X 24 20 17 14 11 10 R
 | 2,1,R=>g13 X X X X X X 24 19 16 13 10 9 8 R
 | 3,0,R=>g13 X X X X X X X 21 18 15 12 10 9 R
 | 3,1,R=>g13 X X X X X X 21 17 14 11 9 8 7 R
 | 4,0,R=>g13 X X X X X X 24 19 16 13 10 9 8 R
 | 4,1,R=>g13 X X X X X 24 18 15 12 9 8 7 X R
 | 5,0,R=>g13 X X X X X X 21 17 14 11 9 8 X R
 | 5,1,R=>g13 X X X X X 21 16 13 10 8 7 X X R
 | 6,0,R=>g13 X X X X X 24 18 15 12 9 8 X X R
 | 6,1,R=>g13 X X X X 24 18 14 11 8 7 6 X X R
 | 7,0,R=>g13 X X X X X 21 16 13 10 8 7 X X R
 | 7,1,R=>g13 X X X X 21 15 12 9 7 6 X X X R
 | 8,0,R=>g13 X X X X 24 18 14 11 8 7 X X X R
 | 8,1,R=>g13 X X X X 18 13 10 7 6 X X X X R
 | 9,0,R=>g13 X X X X 21 15 12 9 7 X X X X R
 | 9,1,R=>g13 X X X X 15 11 8 6 5 X X X X R
 | 10,0,R=>g13 X X X X 18 13 10 7 6 X X X X R
 | 10,1,R=>g13 X X X X 12 9 6 5 X X X X X R
 | 11,0,R=>g13 X X X X 15 11 8 6 X X X X X R
 | 11,1,R=>g13 X X X X 10 7 5 X X X X X X R
 | 12,0,R=>g13 X X X X 12 9 6 X X X X X X R
 | 12,1,R=>g13 X X X X 8 5 4 X X X X X X R
 | 13,0,R=>g13 X X X X 10 7 5 X X X X X X R
 | 13,1,R=>g13 X X X X 6 4 X X X X X X X R
 | 14,0,R=>g13 X X X X 8 5 X X X X X X X R
 | 14,1,R=>g13 X X X X 4 X X X X X X X X R
 | 15,0,R=>g13 X X X X 6 X X X X X X X X R
 | 15,1,R=>g13 X X X X 3 X X X X X X X X R
 | 16,0,R=>g13 X X X X 4 X X X X X X X X R
 | _, _, _ => 999
private def tbl4_e1 : Nat → Nat → Nat
 | 0,7=>24
 | 0,8=>20
 | 0,9=>17
 | 0,10=>14
 | 0,11=>11
 | 0,12=>10
 | 1,7=>21
 | 1,8=>18
 | 1,9=>15
 | 1,10=>12
 | 1,11=>10
 | 1,12=>9
 | 2,6=>24
 | 2,7=>19
 | 2,8=>16
 | 2,9=>13
 | 2,10=>10
 | 2,11=>9
 | 2,12=>8
 | 3,6=>21
 | 3,7=>17
 | 3,8=>14
 | 3,9=>11
 | 3,10=>9
 | 3,11=>8
 | 3,12=>7
 | 4,5=>24
 | 4,6=>18
 | 4,7=>15
 | 4,8=>12
 | 4,9=>9
 | 4,10=>8
 | 4,11=>7
 | 4,12=>7
 | 5,5=>21
 | 5,6=>16
 | 5,7=>13
 | 5,8=>10
 | 5,9=>8
 | 5,10=>7
 | 5,11=>7
 | 5,12=>7
 | 6,4=>24
 | 6,5=>18
 | 6,6=>14
 | 6,7=>11
 | 6,8=>8
 | 6,9=>7
 | 6,10=>6
 | 6,11=>6
 | 6,12=>6
 | 7,4=>21
 | 7,5=>15
 | 7,6=>12
 | 7,7=>9
 | 7,8=>7
 | 7,9=>6
 | 7,10=>6
 | 7,11=>6
 | 7,12=>6
 | 8,4=>18
 | 8,5=>13
 | 8,6=>10
 | 8,7=>7
 | 8,8=>6
 | 8,9=>6
 | 8,10=>6
 | 8,11=>6
 | 8,12=>6
 | 9,4=>15
 | 9,5=>11
 | 9,6=>8
 | 9,7=>6
 | 9,8=>5
 | 9,9=>5
 | 9,10=>5
 | 9,11=>5
 | 9,12=>5
 | 10,4=>12
 | 10,5=>9
 | 10,6=>6
 | 10,7=>5
 | 10,8=>5
 | 10,9=>5
 | 10,10=>5
 | 10,11=>5
 | 10,12=>5
 | 11,4=>10
 | 11,5=>7
 | 11,6=>5
 | 11,7=>5
 | 11,8=>5
 | 11,9=>5
 | 11,10=>5
 | 11,11=>5
 | 11,12=>5
 | 12,4=>8
 | 12,5=>5
 | 12,6=>4
 | 12,7=>4
 | 12,8=>4
 | 12,9=>4
 | 12,10=>4
 | 12,11=>4
 | 12,12=>4
 | 13,4=>6
 | 13,5=>4
 | 13,6=>4
 | 13,7=>4
 | 13,8=>4
 | 13,9=>4
 | 13,10=>4
 | 13,11=>4
 | 13,12=>4
 | 14,4=>4
 | 14,5=>4
 | 14,6=>4
 | 14,7=>4
 | 14,8=>4
 | 14,9=>4
 | 14,10=>4
 | 14,11=>4
 | 14,12=>4
 | 15,4=>3
 | 15,5=>3
 | 15,6=>3
 | 15,7=>3
 | 15,8=>3
 | 15,9=>3
 | 15,10=>3
 | 15,11=>3
 | 15,12=>3
 | _, _ => 999
private def eA : Nat → Nat
 | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 2 | 8 => 2 | _ => 3
private def eB : Nat → Nat
 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 3 | 8 => 4 | _ => 4
private def mF (m : Nat) : Nat :=
  b2n (bit m 0 && bit m 1) * 1 +
  b2n (bit m 0 && bit m 2) * 2 +
  b2n (bit m 0 && bit m 3) * 4 +
  b2n (bit m 0 && bit m 4) * 8 +
  b2n (bit m 1 && bit m 2) * 16 +
  b2n (bit m 1 && bit m 3) * 32 +
  b2n (bit m 1 && bit m 4) * 64 +
  b2n (bit m 2 && bit m 3) * 128 +
  b2n (bit m 2 && bit m 4) * 256 +
  b2n (bit m 3 && bit m 4) * 512
private def degW (ew v : Nat) : Nat :=
  match v with
 | 0 => b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3)
 | 1 => b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6)
 | 2 => b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8)
 | 3 => b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) + b2n (bit ew 9)
 | _ => b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) + b2n (bit ew 9)
private def d10 (a b : Nat) : Bool :=
  !(bit a 0 && bit b 0) && !(bit a 1 && bit b 1) && !(bit a 2 && bit b 2) &&
  !(bit a 3 && bit b 3) && !(bit a 4 && bit b 4) && !(bit a 5 && bit b 5) &&
  !(bit a 6 && bit b 6) && !(bit a 7 && bit b 7) && !(bit a 8 && bit b 8) &&
  !(bit a 9 && bit b 9)
private def anyUp : Nat → Nat → (Nat → Bool) → Bool
 | 0, _, _ => false
 | n + 1, lo, f => f lo || anyUp n (lo + 1) f
private def aR (lo hi : Nat) (f : Nat → Bool) : Bool :=
  if hi < lo then false else anyUp (hi + 1 - lo) lo f
private def sub3 (a b : Nat) : Bool :=
  (!bit a 0 || bit b 0) && (!bit a 1 || bit b 1) && (!bit a 2 || bit b 2)
private def or3 (a b : Nat) : Nat :=
  b2n (bit a 0 || bit b 0) + b2n (bit a 1 || bit b 1) * 2 + b2n (bit a 2 || bit b 2) * 4
private def and3 (a b : Nat) : Nat :=
  b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) * 2 + b2n (bit a 2 && bit b 2) * 4
private def diff3 (a b : Nat) : Nat :=
  b2n (bit a 0 && !bit b 0) + b2n (bit a 1 && !bit b 1) * 2 + b2n (bit a 2 && !bit b 2) * 4
private def and5 (a b : Nat) : Nat :=
  b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) * 2 + b2n (bit a 2 && bit b 2) * 4 +
  b2n (bit a 3 && bit b 3) * 8 + b2n (bit a 4 && bit b 4) * 16
private def or10 (a b : Nat) : Nat :=
  b2n (bit a 0 || bit b 0) + b2n (bit a 1 || bit b 1) * 2 + b2n (bit a 2 || bit b 2) * 4 +
  b2n (bit a 3 || bit b 3) * 8 + b2n (bit a 4 || bit b 4) * 16 + b2n (bit a 5 || bit b 5) * 32 +
  b2n (bit a 6 || bit b 6) * 64 + b2n (bit a 7 || bit b 7) * 128 + b2n (bit a 8 || bit b 8) * 256 +
  b2n (bit a 9 || bit b 9) * 512
private def edgeBit (a b : Nat) : Nat :=
  if a == 0 && b == 1 then 0
  else if a == 0 && b == 2 then 1
  else if a == 0 && b == 3 then 2
  else if a == 0 && b == 4 then 3
  else if a == 1 && b == 2 then 4
  else if a == 1 && b == 3 then 5
  else if a == 1 && b == 4 then 6
  else if a == 2 && b == 3 then 7
  else if a == 2 && b == 4 then 8
  else 9
private def sub5 (a b : Nat) : Bool :=
  (!bit a 0 || bit b 0) && (!bit a 1 || bit b 1) && (!bit a 2 || bit b 2) &&
  (!bit a 3 || bit b 3) && (!bit a 4 || bit b 4)
private def bT2 (wMask badE : Nat) : Nat :=
  let b0 := bit wMask 0;let b1 := bit wMask 1;let b2 := bit wMask 2;let b3 := bit wMask 3;let b4 := bit wMask 4
  if !b0 && !b1 && !b2 && !b3 && !b4 then 3
  else
    let e01 := !bit badE 0;let e02 := !bit badE 1;let e03 := !bit badE 2;let e04 := !bit badE 3
    let e12 := !bit badE 4;let e13 := !bit badE 5;let e14 := !bit badE 6
    let has3 :=
      (b0 && b1 && e01 && ((b2 && e02 && e12) || (b3 && e03 && e13) || (b4 && e04 && e14)))
    if has3 then 0
    else
      let has2 :=
        (b0 && b1 && e01) || (b0 && b2 && e02) || (b0 && b3 && e03) || (b0 && b4 && e04) ||
        (b1 && b2 && e12) || (b1 && b3 && e13) || (b1 && b4 && e14)
      if has2 then 1 else 2
private def minR3 (c2B P : Nat) : Nat :=
  if c2B + tbl4_3 P 4 ≤ 15 then 4
  else if c2B + tbl4_3 P 5 ≤ 15 then 5
  else if c2B + tbl4_3 P 6 ≤ 15 then 6
  else if c2B + tbl4_3 P 7 ≤ 15 then 7
  else if c2B + tbl4_3 P 8 ≤ 15 then 8
  else if c2B + tbl4_3 P 9 ≤ 15 then 9
  else if c2B + tbl4_3 P 10 ≤ 15 then 10
  else if c2B + tbl4_3 P 11 ≤ 15 then 11
  else if c2B + tbl4_3 P 12 ≤ 15 then 12
  else 13
private def fD (forb v : Nat) : Nat :=
  match v with
 | 0 => b2n (!bit forb 0) + b2n (!bit forb 1) + b2n (!bit forb 2) + b2n (!bit forb 3)
 | 1 => b2n (!bit forb 0) + b2n (!bit forb 4) + b2n (!bit forb 5) + b2n (!bit forb 6)
 | 2 => b2n (!bit forb 1) + b2n (!bit forb 4) + b2n (!bit forb 7) + b2n (!bit forb 8)
 | 3 => b2n (!bit forb 2) + b2n (!bit forb 5) + b2n (!bit forb 7) + b2n (!bit forb 9)
 | _ => b2n (!bit forb 3) + b2n (!bit forb 6) + b2n (!bit forb 8) + b2n (!bit forb 9)
private def mpr (tdw qdw fd ba : Nat) : Nat :=
  let cap := min 9 (11 - 2 * tdw - qdw)
  let cap8 := min 8 cap
  if 11 < 2 * tdw + qdw || cap < ba || cap8 < 5 + ba || 6 < 5 - fd then 0
  else min 4 (min (cap8 - 5 - ba) (6 - (5 - fd)))
private def vrW (tdw qdw buPop fd ba p : Nat) : Bool :=
  let rm := if 0 < p then 5 else 0
  let cap := min (if 0 < p then 8 else 9) (11 - 2 * tdw - qdw)
  let ma := cap - rm
  let uHi := min 7 ((11 - rm - qdw + ma) / 2)
  rm + ba + p ≤ cap && (p == 0 || 5 - fd + p ≤ 6) && buPop + p ≤ uHi && rm + qdw + buPop + tdw + p ≤ 11
private def vW (tdw qdw buPop ew ba p r : Nat) : Bool :=
  let cap := min 9 (11 - 2 * tdw - qdw)
  let pdCap := if r == 6 || 0 < p then 8 else 9
  let ma := min pdCap cap - r
  let uHi := min 7 ((11 - r - qdw + ma) / 2)
  ew ≤ r && r + ba + p ≤ min cap pdCap && r - ew + p ≤ 6 &&
  buPop + p ≤ uHi && r + qdw + buPop + tdw + p ≤ 11
private def cuF (m0 m1 badE bm csz2 exT P tMin0 tMin1 hb : Nat)
    (p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 nw0 nw1 nw2 nw3 nw4 td0 td1 td2 td3 td4 : Nat)
    (u0 u1 u2 u3 u4 sp : Nat) : Bool :=
  let rem0 := 11 - r0 - pop3 u0 - td0 - p0
  let rem1 := 11 - r1 - pop3 u1 - td1 - p1
  let rem2 := 10 - r2 - pop3 u2 - td2 - p2
  let rem3 := 10 - r3 - pop3 u3 - td3 - p3
  let rem4 := 10 - r4 - pop3 u4 - td4 - p4
  let mt0 := min (4 - p0) (rem0 / 2)
  let mt1 := min (4 - p1) (rem1 / 2)
  let mt2 := min (4 - p2) (rem2 / 2)
  let mt3 := min (4 - p3) (rem3 / 2)
  let mt4 := min (4 - p4) (rem4 / 2)
  let sumMt := mt0 + mt1 + mt2 + mt3 + mt4
  let maxT2 := min 13 ((126 - sp) / 6)
  if maxT2 < 7 || maxT2 < 3 + exT then false
  else
    let maxR2 := min (maxT2 - 3 - exT) (min ((24 - P + sumMt) / 3) 12)
    if maxR2 < 4 then false
    else
      let wm := fun c excl =>
        b2n (!bit excl 0 && bit u0 c && 1 ≤ rem0) +
        b2n (!bit excl 1 && bit u1 c && 1 ≤ rem1) * 2 +
        b2n (!bit excl 2 && bit u2 c && 1 ≤ rem2) * 4 +
        b2n (!bit excl 3 && bit u3 c && 1 ≤ rem3) * 8 +
        b2n (!bit excl 4 && bit u4 c && 1 ≤ rem4) * 16
      let t2_0 := if bit csz2 0 then bT2 (wm 0 (m0 + (if bit m0 0 then 0 else 1))) badE else 0
      let t2_1 := if bit csz2 1 then bT2 (wm 1 (m1 + (if bit m1 1 then 0 else 2))) badE else 0
      let t2_2 := if bit csz2 2 then bT2 (wm 2 28) badE else 0
      let c2Ex := c2 t2_0 + c2 t2_1 + c2 t2_2
      let blkW := b2n (mt0 == 0) + b2n (mt1 == 0) * 2 + b2n (mt2 == 0) * 4 + b2n (mt3 == 0) * 8 + b2n (mt4 == 0) * 16
      let nv0 := nw0 + (if r0 == 5 then p0 else 0)
      let nv1 := nw1 + (if r1 == 5 then p1 else 0)
      let nv2 := nw2 + (if r2 == 5 then p2 else 0)
      let nv3 := nw3 + (if r3 == 5 then p3 else 0)
      let nv4 := nw4 + (if r4 == 5 then p4 else 0)
      let req := fun c init =>
        let r := if !bit u0 c then max init nv0 else init
        let r := if !bit u1 c then max r nv1 else r
        let r := if !bit u2 c then max r nv2 else r
        let r := if !bit u3 c then max r nv3 else r
        if !bit u4 c then max r nv4 else r
      let req0 := req 0 (if bit bm 0 then 6 else 0)
      let req1 := req 1 (if bit bm 1 then 6 else 0)
      let req2 := req 2 0
      if 6 < req0 || 6 < req1 || 6 < req2 then false else
      aR tMin0 (4 - pop5 m0) fun t0 =>
        aR tMin1 (4 - pop5 m1) fun t1 =>
          let mc2 :=
            (!bit csz2 0 && pop5 m0 + t0 - pop5 (and5 m0 blkW) ≤ 2) ||
            (!bit csz2 1 && pop5 m1 + t1 - pop5 (and5 m1 blkW) ≤ 2) ||
            (!bit csz2 2 && 0 < pop5 (and5 28 blkW))
          let dpv := if mc2 then tbl4_2 P (min maxR2 8) else tbl4_3 P maxR2
          let usedC2 := c2 t0 + c2 t1 + c2Ex + dpv
          let c0m := max req0 (t0 + t2_0)
          let c1m := max req1 (t1 + t2_1)
          let c2m := max req2 t2_2
          let tt := t0 + t1 + t2_0 + t2_1 + t2_2
          let covMin := c0m + c1m + c2m
          !(15 < usedC2) && !(6 < c0m) && !(6 < c1m) && !(6 < c2m) && !(hb < tt + covMin)
private def clF (m0 m1 ew badE bm P tMin0 tMin1 ttMin _c2B covBm rMin : Nat)
    (td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 e0 e1 e2 e3 e4 : Nat) : Bool :=
  let nw0 := r0 - e0;let nw1 := r1 - e1;let nw2 := r2 - e2;let nw3 := r3 - e3;let nw4 := r4 - e4
  let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
  let hb := 12 + P - eRYW
  if hb < ttMin + covBm then false else
  let pdA := (r0 + 1 + p0 + nw0 + p0) + (r1 + 1 + p1 + nw1 + p1) +
             (r2 + p2 + nw2 + p2) + (r3 + p3 + nw3 + p3) + (r4 + p4 + nw4 + p4)
  let ruBase := 39 + ttMin + (r0 + pop3 bu0 + p0 + nw0) + (r1 + pop3 bu1 + p1 + nw1) +
                (r2 + pop3 bu2 + p2 + nw2) + (r3 + pop3 bu3 + p3 + nw3) + (r4 + pop3 bu4 + p4 + nw4)
  let maxSp0 := min 72 (126 - 6 * (3 + rMin))
  if maxSp0 < 14 + pdA || 100 < ruBase then false else
  let cap0 := min (if r0 == 6 || 0 < p0 then 8 else 9) (11 - 2 * td0)
  let cap1 := min (if r1 == 6 || 0 < p1 then 8 else 9) (11 - 2 * td1)
  let cap2 := min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * td2)
  let cap3 := min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * td3)
  let cap4 := min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * td4)
  let ma0 := cap0 - r0;let ma1 := cap1 - r1;let ma2 := cap2 - r2;let ma3 := cap3 - r3;let ma4 := cap4 - r4
  let uHi0 := min 7 ((11 - r0 + ma0) / 2);let uHi1 := min 7 ((11 - r1 + ma1) / 2)
  let uHi2 := min 7 ((10 - r2 + ma2) / 2);let uHi3 := min 7 ((10 - r3 + ma3) / 2)
  let uHi4 := min 7 ((10 - r4 + ma4) / 2)
  let mf0 := if !bit bm 0 then 4 else p0
  let mf1 := if !bit bm 1 then 4 else p1
  if uHi0 < pop3 bu0 + mf0 || uHi1 < pop3 bu1 + mf1 || uHi2 < pop3 bu2 + p2 ||
     uHi3 < pop3 bu3 + p3 || uHi4 < pop3 bu4 + p4 then false else
  if (bit ew 0 && uHi0 + uHi1 < 7) || (bit ew 1 && uHi0 + uHi2 < 7) ||
     (bit ew 2 && uHi0 + uHi3 < 7) || (bit ew 3 && uHi0 + uHi4 < 7) ||
     (bit ew 4 && uHi1 + uHi2 < 7) || (bit ew 5 && uHi1 + uHi3 < 7) ||
     (bit ew 6 && uHi1 + uHi4 < 7) then false else
  let na0b := max (1 + p0) (2 * (pop3 bu0 + mf0) + r0 - 11)
  let na1b := max (1 + p1) (2 * (pop3 bu1 + mf1) + r1 - 11)
  let spBm := 14 + pdA + (na0b - (1 + p0)) + (na1b - (1 + p1))
  if ma0 < na0b || ma1 < na1b || maxSp0 < spBm then false else
  let mt0 := min (4 - p0) ((11 - r0 - pop3 bu0 - td0 - p0) / 2)
  let mt1 := min (4 - p1) ((11 - r1 - pop3 bu1 - td1 - p1) / 2)
  let mt2 := min (4 - p2) ((10 - r2 - pop3 bu2 - td2 - p2) / 2)
  let mt3 := min (4 - p3) ((10 - r3 - pop3 bu3 - td3 - p3) / 2)
  let mt4 := min (4 - p4) ((10 - r4 - pop3 bu4 - td4 - p4) / 2)
  let sumMt0 := mt0 + mt1 + mt2 + mt3 + mt4
  if (24 - P + sumMt0) / 3 < rMin then false else
  let mx0 := min 3 (uHi0 - mf0);let mx1 := min 3 (uHi1 - mf1)
  let mx2 := min 3 (uHi2 - p2);let mx3 := min 3 (uHi3 - p3);let mx4 := min 3 (uHi4 - p4)
  aR 0 7 fun csz2 =>
    let badC := !bit csz2 2 && ((!bit csz2 0 && pop5 (and5 m0 28) == 0) || (!bit csz2 1 && pop5 (and5 m1 28) == 0))
    let exT := pop3 csz2
    if badC || 13 < 3 + exT + rMin then false else
    let maxSp := min 72 (126 - 6 * (3 + exT + rMin))
    if maxSp < spBm then false else
    aR 0 7 fun u0 =>
      if !sub3 bu0 u0 || mx0 < pop3 u0 then false else
      let ru0 := ruBase + (pop3 u0 - pop3 bu0)
      if 100 < ru0 then false else
      let na0 := max (1 + p0 + pop3 (diff3 (diff3 u0 bu0) csz2)) (2 * (pop3 u0 + mf0) + r0 - 11)
      let uh0 := min 7 (min (4 + pop3 u0) ((11 - r0 + ma0) / 2))
      if ma0 < na0 || uh0 < pop3 u0 + mf0 || 11 < r0 + pop3 u0 + td0 + p0 then false else
      let pdU0 := 14 + pdA + (na0 - (1 + p0))
      if maxSp < pdU0 then false else
      aR 0 7 fun u1 =>
        if !sub3 bu1 u1 || mx1 < pop3 u1 || (bit ew 0 && or3 u0 u1 != 7) then false else
        let ru1 := ru0 + (pop3 u1 - pop3 bu1)
        if 100 < ru1 then false else
        let na1 := max (1 + p1 + pop3 (diff3 (diff3 u1 bu1) csz2)) (2 * (pop3 u1 + mf1) + r1 - 11)
        let uh1 := min 7 (min (4 + pop3 u1) ((11 - r1 + ma1) / 2))
        if ma1 < na1 || uh1 < pop3 u1 + mf1 || 11 < r1 + pop3 u1 + td1 + p1 ||
           (bit ew 0 && uh0 + uh1 < 7 + pop3 (and3 u0 u1)) then false else
        let pdU1 := pdU0 + (na1 - (1 + p1))
        if maxSp < pdU1 then false else
        aR 0 7 fun u2 =>
          if !sub3 bu2 u2 || mx2 < pop3 u2 || (bit ew 1 && or3 u0 u2 != 7) || (bit ew 4 && or3 u1 u2 != 7) then false else
          let ru2 := ru1 + (pop3 u2 - pop3 bu2)
          if 100 < ru2 then false else
          let na2 := max (p2 + pop3 (diff3 (diff3 u2 bu2) csz2)) (2 * (pop3 u2 + p2) + r2 + 1 - 11)
          let uh2 := min 7 (min (4 + pop3 u2) ((10 - r2 + ma2) / 2))
          if ma2 < na2 || uh2 < pop3 u2 + p2 || 11 < r2 + 1 + pop3 u2 + td2 + p2 ||
             (bit ew 1 && uh0 + uh2 < 7 + pop3 (and3 u0 u2)) ||
             (bit ew 4 && uh1 + uh2 < 7 + pop3 (and3 u1 u2)) then false else
          let pdU2 := pdU1 + (na2 - p2)
          if maxSp < pdU2 then false else
          aR 0 7 fun u3 =>
            if !sub3 bu3 u3 || mx3 < pop3 u3 || (bit ew 2 && or3 u0 u3 != 7) || (bit ew 5 && or3 u1 u3 != 7) then false else
            let ru3 := ru2 + (pop3 u3 - pop3 bu3)
            if 100 < ru3 then false else
            let na3 := max (p3 + pop3 (diff3 (diff3 u3 bu3) csz2)) (2 * (pop3 u3 + p3) + r3 + 1 - 11)
            let uh3 := min 7 (min (4 + pop3 u3) ((10 - r3 + ma3) / 2))
            if ma3 < na3 || uh3 < pop3 u3 + p3 || 11 < r3 + 1 + pop3 u3 + td3 + p3 ||
               (bit ew 2 && uh0 + uh3 < 7 + pop3 (and3 u0 u3)) ||
               (bit ew 5 && uh1 + uh3 < 7 + pop3 (and3 u1 u3)) then false else
            let pdU3 := pdU2 + (na3 - p3)
            if maxSp < pdU3 then false else
            aR 0 7 fun u4 =>
              if !sub3 bu4 u4 || mx4 < pop3 u4 || (bit ew 3 && or3 u0 u4 != 7) || (bit ew 6 && or3 u1 u4 != 7) then false else
              let ru4 := ru3 + (pop3 u4 - pop3 bu4)
              if 100 < ru4 then false else
              let na4 := max (p4 + pop3 (diff3 (diff3 u4 bu4) csz2)) (2 * (pop3 u4 + p4) + r4 + 1 - 11)
              let uh4 := min 7 (min (4 + pop3 u4) ((10 - r4 + ma4) / 2))
              if ma4 < na4 || uh4 < pop3 u4 + p4 || 11 < r4 + 1 + pop3 u4 + td4 + p4 ||
                 (bit ew 3 && uh0 + uh4 < 7 + pop3 (and3 u0 u4)) ||
                 (bit ew 6 && uh1 + uh4 < 7 + pop3 (and3 u1 u4)) then false else
              let sp := pdU3 + (na4 - p4)
              if maxSp < sp then false else
              cuF m0 m1 badE bm csz2 exT P tMin0 tMin1 hb
                p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 nw0 nw1 nw2 nw3 nw4 td0 td1 td2 td3 td4 u0 u1 u2 u3 u4 sp
private def ceF (m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
    p0 p1 p2 p3 p4 P bm na0b na1b tMin0 tMin1 ttMin covBm c2B rMin maxSpAll : Nat) : Bool :=
  let s0 := decide (0 < p0);let s1 := decide (0 < p1);let s2 := decide (0 < p2)
  let s3 := decide (0 < p3);let s4 := decide (0 < p4)
  let extraBm := (na0b - (1 + p0)) + (na1b - (1 + p1))
  aR 0 127 fun ew =>
    if !d10 ew forb then false else
    let e0 := degW ew 0;let e1 := degW ew 1;let e2 := degW ew 2;let e3 := degW ew 3;let e4 := degW ew 4
    let sr := (if s0 then 10 - e0 else e0) + (if s1 then 10 - e1 else e1) +
              (if s2 then 10 - e2 else e2) + (if s3 then 10 - e3 else e3) + (if s4 then 10 - e4 else e4)
    let eRYW_e := (if s0 then 5 - e0 else 0) + (if s1 then 5 - e1 else 0) +
                  (if s2 then 5 - e2 else 0) + (if s3 then 5 - e3 else 0) + (if s4 then 5 - e4 else 0)
    let sp_e := 14 + sr + 2 + 2 * P + extraBm
    let ru_e := 39 + ttMin + sr + buPopSum + P
    if maxSpAll < sp_e || 100 < ru_e || 12 + P < eRYW_e + ttMin + covBm then false else
    let badE := or10 ew forb
    aR (if s0 then 5 else e0) (if s0 then 6 else e0) fun r0 =>
      if !vW td0 0 (pop3 bu0) e0 1 p0 r0 then false else
      aR (if s1 then 5 else e1) (if s1 then 6 else e1) fun r1 =>
        if !vW td1 0 (pop3 bu1) e1 1 p1 r1 then false else
        aR (if s2 then 5 else e2) (if s2 then 6 else e2) fun r2 =>
          if !vW td2 1 (pop3 bu2) e2 0 p2 r2 then false else
          aR (if s3 then 5 else e3) (if s3 then 6 else e3) fun r3 =>
            if !vW td3 1 (pop3 bu3) e3 0 p3 r3 then false else
            aR (if s4 then 5 else e4) (if s4 then 6 else e4) fun r4 =>
              if !vW td4 1 (pop3 bu4) e4 0 p4 r4 then false else
              clF m0 m1 ew badE bm P tMin0 tMin1 ttMin c2B covBm rMin
                td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 e0 e1 e2 e3 e4
private def stepCheck0 (mc : Nat) (f g : Nat → Nat → Nat) : Bool :=
  (List.range 17).all fun P =>
    (List.range 13).all fun R =>
      (List.range 6).all fun p =>
        (List.range (mc + 1)).all fun k =>
          if P + p ≤ 16 && R + k ≤ 12 && f P R < 999 && colCost mc p 0 k < 999 then
            decide (g (P + p) (R + k) ≤ f P R + colCost mc p 0 k)
          else true
private def pminCheck0 (f g : Nat → Nat → Nat) : Bool :=
  (List.range 17).all fun P =>
    (List.range 13).all fun R1 =>
      (List.range 13).all fun R2 =>
        if R1 ≤ R2 then decide (g P R2 ≤ f P R1) else true
private def stepCheck1 (f g : Nat → Nat → Nat → Nat) : Bool :=
  (List.range 17).all fun P =>
    (List.range 2).all fun e =>
      (List.range 13).all fun R =>
        (List.range 6).all fun p =>
          (List.range 2).all fun q =>
            (List.range 4).all fun k =>
              if P + p ≤ 16 && e + q ≤ 1 && R + k ≤ 12 && f P e R < 999 && colCost 3 p q k < 999 then
                decide (g (P + p) (e + q) (R + k) ≤ f P e R + colCost 3 p q k)
              else true
private def pminCheck1 (f : Nat → Nat → Nat → Nat) (g : Nat → Nat → Nat) : Bool :=
  (List.range 17).all fun P =>
    (List.range 13).all fun R1 =>
      (List.range 13).all fun R2 =>
        if R1 ≤ R2 then decide (g P R2 ≤ f P 1 R1) else true
private def DpB14Ok : Prop :=
  stepCheck0 3 dp3_0 dp3_1 = true ∧ stepCheck0 3 dp3_1 dp3_2 = true ∧
  stepCheck0 3 dp3_2 dp3_3 = true ∧ stepCheck0 3 dp3_3 dp3_4 = true ∧
  pminCheck0 dp3_4 tbl4_3 = true ∧
  stepCheck0 2 dp2_0 dp2_1 = true ∧ stepCheck0 2 dp2_1 dp2_2 = true ∧
  stepCheck0 2 dp2_2 dp2_3 = true ∧ stepCheck0 2 dp2_3 dp2_4 = true ∧
  pminCheck0 dp2_4 tbl4_2 = true ∧
  stepCheck1 dpe_0 dpe_1 = true ∧ stepCheck1 dpe_1 dpe_2 = true ∧
  stepCheck1 dpe_2 dpe_3 = true ∧ stepCheck1 dpe_3 dpe_4 = true ∧
  pminCheck1 dpe_4 tbl4_e1 = true ∧
  (List.range 17).all (fun P => (List.range 9).all (fun R1 => (List.range 13).all (fun R2 =>
    if R1 ≤ R2 then decide (tbl4_3 P R2 ≤ tbl4_2 P R1) else true))) = true ∧
  (List.range 17).all (fun P => (List.range 13).all (fun R1 => (List.range 13).all (fun R2 =>
    if R1 ≤ R2 then decide (tbl4_e1 P R2 ≤ tbl4_e1 P R1) else true))) = true ∧
  (List.range 16).all (fun c2B => (List.range 17).all (fun P => (List.range 13).all (fun R =>
    if 4 ≤ R && c2B + tbl4_3 P R ≤ 15 then decide (minR3 c2B P ≤ R) else true))) = true
private def mp0 (tdw qdw ew ba : Nat) : Nat :=
  let cap := min 9 (11 - 2 * tdw - qdw)
  let cap8 := min 8 cap
  if 11 < 2 * tdw + qdw || cap < ew + ba || cap8 < 5 + ba || 6 < 5 - ew then 0
  else min 4 (min (cap8 - 5 - ba) (6 - (5 - ew)))
private def cln2 (m0 m1 ew : Nat)
    (p2 p3 p4 r0 r1 r2 r3 r4 : Nat) : Bool :=
  let tMin0 := 3 - pop5 m0;let tMin1 := 3 - pop5 m1
  let c2B := c2 tMin0 + c2 tMin1
  let ttMin := tMin0 + tMin1
  if 6 < c2B then false
  else
    let e0 := degW ew 0;let e1 := degW ew 1;let e2 := degW ew 2;let e3 := degW ew 3;let e4 := degW ew 4
    let nw0 := r0 - e0;let nw1 := r1 - e1;let nw2 := r2 - e2;let nw3 := r3 - e3;let nw4 := r4 - e4
    let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
    let P := p2 + p3 + p4
    let bu0 := 1 + b2n (bit m1 0);let bu1 := 1 + b2n (bit m0 1)
    let bu2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
    let bu3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
    let bu4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
    let td0 := b2n (bit m1 0);let td1 := b2n (bit m0 1)
    let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
    let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
    let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
    let na0 := max 1 (2 * (bu0 + 4) + r0 - 11)
    let na1 := max 1 (2 * (bu1 + 4) + r1 - 11)
    let pdA := (r0 + na0 + nw0) + (r1 + na1 + nw1) +
               (r2 + p2 + nw2 + p2) + (r3 + p3 + nw3 + p3) + (r4 + p4 + nw4 + p4)
    let ruA := (r0 + bu0 + 4 + nw0) + (r1 + bu1 + 4 + nw1) +
               (r2 + bu2 + p2 + nw2) + (r3 + bu3 + p3 + nw3) + (r4 + bu4 + p4 + nw4)
    if 100 < 39 + ttMin + ruA then false
    else
      let cap2 := min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * td2)
      let cap3 := min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * td3)
      let cap4 := min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * td4)
      let uHi2 := min 7 ((10 - r2 + (cap2 - r2)) / 2)
      let uHi3 := min 7 ((10 - r3 + (cap3 - r3)) / 2)
      let uHi4 := min 7 ((10 - r4 + (cap4 - r4)) / 2)
      let maxRY5W := (if 3 ≤ uHi2 then min 2 nw2 else 0) +
                     (if 3 ≤ uHi3 then min 2 nw3 else 0) +
                     (if 3 ≤ uHi4 then min 2 nw4 else 0)
      let need2 := 8 - maxRY5W
      let minZ2 := (need2 + 1) / 2
      let sumAcY2 := max (P + 2) (4 + 4 * minZ2 + need2)
      let sp2 := 14 + pdA + 2 * need2 + (sumAcY2 - P)
      if 72 < sp2 || 14 + P < eRYW + 2 * need2 + 2 * ttMin then false
      else
        let mt0 := min 4 ((11 - r0 - bu0 - td0) / 2)
        let mt1 := min 4 ((11 - r1 - bu1 - td1) / 2)
        let mt2 := min (4 - p2) ((10 - r2 - bu2 - td2 - p2) / 2)
        let mt3 := min (4 - p3) ((10 - r3 - bu3 - td3 - p3) / 2)
        let mt4 := min (4 - p4) ((10 - r4 - bu4 - td4 - p4) / 2)
        let maxT2 := min 13 ((126 - sp2) / 6)
        let maxR2 := min (maxT2 - 3) (min ((22 - P + mt0 + mt1 + mt2 + mt3 + mt4) / 3) 12)
        decide (4 ≤ maxR2 && c2B + need2 + 1 + tbl4_e1 P maxR2 ≤ 15)
private def cU (m0 m1 ew badE bm csz2 : Nat)
    (p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat)
    (u0 u1 u2 u3 u4 : Nat) : Bool :=
  let bu0 := 1 + b2n (bit m1 0) * 2
  let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
  let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := 4 + b2n (bit m0 4) + b2n (bit m1 4) * 2
  let td0 := b2n (bit m1 0)
  let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
  let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
  let mf0 := if !bit bm 0 then 4 else p0
  let mf1 := if !bit bm 1 then 4 else p1
  let mf2 := p2
  let mf3 := p3
  let mf4 := p4
  let cap0 := min (if r0 == 6 || 0 < p0 then 8 else 9) (11 - 2 * td0)
  let cap1 := min (if r1 == 6 || 0 < p1 then 8 else 9) (11 - 2 * td1)
  let cap2 := min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * td2)
  let cap3 := min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * td3)
  let cap4 := min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * td4)
  let ma0 := cap0 - r0;let ma1 := cap1 - r1;let ma2 := cap2 - r2;let ma3 := cap3 - r3;let ma4 := cap4 - r4
  let fA0 := pop3 (diff3 (diff3 u0 bu0) csz2)
  let fA1 := pop3 (diff3 (diff3 u1 bu1) csz2)
  let fA2 := pop3 (diff3 (diff3 u2 bu2) csz2)
  let fA3 := pop3 (diff3 (diff3 u3 bu3) csz2)
  let fA4 := pop3 (diff3 (diff3 u4 bu4) csz2)
  let uM0 := pop3 u0 + mf0;let uM1 := pop3 u1 + mf1
  let uM2 := pop3 u2 + mf2;let uM3 := pop3 u3 + mf3;let uM4 := pop3 u4 + mf4
  let na0 := max (1 + p0 + fA0) (2 * uM0 + r0 - 11)
  let na1 := max (1 + p1 + fA1) (2 * uM1 + r1 - 11)
  let na2 := max (p2 + fA2) (2 * uM2 + r2 + 1 - 11)
  let na3 := max (p3 + fA3) (2 * uM3 + r3 + 1 - 11)
  let na4 := max (p4 + fA4) (2 * uM4 + r4 + 1 - 11)
  let uh0 := min 7 (min (4 + pop3 u0) ((11 - r0 + ma0) / 2))
  let uh1 := min 7 (min (4 + pop3 u1) ((11 - r1 + ma1) / 2))
  let uh2 := min 7 (min (4 + pop3 u2) ((10 - r2 + ma2) / 2))
  let uh3 := min 7 (min (4 + pop3 u3) ((10 - r3 + ma3) / 2))
  let uh4 := min 7 (min (4 + pop3 u4) ((10 - r4 + ma4) / 2))
  let okU :=
    sub3 bu0 u0 && sub3 bu1 u1 && sub3 bu2 u2 && sub3 bu3 u3 && sub3 bu4 u4 &&
    na0 ≤ ma0 && na1 ≤ ma1 && na2 ≤ ma2 && na3 ≤ ma3 && na4 ≤ ma4 &&
    uM0 ≤ uh0 && uM1 ≤ uh1 && uM2 ≤ uh2 && uM3 ≤ uh3 && uM4 ≤ uh4 &&
    r0 + pop3 u0 + td0 + p0 ≤ 11 && r1 + pop3 u1 + td1 + p1 ≤ 11 &&
    r2 + 1 + pop3 u2 + td2 + p2 ≤ 11 && r3 + 1 + pop3 u3 + td3 + p3 ≤ 11 &&
    r4 + 1 + pop3 u4 + td4 + p4 ≤ 11
  let okE :=
    (!bit ew 0 || (or3 u0 u1 == 7 && 7 + pop3 (and3 u0 u1) ≤ uh0 + uh1)) &&
    (!bit ew 1 || (or3 u0 u2 == 7 && 7 + pop3 (and3 u0 u2) ≤ uh0 + uh2)) &&
    (!bit ew 2 || (or3 u0 u3 == 7 && 7 + pop3 (and3 u0 u3) ≤ uh0 + uh3)) &&
    (!bit ew 3 || (or3 u0 u4 == 7 && 7 + pop3 (and3 u0 u4) ≤ uh0 + uh4)) &&
    (!bit ew 4 || (or3 u1 u2 == 7 && 7 + pop3 (and3 u1 u2) ≤ uh1 + uh2)) &&
    (!bit ew 5 || (or3 u1 u3 == 7 && 7 + pop3 (and3 u1 u3) ≤ uh1 + uh3)) &&
    (!bit ew 6 || (or3 u1 u4 == 7 && 7 + pop3 (and3 u1 u4) ≤ uh1 + uh4)) &&
    (!bit ew 7 || (or3 u2 u3 == 7 && 7 + pop3 (and3 u2 u3) ≤ uh2 + uh3)) &&
    (!bit ew 8 || (or3 u2 u4 == 7 && 7 + pop3 (and3 u2 u4) ≤ uh2 + uh4)) &&
    (!bit ew 9 || (or3 u3 u4 == 7 && 7 + pop3 (and3 u3 u4) ≤ uh3 + uh4))
  if !okU || !okE then false
  else
    let e0 := degW ew 0;let e1 := degW ew 1;let e2 := degW ew 2;let e3 := degW ew 3;let e4 := degW ew 4
    let nw0 := r0 - e0;let nw1 := r1 - e1;let nw2 := r2 - e2;let nw3 := r3 - e3;let nw4 := r4 - e4
    let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
    let P := p0 + p1 + p2 + p3 + p4
    let sp := 14 + (r0 + na0 + nw0 + p0) + (r1 + na1 + nw1 + p1) + (r2 + na2 + nw2 + p2) +
                   (r3 + na3 + nw3 + p3) + (r4 + na4 + nw4 + p4)
    if 72 < sp then false
    else
      let rem0 := 11 - r0 - pop3 u0 - td0 - p0
      let rem1 := 11 - r1 - pop3 u1 - td1 - p1
      let rem2 := 10 - r2 - pop3 u2 - td2 - p2
      let rem3 := 10 - r3 - pop3 u3 - td3 - p3
      let rem4 := 10 - r4 - pop3 u4 - td4 - p4
      let mt0 := min (4 - p0) (rem0 / 2)
      let mt1 := min (4 - p1) (rem1 / 2)
      let mt2 := min (4 - p2) (rem2 / 2)
      let mt3 := min (4 - p3) (rem3 / 2)
      let mt4 := min (4 - p4) (rem4 / 2)
      let sumMt := mt0 + mt1 + mt2 + mt3 + mt4
      let blkW := b2n (mt0 == 0) + b2n (mt1 == 0) * 2 + b2n (mt2 == 0) * 4 + b2n (mt3 == 0) * 8 + b2n (mt4 == 0) * 16
      let wm := fun c excl =>
        b2n (!bit excl 0 && bit u0 c && 1 ≤ rem0) +
        b2n (!bit excl 1 && bit u1 c && 1 ≤ rem1) * 2 +
        b2n (!bit excl 2 && bit u2 c && 1 ≤ rem2) * 4 +
        b2n (!bit excl 3 && bit u3 c && 1 ≤ rem3) * 8 +
        b2n (!bit excl 4 && bit u4 c && 1 ≤ rem4) * 16
      let t2_0 := if bit csz2 0 then bT2 (wm 0 (m0 + (if bit m0 0 then 0 else 1))) badE else 0
      let t2_1 := if bit csz2 1 then bT2 (wm 1 (m1 + (if bit m1 1 then 0 else 2))) badE else 0
      let t2_2 := if bit csz2 2 then bT2 (wm 2 28) badE else 0
      let c2Ex := c2 t2_0 + c2 t2_1 + c2 t2_2
      let maxT2 := min 13 ((126 - sp) / 6)
      let exT := pop3 csz2
      if maxT2 < 7 || maxT2 < 3 + exT then false
      else
        let maxR2 := min (maxT2 - 3 - exT) (min ((24 - P + sumMt) / 3) 12)
        if maxR2 < 4 then false
        else
          let nv0 := nw0 + (if r0 == 5 then p0 else 0)
          let nv1 := nw1 + (if r1 == 5 then p1 else 0)
          let nv2 := nw2 + (if r2 == 5 then p2 else 0)
          let nv3 := nw3 + (if r3 == 5 then p3 else 0)
          let nv4 := nw4 + (if r4 == 5 then p4 else 0)
          let req := fun c init =>
            let r := init
            let r := if !bit u0 c then max r nv0 else r
            let r := if !bit u1 c then max r nv1 else r
            let r := if !bit u2 c then max r nv2 else r
            let r := if !bit u3 c then max r nv3 else r
            if !bit u4 c then max r nv4 else r
          let req0 := req 0 (if bit bm 0 then 6 else 0)
          let req1 := req 1 (if bit bm 1 then 6 else 0)
          let req2 := req 2 0
          let hb := 12 + P - eRYW
          let tMin0 := 3 - pop5 m0
          let tMin1 := 3 - pop5 m1
          aR tMin0 (4 - pop5 m0) fun t0 =>
            aR tMin1 (4 - pop5 m1) fun t1 =>
              let mc2 :=
                (!bit csz2 0 && pop5 m0 + t0 - pop5 (and5 m0 blkW) ≤ 2) ||
                (!bit csz2 1 && pop5 m1 + t1 - pop5 (and5 m1 blkW) ≤ 2) ||
                (!bit csz2 2 && 0 < pop5 (and5 28 blkW))
              let dpv := if mc2 then tbl4_2 P (min maxR2 8) else tbl4_3 P maxR2
              let usedC2 := c2 t0 + c2 t1 + c2Ex + dpv
              let c0m := max req0 (t0 + t2_0)
              let c1m := max req1 (t1 + t2_1)
              let c2m := max req2 t2_2
              let tt := t0 + t1 + t2_0 + t2_1 + t2_2
              let covMin := c0m + c1m + c2m
              decide (usedC2 ≤ 15 && c0m ≤ 6 && c1m ≤ 6 && c2m ≤ 6 && tt + covMin ≤ hb)
private def cny2 (m0 : Nat) : Bool :=
  let t0 := 3 - pop5 m0
  aR 0 31 fun m1 =>
    if bit m1 1 || 1 < pop5 (and5 m1 28) || 4 < pop5 m1 || pop5 m1 < pop5 m0 || 1 < pop5 (and5 m0 m1) then false
    else
      let t1 := 3 - pop5 m1;let ttMin := t0 + t1;let c2B := c2 t0 + c2 t1
      if 6 < c2B then false else
      let forb := or10 (mF 28) (or10 (mF m0) (mF m1))
      let fd0 := fD forb 0;let fd1 := fD forb 1;let fd2 := fD forb 2
      let fd3 := fD forb 3;let fd4 := fD forb 4
      let td0 := b2n (bit m1 0);let td1 := b2n (bit m0 1)
      let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
      let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
      let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
      let bu0 := 1 + b2n (bit m1 0);let bu1 := 1 + b2n (bit m0 1)
      let bu2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
      let bu3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
      let bu4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
      let na0 := max 1 (2 * (bu0 + 4) + 4 - 11);let na1 := max 1 (2 * (bu1 + 4) + 4 - 11)
      let mp2 := mpr td2 1 fd2 0;let mp3 := mpr td3 1 fd3 0;let mp4 := mpr td4 1 fd4 0
      aR 0 mp2 fun p2 =>
        aR 0 mp3 fun p3 =>
          aR 0 mp4 fun p4 =>
            let P := p2 + p3 + p4
            if 16 < P then false else
            let s2 := decide (0 < p2);let s3 := decide (0 < p3);let s4 := decide (0 < p4)
            let r2m := if s2 then 5 else 0;let r3m := if s3 then 5 else 0;let r4m := if s4 then 5 else 0
            let freeInS :=
              b2n (!bit forb 0) + b2n (s2 && !bit forb 1) + b2n (s3 && !bit forb 2) +
              b2n (s4 && !bit forb 3) + b2n (s2 && !bit forb 4) + b2n (s3 && !bit forb 5) +
              b2n (s4 && !bit forb 6)
            let eRYW_lo :=
              (4 - fd0) + (4 - fd1) + (if s2 then 5 - fd2 else 0) + (if s3 then 5 - fd3 else 0) + (if s4 then 5 - fd4 else 0)
            let sumRNw := max (16 + 2 * (r2m + r3m + r4m) - 2 * freeInS) (8 + r2m + r3m + r4m + eRYW_lo)
            let pdA_lo := sumRNw + na0 + na1 + 2 * P
            let ruA_lo := sumRNw + (bu0 + 4) + (bu1 + 4) + bu2 + bu3 + bu4 + P
            if 100 < 39 + ttMin + ruA_lo then false else
            let cap2 := min (if s2 then 8 else 9) (10 - 2 * td2)
            let cap3 := min (if s3 then 8 else 9) (10 - 2 * td3)
            let cap4 := min (if s4 then 8 else 9) (10 - 2 * td4)
            let uHi2 := min 7 ((10 - r2m + (cap2 - r2m)) / 2)
            let uHi3 := min 7 ((10 - r3m + (cap3 - r3m)) / 2)
            let uHi4 := min 7 ((10 - r4m + (cap4 - r4m)) / 2)
            let maxRY5W := (if 3 ≤ uHi2 then 2 else 0) + (if 3 ≤ uHi3 then 2 else 0) + (if 3 ≤ uHi4 then 2 else 0)
            let need2 := 8 - maxRY5W
            let minZ2 := (need2 + 1) / 2
            let sumAcY2 := max (P + 2) (4 + 4 * minZ2 + need2)
            let sp2 := 14 + pdA_lo + 2 * need2 + (sumAcY2 - P)
            if 72 < sp2 || 14 + P < eRYW_lo + 2 * need2 + 2 * ttMin then false else
            let mtSum :=
              min 4 ((11 - 4 - bu0 - td0) / 2) + min 4 ((11 - 4 - bu1 - td1) / 2) +
              min (4 - p2) ((10 - r2m - bu2 - td2 - p2) / 2) +
              min (4 - p3) ((10 - r3m - bu3 - td3 - p3) / 2) +
              min (4 - p4) ((10 - r4m - bu4 - td4 - p4) / 2)
            let maxT2 := min 13 ((126 - sp2) / 6)
            let maxR2 := min (maxT2 - 3) (min ((22 - P + mtSum) / 3) 12)
            decide (4 ≤ maxR2 && c2B + need2 + 1 + tbl4_e1 P maxR2 ≤ 15)
private def cm01 (m0 m1 p0 p1 : Nat) : Bool :=
  let t0 := 3 - pop5 m0;let t1 := 3 - pop5 m1;let ttMin := t0 + t1;let c2B := c2 t0 + c2 t1
  let forb := or10 (mF 28) (or10 (mF m0) (mF m1))
  let fd0 := fD forb 0;let fd1 := fD forb 1;let fd2 := fD forb 2
  let fd3 := fD forb 3;let fd4 := fD forb 4
  let td0 := b2n (bit m1 0);let td1 := b2n (bit m0 1)
  let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
  let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
  let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
  let bu0 := 1 + b2n (bit m1 0) * 2
  let bu1 := 2 + b2n (bit m0 1)
  let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
  let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
  let bu4 := 4 + b2n (bit m0 4) + b2n (bit m1 4) * 2
  let bp0 := pop3 bu0;let bp1 := pop3 bu1;let bp2 := pop3 bu2;let bp3 := pop3 bu3;let bp4 := pop3 bu4
  let buPopSum := bp0 + bp1 + bp2 + bp3 + bp4
  let minExT := if pop5 (and5 m0 28) == 0 && pop5 (and5 m1 28) == 0 then 1
                else if pop5 (and5 m0 28) == 0 || pop5 (and5 m1 28) == 0 then 1 else 0
  let mp0 := mpr td0 0 fd0 1;let mp1 := mpr td1 0 fd1 1
  let mp2 := mpr td2 1 fd2 0;let mp3 := mpr td3 1 fd3 0;let mp4 := mpr td4 1 fd4 0
  if mp0 < p0 then false else
    if !vrW td0 0 bp0 fd0 1 p0 then false else
    if mp1 < p1 then false else
      if !vrW td1 0 bp1 fd1 1 p1 then false else
      aR 0 mp2 fun p2 =>
        if !vrW td2 1 bp2 fd2 0 p2 then false else
        aR 0 mp3 fun p3 =>
          if !vrW td3 1 bp3 fd3 0 p3 then false else
          aR 0 mp4 fun p4 =>
            if !vrW td4 1 bp4 fd4 0 p4 then false else
            let P := p0 + p1 + p2 + p3 + p4
            if 16 < P then false else
            let rMin := minR3 c2B P
            if 13 < 3 + minExT + rMin then false else
            let maxSpAll := min 72 (126 - 6 * (3 + minExT + rMin))
            let s0 := decide (0 < p0);let s1 := decide (0 < p1);let s2 := decide (0 < p2)
            let s3 := decide (0 < p3);let s4 := decide (0 < p4)
            let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
            let freeInS :=
              b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
              b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
              b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
              b2n (s1 && s4 && !bit forb 6)
            let eRYW_lo :=
              (if s0 then 5 - fd0 else 0) + (if s1 then 5 - fd1 else 0) +
              (if s2 then 5 - fd2 else 0) + (if s3 then 5 - fd3 else 0) + (if s4 then 5 - fd4 else 0)
            let sumRNw := max (10 * cntS - 2 * freeInS) (5 * cntS + eRYW_lo)
            let pdA_lo := sumRNw + 2 + 2 * P
            let ruA_lo := sumRNw + buPopSum + P
            if maxSpAll < 14 + pdA_lo || 100 < 39 + ttMin + ruA_lo || 12 + P < eRYW_lo + 2 * ttMin then false else
            let r0m := if s0 then 5 else 0;let r1m := if s1 then 5 else 0
            let r2m := if s2 then 5 else 0;let r3m := if s3 then 5 else 0;let r4m := if s4 then 5 else 0
            let mtSum :=
              min (4 - p0) ((11 - r0m - bp0 - td0 - p0) / 2) +
              min (4 - p1) ((11 - r1m - bp1 - td1 - p1) / 2) +
              min (4 - p2) ((10 - r2m - bp2 - td2 - p2) / 2) +
              min (4 - p3) ((10 - r3m - bp3 - td3 - p3) / 2) +
              min (4 - p4) ((10 - r4m - bp4 - td4 - p4) / 2)
            if (24 - P + mtSum) / 3 < rMin then false else
            let cap0 := min (if s0 then 8 else 9) (11 - 2 * td0)
            let cap1 := min (if s1 then 8 else 9) (11 - 2 * td1)
            let ma0 := cap0 - r0m;let ma1 := cap1 - r1m
            let uHi0 := min 7 ((11 - r0m + ma0) / 2);let uHi1 := min 7 ((11 - r1m + ma1) / 2)
            aR 0 3 fun bm =>
              let mf0 := if !bit bm 0 then 4 else p0;let mf1 := if !bit bm 1 then 4 else p1
              if uHi0 < bp0 + mf0 || uHi1 < bp1 + mf1 then false else
              let na0b := max (1 + p0) (2 * (bp0 + mf0) + r0m - 11)
              let na1b := max (1 + p1) (2 * (bp1 + mf1) + r1m - 11)
              let covBm := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
              let spBm := 14 + pdA_lo + (na0b - (1 + p0)) + (na1b - (1 + p1))
              if ma0 < na0b || ma1 < na1b || 12 + P < eRYW_lo + ttMin + covBm || maxSpAll < spBm then false else
              ceF m0 m1 forb td0 td1 td2 td3 td4 bu0 bu1 bu2 bu3 bu4 buPopSum
                p0 p1 p2 p3 p4 P bm na0b na1b t0 t1 ttMin covBm c2B rMin maxSpAll
private lemma anyUp_eq_true {n lo x : Nat} {f : Nat → Bool}
    (h1 : lo ≤ x) (h2 : x < lo + n) (hf : f x = true) : anyUp n lo f = true := by
  induction n generalizing lo with
 | zero => omega
 | succ k ih =>
    unfold anyUp
    by_cases hx : lo = x
    · subst hx;simp [hf]
    · simp only [Bool.or_eq_true];exact Or.inr (ih (by omega) (by omega))
private lemma aR_eq_true {lo hi x : Nat} {f : Nat → Bool}
    (h1 : lo ≤ x) (h2 : x ≤ hi) (hf : f x = true) : aR lo hi f = true := by
  unfold aR
  rw [if_neg (by omega)]
  exact anyUp_eq_true h1 (by omega) hf
private lemma if_false_eq_true {c : Prop} [Decidable c] {a : Bool}
    (h : (if c then false else a) = true) : ¬c ∧ a = true := by
  by_cases hc : c
  · rw [if_pos hc] at h;exact (Bool.false_ne_true h).elim
  · rw [if_neg hc] at h;exact ⟨hc, h⟩
private lemma anyUp_exists {n lo : Nat} {f : Nat → Bool} (h : anyUp n lo f = true) :
    ∃ x, lo ≤ x ∧ x < lo + n ∧ f x = true := by
  induction n generalizing lo with
 | zero => simp [anyUp] at h
 | succ k ih =>
    unfold anyUp at h
    cases hlo : f lo
    · rw [hlo,Bool.false_or] at h
      obtain ⟨x, hx1, hx2, hfx⟩ := ih h
      exact ⟨x, by omega, by omega, hfx⟩
    · exact ⟨lo, Nat.le_refl _, by omega, hlo⟩
private lemma aR_exists {lo hi : Nat} {f : Nat → Bool} (h : aR lo hi f = true) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ f x = true := by
  unfold aR at h
  obtain ⟨hlt, hup⟩ := if_false_eq_true h
  obtain ⟨x, hx1, hx2, hfx⟩ := anyUp_exists hup
  exact ⟨x, hx1, by omega, hfx⟩
private def G1 : Prop :=
  (∀ m0, (m0 = 0 ∨ m0 = 2 ∨ m0 = 4 ∨ m0 = 6) → cny2 m0 = false) ∧
  (∀ m1 p0 p1, (m1 = 0 ∨ m1 = 1 ∨ m1 = 4 ∨ m1 = 5) → p0 ≤ 2 → p1 ≤ 2 → cm01 0 m1 p0 p1 = false)
private def G2 : Prop :=
  ∀ m1 p0 p1, (m1 = 1 ∨ m1 = 4 ∨ m1 = 5) → p0 ≤ 2 → p1 ≤ 2 → cm01 2 m1 p0 p1 = false
private def G3 : Prop :=
  ∀ m1 p0 p1, (m1 = 1 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 8 ∨ m1 = 9) → p0 ≤ 2 → p1 ≤ 2 → cm01 4 m1 p0 p1 = false
private def G4 : Prop :=
  ∀ m1 p0 p1, (m1 = 5 ∨ m1 = 9) → p0 ≤ 2 → p1 ≤ 2 → cm01 6 m1 p0 p1 = false

end B14Decide

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
open E19QuadTight E19H4Absorb7Pd9

def H1 : Prop := (B14Decide.G1 ∧ B14Decide.DpB14Ok) ∧ B14Decide.G2
def H2 : Prop := B14Decide.G3
def H3 : Prop := B14Decide.G4
def H4 : Prop := B14Decide.DpB14Ok → ∀ (L M : S), QuadFrame L → QuadCore L M → (∃ x : V, pd M x = 9) → (¬ ∃ c6 : Paint M 6, Proper c6) → ∀ (c : Paint M 7), Proper c → (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') → (∀ i : I, 1 ≤ csz c i) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v = 6 → ac D v = 3 → False) → ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) → ∀ x : V, rdeg M A x = 6 → ac A x = 2 → td M x = 1 → (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 1 → ¬ (B14Decide.G1 ∧ B14Decide.G2 ∧ B14Decide.G3 ∧ B14Decide.G4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 L M hL hM h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq1
  exact h4 h1.1.2 L M hL hM h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq1 ⟨h1.1.1, h1.2, h2, h3⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
