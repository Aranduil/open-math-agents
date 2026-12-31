import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
/-! Thin definitions-only reduction for Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1 (A0_ny23). -/

open private QuadFrame QuadCore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V S I Assign Paint Proper Valid rdeg ac td phi csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private a0_Y5 a0_isCanon from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

namespace A0Ny23Decide
open E19H4Absorb7Pd9H2

open E19H4Absorb7Pd9H2

private def get13 (r a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : Nat :=
  match r with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6
  | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | 12 => a12 | _ => 999


private def c2 (n : Nat) : Nat := n * (n - 1) / 2
private def b2n (b : Bool) : Nat := if b then 1 else 0
private def bit (m k : Nat) : Bool := (m / (2 ^ k)) % 2 == 1
private def pop3 (m : Nat) : Nat := b2n (bit m 0) + b2n (bit m 1) + b2n (bit m 2)
private def pop5 (m : Nat) : Nat :=
  b2n (bit m 0) + b2n (bit m 1) + b2n (bit m 2) + b2n (bit m 3) + b2n (bit m 4)

private def minC2 (k s : Nat) : Nat :=
  if k == 0 || 4 * k < s then 999
  else
    let q := s / k
    let r := s % k
    r * c2 (q + 1) + (k - r) * c2 q

private def colCostNy (p q k : Nat) : Nat :=
  if 4 < p || 3 < q || 6 < p + 2 * q || k == 0 || 3 < k || 11 < 2 * p + 2 * q + 3 * k then 999
  else minC2 k (6 - p - 2 * q)

private def dpNy_1 : Nat → Nat → Nat → Nat
  | 0, 0, R => get13 R 999 999 6 3 999 999 999 999 999 999 999 999 999
  | 0, 1, R => get13 R 999 6 2 1 999 999 999 999 999 999 999 999 999
  | 0, 2, R => get13 R 999 1 0 999 999 999 999 999 999 999 999 999 999
  | 0, 3, R => get13 R 999 0 999 999 999 999 999 999 999 999 999 999 999
  | 1, 0, R => get13 R 999 999 4 2 999 999 999 999 999 999 999 999 999
  | 1, 1, R => get13 R 999 3 1 999 999 999 999 999 999 999 999 999 999
  | 1, 2, R => get13 R 999 0 999 999 999 999 999 999 999 999 999 999 999
  | 1, 3, R => get13 R 999 999 999 999 999 999 999 999 999 999 999 999 999
  | 2, 0, R => get13 R 999 6 2 999 999 999 999 999 999 999 999 999 999
  | 2, 1, R => get13 R 999 1 999 999 999 999 999 999 999 999 999 999 999
  | 2, 2, R => get13 R 999 0 999 999 999 999 999 999 999 999 999 999 999
  | 3, 0, R => get13 R 999 3 999 999 999 999 999 999 999 999 999 999 999
  | 3, 1, R => get13 R 999 0 999 999 999 999 999 999 999 999 999 999 999
  | 4, 0, R => get13 R 999 1 999 999 999 999 999 999 999 999 999 999 999
  | _, _, _ => 999
private def dpNy_2 : Nat → Nat → Nat → Nat
  | 0, 0, R => get13 R 999 999 999 999 12 9 6 999 999 999 999 999 999
  | 0, 1, R => get13 R 999 999 999 12 8 5 4 999 999 999 999 999 999
  | 0, 2, R => get13 R 999 999 12 7 4 3 2 999 999 999 999 999 999
  | 0, 3, R => get13 R 999 999 7 3 2 1 999 999 999 999 999 999 999
  | 1, 0, R => get13 R 999 999 999 999 10 7 5 999 999 999 999 999 999
  | 1, 1, R => get13 R 999 999 999 9 6 4 3 999 999 999 999 999 999
  | 1, 2, R => get13 R 999 999 9 5 3 2 999 999 999 999 999 999 999
  | 1, 3, R => get13 R 999 999 4 2 1 999 999 999 999 999 999 999 999
  | 2, 0, R => get13 R 999 999 999 12 8 5 4 999 999 999 999 999 999
  | 2, 1, R => get13 R 999 999 12 7 4 3 999 999 999 999 999 999 999
  | 2, 2, R => get13 R 999 999 6 3 2 999 999 999 999 999 999 999 999
  | 2, 3, R => get13 R 999 999 2 1 1 999 999 999 999 999 999 999 999
  | 3, 0, R => get13 R 999 999 999 9 6 4 999 999 999 999 999 999 999
  | 3, 1, R => get13 R 999 999 9 5 3 999 999 999 999 999 999 999 999
  | 3, 2, R => get13 R 999 999 4 2 1 999 999 999 999 999 999 999 999
  | 3, 3, R => get13 R 999 999 1 0 999 999 999 999 999 999 999 999 999
  | 4, 0, R => get13 R 999 999 12 7 4 999 999 999 999 999 999 999 999
  | 4, 1, R => get13 R 999 999 6 3 2 999 999 999 999 999 999 999 999
  | 4, 2, R => get13 R 999 999 2 1 999 999 999 999 999 999 999 999 999
  | 4, 3, R => get13 R 999 999 0 999 999 999 999 999 999 999 999 999 999
  | 5, 0, R => get13 R 999 999 9 5 3 999 999 999 999 999 999 999 999
  | 5, 1, R => get13 R 999 999 4 2 999 999 999 999 999 999 999 999 999
  | 5, 2, R => get13 R 999 999 1 999 999 999 999 999 999 999 999 999 999
  | 5, 3, R => get13 R 999 999 0 999 999 999 999 999 999 999 999 999 999
  | 6, 0, R => get13 R 999 999 6 3 999 999 999 999 999 999 999 999 999
  | 6, 1, R => get13 R 999 999 2 999 999 999 999 999 999 999 999 999 999
  | 6, 2, R => get13 R 999 999 0 999 999 999 999 999 999 999 999 999 999
  | 7, 0, R => get13 R 999 999 4 999 999 999 999 999 999 999 999 999 999
  | 7, 1, R => get13 R 999 999 1 999 999 999 999 999 999 999 999 999 999
  | 8, 0, R => get13 R 999 999 2 999 999 999 999 999 999 999 999 999 999
  | _, _, _ => 999
private def dpNy_3 : Nat → Nat → Nat → Nat
  | 0, 0, R => get13 R 999 999 999 999 999 999 18 15 12 9 999 999 999
  | 0, 1, R => get13 R 999 999 999 999 999 18 14 11 8 7 999 999 999
  | 0, 2, R => get13 R 999 999 999 999 18 13 10 7 6 5 999 999 999
  | 0, 3, R => get13 R 999 999 999 18 13 9 6 5 4 3 999 999 999
  | 1, 0, R => get13 R 999 999 999 999 999 999 16 13 10 8 999 999 999
  | 1, 1, R => get13 R 999 999 999 999 999 15 12 9 7 6 999 999 999
  | 1, 2, R => get13 R 999 999 999 999 15 11 8 6 5 4 999 999 999
  | 1, 3, R => get13 R 999 999 999 15 10 7 5 4 3 999 999 999 999
  | 2, 0, R => get13 R 999 999 999 999 999 18 14 11 8 7 999 999 999
  | 2, 1, R => get13 R 999 999 999 999 18 13 10 7 6 5 999 999 999
  | 2, 2, R => get13 R 999 999 999 18 12 9 6 5 4 999 999 999 999
  | 2, 3, R => get13 R 999 999 999 12 8 5 4 3 999 999 999 999 999
  | 3, 0, R => get13 R 999 999 999 999 999 15 12 9 7 6 999 999 999
  | 3, 1, R => get13 R 999 999 999 999 15 11 8 6 5 999 999 999 999
  | 3, 2, R => get13 R 999 999 999 15 10 7 5 4 999 999 999 999 999
  | 3, 3, R => get13 R 999 999 999 9 6 4 3 2 999 999 999 999 999
  | 4, 0, R => get13 R 999 999 999 999 18 13 10 7 6 999 999 999 999
  | 4, 1, R => get13 R 999 999 999 18 12 9 6 5 999 999 999 999 999
  | 4, 2, R => get13 R 999 999 999 12 8 5 4 3 999 999 999 999 999
  | 4, 3, R => get13 R 999 999 999 7 4 3 2 999 999 999 999 999 999
  | 5, 0, R => get13 R 999 999 999 999 15 11 8 6 999 999 999 999 999
  | 5, 1, R => get13 R 999 999 999 15 10 7 5 4 999 999 999 999 999
  | 5, 2, R => get13 R 999 999 999 9 6 4 3 999 999 999 999 999 999
  | 5, 3, R => get13 R 999 999 999 5 3 2 999 999 999 999 999 999 999
  | 6, 0, R => get13 R 999 999 999 18 12 9 6 5 999 999 999 999 999
  | 6, 1, R => get13 R 999 999 999 12 8 5 4 999 999 999 999 999 999
  | 6, 2, R => get13 R 999 999 999 7 4 3 999 999 999 999 999 999 999
  | 6, 3, R => get13 R 999 999 999 3 2 1 999 999 999 999 999 999 999
  | 7, 0, R => get13 R 999 999 999 15 10 7 5 999 999 999 999 999 999
  | 7, 1, R => get13 R 999 999 999 9 6 4 999 999 999 999 999 999 999
  | 7, 2, R => get13 R 999 999 999 5 3 2 999 999 999 999 999 999 999
  | 7, 3, R => get13 R 999 999 999 2 1 999 999 999 999 999 999 999 999
  | 8, 0, R => get13 R 999 999 999 12 8 5 999 999 999 999 999 999 999
  | 8, 1, R => get13 R 999 999 999 7 4 3 999 999 999 999 999 999 999
  | 8, 2, R => get13 R 999 999 999 3 2 999 999 999 999 999 999 999 999
  | 8, 3, R => get13 R 999 999 999 1 999 999 999 999 999 999 999 999 999
  | 9, 0, R => get13 R 999 999 999 9 6 4 999 999 999 999 999 999 999
  | 9, 1, R => get13 R 999 999 999 5 3 999 999 999 999 999 999 999 999
  | 9, 2, R => get13 R 999 999 999 2 999 999 999 999 999 999 999 999 999
  | 9, 3, R => get13 R 999 999 999 0 999 999 999 999 999 999 999 999 999
  | 10, 0, R => get13 R 999 999 999 7 4 999 999 999 999 999 999 999 999
  | 10, 1, R => get13 R 999 999 999 3 999 999 999 999 999 999 999 999 999
  | 10, 2, R => get13 R 999 999 999 1 999 999 999 999 999 999 999 999 999
  | 11, 0, R => get13 R 999 999 999 5 999 999 999 999 999 999 999 999 999
  | 11, 1, R => get13 R 999 999 999 2 999 999 999 999 999 999 999 999 999
  | 12, 0, R => get13 R 999 999 999 3 999 999 999 999 999 999 999 999 999
  | _, _, _ => 999
private def dpNy_4 : Nat → Nat → Nat → Nat
  | 0, 0, R => get13 R 999 999 999 999 999 999 999 999 24 21 18 15 12
  | 0, 1, R => get13 R 999 999 999 999 999 999 999 24 20 17 14 11 10
  | 0, 2, R => get13 R 999 999 999 999 999 999 24 19 16 13 10 9 8
  | 0, 3, R => get13 R 999 999 999 999 999 24 19 15 12 9 8 7 6
  | 1, 0, R => get13 R 999 999 999 999 999 999 999 999 22 19 16 13 11
  | 1, 1, R => get13 R 999 999 999 999 999 999 999 21 18 15 12 10 9
  | 1, 2, R => get13 R 999 999 999 999 999 999 21 17 14 11 9 8 7
  | 1, 3, R => get13 R 999 999 999 999 999 21 16 13 10 8 7 6 5
  | 2, 0, R => get13 R 999 999 999 999 999 999 999 24 20 17 14 11 10
  | 2, 1, R => get13 R 999 999 999 999 999 999 24 19 16 13 10 9 8
  | 2, 2, R => get13 R 999 999 999 999 999 24 18 15 12 9 8 7 6
  | 2, 3, R => get13 R 999 999 999 999 24 18 14 11 8 7 6 5 999
  | 3, 0, R => get13 R 999 999 999 999 999 999 999 21 18 15 12 10 9
  | 3, 1, R => get13 R 999 999 999 999 999 999 21 17 14 11 9 8 7
  | 3, 2, R => get13 R 999 999 999 999 999 21 16 13 10 8 7 6 999
  | 3, 3, R => get13 R 999 999 999 999 21 15 12 9 7 6 5 999 999
  | 4, 0, R => get13 R 999 999 999 999 999 999 24 19 16 13 10 9 8
  | 4, 1, R => get13 R 999 999 999 999 999 24 18 15 12 9 8 7 999
  | 4, 2, R => get13 R 999 999 999 999 24 18 14 11 8 7 6 999 999
  | 4, 3, R => get13 R 999 999 999 999 18 13 10 7 6 5 4 999 999
  | 5, 0, R => get13 R 999 999 999 999 999 999 21 17 14 11 9 8 999
  | 5, 1, R => get13 R 999 999 999 999 999 21 16 13 10 8 7 999 999
  | 5, 2, R => get13 R 999 999 999 999 21 15 12 9 7 6 5 999 999
  | 5, 3, R => get13 R 999 999 999 999 15 11 8 6 5 4 999 999 999
  | 6, 0, R => get13 R 999 999 999 999 999 24 18 15 12 9 8 999 999
  | 6, 1, R => get13 R 999 999 999 999 24 18 14 11 8 7 6 999 999
  | 6, 2, R => get13 R 999 999 999 999 18 13 10 7 6 5 999 999 999
  | 6, 3, R => get13 R 999 999 999 999 12 9 6 5 4 999 999 999 999
  | 7, 0, R => get13 R 999 999 999 999 999 21 16 13 10 8 7 999 999
  | 7, 1, R => get13 R 999 999 999 999 21 15 12 9 7 6 999 999 999
  | 7, 2, R => get13 R 999 999 999 999 15 11 8 6 5 999 999 999 999
  | 7, 3, R => get13 R 999 999 999 999 10 7 5 4 3 999 999 999 999
  | 8, 0, R => get13 R 999 999 999 999 24 18 14 11 8 7 999 999 999
  | 8, 1, R => get13 R 999 999 999 999 18 13 10 7 6 999 999 999 999
  | 8, 2, R => get13 R 999 999 999 999 12 9 6 5 4 999 999 999 999
  | 8, 3, R => get13 R 999 999 999 999 8 5 4 3 999 999 999 999 999
  | 9, 0, R => get13 R 999 999 999 999 21 15 12 9 7 999 999 999 999
  | 9, 1, R => get13 R 999 999 999 999 15 11 8 6 5 999 999 999 999
  | 9, 2, R => get13 R 999 999 999 999 10 7 5 4 999 999 999 999 999
  | 9, 3, R => get13 R 999 999 999 999 6 4 3 999 999 999 999 999 999
  | 10, 0, R => get13 R 999 999 999 999 18 13 10 7 6 999 999 999 999
  | 10, 1, R => get13 R 999 999 999 999 12 9 6 5 999 999 999 999 999
  | 10, 2, R => get13 R 999 999 999 999 8 5 4 999 999 999 999 999 999
  | 10, 3, R => get13 R 999 999 999 999 4 3 2 999 999 999 999 999 999
  | 11, 0, R => get13 R 999 999 999 999 15 11 8 6 999 999 999 999 999
  | 11, 1, R => get13 R 999 999 999 999 10 7 5 999 999 999 999 999 999
  | 11, 2, R => get13 R 999 999 999 999 6 4 3 999 999 999 999 999 999
  | 11, 3, R => get13 R 999 999 999 999 3 2 999 999 999 999 999 999 999
  | 12, 0, R => get13 R 999 999 999 999 12 9 6 999 999 999 999 999 999
  | 12, 1, R => get13 R 999 999 999 999 8 5 4 999 999 999 999 999 999
  | 12, 2, R => get13 R 999 999 999 999 4 3 999 999 999 999 999 999 999
  | 12, 3, R => get13 R 999 999 999 999 2 999 999 999 999 999 999 999 999
  | 13, 0, R => get13 R 999 999 999 999 10 7 5 999 999 999 999 999 999
  | 13, 1, R => get13 R 999 999 999 999 6 4 999 999 999 999 999 999 999
  | 13, 2, R => get13 R 999 999 999 999 3 999 999 999 999 999 999 999 999
  | 13, 3, R => get13 R 999 999 999 999 1 999 999 999 999 999 999 999 999
  | 14, 0, R => get13 R 999 999 999 999 8 5 999 999 999 999 999 999 999
  | 14, 1, R => get13 R 999 999 999 999 4 999 999 999 999 999 999 999 999
  | 14, 2, R => get13 R 999 999 999 999 2 999 999 999 999 999 999 999 999
  | 15, 0, R => get13 R 999 999 999 999 6 999 999 999 999 999 999 999 999
  | 15, 1, R => get13 R 999 999 999 999 3 999 999 999 999 999 999 999 999
  | 16, 0, R => get13 R 999 999 999 999 4 999 999 999 999 999 999 999 999
  | _, _, _ => 999
private def dpNy : Nat → Nat → Nat → Nat → Nat
  | 0, 0, 0, 0 => 0
  | 0, _, _, _ => 999
  | 1, P, e, R => dpNy_1 P e R
  | 2, P, e, R => dpNy_2 P e R
  | 3, P, e, R => dpNy_3 P e R
  | 4, P, e, R => dpNy_4 P e R
  | _, _, _, _ => 999

private def tbl4Ny_0 : Nat → Nat → Nat
  | 0, R => get13 R 999 999 999 999 999 999 999 999 24 21 18 15 12
  | 1, R => get13 R 999 999 999 999 999 999 999 999 22 19 16 13 11
  | 2, R => get13 R 999 999 999 999 999 999 999 24 20 17 14 11 10
  | 3, R => get13 R 999 999 999 999 999 999 999 21 18 15 12 10 9
  | 4, R => get13 R 999 999 999 999 999 999 24 19 16 13 10 9 8
  | 5, R => get13 R 999 999 999 999 999 999 21 17 14 11 9 8 8
  | 6, R => get13 R 999 999 999 999 999 24 18 15 12 9 8 8 8
  | 7, R => get13 R 999 999 999 999 999 21 16 13 10 8 7 7 7
  | 8, R => get13 R 999 999 999 999 24 18 14 11 8 7 7 7 7
  | 9, R => get13 R 999 999 999 999 21 15 12 9 7 7 7 7 7
  | 10, R => get13 R 999 999 999 999 18 13 10 7 6 6 6 6 6
  | 11, R => get13 R 999 999 999 999 15 11 8 6 6 6 6 6 6
  | 12, R => get13 R 999 999 999 999 12 9 6 6 6 6 6 6 6
  | 13, R => get13 R 999 999 999 999 10 7 5 5 5 5 5 5 5
  | 14, R => get13 R 999 999 999 999 8 5 5 5 5 5 5 5 5
  | 15, R => get13 R 999 999 999 999 6 6 6 6 6 6 6 6 6
  | 16, R => get13 R 999 999 999 999 4 4 4 4 4 4 4 4 4
  | _, _ => 999
private def tbl4Ny_1 : Nat → Nat → Nat
  | 0, R => get13 R 999 999 999 999 999 999 999 24 20 17 14 11 10
  | 1, R => get13 R 999 999 999 999 999 999 999 21 18 15 12 10 9
  | 2, R => get13 R 999 999 999 999 999 999 24 19 16 13 10 9 8
  | 3, R => get13 R 999 999 999 999 999 999 21 17 14 11 9 8 7
  | 4, R => get13 R 999 999 999 999 999 24 18 15 12 9 8 7 7
  | 5, R => get13 R 999 999 999 999 999 21 16 13 10 8 7 7 7
  | 6, R => get13 R 999 999 999 999 24 18 14 11 8 7 6 6 6
  | 7, R => get13 R 999 999 999 999 21 15 12 9 7 6 6 6 6
  | 8, R => get13 R 999 999 999 999 18 13 10 7 6 6 6 6 6
  | 9, R => get13 R 999 999 999 999 15 11 8 6 5 5 5 5 5
  | 10, R => get13 R 999 999 999 999 12 9 6 5 5 5 5 5 5
  | 11, R => get13 R 999 999 999 999 10 7 5 5 5 5 5 5 5
  | 12, R => get13 R 999 999 999 999 8 5 4 4 4 4 4 4 4
  | 13, R => get13 R 999 999 999 999 6 4 4 4 4 4 4 4 4
  | 14, R => get13 R 999 999 999 999 4 4 4 4 4 4 4 4 4
  | 15, R => get13 R 999 999 999 999 3 3 3 3 3 3 3 3 3
  | _, _ => 999
private def tbl4Ny_2 : Nat → Nat → Nat
  | 0, R => get13 R 999 999 999 999 999 999 24 19 16 13 10 9 8
  | 1, R => get13 R 999 999 999 999 999 999 21 17 14 11 9 8 7
  | 2, R => get13 R 999 999 999 999 999 24 18 15 12 9 8 7 6
  | 3, R => get13 R 999 999 999 999 999 21 16 13 10 8 7 6 6
  | 4, R => get13 R 999 999 999 999 24 18 14 11 8 7 6 6 6
  | 5, R => get13 R 999 999 999 999 21 15 12 9 7 6 5 5 5
  | 6, R => get13 R 999 999 999 999 18 13 10 7 6 5 5 5 5
  | 7, R => get13 R 999 999 999 999 15 11 8 6 5 5 5 5 5
  | 8, R => get13 R 999 999 999 999 12 9 6 5 4 4 4 4 4
  | 9, R => get13 R 999 999 999 999 10 7 5 4 4 4 4 4 4
  | 10, R => get13 R 999 999 999 999 8 5 4 4 4 4 4 4 4
  | 11, R => get13 R 999 999 999 999 6 4 3 3 3 3 3 3 3
  | 12, R => get13 R 999 999 999 999 4 3 3 3 3 3 3 3 3
  | 13, R => get13 R 999 999 999 999 3 3 3 3 3 3 3 3 3
  | 14, R => get13 R 999 999 999 999 2 2 2 2 2 2 2 2 2
  | _, _ => 999
private def tbl4Ny_3 : Nat → Nat → Nat
  | 0, R => get13 R 999 999 999 999 999 24 19 15 12 9 8 7 6
  | 1, R => get13 R 999 999 999 999 999 21 16 13 10 8 7 6 5
  | 2, R => get13 R 999 999 999 999 24 18 14 11 8 7 6 5 5
  | 3, R => get13 R 999 999 999 999 21 15 12 9 7 6 5 5 5
  | 4, R => get13 R 999 999 999 999 18 13 10 7 6 5 4 4 4
  | 5, R => get13 R 999 999 999 999 15 11 8 6 5 4 4 4 4
  | 6, R => get13 R 999 999 999 999 12 9 6 5 4 4 4 4 4
  | 7, R => get13 R 999 999 999 999 10 7 5 4 3 3 3 3 3
  | 8, R => get13 R 999 999 999 999 8 5 4 3 3 3 3 3 3
  | 9, R => get13 R 999 999 999 999 6 4 3 3 3 3 3 3 3
  | 10, R => get13 R 999 999 999 999 4 3 2 2 2 2 2 2 2
  | 11, R => get13 R 999 999 999 999 3 2 2 2 2 2 2 2 2
  | 12, R => get13 R 999 999 999 999 2 2 2 2 2 2 2 2 2
  | 13, R => get13 R 999 999 999 999 1 1 1 1 1 1 1 1 1
  | _, _ => 999
private def tbl4Ny (P e R : Nat) : Nat :=
  match e with
  | 0 => tbl4Ny_0 P R
  | 1 => tbl4Ny_1 P R
  | 2 => tbl4Ny_2 P R
  | 3 => tbl4Ny_3 P R
  | _ => 999

private def triples1 : List (Nat × Nat × Nat) := [
  (0,0,1), (0,0,3), (0,1,2), (0,1,3), (0,1,9), (0,1,11), (0,4,3), (0,5,3), (0,5,9), (0,5,10), (0,8,8), (0,8,9),
  (0,9,17), (0,12,18), (2,4,1), (2,4,3), (2,5,2), (2,8,11), (2,8,16), (2,8,18), (2,9,8), (2,9,16), (2,9,18), (2,12,8),
  (2,13,16), (6,5,8), (6,5,9), (6,8,16), (6,9,17), (8,8,8), (8,8,9), (8,8,11), (8,9,10), (8,12,11), (10,12,19), (10,13,18),
  (10,13,19)
]
private def triples2 : List (Nat × Nat × Nat) := [
  (0,0,9), (0,4,8), (0,4,9), (0,4,10), (0,4,11), (0,5,8), (0,5,11), (0,8,17), (0,8,18), (0,9,18), (0,12,10), (2,1,3),
  (2,4,11), (2,5,3), (2,5,8), (2,8,2), (2,8,3), (2,8,8), (2,12,3), (2,12,9), (2,12,16), (2,12,17), (2,12,19), (2,13,10),
  (2,13,18), (6,5,11), (6,8,10), (6,12,10), (6,12,18), (8,9,18), (8,9,19), (8,12,16), (8,12,18), (8,13,16), (8,20,19), (10,9,19),
  (10,12,17)
]
private def triples3 : List (Nat × Nat × Nat) := [
  (0,0,8), (0,0,11), (0,1,8), (0,8,10), (0,8,11), (0,12,19), (2,1,8), (2,1,9), (2,1,11), (2,4,8), (2,4,9), (2,5,10),
  (2,5,11), (2,8,9), (2,9,2), (2,9,3), (2,9,10), (2,9,17), (2,12,18), (2,13,3), (2,13,8), (2,13,19), (6,5,3), (6,8,11),
  (6,8,17), (6,9,18), (6,9,19), (6,12,19), (8,8,16), (8,9,16), (8,12,10), (8,12,19), (8,13,18), (8,17,18), (10,9,17), (10,13,17)
]
private def triples4 : List (Nat × Nat × Nat) := [
  (0,0,0), (0,1,1), (0,1,10), (0,4,2), (0,8,16), (0,8,19), (0,9,10), (0,9,19), (0,12,11), (0,13,19), (2,1,1), (2,4,10),
  (2,5,9), (2,8,10), (2,8,17), (2,8,19), (2,9,19), (2,12,10), (2,12,11), (2,13,2), (2,13,17), (6,8,8), (6,8,9), (6,8,18),
  (6,8,19), (6,9,10), (6,12,11), (6,13,19), (8,8,17), (8,8,19), (8,9,17), (8,12,17), (8,13,17), (8,13,19), (8,20,18), (10,12,9),
  (10,12,18)
]

private def anyUp : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | n + 1, lo, f => f lo || anyUp n (lo + 1) f

private def anyRange (lo hi : Nat) (f : Nat → Bool) : Bool :=
  if lo ≤ hi then anyUp (hi + 1 - lo) lo f else false

private def anyF (forb : Bool) (f : Bool → Bool) : Bool :=
  if forb then f false else f false || f true

private def allUp : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | n + 1, lo, f => f lo && allUp n (lo + 1) f

private def and3 (a b : Nat) : Nat :=
  b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) * 2 + b2n (bit a 2 && bit b 2) * 4
private def or3 (a b : Nat) : Nat :=
  b2n (bit a 0 || bit b 0) + b2n (bit a 1 || bit b 1) * 2 + b2n (bit a 2 || bit b 2) * 4
private def diff3 (a b : Nat) : Nat :=
  b2n (bit a 0 && !bit b 0) + b2n (bit a 1 && !bit b 1) * 2 + b2n (bit a 2 && !bit b 2) * 4
private def sub3 (a b : Nat) : Bool :=
  (!bit a 0 || bit b 0) && (!bit a 1 || bit b 1) && (!bit a 2 || bit b 2)
private def and5 (a b : Nat) : Nat :=
  b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) * 2 + b2n (bit a 2 && bit b 2) * 4 +
  b2n (bit a 3 && bit b 3) * 8 + b2n (bit a 4 && bit b 4) * 16
private def sub5 (a b : Nat) : Bool :=
  (!bit a 0 || bit b 0) && (!bit a 1 || bit b 1) && (!bit a 2 || bit b 2) &&
  (!bit a 3 || bit b 3) && (!bit a 4 || bit b 4)
private def maskForb (m : Nat) : Nat :=
  b2n (bit m 0 && bit m 1) +
  b2n (bit m 0 && bit m 2) * 2 +
  b2n (bit m 0 && bit m 3) * 4 +
  b2n (bit m 0 && bit m 4) * 8 +
  b2n (bit m 1 && bit m 2) * 16 +
  b2n (bit m 1 && bit m 3) * 32 +
  b2n (bit m 1 && bit m 4) * 64 +
  b2n (bit m 2 && bit m 3) * 128 +
  b2n (bit m 2 && bit m 4) * 256 +
  b2n (bit m 3 && bit m 4) * 512
private def or10 (a b : Nat) : Nat :=
  b2n (bit a 0 || bit b 0) +
  b2n (bit a 1 || bit b 1) * 2 +
  b2n (bit a 2 || bit b 2) * 4 +
  b2n (bit a 3 || bit b 3) * 8 +
  b2n (bit a 4 || bit b 4) * 16 +
  b2n (bit a 5 || bit b 5) * 32 +
  b2n (bit a 6 || bit b 6) * 64 +
  b2n (bit a 7 || bit b 7) * 128 +
  b2n (bit a 8 || bit b 8) * 256 +
  b2n (bit a 9 || bit b 9) * 512

private def disj10 (a b : Nat) : Bool :=
  !(bit a 0 && bit b 0) && !(bit a 1 && bit b 1) && !(bit a 2 && bit b 2) &&
  !(bit a 3 && bit b 3) && !(bit a 4 && bit b 4) && !(bit a 5 && bit b 5) &&
  !(bit a 6 && bit b 6) && !(bit a 7 && bit b 7) && !(bit a 8 && bit b 8) &&
  !(bit a 9 && bit b 9)

private def degW (ew : Nat) : Nat → Nat
  | 0 => b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3)
  | 1 => b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6)
  | 2 => b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8)
  | 3 => b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) + b2n (bit ew 9)
  | _ => b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) + b2n (bit ew 9)

private def maxIndepW (wMask badE : Nat) : Nat :=
  let w0 := bit wMask 0; let w1 := bit wMask 1; let w2 := bit wMask 2; let w3 := bit wMask 3; let w4 := bit wMask 4
  let e0 := !bit badE 0; let e1 := !bit badE 1; let e2 := !bit badE 2; let e3 := !bit badE 3
  let e4 := !bit badE 4; let e5 := !bit badE 5; let e6 := !bit badE 6
  let e7 := !bit badE 7; let e8 := !bit badE 8; let e9 := !bit badE 9
  let has3 :=
    (w0 && w1 && w2 && e0 && e1 && e4) || (w0 && w1 && w3 && e0 && e2 && e5) ||
    (w0 && w1 && w4 && e0 && e3 && e6) || (w0 && w2 && w3 && e1 && e2 && e7) ||
    (w0 && w2 && w4 && e1 && e3 && e8) || (w0 && w3 && w4 && e2 && e3 && e9) ||
    (w1 && w2 && w3 && e4 && e5 && e7) || (w1 && w2 && w4 && e4 && e6 && e8) ||
    (w1 && w3 && w4 && e5 && e6 && e9) || (w2 && w3 && w4 && e7 && e8 && e9)
  if has3 then 3
  else
    let has2 :=
      (w0 && w1 && e0) || (w0 && w2 && e1) || (w0 && w3 && e2) || (w0 && w4 && e3) ||
      (w1 && w2 && e4) || (w1 && w3 && e5) || (w1 && w4 && e6) ||
      (w2 && w3 && e7) || (w2 && w4 && e8) || (w3 && w4 && e9)
    if has2 then 2
    else if w0 || w1 || w2 || w3 || w4 then 1
    else 0

private def dpNyStepTE (t e : Nat) : Bool :=
  allUp 17 0 fun P => allUp 13 0 fun R =>
    let base := dpNy t P e R
    if base == 999 then true else
    allUp 5 0 fun p => allUp 4 0 fun q => allUp 4 0 fun k =>
      if P + p ≤ 16 && e + q ≤ 3 && R + k ≤ 12 then
        let cc := colCostNy p q k
        if cc == 999 then true else
        Nat.ble (dpNy (t + 1) (P + p) (e + q) (R + k)) (base + cc)
      else true

private def DpNyOk : Prop :=
  dpNyStepTE 0 0 = true ∧ dpNyStepTE 0 1 = true ∧ dpNyStepTE 0 2 = true ∧ dpNyStepTE 0 3 = true ∧
  dpNyStepTE 1 0 = true ∧ dpNyStepTE 1 1 = true ∧ dpNyStepTE 1 2 = true ∧ dpNyStepTE 1 3 = true ∧
  dpNyStepTE 2 0 = true ∧ dpNyStepTE 2 1 = true ∧ dpNyStepTE 2 2 = true ∧ dpNyStepTE 2 3 = true ∧
  dpNyStepTE 3 0 = true ∧ dpNyStepTE 3 1 = true ∧ dpNyStepTE 3 2 = true ∧ dpNyStepTE 3 3 = true ∧
  allUp 5 0 (fun t => allUp 17 0 fun P => allUp 4 0 fun e => allUp 13 0 fun R =>
    Nat.ble (dpNy t P e R) 999) = true ∧
  allUp 17 0 (fun P => allUp 4 0 fun e => allUp 13 0 fun R1 => allUp 13 0 fun R2 =>
    if R1 ≤ R2 then Nat.ble (tbl4Ny P e R2) (dpNy 4 P e R1) else true) = true ∧
  allUp 17 0 (fun P => allUp 4 0 fun e => allUp 13 0 fun R1 => allUp 13 0 fun R2 =>
    if R1 ≤ R2 then Nat.ble (tbl4Ny P e R2) (tbl4Ny P e R1) else true) = true

private def inTriples (a b c : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | (x, y, z) :: rest => (a == x && b == y && c == z) || inTriples a b c rest

private def memTriplesRow (m0 : Nat) : Bool :=
  if bit m0 0 || 1 < pop5 (and5 m0 24) || 4 < pop5 m0 then true
  else allUp 32 0 fun m1 =>
    if bit m1 1 || 1 < pop5 (and5 m1 24) || 4 < pop5 m1 || 1 < pop5 (and5 m0 m1) then true
    else allUp 32 0 fun m2 =>
      if bit m2 2 || 1 < pop5 (and5 m2 24) || 4 < pop5 m2 ||
         1 < pop5 (and5 m0 m2) || 1 < pop5 (and5 m1 m2) || !a0_isCanon m0 m1 m2 then true
      else inTriples m0 m1 m2 triples1 || inTriples m0 m1 m2 triples2 ||
           inTriples m0 m1 m2 triples3 || inTriples m0 m1 m2 triples4

private def TriplesOk : Prop := (List.range 32).all memTriplesRow = true

private def buW (m0 m1 m2 : Nat) : Nat → Nat
  | 0 => 1 + 2 * b2n (bit m1 0) + 4 * b2n (bit m2 0)
  | 1 => 2 + b2n (bit m0 1) + 4 * b2n (bit m2 1)
  | 2 => 4 + b2n (bit m0 2) + 2 * b2n (bit m1 2)
  | 3 => b2n (bit m0 3) + 2 * b2n (bit m1 3) + 4 * b2n (bit m2 3)
  | _ => b2n (bit m0 4) + 2 * b2n (bit m1 4) + 4 * b2n (bit m2 4)

private def tdW (m0 m1 m2 : Nat) : Nat → Nat
  | 0 => b2n (bit m1 0) + b2n (bit m2 0)
  | 1 => b2n (bit m0 1) + b2n (bit m2 1)
  | 2 => b2n (bit m0 2) + b2n (bit m1 2)
  | 3 => b2n (bit m0 3) + b2n (bit m1 3) + b2n (bit m2 3)
  | _ => b2n (bit m0 4) + b2n (bit m1 4) + b2n (bit m2 4)

private def qdW (m0 m1 m2 : Nat) (v : Nat) : Nat :=
  b2n (pop5 m0 == 4 && bit m0 v) + b2n (pop5 m1 == 4 && bit m1 v) + b2n (pop5 m2 == 4 && bit m2 v)

private def tdLW (v : Nat) : Nat := if v < 3 then 0 else 1
private def baW (v : Nat) : Nat := if v < 3 then 1 else 0
private def mf0W (bm v : Nat) : Nat := if v < 3 && !bit bm v then 4 else 0

private def capW (td tdL qd : Nat) : Nat := min 9 (11 - 2 * (td + tdL) - qd)
private def maxAcW (td tdL qd r : Nat) : Nat := capW td tdL qd - r
private def uhOf0 (td tdL qd r : Nat) : Nat := min 7 ((11 - r - 2 * tdL - qd + maxAcW td tdL qd r) / 2)
private def ovOf (pa ra pb rb : Nat) : Nat := max (if ra == 5 then pa else 0) (if rb == 5 then pb else 0)

private def maxPzNy (td tdL qd eW ba : Nat) : Nat :=
  let cap := capW td tdL qd
  if 5 ≤ cap - ba then min 4 (min (cap - 5 - ba) (6 - (5 - eW))) else 0

private def baseNaW (tdL qd bu ba mf0 p r : Nat) : Nat :=
  max (ba + p) (2 * (pop3 bu + max mf0 p) + r + 2 * tdL + qd - 11)

private def validNyW (td tdL qd bu eW ba mf0 p r : Nat) : Bool :=
  let cap := capW td tdL qd
  let ma := cap - r
  let mf := max mf0 p
  let uMin := pop3 bu + mf
  let na := max (ba + p) (2 * uMin + r + 2 * tdL + qd - 11)
  let uh := min 7 ((11 - r - 2 * tdL - qd + ma) / 2)
  eW ≤ r && r + ba + p ≤ cap && (r - eW) + p ≤ 6 &&
  na ≤ ma && uMin ≤ uh && r + 2 * tdL + qd + pop3 bu + td + p ≤ 11

private def mt0W (td tdL qd bu p r : Nat) : Nat :=
  min (4 - p) ((11 - r - 2 * tdL - qd - pop3 bu - td - p) / 2)

private def maxEx0W (td tdL qd bu eW ba mf0 p : Nat) : Nat :=
  if 0 < p then 0
  else
    let cap := capW td tdL qd
    let uMin := pop3 bu + mf0
    let maxRw := min 6 (min (cap - ba) (10 - uMin))
    let uMy5 := max (pop3 bu) 2 + mf0
    let maxRy5 := min maxRw (min (10 - uMy5) ((11 + cap - 2 * uMy5 - 2 * tdL - qd) / 2))
    maxRy5 - eW

private def maxExUW (td tdL qd eW ba mf0 p u : Nat) : Nat :=
  if 0 < p then 0
  else
    let cap := capW td tdL qd
    let uM := pop3 u + mf0
    let maxRu := min 6 (min (cap - ba) (min (10 - uM) ((11 + cap - 2 * uM - 2 * tdL - qd) / 2)))
    maxRu - eW

private def canY5U (bm u : Nat) : Bool :=
  2 ≤ pop3 u && (bm == 0 || or3 u bm == 7)

private def reqCNy (bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 c : Nat) : Nat :=
  let r := if bit bm c then 6 else 0
  let r := if 0 < nv0 && !bit u0 c then max r nv0 else r
  let r := if 0 < nv1 && !bit u1 c then max r nv1 else r
  let r := if 0 < nv2 && !bit u2 c then max r nv2 else r
  let r := if 0 < nv3 && !bit u3 c then max r nv3 else r
  if 0 < nv4 && !bit u4 c then max r nv4 else r

private def covBaseNy (m0 m1 m2 bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 : Nat) : Nat :=
  max (reqCNy bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 0) (3 - pop5 m0) +
  max (reqCNy bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 1) (3 - pop5 m1) +
  max (reqCNy bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4 2) (3 - pop5 m2)

private def t2MinNy (m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 : Nat) (ok0 ok1 ok2 ok3 ok4 : Bool) (c : Nat) : Nat :=
  if !bit csz2 c then 0
  else
    let mc := if c == 0 then m0 else if c == 1 then m1 else m2
    let wMask :=
      b2n (0 != c && !bit mc 0 && bit u0 c && ok0) +
      b2n (1 != c && !bit mc 1 && bit u1 c && ok1) * 2 +
      b2n (2 != c && !bit mc 2 && bit u2 c && ok2) * 4 +
      b2n (!bit mc 3 && bit u3 c && ok3) * 8 +
      b2n (!bit mc 4 && bit u4 c && ok4) * 16
    3 - maxIndepW wMask badE

private def sANy (bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 sl0 sl1 sl2 sl3 sl4 : Nat) : Nat :=
  min sl0 (pop3 (diff3 u0 bu0)) + min sl1 (pop3 (diff3 u1 bu1)) + min sl2 (pop3 (diff3 u2 bu2)) +
  min sl3 (pop3 (diff3 u3 bu3)) + min sl4 (pop3 (diff3 u4 bu4))

private def bmOfIdx : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4

private def checkExactR (m0 m1 m2 ew bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
    csz2 u0 u1 u2 u3 u4 nY5 eAY t2Sum c2Ex exMax0 exMax1 exMax2 exMax3 exMax4 : Nat) : Bool :=
  let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
  let bu0 := buW m0 m1 m2 0; let bu1 := buW m0 m1 m2 1; let bu2 := buW m0 m1 m2 2
  let bu3 := buW m0 m1 m2 3; let bu4 := buW m0 m1 m2 4
  let td0 := tdW m0 m1 m2 0; let td1 := tdW m0 m1 m2 1; let td2 := tdW m0 m1 m2 2
  let td3 := tdW m0 m1 m2 3; let td4 := tdW m0 m1 m2 4
  let qd0 := qdW m0 m1 m2 0; let qd1 := qdW m0 m1 m2 1; let qd2 := qdW m0 m1 m2 2
  let qd3 := qdW m0 m1 m2 3; let qd4 := qdW m0 m1 m2 4
  let cap0 := capW td0 0 qd0; let cap1 := capW td1 0 qd1; let cap2 := capW td2 0 qd2
  let cap3 := capW td3 1 qd3; let cap4 := capW td4 1 qd4
  let mf0_0 := max (mf0W bm 0) p0; let mf0_1 := max (mf0W bm 1) p1; let mf0_2 := max (mf0W bm 2) p2
  let mf0_3 := p3; let mf0_4 := p4
  let fA0 := pop3 (diff3 (diff3 u0 bu0) csz2); let fA1 := pop3 (diff3 (diff3 u1 bu1) csz2)
  let fA2 := pop3 (diff3 (diff3 u2 bu2) csz2); let fA3 := pop3 (diff3 (diff3 u3 bu3) csz2)
  let fA4 := pop3 (diff3 (diff3 u4 bu4) csz2)
  let rHi0 := if 0 < p0 || !canY5U bm u0 then r0 else min (r0 + nY5) (e0 + exMax0)
  let rHi1 := if 0 < p1 || !canY5U bm u1 then r1 else min (r1 + nY5) (e1 + exMax1)
  let rHi2 := if 0 < p2 || !canY5U bm u2 then r2 else min (r2 + nY5) (e2 + exMax2)
  let rHi3 := if 0 < p3 || !canY5U bm u3 then r3 else min (r3 + nY5) (e3 + exMax3)
  let rHi4 := if 0 < p4 || !canY5U bm u4 then r4 else min (r4 + nY5) (e4 + exMax4)
  let P := p0 + p1 + p2 + p3 + p4
  let ttMin := (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)
  let c2B := c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)
  let exT := pop3 csz2
  anyRange r0 rHi0 fun rr0 =>
    let nw0 := rr0 - e0
    if cap0 < rr0 + 1 + p0 || 6 < nw0 + p0 then false else
    let ma0 := cap0 - rr0
    let na0 := max (1 + p0 + fA0) (2 * (pop3 u0 + mf0_0) + rr0 + qd0 - 11)
    let uh0 := min 7 (min (4 + pop3 u0) ((11 - rr0 - qd0 + ma0) / 2))
    if ma0 < na0 || uh0 < pop3 u0 + mf0_0 || 11 < rr0 + qd0 + pop3 u0 + td0 + p0 then false else
    anyRange r1 rHi1 fun rr1 =>
      let nw1 := rr1 - e1
      if cap1 < rr1 + 1 + p1 || 6 < nw1 + p1 then false else
      let ma1 := cap1 - rr1
      let na1 := max (1 + p1 + fA1) (2 * (pop3 u1 + mf0_1) + rr1 + qd1 - 11)
      let uh1 := min 7 (min (4 + pop3 u1) ((11 - rr1 - qd1 + ma1) / 2))
      if ma1 < na1 || uh1 < pop3 u1 + mf0_1 || 11 < rr1 + qd1 + pop3 u1 + td1 + p1 then false else
      if bit ew 0 && uh0 + uh1 < 7 + pop3 (and3 u0 u1) + ovOf p0 rr0 p1 rr1 then false else
      anyRange r2 rHi2 fun rr2 =>
        let nw2 := rr2 - e2
        if cap2 < rr2 + 1 + p2 || 6 < nw2 + p2 then false else
        let ma2 := cap2 - rr2
        let na2 := max (1 + p2 + fA2) (2 * (pop3 u2 + mf0_2) + rr2 + qd2 - 11)
        let uh2 := min 7 (min (4 + pop3 u2) ((11 - rr2 - qd2 + ma2) / 2))
        if ma2 < na2 || uh2 < pop3 u2 + mf0_2 || 11 < rr2 + qd2 + pop3 u2 + td2 + p2 then false else
        if (bit ew 1 && uh0 + uh2 < 7 + pop3 (and3 u0 u2) + ovOf p0 rr0 p2 rr2) ||
           (bit ew 4 && uh1 + uh2 < 7 + pop3 (and3 u1 u2) + ovOf p1 rr1 p2 rr2) then false else
        anyRange r3 rHi3 fun rr3 =>
          let nw3 := rr3 - e3
          if cap3 < rr3 + p3 || 6 < nw3 + p3 then false else
          let ma3 := cap3 - rr3
          let na3 := max (p3 + fA3) (2 * (pop3 u3 + mf0_3) + rr3 + 2 + qd3 - 11)
          let uh3 := min 7 (min (4 + pop3 u3) ((11 - rr3 - 2 - qd3 + ma3) / 2))
          if ma3 < na3 || uh3 < pop3 u3 + mf0_3 || 11 < rr3 + 2 + qd3 + pop3 u3 + td3 + p3 then false else
          if (bit ew 2 && uh0 + uh3 < 7 + pop3 (and3 u0 u3) + ovOf p0 rr0 p3 rr3) ||
             (bit ew 5 && uh1 + uh3 < 7 + pop3 (and3 u1 u3) + ovOf p1 rr1 p3 rr3) ||
             (bit ew 7 && uh2 + uh3 < 7 + pop3 (and3 u2 u3) + ovOf p2 rr2 p3 rr3) then false else
          anyRange r4 rHi4 fun rr4 =>
            let nw4 := rr4 - e4
            if cap4 < rr4 + p4 || 6 < nw4 + p4 then false else
            let ma4 := cap4 - rr4
            let na4 := max (p4 + fA4) (2 * (pop3 u4 + mf0_4) + rr4 + 2 + qd4 - 11)
            let uh4 := min 7 (min (4 + pop3 u4) ((11 - rr4 - 2 - qd4 + ma4) / 2))
            if ma4 < na4 || uh4 < pop3 u4 + mf0_4 || 11 < rr4 + 2 + qd4 + pop3 u4 + td4 + p4 then false else
            if (bit ew 3 && uh0 + uh4 < 7 + pop3 (and3 u0 u4) + ovOf p0 rr0 p4 rr4) ||
               (bit ew 6 && uh1 + uh4 < 7 + pop3 (and3 u1 u4) + ovOf p1 rr1 p4 rr4) ||
               (bit ew 8 && uh2 + uh4 < 7 + pop3 (and3 u2 u4) + ovOf p2 rr2 p4 rr4) then false else
            let ry5E :=
              (if canY5U bm u0 then min nY5 nw0 else 0) +
              (if canY5U bm u1 then min nY5 nw1 else 0) +
              (if canY5U bm u2 then min nY5 nw2 else 0) +
              (if canY5U bm u3 then min nY5 nw3 else 0) +
              (if canY5U bm u4 then min nY5 nw4 else 0)
            let ndE := 4 * nY5 - ry5E
            if nY5 * (6 - nY5) < ndE then false else
            let mzE := (ndE + 2) / 3
            let nv0 := nw0 + (if rr0 == 5 then p0 else 0); let nv1 := nw1 + (if rr1 == 5 then p1 else 0)
            let nv2 := nw2 + (if rr2 == 5 then p2 else 0); let nv3 := nw3 + (if rr3 == 5 then p3 else 0)
            let nv4 := nw4 + (if rr4 == 5 then p4 else 0)
            let covE := covBaseNy m0 m1 m2 bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4
            if 18 - 2 * nY5 < covE then false else
            let sumAcYE := max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * mzE + ndE)
            let spE := 15 + (rr0 + na0 + nw0 + p0) + (rr1 + na1 + nw1 + p1) + (rr2 + na2 + nw2 + p2) +
              (rr3 + na3 + nw3 + p3) + (rr4 + na4 + nw4 + p4) + 2 * ndE + (sumAcYE - P)
            let ruE := 39 + covE + (rr0 + pop3 u0 + mf0_0 + nw0) + (rr1 + pop3 u1 + mf0_1 + nw1) +
              (rr2 + pop3 u2 + mf0_2 + nw2) + (rr3 + pop3 u3 + mf0_3 + nw3) + (rr4 + pop3 u4 + mf0_4 + nw4) + 2 * ndE
            if 72 < spE || 100 < ruE then false else
            let eRYWE := nw0 + nw1 + nw2 + nw3 + nw4
            if 12 + P + 2 * eAY < eRYWE + 2 * ndE + (ttMin + t2Sum) + max covE (ttMin + t2Sum) then false else
            let sumMtE :=
              min (4 - p0) ((11 - rr0 - qd0 - pop3 u0 - td0 - p0) / 2) +
              min (4 - p1) ((11 - rr1 - qd1 - pop3 u1 - td1 - p1) / 2) +
              min (4 - p2) ((11 - rr2 - qd2 - pop3 u2 - td2 - p2) / 2) +
              min (4 - p3) ((11 - rr3 - 2 - qd3 - pop3 u3 - td3 - p3) / 2) +
              min (4 - p4) ((11 - rr4 - 2 - qd4 - pop3 u4 - td4 - p4) / 2)
            let mTE := min 12 ((120 - spE) / 6)
            let mRE := min (mTE - 3 - exT) (min ((24 - P - 2 * eAY + sumMtE) / 3) 12)
            if mRE < 4 then false else
            let uC2E := c2B + c2Ex + ndE + eAY + tbl4Ny P eAY mRE
            if 15 < uC2E then false else
            let sAE := sANy bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4
              (min (ma0 - 1 - p0) (6 - (nw0 + p0))) (min (ma1 - 1 - p1) (6 - (nw1 + p1)))
              (min (ma2 - 1 - p2) (6 - (nw2 + p2))) (min (ma3 - p3) (6 - (nw3 + p3)))
              (min (ma4 - p4) (6 - (nw4 + p4)))
            !(P + 2 * eAY + sAE + 2 * (15 - uC2E) < sumAcYE)

private def checkUNy (m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
    pdA ruA P eRYW nY5 csz2 : Nat) : Bool :=
  let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
  let bu0 := buW m0 m1 m2 0; let bu1 := buW m0 m1 m2 1; let bu2 := buW m0 m1 m2 2
  let bu3 := buW m0 m1 m2 3; let bu4 := buW m0 m1 m2 4
  let td0 := tdW m0 m1 m2 0; let td1 := tdW m0 m1 m2 1; let td2 := tdW m0 m1 m2 2
  let td3 := tdW m0 m1 m2 3; let td4 := tdW m0 m1 m2 4
  let qd0 := qdW m0 m1 m2 0; let qd1 := qdW m0 m1 m2 1; let qd2 := qdW m0 m1 m2 2
  let qd3 := qdW m0 m1 m2 3; let qd4 := qdW m0 m1 m2 4
  let ma0 := maxAcW td0 0 qd0 r0; let ma1 := maxAcW td1 0 qd1 r1; let ma2 := maxAcW td2 0 qd2 r2
  let ma3 := maxAcW td3 1 qd3 r3; let ma4 := maxAcW td4 1 qd4 r4
  let nw0 := r0 - e0; let nw1 := r1 - e1; let nw2 := r2 - e2; let nw3 := r3 - e3; let nw4 := r4 - e4
  let mf0_0 := max (mf0W bm 0) p0; let mf0_1 := max (mf0W bm 1) p1; let mf0_2 := max (mf0W bm 2) p2
  let mf0_3 := p3; let mf0_4 := p4
  let bna0 := baseNaW 0 qd0 bu0 1 (mf0W bm 0) p0 r0; let bna1 := baseNaW 0 qd1 bu1 1 (mf0W bm 1) p1 r1
  let bna2 := baseNaW 0 qd2 bu2 1 (mf0W bm 2) p2 r2; let bna3 := baseNaW 1 qd3 bu3 0 0 p3 r3
  let bna4 := baseNaW 1 qd4 bu4 0 0 p4 r4
  let ttMin := (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)
  let c2B := c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)
  let exT := pop3 csz2
  let eLo := (nY5 + 1) / 2; let eHi := c2 nY5
  anyRange 0 7 fun u0 =>
    if !sub3 bu0 u0 then false else
    let fA0 := pop3 (diff3 (diff3 u0 bu0) csz2)
    let na0 := max (1 + p0 + fA0) (2 * (pop3 u0 + mf0_0) + r0 + qd0 - 11)
    let uh0 := min 7 (min (4 + pop3 u0) ((11 - r0 - qd0 + ma0) / 2))
    if ma0 < na0 || uh0 < pop3 u0 + mf0_0 || 11 < r0 + qd0 + pop3 u0 + td0 + p0 then false else
    let exMax0 := maxExUW td0 0 qd0 e0 1 (mf0W bm 0) p0 u0
    let exPd0 := na0 - bna0; let exRu0 := pop3 u0 - pop3 bu0
    anyRange 0 7 fun u1 =>
      if !sub3 bu1 u1 then false else
      let fA1 := pop3 (diff3 (diff3 u1 bu1) csz2)
      let na1 := max (1 + p1 + fA1) (2 * (pop3 u1 + mf0_1) + r1 + qd1 - 11)
      let uh1 := min 7 (min (4 + pop3 u1) ((11 - r1 - qd1 + ma1) / 2))
      if ma1 < na1 || uh1 < pop3 u1 + mf0_1 || 11 < r1 + qd1 + pop3 u1 + td1 + p1 then false else
      if bit ew 0 && (or3 u0 u1 != 7 || uh0 + uh1 < 7 + pop3 (and3 u0 u1)) then false else
      let exMax1 := maxExUW td1 0 qd1 e1 1 (mf0W bm 1) p1 u1
      let exPd1 := exPd0 + (na1 - bna1); let exRu1 := exRu0 + (pop3 u1 - pop3 bu1)
      anyRange 0 7 fun u2 =>
        if !sub3 bu2 u2 then false else
        let fA2 := pop3 (diff3 (diff3 u2 bu2) csz2)
        let na2 := max (1 + p2 + fA2) (2 * (pop3 u2 + mf0_2) + r2 + qd2 - 11)
        let uh2 := min 7 (min (4 + pop3 u2) ((11 - r2 - qd2 + ma2) / 2))
        if ma2 < na2 || uh2 < pop3 u2 + mf0_2 || 11 < r2 + qd2 + pop3 u2 + td2 + p2 then false else
        if (bit ew 1 && (or3 u0 u2 != 7 || uh0 + uh2 < 7 + pop3 (and3 u0 u2))) ||
           (bit ew 4 && (or3 u1 u2 != 7 || uh1 + uh2 < 7 + pop3 (and3 u1 u2))) then false else
        let exMax2 := maxExUW td2 0 qd2 e2 1 (mf0W bm 2) p2 u2
        let exPd2 := exPd1 + (na2 - bna2); let exRu2 := exRu1 + (pop3 u2 - pop3 bu2)
        anyRange 0 7 fun u3 =>
          if !sub3 bu3 u3 then false else
          let fA3 := pop3 (diff3 (diff3 u3 bu3) csz2)
          let na3 := max (p3 + fA3) (2 * (pop3 u3 + mf0_3) + r3 + 2 + qd3 - 11)
          let uh3 := min 7 (min (4 + pop3 u3) ((11 - r3 - 2 - qd3 + ma3) / 2))
          if ma3 < na3 || uh3 < pop3 u3 + mf0_3 || 11 < r3 + 2 + qd3 + pop3 u3 + td3 + p3 then false else
          if (bit ew 2 && (or3 u0 u3 != 7 || uh0 + uh3 < 7 + pop3 (and3 u0 u3))) ||
             (bit ew 5 && (or3 u1 u3 != 7 || uh1 + uh3 < 7 + pop3 (and3 u1 u3))) ||
             (bit ew 7 && (or3 u2 u3 != 7 || uh2 + uh3 < 7 + pop3 (and3 u2 u3))) then false else
          let exMax3 := maxExUW td3 1 qd3 e3 0 0 p3 u3
          let exPd3 := exPd2 + (na3 - bna3); let exRu3 := exRu2 + (pop3 u3 - pop3 bu3)
          anyRange 0 7 fun u4 =>
            if !sub3 bu4 u4 then false else
            let fA4 := pop3 (diff3 (diff3 u4 bu4) csz2)
            let na4 := max (p4 + fA4) (2 * (pop3 u4 + mf0_4) + r4 + 2 + qd4 - 11)
            let uh4 := min 7 (min (4 + pop3 u4) ((11 - r4 - 2 - qd4 + ma4) / 2))
            if ma4 < na4 || uh4 < pop3 u4 + mf0_4 || 11 < r4 + 2 + qd4 + pop3 u4 + td4 + p4 then false else
            if (bit ew 3 && (or3 u0 u4 != 7 || uh0 + uh4 < 7 + pop3 (and3 u0 u4))) ||
               (bit ew 6 && (or3 u1 u4 != 7 || uh1 + uh4 < 7 + pop3 (and3 u1 u4))) ||
               (bit ew 8 && (or3 u2 u4 != 7 || uh2 + uh4 < 7 + pop3 (and3 u2 u4))) then false else
            let exMax4 := maxExUW td4 1 qd4 e4 0 0 p4 u4
            let exPd := exPd3 + (na4 - bna4); let exRu := exRu3 + (pop3 u4 - pop3 bu4)
            let nv0 := nw0 + (if r0 == 5 then p0 else 0); let nv1 := nw1 + (if r1 == 5 then p1 else 0)
            let nv2 := nw2 + (if r2 == 5 then p2 else 0); let nv3 := nw3 + (if r3 == 5 then p3 else 0)
            let nv4 := nw4 + (if r4 == 5 then p4 else 0)
            let covB := covBaseNy m0 m1 m2 bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4
            if 18 - 2 * nY5 < covB then false else
            let r11_0 := 11 - r0 - qd0 - pop3 u0 - td0 - p0
            let r11_1 := 11 - r1 - qd1 - pop3 u1 - td1 - p1
            let r11_2 := 11 - r2 - qd2 - pop3 u2 - td2 - p2
            let r11_3 := 11 - r3 - 2 - qd3 - pop3 u3 - td3 - p3
            let r11_4 := 11 - r4 - 2 - qd4 - pop3 u4 - td4 - p4
            let t2_0 := t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11_0)) (decide (1 ≤ r11_1)) (decide (1 ≤ r11_2)) (decide (1 ≤ r11_3)) (decide (1 ≤ r11_4)) 0
            let t2_1 := t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11_0)) (decide (1 ≤ r11_1)) (decide (1 ≤ r11_2)) (decide (1 ≤ r11_3)) (decide (1 ≤ r11_4)) 1
            let t2_2 := t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4 (decide (1 ≤ r11_0)) (decide (1 ≤ r11_1)) (decide (1 ≤ r11_2)) (decide (1 ≤ r11_3)) (decide (1 ≤ r11_4)) 2
            let t2Sum := t2_0 + t2_1 + t2_2
            let c2Ex := c2 t2_0 + c2 t2_1 + c2 t2_2
            let sumMt2 := min (4 - p0) (r11_0 / 2) + min (4 - p1) (r11_1 / 2) + min (4 - p2) (r11_2 / 2) +
              min (4 - p3) (r11_3 / 2) + min (4 - p4) (r11_4 / 2)
            let sA := sANy bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4
              (min (ma0 - 1 - p0) (6 - (nw0 + p0))) (min (ma1 - 1 - p1) (6 - (nw1 + p1)))
              (min (ma2 - 1 - p2) (6 - (nw2 + p2))) (min (ma3 - p3) (6 - (nw3 + p3)))
              (min (ma4 - p4) (6 - (nw4 + p4)))
            let ry5p :=
              (if 0 < p0 && canY5U bm u0 then min nY5 nw0 else 0) +
              (if 0 < p1 && canY5U bm u1 then min nY5 nw1 else 0) +
              (if 0 < p2 && canY5U bm u2 then min nY5 nw2 else 0) +
              (if 0 < p3 && canY5U bm u3 then min nY5 nw3 else 0) +
              (if 0 < p4 && canY5U bm u4 then min nY5 nw4 else 0)
            let capE :=
              (if p0 == 0 && canY5U bm u0 then min nY5 exMax0 else 0) +
              (if p1 == 0 && canY5U bm u1 then min nY5 exMax1 else 0) +
              (if p2 == 0 && canY5U bm u2 then min nY5 exMax2 else 0) +
              (if p3 == 0 && canY5U bm u3 then min nY5 exMax3 else 0) +
              (if p4 == 0 && canY5U bm u4 then min nY5 exMax4 else 0)
            let eH := min capE ((57 - pdA - exPd) / 2)
            anyRange 0 eH fun ex =>
              let nd := 4 * nY5 - (ry5p + ex)
              if nY5 * (6 - nY5) < nd then false else
              let mz := (nd + 2) / 3
              anyRange eLo eHi fun eAY =>
                let sumAcY := max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * mz + nd)
                let sp := 15 + pdA + exPd + 2 * ex + 2 * nd + (sumAcY - P)
                if 72 < sp || 100 < 39 + covB + ruA + exRu + 2 * ex + 2 * nd then false else
                if 12 + P + 2 * eAY < eRYW + ex + 2 * nd + (ttMin + t2Sum) + max covB (ttMin + t2Sum) then false else
                let mT := min 12 ((120 - sp) / 6)
                let mR := min (mT - 3 - exT) (min ((24 - P - 2 * eAY + sumMt2) / 3) 12)
                if mR < 4 then false else
                let uC2 := c2B + c2Ex + nd + eAY + tbl4Ny P eAY mR
                if 15 < uC2 || P + 2 * eAY + sA + 2 * (15 - uC2) < sumAcY then false else
                checkExactR m0 m1 m2 ew bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 csz2 u0 u1 u2 u3 u4
                  nY5 eAY t2Sum c2Ex exMax0 exMax1 exMax2 exMax3 exMax4

private def checkLeafNy (m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 : Nat) : Bool :=
  let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
  let bu0 := buW m0 m1 m2 0; let bu1 := buW m0 m1 m2 1; let bu2 := buW m0 m1 m2 2
  let bu3 := buW m0 m1 m2 3; let bu4 := buW m0 m1 m2 4
  let td0 := tdW m0 m1 m2 0; let td1 := tdW m0 m1 m2 1; let td2 := tdW m0 m1 m2 2
  let td3 := tdW m0 m1 m2 3; let td4 := tdW m0 m1 m2 4
  let qd0 := qdW m0 m1 m2 0; let qd1 := qdW m0 m1 m2 1; let qd2 := qdW m0 m1 m2 2
  let qd3 := qdW m0 m1 m2 3; let qd4 := qdW m0 m1 m2 4
  let nw0 := r0 - e0; let nw1 := r1 - e1; let nw2 := r2 - e2; let nw3 := r3 - e3; let nw4 := r4 - e4
  let mf0_0 := max (mf0W bm 0) p0; let mf0_1 := max (mf0W bm 1) p1; let mf0_2 := max (mf0W bm 2) p2
  let mf0_3 := p3; let mf0_4 := p4
  let bna0 := baseNaW 0 qd0 bu0 1 (mf0W bm 0) p0 r0; let bna1 := baseNaW 0 qd1 bu1 1 (mf0W bm 1) p1 r1
  let bna2 := baseNaW 0 qd2 bu2 1 (mf0W bm 2) p2 r2; let bna3 := baseNaW 1 qd3 bu3 0 0 p3 r3
  let bna4 := baseNaW 1 qd4 bu4 0 0 p4 r4
  let pdA := (r0 + bna0 + nw0 + p0) + (r1 + bna1 + nw1 + p1) + (r2 + bna2 + nw2 + p2) +
    (r3 + bna3 + nw3 + p3) + (r4 + bna4 + nw4 + p4)
  let ruA := (r0 + pop3 bu0 + mf0_0 + nw0) + (r1 + pop3 bu1 + mf0_1 + nw1) + (r2 + pop3 bu2 + mf0_2 + nw2) +
    (r3 + pop3 bu3 + mf0_3 + nw3) + (r4 + pop3 bu4 + mf0_4 + nw4)
  let ttMin := (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)
  let c2B := c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)
  let P := p0 + p1 + p2 + p3 + p4
  if 55 < pdA || 61 - ttMin < ruA || 15 < P then false else
  let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
  let sumMt0 := mt0W td0 0 qd0 bu0 p0 r0 + mt0W td1 0 qd1 bu1 p1 r1 +
    mt0W td2 0 qd2 bu2 p2 r2 + mt0W td3 1 qd3 bu3 p3 r3 + mt0W td4 1 qd4 bu4 p4 r4
  let uh0 := uhOf0 td0 0 qd0 r0; let uh1 := uhOf0 td1 0 qd1 r1; let uh2 := uhOf0 td2 0 qd2 r2
  let uh3 := uhOf0 td3 1 qd3 r3; let uh4 := uhOf0 td4 1 qd4 r4
  let mx0 := maxEx0W td0 0 qd0 bu0 e0 1 (mf0W bm 0) p0
  let mx1 := maxEx0W td1 0 qd1 bu1 e1 1 (mf0W bm 1) p1
  let mx2 := maxEx0W td2 0 qd2 bu2 e2 1 (mf0W bm 2) p2
  let mx3 := maxEx0W td3 1 qd3 bu3 e3 0 0 p3
  let mx4 := maxEx0W td4 1 qd4 bu4 e4 0 0 p4
  anyRange 2 3 fun nY5 =>
    let eLo := (nY5 + 1) / 2; let eHi := c2 nY5
    let ry5_pz :=
      (if 0 < p0 && 2 + mf0_0 ≤ uh0 then min nY5 nw0 else 0) +
      (if 0 < p1 && 2 + mf0_1 ≤ uh1 then min nY5 nw1 else 0) +
      (if 0 < p2 && 2 + mf0_2 ≤ uh2 then min nY5 nw2 else 0) +
      (if 0 < p3 && 2 + mf0_3 ≤ uh3 then min nY5 nw3 else 0) +
      (if 0 < p4 && 2 + mf0_4 ≤ uh4 then min nY5 nw4 else 0)
    let cap_ex :=
      (if p0 == 0 then min nY5 mx0 else 0) + (if p1 == 0 then min nY5 mx1 else 0) +
      (if p2 == 0 then min nY5 mx2 else 0) + (if p3 == 0 then min nY5 mx3 else 0) +
      (if p4 == 0 then min nY5 mx4 else 0)
    let exHi := min cap_ex ((57 - pdA) / 2)
    let anyE := anyRange 0 exHi fun ex =>
      let nd := 4 * nY5 - (ry5_pz + ex)
      if nY5 * (6 - nY5) < nd then false else
      let mz := (nd + 2) / 3
      anyRange eLo eHi fun eAY =>
        let sumAcY := max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * mz + nd)
        let sp := 15 + pdA + 2 * ex + 2 * nd + (sumAcY - P)
        if 72 < sp || 100 < 39 + ttMin + ruA + 2 * ex + 2 * nd then false else
        if 12 + P + 2 * eAY < eRYW + ex + 2 * nd + 2 * ttMin then false else
        let mT := min 12 ((120 - sp) / 6)
        let mR := min (mT - 3) (min ((24 - P - 2 * eAY + sumMt0) / 3) 12)
        4 ≤ mR && c2B + nd + eAY + tbl4Ny P eAY mR ≤ 15
    if !anyE then false else
    anyRange 0 7 fun csz2 =>
      checkUNy m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 pdA ruA P eRYW nY5 csz2


private def minVC5 (em : Nat) : Nat :=
  if em == 0 then 0 else
  let covers (m : Nat) : Bool :=
    (!bit em 0 || bit m 0 || bit m 1) &&
    (!bit em 1 || bit m 0 || bit m 2) &&
    (!bit em 2 || bit m 0 || bit m 3) &&
    (!bit em 3 || bit m 0 || bit m 4) &&
    (!bit em 4 || bit m 1 || bit m 2) &&
    (!bit em 5 || bit m 1 || bit m 3) &&
    (!bit em 6 || bit m 1 || bit m 4) &&
    (!bit em 7 || bit m 2 || bit m 3) &&
    (!bit em 8 || bit m 2 || bit m 4)
  if covers 1 || covers 2 || covers 4 || covers 8 || covers 16 then 1
  else if covers 3 || covers 5 || covers 6 || covers 9 || covers 10 || covers 12 || covers 17 || covers 18 || covers 20 || covers 24 then 2
  else if covers 7 || covers 11 || covers 13 || covers 14 || covers 19 || covers 21 || covers 22 || covers 25 || covers 26 || covers 28 then 3
  else 4

private def colEdgeMask (ew bu0 bu1 bu2 bu3 bu4 c : Nat) : Nat :=
  let n0 := !bit bu0 c; let n1 := !bit bu1 c; let n2 := !bit bu2 c; let n3 := !bit bu3 c; let n4 := !bit bu4 c
  b2n (bit ew 0 && n0 && n1) +
  b2n (bit ew 1 && n0 && n2) * 2 +
  b2n (bit ew 2 && n0 && n3) * 4 +
  b2n (bit ew 3 && n0 && n4) * 8 +
  b2n (bit ew 4 && n1 && n2) * 16 +
  b2n (bit ew 5 && n1 && n3) * 32 +
  b2n (bit ew 6 && n1 && n4) * 64 +
  b2n (bit ew 7 && n2 && n3) * 128 +
  b2n (bit ew 8 && n2 && n4) * 256

private def minExRu (ew bu0 bu1 bu2 bu3 bu4 : Nat) : Nat :=
  minVC5 (colEdgeMask ew bu0 bu1 bu2 bu3 bu4 0) +
  minVC5 (colEdgeMask ew bu0 bu1 bu2 bu3 bu4 1) +
  minVC5 (colEdgeMask ew bu0 bu1 bu2 bu3 bu4 2)

private def minN (a b : Nat) : Nat := if Nat.ble a b then a else b
private def maxN (a b : Nat) : Nat := if Nat.ble a b then b else a

private def t2ValNy (m0 m1 m2 badE u0 u1 u2 u3 u4 : Nat) (ok0 ok1 ok2 ok3 ok4 : Bool) (c : Nat) : Nat :=
  let mc := if c == 0 then m0 else if c == 1 then m1 else m2
  let wMask :=
    b2n (0 != c && !bit mc 0 && bit u0 c && ok0) +
    b2n (1 != c && !bit mc 1 && bit u1 c && ok1) * 2 +
    b2n (2 != c && !bit mc 2 && bit u2 c && ok2) * 4 +
    b2n (!bit mc 3 && bit u3 c && ok3) * 8 +
    b2n (!bit mc 4 && bit u4 c && ok4) * 16
  3 - maxIndepW wMask badE

private structure ROpt where
  rr : Nat
  nw : Nat
  na : Nat
  uh : Nat
  ov : Nat
  ry : Nat
  pd : Nat
  ru : Nat
  mt : Nat
  g1 : Nat
  g2 : Nat
  g4 : Nat

private def mkROpt (td tdL qd eW ba mf0 fA p u bm nY5 rr : Nat) : ROpt :=
  let nw := rr - eW
  let ma := capW td tdL qd - rr
  let na := maxN (ba + p + fA) (2 * (pop3 u + mf0) + rr + 2 * tdL + qd - 11)
  let uh := minN 7 (minN (4 + pop3 u) ((11 - rr - 2 * tdL - qd + ma) / 2))
  let ov := if rr == 5 then p else 0
  let ry := if canY5U bm u then minN nY5 nw else 0
  let pd := rr + na + nw + p
  let ru := rr + pop3 u + mf0 + nw
  let mt := minN (4 - p) ((11 - rr - 2 * tdL - qd - pop3 u - td - p) / 2)
  ⟨rr, nw, na, uh, ov, ry, pd, ru, mt,
   6 + ru - 2 * ry,
   6 + pd - 2 * ry,
   40 + pd - 5 * p - 6 * ry⟩

private def buildROptsGo (td tdL qd eW ba mf0 fA p u bm nY5 : Nat) : Nat → Nat → List ROpt → List ROpt
  | 0, _, acc => acc
  | k + 1, rr, acc =>
    let cap := capW td tdL qd
    let pu := pop3 u
    let nw := rr - eW
    let ma := cap - rr
    let na := maxN (ba + p + fA) (2 * (pu + mf0) + rr + 2 * tdL + qd - 11)
    let uh := minN 7 (minN (4 + pu) ((11 - rr - 2 * tdL - qd + ma) / 2))
    let acc' :=
      if Nat.ble (rr + ba + p) cap && Nat.ble (nw + p) 6 &&
         Nat.ble na ma && Nat.ble (pu + mf0) uh && Nat.ble (rr + 2 * tdL + qd + pu + td + p) 11 then
        mkROpt td tdL qd eW ba mf0 fA p u bm nY5 rr :: acc
      else acc
    buildROptsGo td tdL qd eW ba mf0 fA p u bm nY5 k (rr + 1) acc'

private def buildROpts (td tdL qd eW ba mf0 fA p u bm nY5 rLo rHi : Nat) : List ROpt :=
  if Nat.ble rLo rHi then buildROptsGo td tdL qd eW ba mf0 fA p u bm nY5 (rHi - rLo + 1) rLo [] else []

private structure RMin where
  g1 : Nat
  g2 : Nat
  g4 : Nat

private def addRMin (a b : RMin) : RMin :=
  ⟨a.g1 + b.g1, a.g2 + b.g2, a.g4 + b.g4⟩

private def minROptGo : List ROpt → RMin → RMin
  | [], a => a
  | o :: os, s => minROptGo os ⟨minN s.g1 o.g1, minN s.g2 o.g2, minN s.g4 o.g4⟩

private def minROpt (xs : List ROpt) : RMin := minROptGo xs ⟨999, 999, 999⟩

private def checkExactRV5 (m0 m1 m2 ew bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
    csz2 u0 u1 u2 u3 u4 nY5 eAY t2Sum c2Ex exMax0 exMax1 exMax2 exMax3 exMax4 : Nat) : Bool :=
  let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
  let bu0 := buW m0 m1 m2 0; let bu1 := buW m0 m1 m2 1; let bu2 := buW m0 m1 m2 2
  let bu3 := buW m0 m1 m2 3; let bu4 := buW m0 m1 m2 4
  let td0 := tdW m0 m1 m2 0; let td1 := tdW m0 m1 m2 1; let td2 := tdW m0 m1 m2 2
  let td3 := tdW m0 m1 m2 3; let td4 := tdW m0 m1 m2 4
  let qd0 := qdW m0 m1 m2 0; let qd1 := qdW m0 m1 m2 1; let qd2 := qdW m0 m1 m2 2
  let qd3 := qdW m0 m1 m2 3; let qd4 := qdW m0 m1 m2 4
  let mf0_0 := maxN (mf0W bm 0) p0; let mf0_1 := maxN (mf0W bm 1) p1; let mf0_2 := maxN (mf0W bm 2) p2
  let mf0_3 := p3; let mf0_4 := p4
  let fA0 := pop3 (diff3 (diff3 u0 bu0) csz2); let fA1 := pop3 (diff3 (diff3 u1 bu1) csz2)
  let fA2 := pop3 (diff3 (diff3 u2 bu2) csz2); let fA3 := pop3 (diff3 (diff3 u3 bu3) csz2)
  let fA4 := pop3 (diff3 (diff3 u4 bu4) csz2)
  let rHi0 := if Nat.blt 0 p0 || !canY5U bm u0 then r0 else minN (r0 + nY5) (e0 + exMax0)
  let rHi1 := if Nat.blt 0 p1 || !canY5U bm u1 then r1 else minN (r1 + nY5) (e1 + exMax1)
  let rHi2 := if Nat.blt 0 p2 || !canY5U bm u2 then r2 else minN (r2 + nY5) (e2 + exMax2)
  let rHi3 := if Nat.blt 0 p3 || !canY5U bm u3 then r3 else minN (r3 + nY5) (e3 + exMax3)
  let rHi4 := if Nat.blt 0 p4 || !canY5U bm u4 then r4 else minN (r4 + nY5) (e4 + exMax4)
  let l0 := buildROpts td0 0 qd0 e0 1 mf0_0 fA0 p0 u0 bm nY5 r0 rHi0
  let l1 := buildROpts td1 0 qd1 e1 1 mf0_1 fA1 p1 u1 bm nY5 r1 rHi1
  let l2 := buildROpts td2 0 qd2 e2 1 mf0_2 fA2 p2 u2 bm nY5 r2 rHi2
  let l3 := buildROpts td3 1 qd3 e3 0 mf0_3 fA3 p3 u3 bm nY5 r3 rHi3
  let l4 := buildROpts td4 1 qd4 e4 0 mf0_4 fA4 p4 u4 bm nY5 r4 rHi4
  if l0.isEmpty || l1.isEmpty || l2.isEmpty || l3.isEmpty || l4.isEmpty then false else
  let P := p0 + p1 + p2 + p3 + p4
  let ttMin := (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)
  let c2B := c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)
  let exT := pop3 csz2
  let covB0 := maxN (if bit bm 0 then 6 else 0) (3 - pop5 m0) +
               maxN (if bit bm 1 then 6 else 0) (3 - pop5 m1) +
               maxN (if bit bm 2 then 6 else 0) (3 - pop5 m2)
  let lim1 := 91 - covB0 - 8 * nY5
  let lim2 := 87 - 8 * nY5 - 2 * eAY
  let lim4 := 227 + 4 * eAY - 4 * (c2B + c2Ex) - 24 * nY5
  let s4 := minROpt l4
  let s3 := addRMin (minROpt l3) s4
  let s2 := addRMin (minROpt l2) s3
  let s1 := addRMin (minROpt l1) s2
  let s0 := addRMin (minROpt l0) s1
  if Nat.blt lim1 s0.g1 || Nat.blt lim2 s0.g2 || Nat.blt lim4 s0.g4 then false else
  let bmF := if bm == 0 then 2 else 4
  let a01 := 7 + pop3 (and3 u0 u1); let a02 := 7 + pop3 (and3 u0 u2); let a12 := 7 + pop3 (and3 u1 u2)
  let a03 := 7 + pop3 (and3 u0 u3); let a13 := 7 + pop3 (and3 u1 u3); let a23 := 7 + pop3 (and3 u2 u3)
  let a04 := 7 + pop3 (and3 u0 u4); let a14 := 7 + pop3 (and3 u1 u4); let a24 := 7 + pop3 (and3 u2 u4)
  l0.any fun o0 =>
    if Nat.blt lim1 (o0.g1 + s1.g1) || Nat.blt lim2 (o0.g2 + s1.g2) || Nat.blt lim4 (o0.g4 + s1.g4) then false else
    l1.any fun o1 =>
      if bit ew 0 && Nat.blt (o0.uh + o1.uh) (a01 + maxN o0.ov o1.ov) then false else
      let x1 := o0.g1 + o1.g1; let x2 := o0.g2 + o1.g2; let x4 := o0.g4 + o1.g4
      if Nat.blt lim1 (x1 + s2.g1) || Nat.blt lim2 (x2 + s2.g2) || Nat.blt lim4 (x4 + s2.g4) then false else
      l2.any fun o2 =>
        if (bit ew 1 && Nat.blt (o0.uh + o2.uh) (a02 + maxN o0.ov o2.ov)) ||
           (bit ew 4 && Nat.blt (o1.uh + o2.uh) (a12 + maxN o1.ov o2.ov)) then false else
        let y1 := x1 + o2.g1; let y2 := x2 + o2.g2; let y4 := x4 + o2.g4
        if Nat.blt lim1 (y1 + s3.g1) || Nat.blt lim2 (y2 + s3.g2) || Nat.blt lim4 (y4 + s3.g4) then false else
        l3.any fun o3 =>
          if (bit ew 2 && Nat.blt (o0.uh + o3.uh) (a03 + maxN o0.ov o3.ov)) ||
             (bit ew 5 && Nat.blt (o1.uh + o3.uh) (a13 + maxN o1.ov o3.ov)) ||
             (bit ew 7 && Nat.blt (o2.uh + o3.uh) (a23 + maxN o2.ov o3.ov)) then false else
          let z1 := y1 + o3.g1; let z2 := y2 + o3.g2; let z4 := y4 + o3.g4
          if Nat.blt lim1 (z1 + s4.g1) || Nat.blt lim2 (z2 + s4.g2) || Nat.blt lim4 (z4 + s4.g4) then false else
          l4.any fun o4 =>
            if (bit ew 3 && Nat.blt (o0.uh + o4.uh) (a04 + maxN o0.ov o4.ov)) ||
               (bit ew 6 && Nat.blt (o1.uh + o4.uh) (a14 + maxN o1.ov o4.ov)) ||
               (bit ew 8 && Nat.blt (o2.uh + o4.uh) (a24 + maxN o2.ov o4.ov)) then false else
            if Nat.blt lim1 (z1 + o4.g1) || Nat.blt lim2 (z2 + o4.g2) || Nat.blt lim4 (z4 + o4.g4) then false else
            let ry5E := o0.ry + o1.ry + o2.ry + o3.ry + o4.ry
            let ndE := 4 * nY5 - ry5E
            if Nat.blt (nY5 * (6 - nY5)) ndE then false else
            let mzE := (ndE + 2) / 3
            let covE := covBaseNy m0 m1 m2 bm (o0.nw + o0.ov) (o1.nw + o1.ov) (o2.nw + o2.ov) (o3.nw + o3.ov) (o4.nw + o4.ov) u0 u1 u2 u3 u4
            if Nat.blt (18 - 2 * nY5) covE then false else
            let pdE := o0.pd + o1.pd + o2.pd + o3.pd + o4.pd
            let ruE := o0.ru + o1.ru + o2.ru + o3.ru + o4.ru
            let eRYE := o0.nw + o1.nw + o2.nw + o3.nw + o4.nw
            let sumAcY := maxN (P + 2 * eAY) (bmF * nY5 + 2 * mzE + ndE)
            let spE := 15 + pdE + 2 * ndE + (sumAcY - P)
            if Nat.blt 72 spE || Nat.blt 100 (39 + covE + ruE + 2 * ndE) then false else
            if Nat.blt (12 + P + 2 * eAY) (eRYE + 2 * ndE + (ttMin + t2Sum) + maxN covE (ttMin + t2Sum)) then false else
            let sumMtE := o0.mt + o1.mt + o2.mt + o3.mt + o4.mt
            let mTE := minN 12 ((120 - spE) / 6)
            let mRE := minN (mTE - 3 - exT) (minN ((24 - P - 2 * eAY + sumMtE) / 3) 12)
            if Nat.blt mRE 4 then false else
            let uC2E := c2B + c2Ex + ndE + eAY + tbl4Ny P eAY mRE
            if Nat.blt 15 uC2E then false else
            let ma0 := capW td0 0 qd0 - o0.rr; let ma1 := capW td1 0 qd1 - o1.rr; let ma2 := capW td2 0 qd2 - o2.rr
            let ma3 := capW td3 1 qd3 - o3.rr; let ma4 := capW td4 1 qd4 - o4.rr
            let sAE := sANy bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4
              (minN (ma0 - 1 - p0) (6 - (o0.nw + p0))) (minN (ma1 - 1 - p1) (6 - (o1.nw + p1)))
              (minN (ma2 - 1 - p2) (6 - (o2.nw + p2))) (minN (ma3 - p3) (6 - (o3.nw + p3)))
              (minN (ma4 - p4) (6 - (o4.nw + p4)))
            Nat.ble sumAcY (P + 2 * eAY + sAE + 2 * (15 - uC2E))

private def checkUNyV5 (m0 m1 m2 ew badE bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 pdA ruA P eRYW nY5 eAY : Nat) : Bool :=
  let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
  let bu0 := buW m0 m1 m2 0; let bu1 := buW m0 m1 m2 1; let bu2 := buW m0 m1 m2 2
  let bu3 := buW m0 m1 m2 3; let bu4 := buW m0 m1 m2 4
  let td0 := tdW m0 m1 m2 0; let td1 := tdW m0 m1 m2 1; let td2 := tdW m0 m1 m2 2
  let td3 := tdW m0 m1 m2 3; let td4 := tdW m0 m1 m2 4
  let qd0 := qdW m0 m1 m2 0; let qd1 := qdW m0 m1 m2 1; let qd2 := qdW m0 m1 m2 2
  let qd3 := qdW m0 m1 m2 3; let qd4 := qdW m0 m1 m2 4
  let ma0 := maxAcW td0 0 qd0 r0; let ma1 := maxAcW td1 0 qd1 r1; let ma2 := maxAcW td2 0 qd2 r2
  let ma3 := maxAcW td3 1 qd3 r3; let ma4 := maxAcW td4 1 qd4 r4
  let mf0_0 := maxN (mf0W bm 0) p0; let mf0_1 := maxN (mf0W bm 1) p1; let mf0_2 := maxN (mf0W bm 2) p2
  let mf0_3 := p3; let mf0_4 := p4
  let bna0 := baseNaW 0 qd0 bu0 1 (mf0W bm 0) p0 r0; let bna1 := baseNaW 0 qd1 bu1 1 (mf0W bm 1) p1 r1
  let bna2 := baseNaW 0 qd2 bu2 1 (mf0W bm 2) p2 r2; let bna3 := baseNaW 1 qd3 bu3 0 0 p3 r3
  let bna4 := baseNaW 1 qd4 bu4 0 0 p4 r4
  let nw0 := r0 - e0; let nw1 := r1 - e1; let nw2 := r2 - e2; let nw3 := r3 - e3; let nw4 := r4 - e4
  let nv0 := nw0 + (if r0 == 5 then p0 else 0); let nv1 := nw1 + (if r1 == 5 then p1 else 0)
  let nv2 := nw2 + (if r2 == 5 then p2 else 0); let nv3 := nw3 + (if r3 == 5 then p3 else 0)
  let nv4 := nw4 + (if r4 == 5 then p4 else 0)
  let ttMin := (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)
  let c2B := c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)
  let sl0 := minN (ma0 - 1 - p0) (6 - (nw0 + p0)); let sl1 := minN (ma1 - 1 - p1) (6 - (nw1 + p1))
  let sl2 := minN (ma2 - 1 - p2) (6 - (nw2 + p2)); let sl3 := minN (ma3 - p3) (6 - (nw3 + p3))
  let sl4 := minN (ma4 - p4) (6 - (nw4 + p4))
  let bmF := if bm == 0 then 2 else 4
  anyRange 0 7 fun u0 =>
    if !sub3 bu0 u0 then false else
    let pu0 := pop3 u0
    let uh0 := minN 7 (minN (4 + pu0) ((11 - r0 - qd0 + ma0) / 2))
    let na0_0 := maxN (1 + p0) (2 * (pu0 + mf0_0) + r0 + qd0 - 11)
    if Nat.blt ma0 na0_0 || Nat.blt uh0 (pu0 + mf0_0) || Nat.blt 11 (r0 + qd0 + pu0 + td0 + p0) then false else
    let exRu0 := pu0 - pop3 bu0
    anyRange 0 7 fun u1 =>
      if !sub3 bu1 u1 then false else
      let pu1 := pop3 u1
      let uh1 := minN 7 (minN (4 + pu1) ((11 - r1 - qd1 + ma1) / 2))
      let na1_0 := maxN (1 + p1) (2 * (pu1 + mf0_1) + r1 + qd1 - 11)
      if Nat.blt ma1 na1_0 || Nat.blt uh1 (pu1 + mf0_1) || Nat.blt 11 (r1 + qd1 + pu1 + td1 + p1) then false else
      if bit ew 0 && (or3 u0 u1 != 7 || Nat.blt (uh0 + uh1) (7 + pop3 (and3 u0 u1))) then false else
      let exRu1 := exRu0 + (pu1 - pop3 bu1)
      anyRange 0 7 fun u2 =>
        if !sub3 bu2 u2 then false else
        let pu2 := pop3 u2
        let uh2 := minN 7 (minN (4 + pu2) ((11 - r2 - qd2 + ma2) / 2))
        let na2_0 := maxN (1 + p2) (2 * (pu2 + mf0_2) + r2 + qd2 - 11)
        if Nat.blt ma2 na2_0 || Nat.blt uh2 (pu2 + mf0_2) || Nat.blt 11 (r2 + qd2 + pu2 + td2 + p2) then false else
        if (bit ew 1 && (or3 u0 u2 != 7 || Nat.blt (uh0 + uh2) (7 + pop3 (and3 u0 u2)))) ||
           (bit ew 4 && (or3 u1 u2 != 7 || Nat.blt (uh1 + uh2) (7 + pop3 (and3 u1 u2)))) then false else
        let exRu2 := exRu1 + (pu2 - pop3 bu2)
        anyRange 0 7 fun u3 =>
          if !sub3 bu3 u3 then false else
          let pu3 := pop3 u3
          let uh3 := minN 7 (minN (4 + pu3) ((11 - r3 - 2 - qd3 + ma3) / 2))
          let na3_0 := maxN p3 (2 * (pu3 + mf0_3) + r3 + 2 + qd3 - 11)
          if Nat.blt ma3 na3_0 || Nat.blt uh3 (pu3 + mf0_3) || Nat.blt 11 (r3 + 2 + qd3 + pu3 + td3 + p3) then false else
          if (bit ew 2 && (or3 u0 u3 != 7 || Nat.blt (uh0 + uh3) (7 + pop3 (and3 u0 u3)))) ||
             (bit ew 5 && (or3 u1 u3 != 7 || Nat.blt (uh1 + uh3) (7 + pop3 (and3 u1 u3)))) ||
             (bit ew 7 && (or3 u2 u3 != 7 || Nat.blt (uh2 + uh3) (7 + pop3 (and3 u2 u3)))) then false else
          let exRu3 := exRu2 + (pu3 - pop3 bu3)
          anyRange 0 7 fun u4 =>
            if !sub3 bu4 u4 then false else
            let pu4 := pop3 u4
            let uh4 := minN 7 (minN (4 + pu4) ((11 - r4 - 2 - qd4 + ma4) / 2))
            let na4_0 := maxN p4 (2 * (pu4 + mf0_4) + r4 + 2 + qd4 - 11)
            if Nat.blt ma4 na4_0 || Nat.blt uh4 (pu4 + mf0_4) || Nat.blt 11 (r4 + 2 + qd4 + pu4 + td4 + p4) then false else
            if (bit ew 3 && (or3 u0 u4 != 7 || Nat.blt (uh0 + uh4) (7 + pop3 (and3 u0 u4)))) ||
               (bit ew 6 && (or3 u1 u4 != 7 || Nat.blt (uh1 + uh4) (7 + pop3 (and3 u1 u4)))) ||
               (bit ew 8 && (or3 u2 u4 != 7 || Nat.blt (uh2 + uh4) (7 + pop3 (and3 u2 u4)))) then false else
            let covB := covBaseNy m0 m1 m2 bm nv0 nv1 nv2 nv3 nv4 u0 u1 u2 u3 u4
            if Nat.blt (18 - 2 * nY5) covB then false else
            let exRu := exRu3 + (pu4 - pop3 bu4)
            let ry5p :=
              (if Nat.blt 0 p0 && canY5U bm u0 then minN nY5 nw0 else 0) +
              (if Nat.blt 0 p1 && canY5U bm u1 then minN nY5 nw1 else 0) +
              (if Nat.blt 0 p2 && canY5U bm u2 then minN nY5 nw2 else 0) +
              (if Nat.blt 0 p3 && canY5U bm u3 then minN nY5 nw3 else 0) +
              (if Nat.blt 0 p4 && canY5U bm u4 then minN nY5 nw4 else 0)
            if Nat.blt 100 (39 + covB + ruA + exRu + 2 * (4 * nY5 - ry5p)) then false else
            let exPd0 := (na0_0 - bna0) + (na1_0 - bna1) + (na2_0 - bna2) + (na3_0 - bna3) + (na4_0 - bna4)
            if Nat.blt 72 (15 + pdA + exPd0 + 2 * (4 * nY5 - ry5p) + 2 * eAY) then false else
            let exMax0 := maxExUW td0 0 qd0 e0 1 (mf0W bm 0) p0 u0
            let exMax1 := maxExUW td1 0 qd1 e1 1 (mf0W bm 1) p1 u1
            let exMax2 := maxExUW td2 0 qd2 e2 1 (mf0W bm 2) p2 u2
            let exMax3 := maxExUW td3 1 qd3 e3 0 0 p3 u3
            let exMax4 := maxExUW td4 1 qd4 e4 0 0 p4 u4
            let capE :=
              (if p0 == 0 && canY5U bm u0 then minN nY5 exMax0 else 0) +
              (if p1 == 0 && canY5U bm u1 then minN nY5 exMax1 else 0) +
              (if p2 == 0 && canY5U bm u2 then minN nY5 exMax2 else 0) +
              (if p3 == 0 && canY5U bm u3 then minN nY5 exMax3 else 0) +
              (if p4 == 0 && canY5U bm u4 then minN nY5 exMax4 else 0)
            if Nat.blt (12 + P + 2 * eAY + capE) (eRYW + 2 * (4 * nY5 - ry5p) + ttMin + covB) then false else
            let r11_0 := 11 - r0 - qd0 - pu0 - td0 - p0
            let r11_1 := 11 - r1 - qd1 - pu1 - td1 - p1
            let r11_2 := 11 - r2 - qd2 - pu2 - td2 - p2
            let r11_3 := 11 - r3 - 2 - qd3 - pu3 - td3 - p3
            let r11_4 := 11 - r4 - 2 - qd4 - pu4 - td4 - p4
            let sumMt2 := minN (4 - p0) (r11_0 / 2) + minN (4 - p1) (r11_1 / 2) + minN (4 - p2) (r11_2 / 2) +
              minN (4 - p3) (r11_3 / 2) + minN (4 - p4) (r11_4 / 2)
            let sA := sANy bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 sl0 sl1 sl2 sl3 sl4
            let ok0 := Nat.ble 1 r11_0; let ok1 := Nat.ble 1 r11_1; let ok2 := Nat.ble 1 r11_2
            let ok3 := Nat.ble 1 r11_3; let ok4 := Nat.ble 1 r11_4
            let tv0 := t2ValNy m0 m1 m2 badE u0 u1 u2 u3 u4 ok0 ok1 ok2 ok3 ok4 0
            let tv1 := t2ValNy m0 m1 m2 badE u0 u1 u2 u3 u4 ok0 ok1 ok2 ok3 ok4 1
            let tv2 := t2ValNy m0 m1 m2 badE u0 u1 u2 u3 u4 ok0 ok1 ok2 ok3 ok4 2
            let d0 := diff3 u0 bu0; let d1 := diff3 u1 bu1; let d2 := diff3 u2 bu2
            let d3 := diff3 u3 bu3; let d4 := diff3 u4 bu4
            anyRange 0 7 fun csz2 =>
              let na0 := maxN (1 + p0 + pop3 (diff3 d0 csz2)) (2 * (pu0 + mf0_0) + r0 + qd0 - 11)
              let na1 := maxN (1 + p1 + pop3 (diff3 d1 csz2)) (2 * (pu1 + mf0_1) + r1 + qd1 - 11)
              let na2 := maxN (1 + p2 + pop3 (diff3 d2 csz2)) (2 * (pu2 + mf0_2) + r2 + qd2 - 11)
              let na3 := maxN (p3 + pop3 (diff3 d3 csz2)) (2 * (pu3 + mf0_3) + r3 + 2 + qd3 - 11)
              let na4 := maxN (p4 + pop3 (diff3 d4 csz2)) (2 * (pu4 + mf0_4) + r4 + 2 + qd4 - 11)
              if Nat.blt ma0 na0 || Nat.blt ma1 na1 || Nat.blt ma2 na2 || Nat.blt ma3 na3 || Nat.blt ma4 na4 then false else
              let exPd := (na0 - bna0) + (na1 - bna1) + (na2 - bna2) + (na3 - bna3) + (na4 - bna4)
              let t2_0 := if bit csz2 0 then tv0 else 0
              let t2_1 := if bit csz2 1 then tv1 else 0
              let t2_2 := if bit csz2 2 then tv2 else 0
              let t2Sum := t2_0 + t2_1 + t2_2
              let c2Ex := c2 t2_0 + c2 t2_1 + c2 t2_2
              let exT := pop3 csz2
              let eH := minN capE ((57 - pdA - exPd) / 2)
              let anyExU := anyRange 0 eH fun ex =>
                let nd := 4 * nY5 - (ry5p + ex)
                if Nat.blt (nY5 * (6 - nY5)) nd then false else
                let mz := (nd + 2) / 3
                let sumAcY := maxN (P + 2 * eAY) (bmF * nY5 + 2 * mz + nd)
                let sp := 15 + pdA + exPd + 2 * ex + 2 * nd + (sumAcY - P)
                if Nat.blt 72 sp || Nat.blt 100 (39 + covB + ruA + exRu + 2 * ex + 2 * nd) then false else
                if Nat.blt (12 + P + 2 * eAY) (eRYW + ex + 2 * nd + (ttMin + t2Sum) + maxN covB (ttMin + t2Sum)) then false else
                let mT := minN 12 ((120 - sp) / 6)
                let mR := minN (mT - 3 - exT) (minN ((24 - P - 2 * eAY + sumMt2) / 3) 12)
                if Nat.blt mR 4 then false else
                let uC2 := c2B + c2Ex + nd + eAY + tbl4Ny P eAY mR
                Nat.ble uC2 15 && Nat.ble sumAcY (P + 2 * eAY + sA + 2 * (15 - uC2))
              if !anyExU then false else
              checkExactRV5 m0 m1 m2 ew bm p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 csz2 u0 u1 u2 u3 u4
                nY5 eAY t2Sum c2Ex exMax0 exMax1 exMax2 exMax3 exMax4

private structure VOpt where
  p : Nat
  r : Nat
  u : Nat
  ov : Nat
  nw : Nat
  pd : Nat
  ru : Nat
  mt0 : Nat
  ry : Nat
  ce : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  f7 : Nat

private def mkVOpt (td tdL qd bu eW ba mf0 nY5 p r u : Nat) : VOpt :=
  let nw := r - eW
  let bna := baseNaW tdL qd bu ba mf0 p r
  let pd := r + bna + nw + p
  let ru := r + pop3 bu + maxN mf0 p + nw
  let mt0 := mt0W td tdL qd bu p r
  let ry := if Nat.blt 0 p && Nat.ble (2 + maxN mf0 p) u then minN nY5 nw else 0
  let ce := if p == 0 then minN nY5 (maxEx0W td tdL qd bu eW ba mf0 0) else 0
  let ov := if r == 5 then p else 0
  ⟨p, r, u, ov, nw, pd, ru, mt0, ry, ce,
   6 + ru - 2 * ry,
   6 + pd - 2 * ry,
   34 + pd - 4 * p - 4 * ry - 2 * ce,
   50 + pd - 5 * p - 6 * ry - 4 * ce,
   13 + nw - p - 2 * ry - ce,
   14 - (mt0 + p + ry + ce),
   60 + pd - 6 * p - 7 * ry - 5 * ce⟩

private def baseNaF (tdL qd bp ba mf0 p r : Nat) : Nat :=
  maxN (ba + p) (2 * (bp + maxN mf0 p) + r + 2 * tdL + qd - 11)

private def p0OkNy (cap td tdL qd bp eW ba mf0 uE : Nat) : Bool :=
  Nat.ble (eW + ba) cap && Nat.ble (baseNaF tdL qd bp ba mf0 0 eW) (cap - eW) &&
  Nat.ble (bp + mf0) uE && Nat.ble (eW + 2 * tdL + qd + bp + td) 11

private def pMaxNyR (cap td tdL qd bp eW ba mf0 r uR : Nat) : Nat :=
  if Nat.blt r eW || Nat.blt cap (r + ba) || Nat.blt 6 (r - eW) || Nat.blt 11 (r + 2 * tdL + qd + bp + td) || Nat.blt uR (bp + mf0) then 0
  else
    let m1 := minN 4 (minN (cap - r - ba) (minN (6 - (r - eW)) (minN (uR - bp) (11 - r - 2 * tdL - qd - bp - td))))
    let m2 := (cap - r + 11 - r - 2 * tdL - qd) / 2
    if Nat.blt m2 (bp + mf0) then 0
    else minN m1 (m2 - bp)

private def addR (td tdL qd bu eW ba mf0 nY5 r u : Nat) : Nat → List VOpt → List VOpt
  | 0, acc => acc
  | k + 1, acc => addR td tdL qd bu eW ba mf0 nY5 r u k (mkVOpt td tdL qd bu eW ba mf0 nY5 (k + 1) r u :: acc)

private def buildOpts (cap td tdL qd bu bp eW ba mf0 uE u5 u6 nY5 : Nat) : List VOpt :=
  let l0 := if p0OkNy cap td tdL qd bp eW ba mf0 uE then [mkVOpt td tdL qd bu eW ba mf0 nY5 0 eW uE] else []
  let pm5 := pMaxNyR cap td tdL qd bp eW ba mf0 5 u5
  let pm6 := pMaxNyR cap td tdL qd bp eW ba mf0 6 u6
  addR td tdL qd bu eW ba mf0 nY5 5 u5 pm5 (addR td tdL qd bu eW ba mf0 nY5 6 u6 pm6 l0)

private structure SMin where
  f0 : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  f7 : Nat

private def minOptGo : List VOpt → SMin → SMin
  | [], a => a
  | o :: os, a => minOptGo os ⟨minN a.f0 o.pd, minN a.f1 o.f1, minN a.f2 o.f2, minN a.f3 o.f3,
                               minN a.f4 o.f4, minN a.f5 o.f5, minN a.f6 o.f6, minN a.f7 o.f7⟩

private def minOpt (xs : List VOpt) : SMin :=
  minOptGo xs ⟨999, 999, 999, 999, 999, 999, 999, 999⟩

private def addSMin (a b : SMin) : SMin :=
  ⟨a.f0 + b.f0, a.f1 + b.f1, a.f2 + b.f2, a.f3 + b.f3, a.f4 + b.f4, a.f5 + b.f5, a.f6 + b.f6, a.f7 + b.f7⟩

private def checkLeafNyV5 (m0 m1 m2 ew badE bm ttMin c2B covB0 exRuMin nY5 eAY : Nat)
    (o0 o1 o2 o3 o4 : VOpt) : Bool :=
  let P := o0.p + o1.p + o2.p + o3.p + o4.p
  let pdA := o0.pd + o1.pd + o2.pd + o3.pd + o4.pd
  let ruA := o0.ru + o1.ru + o2.ru + o3.ru + o4.ru
  let eRYW := o0.nw + o1.nw + o2.nw + o3.nw + o4.nw
  let sumMt0 := o0.mt0 + o1.mt0 + o2.mt0 + o3.mt0 + o4.mt0
  let ry5_pz := o0.ry + o1.ry + o2.ry + o3.ry + o4.ry
  let cap_ex := o0.ce + o1.ce + o2.ce + o3.ce + o4.ce
  let exHi := minN cap_ex ((57 - pdA) / 2)
  let bmF := if bm == 0 then 2 else 4
  let anyE := anyRange 0 exHi fun ex =>
    let nd := 4 * nY5 - (ry5_pz + ex)
    if Nat.blt (nY5 * (6 - nY5)) nd then false else
    let mz := (nd + 2) / 3
    let sumAcY := maxN (P + 2 * eAY) (bmF * nY5 + 2 * mz + nd)
    let sp := 15 + pdA + 2 * ex + 2 * nd + (sumAcY - P)
    if Nat.blt 72 sp || Nat.blt 100 (39 + covB0 + exRuMin + ruA + 2 * ex + 2 * nd) then false else
    if Nat.blt (12 + P + 2 * eAY) (eRYW + ex + 2 * nd + ttMin + covB0) then false else
    let mT := minN 12 ((120 - sp) / 6)
    let mR := minN (mT - 3) (minN ((24 - P - 2 * eAY + sumMt0) / 3) 12)
    Nat.ble 4 mR && Nat.ble (c2B + nd + eAY + tbl4Ny P eAY mR) 15
  if !anyE then false else
  checkUNyV5 m0 m1 m2 ew badE bm o0.p o1.p o2.p o3.p o4.p o0.r o1.r o2.r o3.r o4.r pdA ruA P eRYW nY5 eAY

private def checkEwNyV5 (m0 m1 m2 forbE bu0 bu1 bu2 bu3 bu4 bp0 bp1 bp2 bp3 bp4
    td0 td1 td2 td3 td4 qd0 qd1 qd2 qd3 qd4 cap0 cap1 cap2 cap3 cap4
    u50 u51 u52 u53 u54 u60 u61 u62 u63 u64 ttMin c2B : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Bool :=
  let ew := b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16 + b2n b5 * 32 + b2n b6 * 64 + b2n b7 * 128 + b2n b8 * 256
  let badE := or10 ew forbE
  let exRuMin := minExRu ew bu0 bu1 bu2 bu3 bu4
  let e0 := b2n b0 + b2n b1 + b2n b2 + b2n b3
  let e1 := b2n b0 + b2n b4 + b2n b5 + b2n b6
  let e2 := b2n b1 + b2n b4 + b2n b7 + b2n b8
  let e3 := b2n b2 + b2n b5 + b2n b7
  let e4 := b2n b3 + b2n b6 + b2n b8
  let uE0 := uhOf0 td0 0 qd0 e0; let uE1 := uhOf0 td1 0 qd1 e1; let uE2 := uhOf0 td2 0 qd2 e2
  let uE3 := uhOf0 td3 1 qd3 e3; let uE4 := uhOf0 td4 1 qd4 e4
  anyRange 2 3 fun nY5 =>
    let l3 := buildOpts cap3 td3 1 qd3 bu3 bp3 e3 0 0 uE3 u53 u63 nY5
    let l4 := buildOpts cap4 td4 1 qd4 bu4 bp4 e4 0 0 uE4 u54 u64 nY5
    if l3.isEmpty || l4.isEmpty then false else
    let sm4 := minOpt l4
    let sm3 := addSMin (minOpt l3) sm4
    anyRange 0 3 fun bi =>
      let bm := bmOfIdx bi
      let covB0 := maxN (if bit bm 0 then 6 else 0) (3 - pop5 m0) +
                   maxN (if bit bm 1 then 6 else 0) (3 - pop5 m1) +
                   maxN (if bit bm 2 then 6 else 0) (3 - pop5 m2)
      if Nat.blt (18 - 2 * nY5) covB0 then false else
      let l0 := buildOpts cap0 td0 0 qd0 bu0 bp0 e0 1 (mf0W bm 0) uE0 u50 u60 nY5
      let l1 := buildOpts cap1 td1 0 qd1 bu1 bp1 e1 1 (mf0W bm 1) uE1 u51 u61 nY5
      let l2 := buildOpts cap2 td2 0 qd2 bu2 bp2 e2 1 (mf0W bm 2) uE2 u52 u62 nY5
      if l0.isEmpty || l1.isEmpty || l2.isEmpty then false else
      let sm2 := addSMin (minOpt l2) sm3
      let sm1 := addSMin (minOpt l1) sm2
      let sm0 := addSMin (minOpt l0) sm1
      let bmF := if bm == 0 then 2 else 4
      let eLo := (nY5 + 1) / 2; let eHi := c2 nY5
      anyRange eLo eHi fun eAY =>
        let r0 := 55
        let r1 := 91 - covB0 - exRuMin - 8 * nY5
        let r2 := 87 - 8 * nY5 - 2 * eAY
        let r3 := 191 + 4 * eAY - 2 * c2B - 16 * nY5
        let r4 := 277 + 4 * eAY - 4 * c2B - 24 * nY5
        let r5 := 77 + 2 * eAY - ttMin - covB0 - 8 * nY5
        let r6 := 61 + eAY - 4 * nY5 - c2B
        let r7 := 327 + 6 * eAY - 4 * c2B - (28 + bmF) * nY5
        if Nat.blt r0 sm0.f0 || Nat.blt r1 sm0.f1 || Nat.blt r2 sm0.f2 || Nat.blt r3 sm0.f3 ||
           Nat.blt r4 sm0.f4 || Nat.blt r5 sm0.f5 || Nat.blt r6 sm0.f6 || Nat.blt r7 sm0.f7 then false else
        l0.any fun o0 =>
          if Nat.blt r0 (o0.pd + sm1.f0) || Nat.blt r1 (o0.f1 + sm1.f1) || Nat.blt r2 (o0.f2 + sm1.f2) ||
             Nat.blt r3 (o0.f3 + sm1.f3) || Nat.blt r4 (o0.f4 + sm1.f4) || Nat.blt r5 (o0.f5 + sm1.f5) ||
             Nat.blt r6 (o0.f6 + sm1.f6) || Nat.blt r7 (o0.f7 + sm1.f7) then false else
          l1.any fun o1 =>
            if b0 && Nat.blt (o0.u + o1.u) (7 + maxN o0.ov o1.ov) then false else
            let a0 := o0.pd + o1.pd; let a1 := o0.f1 + o1.f1; let a2 := o0.f2 + o1.f2; let a3 := o0.f3 + o1.f3
            let a4 := o0.f4 + o1.f4; let a5 := o0.f5 + o1.f5; let a6 := o0.f6 + o1.f6; let a7 := o0.f7 + o1.f7
            if Nat.blt r0 (a0 + sm2.f0) || Nat.blt r1 (a1 + sm2.f1) || Nat.blt r2 (a2 + sm2.f2) ||
               Nat.blt r3 (a3 + sm2.f3) || Nat.blt r4 (a4 + sm2.f4) || Nat.blt r5 (a5 + sm2.f5) ||
               Nat.blt r6 (a6 + sm2.f6) || Nat.blt r7 (a7 + sm2.f7) then false else
            l2.any fun o2 =>
              if (b1 && Nat.blt (o0.u + o2.u) (7 + maxN o0.ov o2.ov)) ||
                 (b4 && Nat.blt (o1.u + o2.u) (7 + maxN o1.ov o2.ov)) then false else
              let b0a := a0 + o2.pd; let b1a := a1 + o2.f1; let b2a := a2 + o2.f2; let b3a := a3 + o2.f3
              let b4a := a4 + o2.f4; let b5a := a5 + o2.f5; let b6a := a6 + o2.f6; let b7a := a7 + o2.f7
              if Nat.blt r0 (b0a + sm3.f0) || Nat.blt r1 (b1a + sm3.f1) || Nat.blt r2 (b2a + sm3.f2) ||
                 Nat.blt r3 (b3a + sm3.f3) || Nat.blt r4 (b4a + sm3.f4) || Nat.blt r5 (b5a + sm3.f5) ||
                 Nat.blt r6 (b6a + sm3.f6) || Nat.blt r7 (b7a + sm3.f7) then false else
              l3.any fun o3 =>
                if Nat.blt 15 (o0.p + o1.p + o2.p + o3.p) then false else
                if (b2 && Nat.blt (o0.u + o3.u) (7 + maxN o0.ov o3.ov)) ||
                   (b5 && Nat.blt (o1.u + o3.u) (7 + maxN o1.ov o3.ov)) ||
                   (b7 && Nat.blt (o2.u + o3.u) (7 + maxN o2.ov o3.ov)) then false else
                let c0a := b0a + o3.pd; let c1a := b1a + o3.f1; let c2a := b2a + o3.f2; let c3a := b3a + o3.f3
                let c4a := b4a + o3.f4; let c5a := b5a + o3.f5; let c6a := b6a + o3.f6; let c7a := b7a + o3.f7
                if Nat.blt r0 (c0a + sm4.f0) || Nat.blt r1 (c1a + sm4.f1) || Nat.blt r2 (c2a + sm4.f2) ||
                   Nat.blt r3 (c3a + sm4.f3) || Nat.blt r4 (c4a + sm4.f4) || Nat.blt r5 (c5a + sm4.f5) ||
                   Nat.blt r6 (c6a + sm4.f6) || Nat.blt r7 (c7a + sm4.f7) then false else
                l4.any fun o4 =>
                  if Nat.blt 15 (o0.p + o1.p + o2.p + o3.p + o4.p) then false else
                  if (b3 && Nat.blt (o0.u + o4.u) (7 + maxN o0.ov o4.ov)) ||
                     (b6 && Nat.blt (o1.u + o4.u) (7 + maxN o1.ov o4.ov)) ||
                     (b8 && Nat.blt (o2.u + o4.u) (7 + maxN o2.ov o4.ov)) then false else
                  if Nat.blt r0 (c0a + o4.pd) || Nat.blt r1 (c1a + o4.f1) || Nat.blt r2 (c2a + o4.f2) ||
                     Nat.blt r3 (c3a + o4.f3) || Nat.blt r4 (c4a + o4.f4) || Nat.blt r5 (c5a + o4.f5) ||
                     Nat.blt r6 (c6a + o4.f6) || Nat.blt r7 (c7a + o4.f7) then false else
                  checkLeafNyV5 m0 m1 m2 ew badE bm ttMin c2B covB0 exRuMin nY5 eAY o0 o1 o2 o3 o4

private structure CtxNy where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  forbE : Nat
  bu0 : Nat
  bu1 : Nat
  bu2 : Nat
  bu3 : Nat
  bu4 : Nat
  bp0 : Nat
  bp1 : Nat
  bp2 : Nat
  bp3 : Nat
  bp4 : Nat
  td0 : Nat
  td1 : Nat
  td2 : Nat
  td3 : Nat
  td4 : Nat
  qd0 : Nat
  qd1 : Nat
  qd2 : Nat
  qd3 : Nat
  qd4 : Nat
  cap0 : Nat
  cap1 : Nat
  cap2 : Nat
  cap3 : Nat
  cap4 : Nat
  u50 : Nat
  u51 : Nat
  u52 : Nat
  u53 : Nat
  u54 : Nat
  u60 : Nat
  u61 : Nat
  u62 : Nat
  u63 : Nat
  u64 : Nat
  ttMin : Nat
  c2B : Nat

private def mkCtxNy (m0 m1 m2 : Nat) : CtxNy :=
  let forbE := or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2)))
  let bu0 := buW m0 m1 m2 0; let bu1 := buW m0 m1 m2 1; let bu2 := buW m0 m1 m2 2
  let bu3 := buW m0 m1 m2 3; let bu4 := buW m0 m1 m2 4
  let bp0 := pop3 bu0; let bp1 := pop3 bu1; let bp2 := pop3 bu2; let bp3 := pop3 bu3; let bp4 := pop3 bu4
  let td0 := tdW m0 m1 m2 0; let td1 := tdW m0 m1 m2 1; let td2 := tdW m0 m1 m2 2
  let td3 := tdW m0 m1 m2 3; let td4 := tdW m0 m1 m2 4
  let qd0 := qdW m0 m1 m2 0; let qd1 := qdW m0 m1 m2 1; let qd2 := qdW m0 m1 m2 2
  let qd3 := qdW m0 m1 m2 3; let qd4 := qdW m0 m1 m2 4
  let cap0 := capW td0 0 qd0; let cap1 := capW td1 0 qd1; let cap2 := capW td2 0 qd2
  let cap3 := capW td3 1 qd3; let cap4 := capW td4 1 qd4
  let u50 := uhOf0 td0 0 qd0 5; let u51 := uhOf0 td1 0 qd1 5; let u52 := uhOf0 td2 0 qd2 5
  let u53 := uhOf0 td3 1 qd3 5; let u54 := uhOf0 td4 1 qd4 5
  let u60 := uhOf0 td0 0 qd0 6; let u61 := uhOf0 td1 0 qd1 6; let u62 := uhOf0 td2 0 qd2 6
  let u63 := uhOf0 td3 1 qd3 6; let u64 := uhOf0 td4 1 qd4 6
  let ttMin := (3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2)
  let c2B := c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2)
  ⟨m0, m1, m2, forbE, bu0, bu1, bu2, bu3, bu4, bp0, bp1, bp2, bp3, bp4,
   td0, td1, td2, td3, td4, qd0, qd1, qd2, qd3, qd4, cap0, cap1, cap2, cap3, cap4,
   u50, u51, u52, u53, u54, u60, u61, u62, u63, u64, ttMin, c2B⟩

private def go7 (c : CtxNy) (b0 b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  anyF (bit c.forbE 7) fun b7 =>
    anyF (bit c.forbE 8) fun b8 =>
      checkEwNyV5 c.m0 c.m1 c.m2 c.forbE c.bu0 c.bu1 c.bu2 c.bu3 c.bu4 c.bp0 c.bp1 c.bp2 c.bp3 c.bp4
        c.td0 c.td1 c.td2 c.td3 c.td4 c.qd0 c.qd1 c.qd2 c.qd3 c.qd4 c.cap0 c.cap1 c.cap2 c.cap3 c.cap4
        c.u50 c.u51 c.u52 c.u53 c.u54 c.u60 c.u61 c.u62 c.u63 c.u64 c.ttMin c.c2B
        b0 b1 b2 b3 b4 b5 b6 b7 b8
private def go6 (c : CtxNy) (b0 b1 b2 b3 b4 b5 : Bool) : Bool := anyF (bit c.forbE 6) fun b6 => go7 c b0 b1 b2 b3 b4 b5 b6
private def go5 (c : CtxNy) (b0 b1 b2 b3 b4 : Bool) : Bool := anyF (bit c.forbE 5) fun b5 => go6 c b0 b1 b2 b3 b4 b5
private def go4 (c : CtxNy) (b0 b1 b2 b3 : Bool) : Bool := anyF (bit c.forbE 4) fun b4 => go5 c b0 b1 b2 b3 b4
private def go3 (c : CtxNy) (b0 b1 b2 : Bool) : Bool := anyF (bit c.forbE 3) fun b3 => go4 c b0 b1 b2 b3
private def go2 (c : CtxNy) (b0 b1 : Bool) : Bool := anyF (bit c.forbE 2) fun b2 => go3 c b0 b1 b2
private def go1 (c : CtxNy) (b0 : Bool) : Bool := anyF (bit c.forbE 1) fun b1 => go2 c b0 b1
private def go0 (c : CtxNy) : Bool := anyF (bit c.forbE 0) fun b0 => go1 c b0

private def checkT7 (m0 m1 m2 : Nat) (b0 b1 b2 b3 b4 b5 b6 : Bool) : Bool := go7 (mkCtxNy m0 m1 m2) b0 b1 b2 b3 b4 b5 b6
private def checkT6 (m0 m1 m2 : Nat) (b0 b1 b2 b3 b4 b5 : Bool) : Bool := go6 (mkCtxNy m0 m1 m2) b0 b1 b2 b3 b4 b5
private def checkT5 (m0 m1 m2 : Nat) (b0 b1 b2 b3 b4 : Bool) : Bool := go5 (mkCtxNy m0 m1 m2) b0 b1 b2 b3 b4
private def checkT4 (m0 m1 m2 : Nat) (b0 b1 b2 b3 : Bool) : Bool := go4 (mkCtxNy m0 m1 m2) b0 b1 b2 b3
private def checkT3 (m0 m1 m2 : Nat) (b0 b1 b2 : Bool) : Bool := go3 (mkCtxNy m0 m1 m2) b0 b1 b2
private def checkT2 (m0 m1 m2 : Nat) (b0 b1 : Bool) : Bool := go2 (mkCtxNy m0 m1 m2) b0 b1
private def checkT1 (m0 m1 m2 : Nat) (b0 : Bool) : Bool := go1 (mkCtxNy m0 m1 m2) b0
private def checkT0 (m0 m1 m2 : Nat) : Bool := go0 (mkCtxNy m0 m1 m2)
private def checkTripleNy (m0 m1 m2 : Nat) : Bool := checkT0 m0 m1 m2

private def forbOf (m0 m1 m2 : Nat) : Nat :=
  or10 512 (or10 (maskForb m0) (or10 (maskForb m1) (maskForb m2)))

private theorem c0T {m0 m1 m2 : Nat} (hf : bit (forbOf m0 m1 m2) 0 = true)
    (h0 : checkT1 m0 m1 m2 false = false) : checkT0 m0 m1 m2 = false := by
  unfold checkT0 go0 anyF; change (if bit (forbOf m0 m1 m2) 0 then _ else _) = false; rw [hf]; exact h0
private theorem c0F {m0 m1 m2 : Nat} (hf : bit (forbOf m0 m1 m2) 0 = false)
    (h0 : checkT1 m0 m1 m2 false = false) (h1 : checkT1 m0 m1 m2 true = false) : checkT0 m0 m1 m2 = false := by
  unfold checkT0 go0 anyF; change (if bit (forbOf m0 m1 m2) 0 then _ else _) = false; rw [hf]; exact Bool.or_eq_false_iff.mpr ⟨h0, h1⟩
private theorem c1T {m0 m1 m2 : Nat} {b0 : Bool} (hf : bit (forbOf m0 m1 m2) 1 = true)
    (h0 : checkT2 m0 m1 m2 b0 false = false) : checkT1 m0 m1 m2 b0 = false := by
  unfold checkT1 go1 anyF; change (if bit (forbOf m0 m1 m2) 1 then _ else _) = false; rw [hf]; exact h0
private theorem c1F {m0 m1 m2 : Nat} {b0 : Bool} (hf : bit (forbOf m0 m1 m2) 1 = false)
    (h0 : checkT2 m0 m1 m2 b0 false = false) (h1 : checkT2 m0 m1 m2 b0 true = false) : checkT1 m0 m1 m2 b0 = false := by
  unfold checkT1 go1 anyF; change (if bit (forbOf m0 m1 m2) 1 then _ else _) = false; rw [hf]; exact Bool.or_eq_false_iff.mpr ⟨h0, h1⟩
private theorem c2T {m0 m1 m2 : Nat} {b0 b1 : Bool} (hf : bit (forbOf m0 m1 m2) 2 = true)
    (h0 : checkT3 m0 m1 m2 b0 b1 false = false) : checkT2 m0 m1 m2 b0 b1 = false := by
  unfold checkT2 go2 anyF; change (if bit (forbOf m0 m1 m2) 2 then _ else _) = false; rw [hf]; exact h0
private theorem c2F {m0 m1 m2 : Nat} {b0 b1 : Bool} (hf : bit (forbOf m0 m1 m2) 2 = false)
    (h0 : checkT3 m0 m1 m2 b0 b1 false = false) (h1 : checkT3 m0 m1 m2 b0 b1 true = false) : checkT2 m0 m1 m2 b0 b1 = false := by
  unfold checkT2 go2 anyF; change (if bit (forbOf m0 m1 m2) 2 then _ else _) = false; rw [hf]; exact Bool.or_eq_false_iff.mpr ⟨h0, h1⟩
private theorem c3T {m0 m1 m2 : Nat} {b0 b1 b2 : Bool} (hf : bit (forbOf m0 m1 m2) 3 = true)
    (h0 : checkT4 m0 m1 m2 b0 b1 b2 false = false) : checkT3 m0 m1 m2 b0 b1 b2 = false := by
  unfold checkT3 go3 anyF; change (if bit (forbOf m0 m1 m2) 3 then _ else _) = false; rw [hf]; exact h0
private theorem c3F {m0 m1 m2 : Nat} {b0 b1 b2 : Bool} (hf : bit (forbOf m0 m1 m2) 3 = false)
    (h0 : checkT4 m0 m1 m2 b0 b1 b2 false = false) (h1 : checkT4 m0 m1 m2 b0 b1 b2 true = false) : checkT3 m0 m1 m2 b0 b1 b2 = false := by
  unfold checkT3 go3 anyF; change (if bit (forbOf m0 m1 m2) 3 then _ else _) = false; rw [hf]; exact Bool.or_eq_false_iff.mpr ⟨h0, h1⟩
private theorem c4T {m0 m1 m2 : Nat} {b0 b1 b2 b3 : Bool} (hf : bit (forbOf m0 m1 m2) 4 = true)
    (h0 : checkT5 m0 m1 m2 b0 b1 b2 b3 false = false) : checkT4 m0 m1 m2 b0 b1 b2 b3 = false := by
  unfold checkT4 go4 anyF; change (if bit (forbOf m0 m1 m2) 4 then _ else _) = false; rw [hf]; exact h0
private theorem c4F {m0 m1 m2 : Nat} {b0 b1 b2 b3 : Bool} (hf : bit (forbOf m0 m1 m2) 4 = false)
    (h0 : checkT5 m0 m1 m2 b0 b1 b2 b3 false = false) (h1 : checkT5 m0 m1 m2 b0 b1 b2 b3 true = false) : checkT4 m0 m1 m2 b0 b1 b2 b3 = false := by
  unfold checkT4 go4 anyF; change (if bit (forbOf m0 m1 m2) 4 then _ else _) = false; rw [hf]; exact Bool.or_eq_false_iff.mpr ⟨h0, h1⟩
private theorem c5T {m0 m1 m2 : Nat} {b0 b1 b2 b3 b4 : Bool} (hf : bit (forbOf m0 m1 m2) 5 = true)
    (h0 : checkT6 m0 m1 m2 b0 b1 b2 b3 b4 false = false) : checkT5 m0 m1 m2 b0 b1 b2 b3 b4 = false := by
  unfold checkT5 go5 anyF; change (if bit (forbOf m0 m1 m2) 5 then _ else _) = false; rw [hf]; exact h0
private theorem c5F {m0 m1 m2 : Nat} {b0 b1 b2 b3 b4 : Bool} (hf : bit (forbOf m0 m1 m2) 5 = false)
    (h0 : checkT6 m0 m1 m2 b0 b1 b2 b3 b4 false = false) (h1 : checkT6 m0 m1 m2 b0 b1 b2 b3 b4 true = false) : checkT5 m0 m1 m2 b0 b1 b2 b3 b4 = false := by
  unfold checkT5 go5 anyF; change (if bit (forbOf m0 m1 m2) 5 then _ else _) = false; rw [hf]; exact Bool.or_eq_false_iff.mpr ⟨h0, h1⟩
private theorem c6T {m0 m1 m2 : Nat} {b0 b1 b2 b3 b4 b5 : Bool} (hf : bit (forbOf m0 m1 m2) 6 = true)
    (h0 : checkT7 m0 m1 m2 b0 b1 b2 b3 b4 b5 false = false) : checkT6 m0 m1 m2 b0 b1 b2 b3 b4 b5 = false := by
  unfold checkT6 go6 anyF; change (if bit (forbOf m0 m1 m2) 6 then _ else _) = false; rw [hf]; exact h0
private theorem c6F {m0 m1 m2 : Nat} {b0 b1 b2 b3 b4 b5 : Bool} (hf : bit (forbOf m0 m1 m2) 6 = false)
    (h0 : checkT7 m0 m1 m2 b0 b1 b2 b3 b4 b5 false = false) (h1 : checkT7 m0 m1 m2 b0 b1 b2 b3 b4 b5 true = false) : checkT6 m0 m1 m2 b0 b1 b2 b3 b4 b5 = false := by
  unfold checkT6 go6 anyF; change (if bit (forbOf m0 m1 m2) 6 then _ else _) = false; rw [hf]; exact Bool.or_eq_false_iff.mpr ⟨h0, h1⟩

private def G1 : Prop := triples1.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
private def G2 : Prop := triples2.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
private def G3 : Prop := triples3.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true
private def G4 : Prop := triples4.all (fun t => !checkTripleNy t.1 t.2.1 t.2.2) = true

set_option maxHeartbeats 1200000 in
private def nyT2 (m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 k : Nat) : Nat :=
  t2MinNy m0 m1 m2 csz2 badE u0 u1 u2 u3 u4
    (decide (1 ≤ 11 - r0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0))
    (decide (1 ≤ 11 - r1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1))
    (decide (1 ≤ 11 - r2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2))
    (decide (1 ≤ 11 - r3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3))
    (decide (1 ≤ 11 - r4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4)) k

private def nyT2Sum (m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 : Nat) : Nat :=
  nyT2 m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0 +
  nyT2 m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1 +
  nyT2 m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 2

private def nyC2Ex (m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 : Nat) : Nat :=
  c2 (nyT2 m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 0) +
  c2 (nyT2 m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 1) +
  c2 (nyT2 m0 m1 m2 csz2 badE p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 2)

private def nyNaW0 (qd bu mf0 csz2 p rr u : Nat) : Nat :=
  max (1 + p + pop3 (diff3 (diff3 u bu) csz2)) (2 * (pop3 u + max mf0 p) + rr + qd - 11)

private def nyNaW1 (qd bu csz2 p rr u : Nat) : Nat :=
  max (p + pop3 (diff3 (diff3 u bu) csz2)) (2 * (pop3 u + p) + rr + 2 + qd - 11)

private def nyPdE (m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 : Nat) : Nat :=
  (rr0 + nyNaW0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (mf0W bm 0) csz2 p0 rr0 u0 + (rr0 - degW ew 0) + p0) +
  (rr1 + nyNaW0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (mf0W bm 1) csz2 p1 rr1 u1 + (rr1 - degW ew 1) + p1) +
  (rr2 + nyNaW0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (mf0W bm 2) csz2 p2 rr2 u2 + (rr2 - degW ew 2) + p2) +
  (rr3 + nyNaW1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) csz2 p3 rr3 u3 + (rr3 - degW ew 3) + p3) +
  (rr4 + nyNaW1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) csz2 p4 rr4 u4 + (rr4 - degW ew 4) + p4)

private def nyRy5E (ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 : Nat) : Nat :=
  (if canY5U bm u0 then min nY5 (rr0 - degW ew 0) else 0) +
  (if canY5U bm u1 then min nY5 (rr1 - degW ew 1) else 0) +
  (if canY5U bm u2 then min nY5 (rr2 - degW ew 2) else 0) +
  (if canY5U bm u3 then min nY5 (rr3 - degW ew 3) else 0) +
  (if canY5U bm u4 then min nY5 (rr4 - degW ew 4) else 0)

private def nyCovE (m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 : Nat) : Nat :=
  covBaseNy m0 m1 m2 bm
    ((rr0 - degW ew 0) + (if rr0 == 5 then p0 else 0))
    ((rr1 - degW ew 1) + (if rr1 == 5 then p1 else 0))
    ((rr2 - degW ew 2) + (if rr2 == 5 then p2 else 0))
    ((rr3 - degW ew 3) + (if rr3 == 5 then p3 else 0))
    ((rr4 - degW ew 4) + (if rr4 == 5 then p4 else 0)) u0 u1 u2 u3 u4

private def nySumMtE (m0 m1 m2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 : Nat) : Nat :=
  min (4 - p0) ((11 - rr0 - qdW m0 m1 m2 0 - pop3 u0 - tdW m0 m1 m2 0 - p0) / 2) +
  min (4 - p1) ((11 - rr1 - qdW m0 m1 m2 1 - pop3 u1 - tdW m0 m1 m2 1 - p1) / 2) +
  min (4 - p2) ((11 - rr2 - qdW m0 m1 m2 2 - pop3 u2 - tdW m0 m1 m2 2 - p2) / 2) +
  min (4 - p3) ((11 - rr3 - 2 - qdW m0 m1 m2 3 - pop3 u3 - tdW m0 m1 m2 3 - p3) / 2) +
  min (4 - p4) ((11 - rr4 - 2 - qdW m0 m1 m2 4 - pop3 u4 - tdW m0 m1 m2 4 - p4) / 2)

private def nySpE (m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4 : Nat) : Nat :=
  let nd := 4 * nY5 - nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4
  let P := p0 + p1 + p2 + p3 + p4
  15 + (rr0 + nyNaW0 (qdW m0 m1 m2 0) (buW m0 m1 m2 0) (mf0W bm 0) csz2 p0 rr0 u0 + (rr0 - degW ew 0) + p0) +
    (rr1 + nyNaW0 (qdW m0 m1 m2 1) (buW m0 m1 m2 1) (mf0W bm 1) csz2 p1 rr1 u1 + (rr1 - degW ew 1) + p1) +
    (rr2 + nyNaW0 (qdW m0 m1 m2 2) (buW m0 m1 m2 2) (mf0W bm 2) csz2 p2 rr2 u2 + (rr2 - degW ew 2) + p2) +
    (rr3 + nyNaW1 (qdW m0 m1 m2 3) (buW m0 m1 m2 3) csz2 p3 rr3 u3 + (rr3 - degW ew 3) + p3) +
    (rr4 + nyNaW1 (qdW m0 m1 m2 4) (buW m0 m1 m2 4) csz2 p4 rr4 u4 + (rr4 - degW ew 4) + p4) + 2 * nd +
    (max (P + 2 * eAY) ((if bm == 0 then 2 else 4) * nY5 + 2 * ((nd + 2) / 3) + nd) - P)

private def nyMRE (m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4 : Nat) : Nat :=
  let sp := nySpE m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4
  let P := p0 + p1 + p2 + p3 + p4
  min (min 12 ((120 - sp) / 6) - 3 - pop3 csz2)
    (min ((24 - P - 2 * eAY + nySumMtE m0 m1 m2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4) / 3) 12)

private def nyRuE (m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 rr0 rr1 rr2 rr3 rr4 : Nat) : Nat :=
  let nd := 4 * nY5 - nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4
  39 + nyCovE m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 +
    (rr0 + pop3 u0 + max (mf0W bm 0) p0 + (rr0 - degW ew 0)) +
    (rr1 + pop3 u1 + max (mf0W bm 1) p1 + (rr1 - degW ew 1)) +
    (rr2 + pop3 u2 + max (mf0W bm 2) p2 + (rr2 - degW ew 2)) +
    (rr3 + pop3 u3 + p3 + (rr3 - degW ew 3)) +
    (rr4 + pop3 u4 + p4 + (rr4 - degW ew 4)) + 2 * nd

private def nySAE (m0 m1 m2 ew p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 : Nat) : Nat :=
  sANy (buW m0 m1 m2 0) (buW m0 m1 m2 1) (buW m0 m1 m2 2) (buW m0 m1 m2 3) (buW m0 m1 m2 4) u0 u1 u2 u3 u4
    (min (capW (tdW m0 m1 m2 0) 0 (qdW m0 m1 m2 0) - rr0 - 1 - p0) (6 - ((rr0 - degW ew 0) + p0)))
    (min (capW (tdW m0 m1 m2 1) 0 (qdW m0 m1 m2 1) - rr1 - 1 - p1) (6 - ((rr1 - degW ew 1) + p1)))
    (min (capW (tdW m0 m1 m2 2) 0 (qdW m0 m1 m2 2) - rr2 - 1 - p2) (6 - ((rr2 - degW ew 2) + p2)))
    (min (capW (tdW m0 m1 m2 3) 1 (qdW m0 m1 m2 3) - rr3 - p3) (6 - ((rr3 - degW ew 3) + p3)))
    (min (capW (tdW m0 m1 m2 4) 1 (qdW m0 m1 m2 4) - rr4 - p4) (6 - ((rr4 - degW ew 4) + p4)))

private def NyGlobH (m0 m1 m2 ew bm p0 p1 p2 p3 p4 csz2 u0 u1 u2 u3 u4 nY5 eAY t2Sum c2Ex rr0 rr1 rr2 rr3 rr4 : Nat) : Prop :=
  4 * nY5 - nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 ≤ nY5 * (6 - nY5) ∧
  nyCovE m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 ≤ 18 - 2 * nY5 ∧
  nySpE m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4 ≤ 72 ∧
  nyRuE m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 rr0 rr1 rr2 rr3 rr4 ≤ 100 ∧
  ((rr0 - degW ew 0) + (rr1 - degW ew 1) + (rr2 - degW ew 2) + (rr3 - degW ew 3) + (rr4 - degW ew 4)) +
    2 * (4 * nY5 - nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4) +
    ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2) + t2Sum) +
    max (nyCovE m0 m1 m2 ew bm p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4)
        ((3 - pop5 m0) + (3 - pop5 m1) + (3 - pop5 m2) + t2Sum) ≤
    12 + (p0 + p1 + p2 + p3 + p4) + 2 * eAY ∧
  4 ≤ nyMRE m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4 ∧
  c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + c2Ex +
    (4 * nY5 - nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4) + eAY +
    tbl4Ny (p0 + p1 + p2 + p3 + p4) eAY (nyMRE m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4) ≤ 15 ∧
  max ((p0 + p1 + p2 + p3 + p4) + 2 * eAY)
      ((if bm == 0 then 2 else 4) * nY5 + 2 * ((4 * nY5 - nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 + 2) / 3) +
       (4 * nY5 - nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4)) ≤
    (p0 + p1 + p2 + p3 + p4) + 2 * eAY + nySAE m0 m1 m2 ew p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4 +
    2 * (15 - (c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + c2Ex +
      (4 * nY5 - nyRy5E ew bm nY5 u0 u1 u2 u3 u4 rr0 rr1 rr2 rr3 rr4) + eAY +
      tbl4Ny (p0 + p1 + p2 + p3 + p4) eAY (nyMRE m0 m1 m2 ew bm csz2 p0 p1 p2 p3 p4 u0 u1 u2 u3 u4 nY5 eAY rr0 rr1 rr2 rr3 rr4)))

private def covers5 (em m : Nat) : Bool :=
  (!bit em 0 || bit m 0 || bit m 1) &&
  (!bit em 1 || bit m 0 || bit m 2) &&
  (!bit em 2 || bit m 0 || bit m 3) &&
  (!bit em 3 || bit m 0 || bit m 4) &&
  (!bit em 4 || bit m 1 || bit m 2) &&
  (!bit em 5 || bit m 1 || bit m 3) &&
  (!bit em 6 || bit m 1 || bit m 4) &&
  (!bit em 7 || bit m 2 || bit m 3) &&
  (!bit em 8 || bit m 2 || bit m 4)

private def checkTbl4P (eAY : Nat) : Bool :=
  allUp 16 0 fun P =>
    allUp 9 4 fun mR =>
      let t := tbl4Ny P eAY mR
      if Nat.ble t 15 then
        Nat.ble (120 - 10 * eAY) (6 * mR + 4 * t + 5 * P) &&
        Nat.ble (48 - 4 * eAY) (3 * mR + t + 2 * P)
      else true

private def Tbl4POk : Prop := checkTbl4P 1 = true ∧ checkTbl4P 2 = true ∧ checkTbl4P 3 = true


end A0Ny23Decide

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open E19QuadTight E19H4Absorb7Pd9

def H1 : Prop := A0Ny23Decide.G1 ∧ A0Ny23Decide.G2
def H2 : Prop := A0Ny23Decide.G3 ∧ A0Ny23Decide.G4
def H3 : Prop := A0Ny23Decide.DpNyOk ∧ A0Ny23Decide.TriplesOk ∧ A0Ny23Decide.Tbl4POk
def H4 : Prop := A0Ny23Decide.DpNyOk → A0Ny23Decide.TriplesOk → A0Ny23Decide.Tbl4POk → ∀ (L M : S), QuadFrame L → QuadCore L M → ∀ (c : Paint M 7), Proper c → (∀ i : I, 1 ≤ csz c i) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) → ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) → ∀ x : V, rdeg M A x = 6 → ac A x = 3 → td M x = 0 → 2 ≤ (a0_Y5 M c A x).card → (a0_Y5 M c A x).card ≤ 3 → ∃ t : Nat × Nat × Nat, (t ∈ A0Ny23Decide.triples1 ∨ t ∈ A0Ny23Decide.triples2 ∨ t ∈ A0Ny23Decide.triples3 ∨ t ∈ A0Ny23Decide.triples4) ∧ A0Ny23Decide.checkTripleNy t.1 t.2.1 t.2.2 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L M hL hM _ _ c hc _ hpos hr6 A hA hmin x hrx hac htd hY5_2 hY5_3
  obtain ⟨t, ht, htrue⟩ := h4 h3.1 h3.2.1 h3.2.2 L M hL hM c hc hpos hr6 A hA hmin x hrx hac htd hY5_2 hY5_3
  rcases ht with h | h | h | h
  · have hf := List.all_eq_true.mp h1.1 t h; simp [htrue] at hf
  · have hf := List.all_eq_true.mp h1.2 t h; simp [htrue] at hf
  · have hf := List.all_eq_true.mp h2.1 t h; simp [htrue] at hf
  · have hf := List.all_eq_true.mp h2.2 t h; simp [htrue] at hf

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
