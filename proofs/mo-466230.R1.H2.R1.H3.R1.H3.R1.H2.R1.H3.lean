import OMAReductions.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Direct kernel-verified proof of the finite-range rational inequality H3 for
-- 30004 <= N < 200000 with N % 6 = 4, using:
-- 1. Exact rational Taylor bounds for exp(sqrt k) (k = 106..149) pinning Q = floor((log N)^2).
-- 2. Exact multiplicative decomposition of squarefree q <= Q as d * m with d | 6 and gcd(m, 6) = 1.
-- 3. Pure-Nat primorial-tree gcd verifier (scale S = 10^7) over primes p <= 317 plus cofactor
--    upper bounds for primes p > 317, verified purely by kernel decide +kernel
--    (zero native_decide, zero sorry, standard 3 axioms only).

namespace OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3

open Finset Real
open scoped Classical

/-! ### Part 1: Pure-Nat primorial-tree definitions -/

def S : Nat := 10000000
theorem Spos : 0 < S := by decide

def P317 : Nat := 3226897773450137193911904175718720013777149602095260626984493735702502061642772863182824555873946778267921912604858040047399996095
def P148 : Nat := 1669107775099865011251538855274990009561055775533405515
def f0Hi : Nat := 23856015
def fmBig1 : Nat := 10060791
def fmBig2 : Nat := 10121951
def feBig1 : Nat := 10030396
def feBig2 : Nat := 10060883
def primes317 : List Nat := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]
def p148 : List Nat := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]
def p5List : List Nat := [7, 11, 13, 17, 19, 23, 29]
def p7List : List Nat := [11, 13, 17, 19]
def mAll : List Nat := [5, 7, 11, 13, 17, 19, 23, 29, 31, 35, 37, 41, 43, 47, 53, 55, 59, 61, 65, 67, 71, 73, 77, 79, 83, 85, 89, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119, 127, 131, 133, 137, 139, 143, 145]
def threshL : List Nat := [29602, 31072, 32607, 34211, 35885, 37633, 39458, 41363, 43350, 45424, 47587, 49844, 52197, 54650, 57208, 59874, 62652, 65547, 68564, 71706, 74979, 78388, 81937, 85632, 89478, 93481, 97648, 101983, 106493, 111184, 116064, 121139, 126416, 131903, 137607, 143536, 149698, 156101, 162754, 169667, 176848, 184306, 192052, 200096]
def threshU : List Nat := [29603, 31073, 32608, 34212, 35886, 37634, 39459, 41364, 43351, 45425, 47588, 49845, 52198, 54651, 57209, 59875, 62653, 65548, 68565, 71707, 74980, 78389, 81938, 85633, 89479, 93482, 97649, 101984, 106494, 111185, 116065, 121140, 126417, 131904, 137608, 143537, 149699, 156102, 162755, 169668, 176849, 184307, 192053, 200097]
def cBaseTable : List Nat := [2070999453684, 2089696262787, 2108772745128, 2127473332467, 2165546576690, 2178768664883, 2197993864436, 2216856922832, 2206509772472, 2230034047925, 2249022610280, 2268011172635, 2285856368798, 2308173612341, 2327178096980, 2346182581619, 2364083769384, 2377661895708, 2396603124504, 2415544353300, 2434485582096, 2453105917452, 2472044619528, 2485844670588, 2519768091490, 2538494003275, 2557528372300, 2579469737620, 2597527487416, 2616574368640, 2635621249864, 2654371325383, 2649959155906, 2668532327467, 2687395890220, 2701596837337, 2719482448586, 2740602709853, 2759435097224, 2781757486985, 2799702195968, 2818550820476, 2837399444984]

def isSqf (m : Nat) : Bool := (List.range' 2 13).all (fun d => m % (d * d) != 0)

def s23 (m : Nat) : Nat :=
  let m := if m % 65536 == 0 then m / 65536 else m
  let m := if m % 256 == 0 then m / 256 else m
  let m := if m % 16 == 0 then m / 16 else m
  let m := if m % 4 == 0 then m / 4 else m
  let m := if m % 2 == 0 then m / 2 else m
  let m := if m % 6561 == 0 then m / 6561 else m
  let m := if m % 81 == 0 then m / 81 else m
  let m := if m % 9 == 0 then m / 9 else m
  if m % 3 == 0 then m / 3 else m

def stripG : Nat → Nat → Nat → Nat
  | 0, c, _ => c
  | k + 1, c, g =>
    let d := Nat.gcd c g
    if d == 1 then c else stripG k (c / d) g

def wbNat (Q m : Nat) : Nat :=
  let qD := 987 * Q
  (qD - 100 * m) +
    (if 2 * m ≤ Q then qD - 200 * m else 0) +
    (if 3 * m ≤ Q then 2 * (qD - 300 * m) else 0) +
    (if 6 * m ≤ Q then 2 * (qD - 600 * m) else 0)

def wcInt (Q m : Nat) : Int :=
  let pm : Int := 50 * (m : Int)
  pm - (if 2 * m ≤ Q then 2 * pm else 0) -
    (if 3 * m ≤ Q then 3 * pm else 0) +
    (if 6 * m ≤ Q then 6 * pm else 0)

def abLo (p : Nat) : Int := (-4 * (S : Int)) / ((p - 2 : Int) ^ 2)
def abHi (p : Nat) : Int := abLo p + 1
def deltaLo (p : Nat) : Nat := (p * S) / ((p - 2) ^ 2)
def deltaHi (p : Nat) : Nat := (p * S + (p - 2) ^ 2 - 1) / ((p - 2) ^ 2)

-- Unrolled cNLo and c2Lo (zero List.foldl / List.contains overhead!)
def cNLo (Q p : Nat) : Nat :=
  let v0 : Int := (wbNat Q p : Int) * (S : Int)
  let v : Int :=
    match p with
    | 5 => v0
        + (if 35 ≤ Q then (wbNat Q 35 : Int) * abLo 7 else 0)
        + (if 55 ≤ Q then (wbNat Q 55 : Int) * abLo 11 else 0)
        + (if 65 ≤ Q then (wbNat Q 65 : Int) * abLo 13 else 0)
        + (if 85 ≤ Q then (wbNat Q 85 : Int) * abLo 17 else 0)
        + (if 95 ≤ Q then (wbNat Q 95 : Int) * abLo 19 else 0)
        + (if 115 ≤ Q then (wbNat Q 115 : Int) * abLo 23 else 0)
        + (if 145 ≤ Q then (wbNat Q 145 : Int) * abLo 29 else 0)
    | 7 => v0
        + (if 35 ≤ Q then (wbNat Q 35 : Int) * abLo 5 else 0)
        + (if 77 ≤ Q then (wbNat Q 77 : Int) * abLo 11 else 0)
        + (if 91 ≤ Q then (wbNat Q 91 : Int) * abLo 13 else 0)
        + (if 119 ≤ Q then (wbNat Q 119 : Int) * abLo 17 else 0)
        + (if 133 ≤ Q then (wbNat Q 133 : Int) * abLo 19 else 0)
    | 11 => v0
        + (if 55 ≤ Q then (wbNat Q 55 : Int) * abLo 5 else 0)
        + (if 77 ≤ Q then (wbNat Q 77 : Int) * abLo 7 else 0)
        + (if 143 ≤ Q then (wbNat Q 143 : Int) * abLo 13 else 0)
    | 13 => v0
        + (if 65 ≤ Q then (wbNat Q 65 : Int) * abLo 5 else 0)
        + (if 91 ≤ Q then (wbNat Q 91 : Int) * abLo 7 else 0)
        + (if 143 ≤ Q then (wbNat Q 143 : Int) * abLo 11 else 0)
    | 17 => v0
        + (if 85 ≤ Q then (wbNat Q 85 : Int) * abLo 5 else 0)
        + (if 119 ≤ Q then (wbNat Q 119 : Int) * abLo 7 else 0)
    | 19 => v0
        + (if 95 ≤ Q then (wbNat Q 95 : Int) * abLo 5 else 0)
        + (if 133 ≤ Q then (wbNat Q 133 : Int) * abLo 7 else 0)
    | 23 => v0
        + (if 115 ≤ Q then (wbNat Q 115 : Int) * abLo 5 else 0)
    | 29 => v0
        + (if 145 ≤ Q then (wbNat Q 145 : Int) * abLo 5 else 0)
    | _ => v0
  v.toNat

def addW (w : Int) (q : Nat) : Int := if 0 ≤ w then w * abLo q else w * abHi q

def c2Lo (Q p : Nat) : Int :=
  let v0 : Int := wcInt Q p * (S : Int)
  match p with
  | 5 => v0
      + (if 35 ≤ Q then addW (wcInt Q 35) 7 else 0)
      + (if 55 ≤ Q then addW (wcInt Q 55) 11 else 0)
      + (if 65 ≤ Q then addW (wcInt Q 65) 13 else 0)
      + (if 85 ≤ Q then addW (wcInt Q 85) 17 else 0)
      + (if 95 ≤ Q then addW (wcInt Q 95) 19 else 0)
      + (if 115 ≤ Q then addW (wcInt Q 115) 23 else 0)
      + (if 145 ≤ Q then addW (wcInt Q 145) 29 else 0)
  | 7 => v0
      + (if 35 ≤ Q then addW (wcInt Q 35) 5 else 0)
      + (if 77 ≤ Q then addW (wcInt Q 77) 11 else 0)
      + (if 91 ≤ Q then addW (wcInt Q 91) 13 else 0)
      + (if 119 ≤ Q then addW (wcInt Q 119) 17 else 0)
      + (if 133 ≤ Q then addW (wcInt Q 133) 19 else 0)
  | 11 => v0
      + (if 55 ≤ Q then addW (wcInt Q 55) 5 else 0)
      + (if 77 ≤ Q then addW (wcInt Q 77) 7 else 0)
      + (if 143 ≤ Q then addW (wcInt Q 143) 13 else 0)
  | 13 => v0
      + (if 65 ≤ Q then addW (wcInt Q 65) 5 else 0)
      + (if 91 ≤ Q then addW (wcInt Q 91) 7 else 0)
      + (if 143 ≤ Q then addW (wcInt Q 143) 11 else 0)
  | 17 => v0
      + (if 85 ≤ Q then addW (wcInt Q 85) 5 else 0)
      + (if 119 ≤ Q then addW (wcInt Q 119) 7 else 0)
  | 19 => v0
      + (if 95 ≤ Q then addW (wcInt Q 95) 5 else 0)
      + (if 133 ≤ Q then addW (wcInt Q 133) 7 else 0)
  | 23 => v0
      + (if 115 ≤ Q then addW (wcInt Q 115) 5 else 0)
  | 29 => v0
      + (if 145 ≤ Q then addW (wcInt Q 145) 5 else 0)
  | _ => v0

def dNVal (Q p : Nat) : Nat :=
  if p > 29 then wbNat Q p * deltaLo p
  else (cNLo Q p * deltaLo p) / S

def d2PosVal (Q p : Nat) : Nat :=
  if p > 29 then
    let w := wcInt Q p
    if 0 ≤ w then w.toNat * deltaLo p else 0
  else
    let lo := c2Lo Q p
    if 0 ≤ lo then (lo.toNat * deltaLo p) / S else 0

def d2NegVal (Q p : Nat) : Nat :=
  if p > 29 then
    let w := wcInt Q p
    if 0 ≤ w then 0 else (-w).toNat * deltaHi p
  else
    let lo := c2Lo Q p
    if 0 ≤ lo then 0 else ((-lo).toNat * deltaHi p + S - 1) / S

def dpNVal (Q a b : Nat) : Nat :=
  if a * b ≤ Q then (wbNat Q (a * b) * deltaLo a * deltaLo b) / S else 0

def dp2PosVal (Q a b : Nat) : Nat :=
  if a * b ≤ Q then
    let w := wcInt Q (a * b)
    if 0 ≤ w then (w.toNat * deltaLo a * deltaLo b) / S else 0
  else 0

def dp2NegVal (Q a b : Nat) : Nat :=
  if a * b ≤ Q then
    let w := wcInt Q (a * b)
    if 0 ≤ w then 0 else ((-w).toNat * deltaHi a * deltaHi b + S - 1) / S
  else 0

def mulMid_0 (g f : Nat) : Nat :=
  if Nat.gcd g 1078282205 == 1 then f else
  let f := (
    if Nat.gcd g 5005 == 1 then f else
    let f := (
      if Nat.gcd g 35 == 1 then f else
      let f := (
        if Nat.gcd g 5 == 1 then f else (f * 30000000 + 9999999) / 10000000
      )
      if Nat.gcd g 7 == 1 then f else (f * 16666667 + 9999999) / 10000000
    )
    if Nat.gcd g 143 == 1 then f else
    let f := (
      if Nat.gcd g 11 == 1 then f else (f * 12857143 + 9999999) / 10000000
    )
    if Nat.gcd g 13 == 1 then f else (f * 12222223 + 9999999) / 10000000
  )
  if Nat.gcd g 215441 == 1 then f else
  let f := (
    if Nat.gcd g 323 == 1 then f else
    let f := (
      if Nat.gcd g 17 == 1 then f else (f * 11538462 + 9999999) / 10000000
    )
    if Nat.gcd g 19 == 1 then f else (f * 11333334 + 9999999) / 10000000
  )
  if Nat.gcd g 667 == 1 then f else
  let f := (
    if Nat.gcd g 23 == 1 then f else (f * 11052632 + 9999999) / 10000000
  )
  if Nat.gcd g 29 == 1 then f else (f * 10800000 + 9999999) / 10000000
def mulMid_1 (g f : Nat) : Nat :=
  if Nat.gcd g 18128893780549 == 1 then f else
  let f := (
    if Nat.gcd g 2022161 == 1 then f else
    let f := (
      if Nat.gcd g 1147 == 1 then f else
      let f := (
        if Nat.gcd g 31 == 1 then f else (f * 10740741 + 9999999) / 10000000
      )
      if Nat.gcd g 37 == 1 then f else (f * 10606061 + 9999999) / 10000000
    )
    if Nat.gcd g 1763 == 1 then f else
    let f := (
      if Nat.gcd g 41 == 1 then f else (f * 10540541 + 9999999) / 10000000
    )
    if Nat.gcd g 43 == 1 then f else (f * 10512821 + 9999999) / 10000000
  )
  if Nat.gcd g 8965109 == 1 then f else
  let f := (
    if Nat.gcd g 2491 == 1 then f else
    let f := (
      if Nat.gcd g 47 == 1 then f else (f * 10465117 + 9999999) / 10000000
    )
    if Nat.gcd g 53 == 1 then f else (f * 10408164 + 9999999) / 10000000
  )
  if Nat.gcd g 3599 == 1 then f else
  let f := (
    if Nat.gcd g 59 == 1 then f else (f * 10363637 + 9999999) / 10000000
  )
  if Nat.gcd g 61 == 1 then f else (f * 10350878 + 9999999) / 10000000
def mulMid_2 (g f : Nat) : Nat :=
  if Nat.gcd g 1985383050388741 == 1 then f else
  let f := (
    if Nat.gcd g 27433619 == 1 then f else
    let f := (
      if Nat.gcd g 4757 == 1 then f else
      let f := (
        if Nat.gcd g 67 == 1 then f else (f * 10317461 + 9999999) / 10000000
      )
      if Nat.gcd g 71 == 1 then f else (f * 10298508 + 9999999) / 10000000
    )
    if Nat.gcd g 5767 == 1 then f else
    let f := (
      if Nat.gcd g 73 == 1 then f else (f * 10289856 + 9999999) / 10000000
    )
    if Nat.gcd g 79 == 1 then f else (f * 10266667 + 9999999) / 10000000
  )
  if Nat.gcd g 72370439 == 1 then f else
  let f := (
    if Nat.gcd g 7387 == 1 then f else
    let f := (
      if Nat.gcd g 83 == 1 then f else (f * 10253165 + 9999999) / 10000000
    )
    if Nat.gcd g 89 == 1 then f else (f * 10235295 + 9999999) / 10000000
  )
  if Nat.gcd g 9797 == 1 then f else
  let f := (
    if Nat.gcd g 97 == 1 then f else (f * 10215054 + 9999999) / 10000000
  )
  if Nat.gcd g 101 == 1 then f else (f * 10206186 + 9999999) / 10000000
def mulMid_3 (g f : Nat) : Nat :=
  if Nat.gcd g 43006720635977887 == 1 then f else
  let f := (
    if Nat.gcd g 135745657 == 1 then f else
    let f := (
      if Nat.gcd g 11021 == 1 then f else
      let f := (
        if Nat.gcd g 103 == 1 then f else (f * 10202021 + 9999999) / 10000000
      )
      if Nat.gcd g 107 == 1 then f else (f * 10194175 + 9999999) / 10000000
    )
    if Nat.gcd g 12317 == 1 then f else
    let f := (
      if Nat.gcd g 109 == 1 then f else (f * 10190477 + 9999999) / 10000000
    )
    if Nat.gcd g 113 == 1 then f else (f * 10183487 + 9999999) / 10000000
  )
  if Nat.gcd g 316818391 == 1 then f else
  let f := (
    if Nat.gcd g 16637 == 1 then f else
    let f := (
      if Nat.gcd g 127 == 1 then f else (f * 10162602 + 9999999) / 10000000
    )
    if Nat.gcd g 131 == 1 then f else (f * 10157481 + 9999999) / 10000000
  )
  if Nat.gcd g 19043 == 1 then f else
  let f := (
    if Nat.gcd g 137 == 1 then f else (f * 10150376 + 9999999) / 10000000
  )
  if Nat.gcd g 139 == 1 then f else (f * 10148149 + 9999999) / 10000000
def mulMid_4 (g f : Nat) : Nat :=
  if Nat.gcd g 538945254996352681 == 1 then f else
  let f := (
    if Nat.gcd g 575771909 == 1 then f else
    let f := (
      if Nat.gcd g 22499 == 1 then f else
      let f := (
        if Nat.gcd g 149 == 1 then f else (f * 10137932 + 9999999) / 10000000
      )
      if Nat.gcd g 151 == 1 then f else (f * 10136055 + 9999999) / 10000000
    )
    if Nat.gcd g 25591 == 1 then f else
    let f := (
      if Nat.gcd g 157 == 1 then f else (f * 10130719 + 9999999) / 10000000
    )
    if Nat.gcd g 163 == 1 then f else (f * 10125787 + 9999999) / 10000000
  )
  if Nat.gcd g 936039509 == 1 then f else
  let f := (
    if Nat.gcd g 28891 == 1 then f else
    let f := (
      if Nat.gcd g 167 == 1 then f else (f * 10122700 + 9999999) / 10000000
    )
    if Nat.gcd g 173 == 1 then f else (f * 10118344 + 9999999) / 10000000
  )
  if Nat.gcd g 32399 == 1 then f else
  let f := (
    if Nat.gcd g 179 == 1 then f else (f * 10114286 + 9999999) / 10000000
  )
  if Nat.gcd g 181 == 1 then f else (f * 10112995 + 9999999) / 10000000
def mulMid_5 (g f : Nat) : Nat :=
  if Nat.gcd g 3534749459194562711 == 1 then f else
  let f := (
    if Nat.gcd g 1445140189 == 1 then f else
    let f := (
      if Nat.gcd g 36863 == 1 then f else
      let f := (
        if Nat.gcd g 191 == 1 then f else (f * 10106952 + 9999999) / 10000000
      )
      if Nat.gcd g 193 == 1 then f else (f * 10105821 + 9999999) / 10000000
    )
    if Nat.gcd g 39203 == 1 then f else
    let f := (
      if Nat.gcd g 197 == 1 then f else (f * 10103627 + 9999999) / 10000000
    )
    if Nat.gcd g 199 == 1 then f else (f * 10102565 + 9999999) / 10000000
  )
  if Nat.gcd g 2445956099 == 1 then f else
  let f := (
    if Nat.gcd g 47053 == 1 then f else
    let f := (
      if Nat.gcd g 211 == 1 then f else (f * 10096619 + 9999999) / 10000000
    )
    if Nat.gcd g 223 == 1 then f else (f * 10091325 + 9999999) / 10000000
  )
  if Nat.gcd g 51983 == 1 then f else
  let f := (
    if Nat.gcd g 227 == 1 then f else (f * 10089687 + 9999999) / 10000000
  )
  if Nat.gcd g 229 == 1 then f else (f * 10088889 + 9999999) / 10000000
def mulMid_6 (g f : Nat) : Nat :=
  if Nat.gcd g 16597972042436927953 == 1 then f else
  let f := (
    if Nat.gcd g 3368562317 == 1 then f else
    let f := (
      if Nat.gcd g 55687 == 1 then f else
      let f := (
        if Nat.gcd g 233 == 1 then f else (f * 10087337 + 9999999) / 10000000
      )
      if Nat.gcd g 239 == 1 then f else (f * 10085107 + 9999999) / 10000000
    )
    if Nat.gcd g 60491 == 1 then f else
    let f := (
      if Nat.gcd g 241 == 1 then f else (f * 10084389 + 9999999) / 10000000
    )
    if Nat.gcd g 251 == 1 then f else (f * 10080972 + 9999999) / 10000000
  )
  if Nat.gcd g 4927316309 == 1 then f else
  let f := (
    if Nat.gcd g 67591 == 1 then f else
    let f := (
      if Nat.gcd g 257 == 1 then f else (f * 10079052 + 9999999) / 10000000
    )
    if Nat.gcd g 263 == 1 then f else (f * 10077221 + 9999999) / 10000000
  )
  if Nat.gcd g 72899 == 1 then f else
  let f := (
    if Nat.gcd g 269 == 1 then f else (f * 10075472 + 9999999) / 10000000
  )
  if Nat.gcd g 271 == 1 then f else (f * 10074907 + 9999999) / 10000000
def mulMid_7 (g f : Nat) : Nat :=
  if Nat.gcd g 61142403828089875651 == 1 then f else
  let f := (
    if Nat.gcd g 6454166203 == 1 then f else
    let f := (
      if Nat.gcd g 77837 == 1 then f else
      let f := (
        if Nat.gcd g 277 == 1 then f else (f * 10073261 + 9999999) / 10000000
      )
      if Nat.gcd g 281 == 1 then f else (f * 10072203 + 9999999) / 10000000
    )
    if Nat.gcd g 82919 == 1 then f else
    let f := (
      if Nat.gcd g 283 == 1 then f else (f * 10071685 + 9999999) / 10000000
    )
    if Nat.gcd g 293 == 1 then f else (f * 10069205 + 9999999) / 10000000
  )
  if Nat.gcd g 9473323417 == 1 then f else
  let f := (
    if Nat.gcd g 95477 == 1 then f else
    let f := (
      if Nat.gcd g 307 == 1 then f else (f * 10066007 + 9999999) / 10000000
    )
    if Nat.gcd g 311 == 1 then f else (f * 10065147 + 9999999) / 10000000
  )
  if Nat.gcd g 99221 == 1 then f else
  let f := (
    if Nat.gcd g 313 == 1 then f else (f * 10064725 + 9999999) / 10000000
  )
  if Nat.gcd g 317 == 1 then f else (f * 10063898 + 9999999) / 10000000
def mulMid (g f0 : Nat) : Nat :=
  let f := f0
  let f := if Nat.gcd g 1078282205 == 1 then f else mulMid_0 g f
  let f := if Nat.gcd g 18128893780549 == 1 then f else mulMid_1 g f
  let f := if Nat.gcd g 1985383050388741 == 1 then f else mulMid_2 g f
  let f := if Nat.gcd g 43006720635977887 == 1 then f else mulMid_3 g f
  let f := if Nat.gcd g 538945254996352681 == 1 then f else mulMid_4 g f
  let f := if Nat.gcd g 3534749459194562711 == 1 then f else mulMid_5 g f
  let f := if Nat.gcd g 16597972042436927953 == 1 then f else mulMid_6 g f
  let f := if Nat.gcd g 61142403828089875651 == 1 then f else mulMid_7 g f
  f
def mulEnd_0 (g f : Nat) : Nat :=
  if Nat.gcd g 1078282205 == 1 then f else
  let f := (
    if Nat.gcd g 5005 == 1 then f else
    let f := (
      if Nat.gcd g 35 == 1 then f else
      let f := (
        if Nat.gcd g 5 == 1 then f else (f * 20000000 + 9999999) / 10000000
      )
      if Nat.gcd g 7 == 1 then f else (f * 13333334 + 9999999) / 10000000
    )
    if Nat.gcd g 143 == 1 then f else
    let f := (
      if Nat.gcd g 11 == 1 then f else (f * 11428572 + 9999999) / 10000000
    )
    if Nat.gcd g 13 == 1 then f else (f * 11111112 + 9999999) / 10000000
  )
  if Nat.gcd g 215441 == 1 then f else
  let f := (
    if Nat.gcd g 323 == 1 then f else
    let f := (
      if Nat.gcd g 17 == 1 then f else (f * 10769231 + 9999999) / 10000000
    )
    if Nat.gcd g 19 == 1 then f else (f * 10666667 + 9999999) / 10000000
  )
  if Nat.gcd g 667 == 1 then f else
  let f := (
    if Nat.gcd g 23 == 1 then f else (f * 10526316 + 9999999) / 10000000
  )
  if Nat.gcd g 29 == 1 then f else (f * 10400000 + 9999999) / 10000000
def mulEnd_1 (g f : Nat) : Nat :=
  if Nat.gcd g 18128893780549 == 1 then f else
  let f := (
    if Nat.gcd g 2022161 == 1 then f else
    let f := (
      if Nat.gcd g 1147 == 1 then f else
      let f := (
        if Nat.gcd g 31 == 1 then f else (f * 10370371 + 9999999) / 10000000
      )
      if Nat.gcd g 37 == 1 then f else (f * 10303031 + 9999999) / 10000000
    )
    if Nat.gcd g 1763 == 1 then f else
    let f := (
      if Nat.gcd g 41 == 1 then f else (f * 10270271 + 9999999) / 10000000
    )
    if Nat.gcd g 43 == 1 then f else (f * 10256411 + 9999999) / 10000000
  )
  if Nat.gcd g 8965109 == 1 then f else
  let f := (
    if Nat.gcd g 2491 == 1 then f else
    let f := (
      if Nat.gcd g 47 == 1 then f else (f * 10232559 + 9999999) / 10000000
    )
    if Nat.gcd g 53 == 1 then f else (f * 10204082 + 9999999) / 10000000
  )
  if Nat.gcd g 3599 == 1 then f else
  let f := (
    if Nat.gcd g 59 == 1 then f else (f * 10181819 + 9999999) / 10000000
  )
  if Nat.gcd g 61 == 1 then f else (f * 10175439 + 9999999) / 10000000
def mulEnd_2 (g f : Nat) : Nat :=
  if Nat.gcd g 1985383050388741 == 1 then f else
  let f := (
    if Nat.gcd g 27433619 == 1 then f else
    let f := (
      if Nat.gcd g 4757 == 1 then f else
      let f := (
        if Nat.gcd g 67 == 1 then f else (f * 10158731 + 9999999) / 10000000
      )
      if Nat.gcd g 71 == 1 then f else (f * 10149254 + 9999999) / 10000000
    )
    if Nat.gcd g 5767 == 1 then f else
    let f := (
      if Nat.gcd g 73 == 1 then f else (f * 10144928 + 9999999) / 10000000
    )
    if Nat.gcd g 79 == 1 then f else (f * 10133334 + 9999999) / 10000000
  )
  if Nat.gcd g 72370439 == 1 then f else
  let f := (
    if Nat.gcd g 7387 == 1 then f else
    let f := (
      if Nat.gcd g 83 == 1 then f else (f * 10126583 + 9999999) / 10000000
    )
    if Nat.gcd g 89 == 1 then f else (f * 10117648 + 9999999) / 10000000
  )
  if Nat.gcd g 9797 == 1 then f else
  let f := (
    if Nat.gcd g 97 == 1 then f else (f * 10107527 + 9999999) / 10000000
  )
  if Nat.gcd g 101 == 1 then f else (f * 10103093 + 9999999) / 10000000
def mulEnd_3 (g f : Nat) : Nat :=
  if Nat.gcd g 43006720635977887 == 1 then f else
  let f := (
    if Nat.gcd g 135745657 == 1 then f else
    let f := (
      if Nat.gcd g 11021 == 1 then f else
      let f := (
        if Nat.gcd g 103 == 1 then f else (f * 10101011 + 9999999) / 10000000
      )
      if Nat.gcd g 107 == 1 then f else (f * 10097088 + 9999999) / 10000000
    )
    if Nat.gcd g 12317 == 1 then f else
    let f := (
      if Nat.gcd g 109 == 1 then f else (f * 10095239 + 9999999) / 10000000
    )
    if Nat.gcd g 113 == 1 then f else (f * 10091744 + 9999999) / 10000000
  )
  if Nat.gcd g 316818391 == 1 then f else
  let f := (
    if Nat.gcd g 16637 == 1 then f else
    let f := (
      if Nat.gcd g 127 == 1 then f else (f * 10081301 + 9999999) / 10000000
    )
    if Nat.gcd g 131 == 1 then f else (f * 10078741 + 9999999) / 10000000
  )
  if Nat.gcd g 19043 == 1 then f else
  let f := (
    if Nat.gcd g 137 == 1 then f else (f * 10075188 + 9999999) / 10000000
  )
  if Nat.gcd g 139 == 1 then f else (f * 10074075 + 9999999) / 10000000
def mulEnd_4 (g f : Nat) : Nat :=
  if Nat.gcd g 538945254996352681 == 1 then f else
  let f := (
    if Nat.gcd g 575771909 == 1 then f else
    let f := (
      if Nat.gcd g 22499 == 1 then f else
      let f := (
        if Nat.gcd g 149 == 1 then f else (f * 10068966 + 9999999) / 10000000
      )
      if Nat.gcd g 151 == 1 then f else (f * 10068028 + 9999999) / 10000000
    )
    if Nat.gcd g 25591 == 1 then f else
    let f := (
      if Nat.gcd g 157 == 1 then f else (f * 10065360 + 9999999) / 10000000
    )
    if Nat.gcd g 163 == 1 then f else (f * 10062894 + 9999999) / 10000000
  )
  if Nat.gcd g 936039509 == 1 then f else
  let f := (
    if Nat.gcd g 28891 == 1 then f else
    let f := (
      if Nat.gcd g 167 == 1 then f else (f * 10061350 + 9999999) / 10000000
    )
    if Nat.gcd g 173 == 1 then f else (f * 10059172 + 9999999) / 10000000
  )
  if Nat.gcd g 32399 == 1 then f else
  let f := (
    if Nat.gcd g 179 == 1 then f else (f * 10057143 + 9999999) / 10000000
  )
  if Nat.gcd g 181 == 1 then f else (f * 10056498 + 9999999) / 10000000
def mulEnd_5 (g f : Nat) : Nat :=
  if Nat.gcd g 3534749459194562711 == 1 then f else
  let f := (
    if Nat.gcd g 1445140189 == 1 then f else
    let f := (
      if Nat.gcd g 36863 == 1 then f else
      let f := (
        if Nat.gcd g 191 == 1 then f else (f * 10053476 + 9999999) / 10000000
      )
      if Nat.gcd g 193 == 1 then f else (f * 10052911 + 9999999) / 10000000
    )
    if Nat.gcd g 39203 == 1 then f else
    let f := (
      if Nat.gcd g 197 == 1 then f else (f * 10051814 + 9999999) / 10000000
    )
    if Nat.gcd g 199 == 1 then f else (f * 10051283 + 9999999) / 10000000
  )
  if Nat.gcd g 2445956099 == 1 then f else
  let f := (
    if Nat.gcd g 47053 == 1 then f else
    let f := (
      if Nat.gcd g 211 == 1 then f else (f * 10048310 + 9999999) / 10000000
    )
    if Nat.gcd g 223 == 1 then f else (f * 10045663 + 9999999) / 10000000
  )
  if Nat.gcd g 51983 == 1 then f else
  let f := (
    if Nat.gcd g 227 == 1 then f else (f * 10044844 + 9999999) / 10000000
  )
  if Nat.gcd g 229 == 1 then f else (f * 10044445 + 9999999) / 10000000
def mulEnd_6 (g f : Nat) : Nat :=
  if Nat.gcd g 16597972042436927953 == 1 then f else
  let f := (
    if Nat.gcd g 3368562317 == 1 then f else
    let f := (
      if Nat.gcd g 55687 == 1 then f else
      let f := (
        if Nat.gcd g 233 == 1 then f else (f * 10043669 + 9999999) / 10000000
      )
      if Nat.gcd g 239 == 1 then f else (f * 10042554 + 9999999) / 10000000
    )
    if Nat.gcd g 60491 == 1 then f else
    let f := (
      if Nat.gcd g 241 == 1 then f else (f * 10042195 + 9999999) / 10000000
    )
    if Nat.gcd g 251 == 1 then f else (f * 10040486 + 9999999) / 10000000
  )
  if Nat.gcd g 4927316309 == 1 then f else
  let f := (
    if Nat.gcd g 67591 == 1 then f else
    let f := (
      if Nat.gcd g 257 == 1 then f else (f * 10039526 + 9999999) / 10000000
    )
    if Nat.gcd g 263 == 1 then f else (f * 10038611 + 9999999) / 10000000
  )
  if Nat.gcd g 72899 == 1 then f else
  let f := (
    if Nat.gcd g 269 == 1 then f else (f * 10037736 + 9999999) / 10000000
  )
  if Nat.gcd g 271 == 1 then f else (f * 10037454 + 9999999) / 10000000
def mulEnd_7 (g f : Nat) : Nat :=
  if Nat.gcd g 61142403828089875651 == 1 then f else
  let f := (
    if Nat.gcd g 6454166203 == 1 then f else
    let f := (
      if Nat.gcd g 77837 == 1 then f else
      let f := (
        if Nat.gcd g 277 == 1 then f else (f * 10036631 + 9999999) / 10000000
      )
      if Nat.gcd g 281 == 1 then f else (f * 10036102 + 9999999) / 10000000
    )
    if Nat.gcd g 82919 == 1 then f else
    let f := (
      if Nat.gcd g 283 == 1 then f else (f * 10035843 + 9999999) / 10000000
    )
    if Nat.gcd g 293 == 1 then f else (f * 10034603 + 9999999) / 10000000
  )
  if Nat.gcd g 9473323417 == 1 then f else
  let f := (
    if Nat.gcd g 95477 == 1 then f else
    let f := (
      if Nat.gcd g 307 == 1 then f else (f * 10033004 + 9999999) / 10000000
    )
    if Nat.gcd g 311 == 1 then f else (f * 10032574 + 9999999) / 10000000
  )
  if Nat.gcd g 99221 == 1 then f else
  let f := (
    if Nat.gcd g 313 == 1 then f else (f * 10032363 + 9999999) / 10000000
  )
  if Nat.gcd g 317 == 1 then f else (f * 10031949 + 9999999) / 10000000
def mulEnd (g f0 : Nat) : Nat :=
  let f := f0
  let f := if Nat.gcd g 1078282205 == 1 then f else mulEnd_0 g f
  let f := if Nat.gcd g 18128893780549 == 1 then f else mulEnd_1 g f
  let f := if Nat.gcd g 1985383050388741 == 1 then f else mulEnd_2 g f
  let f := if Nat.gcd g 43006720635977887 == 1 then f else mulEnd_3 g f
  let f := if Nat.gcd g 538945254996352681 == 1 then f else mulEnd_4 g f
  let f := if Nat.gcd g 3534749459194562711 == 1 then f else mulEnd_5 g f
  let f := if Nat.gcd g 16597972042436927953 == 1 then f else mulEnd_6 g f
  let f := if Nat.gcd g 61142403828089875651 == 1 then f else mulEnd_7 g f
  f
def addPos_0 (Q gAll gm ge hm he pos : Nat) : Nat :=
  if Nat.gcd gAll 1078282205 == 1 then pos else
  let pos := (
    if Nat.gcd gAll 5005 == 1 then pos else
    let pos := (
      if Nat.gcd gAll 35 == 1 then pos else
      let pos := (
        if 5 ≤ Q then
          let a := if Nat.gcd gm 5 == 1 then (if Nat.gcd ge 5 == 1 then pos else pos + dNVal Q 5) else pos + 2 * dNVal Q 5
          if Nat.gcd hm 5 == 1 then (if Nat.gcd he 5 == 1 then a else a + d2PosVal Q 5) else a + 2 * d2PosVal Q 5
        else pos
      )
      if 7 ≤ Q then
        let a := if Nat.gcd gm 7 == 1 then (if Nat.gcd ge 7 == 1 then pos else pos + dNVal Q 7) else pos + 2 * dNVal Q 7
        if Nat.gcd hm 7 == 1 then (if Nat.gcd he 7 == 1 then a else a + d2PosVal Q 7) else a + 2 * d2PosVal Q 7
      else pos
    )
    if Nat.gcd gAll 143 == 1 then pos else
    let pos := (
      if 11 ≤ Q then
        let a := if Nat.gcd gm 11 == 1 then (if Nat.gcd ge 11 == 1 then pos else pos + dNVal Q 11) else pos + 2 * dNVal Q 11
        if Nat.gcd hm 11 == 1 then (if Nat.gcd he 11 == 1 then a else a + d2PosVal Q 11) else a + 2 * d2PosVal Q 11
      else pos
    )
    if 13 ≤ Q then
      let a := if Nat.gcd gm 13 == 1 then (if Nat.gcd ge 13 == 1 then pos else pos + dNVal Q 13) else pos + 2 * dNVal Q 13
      if Nat.gcd hm 13 == 1 then (if Nat.gcd he 13 == 1 then a else a + d2PosVal Q 13) else a + 2 * d2PosVal Q 13
    else pos
  )
  if Nat.gcd gAll 215441 == 1 then pos else
  let pos := (
    if Nat.gcd gAll 323 == 1 then pos else
    let pos := (
      if 17 ≤ Q then
        let a := if Nat.gcd gm 17 == 1 then (if Nat.gcd ge 17 == 1 then pos else pos + dNVal Q 17) else pos + 2 * dNVal Q 17
        if Nat.gcd hm 17 == 1 then (if Nat.gcd he 17 == 1 then a else a + d2PosVal Q 17) else a + 2 * d2PosVal Q 17
      else pos
    )
    if 19 ≤ Q then
      let a := if Nat.gcd gm 19 == 1 then (if Nat.gcd ge 19 == 1 then pos else pos + dNVal Q 19) else pos + 2 * dNVal Q 19
      if Nat.gcd hm 19 == 1 then (if Nat.gcd he 19 == 1 then a else a + d2PosVal Q 19) else a + 2 * d2PosVal Q 19
    else pos
  )
  if Nat.gcd gAll 667 == 1 then pos else
  let pos := (
    if 23 ≤ Q then
      let a := if Nat.gcd gm 23 == 1 then (if Nat.gcd ge 23 == 1 then pos else pos + dNVal Q 23) else pos + 2 * dNVal Q 23
      if Nat.gcd hm 23 == 1 then (if Nat.gcd he 23 == 1 then a else a + d2PosVal Q 23) else a + 2 * d2PosVal Q 23
    else pos
  )
  if 29 ≤ Q then
    let a := if Nat.gcd gm 29 == 1 then (if Nat.gcd ge 29 == 1 then pos else pos + dNVal Q 29) else pos + 2 * dNVal Q 29
    if Nat.gcd hm 29 == 1 then (if Nat.gcd he 29 == 1 then a else a + d2PosVal Q 29) else a + 2 * d2PosVal Q 29
  else pos
def addPos_1 (Q gAll gm ge hm he pos : Nat) : Nat :=
  if Nat.gcd gAll 18128893780549 == 1 then pos else
  let pos := (
    if Nat.gcd gAll 2022161 == 1 then pos else
    let pos := (
      if Nat.gcd gAll 1147 == 1 then pos else
      let pos := (
        if 31 ≤ Q then
          let a := if Nat.gcd gm 31 == 1 then (if Nat.gcd ge 31 == 1 then pos else pos + dNVal Q 31) else pos + 2 * dNVal Q 31
          if Nat.gcd hm 31 == 1 then (if Nat.gcd he 31 == 1 then a else a + d2PosVal Q 31) else a + 2 * d2PosVal Q 31
        else pos
      )
      if 37 ≤ Q then
        let a := if Nat.gcd gm 37 == 1 then (if Nat.gcd ge 37 == 1 then pos else pos + dNVal Q 37) else pos + 2 * dNVal Q 37
        if Nat.gcd hm 37 == 1 then (if Nat.gcd he 37 == 1 then a else a + d2PosVal Q 37) else a + 2 * d2PosVal Q 37
      else pos
    )
    if Nat.gcd gAll 1763 == 1 then pos else
    let pos := (
      if 41 ≤ Q then
        let a := if Nat.gcd gm 41 == 1 then (if Nat.gcd ge 41 == 1 then pos else pos + dNVal Q 41) else pos + 2 * dNVal Q 41
        if Nat.gcd hm 41 == 1 then (if Nat.gcd he 41 == 1 then a else a + d2PosVal Q 41) else a + 2 * d2PosVal Q 41
      else pos
    )
    if 43 ≤ Q then
      let a := if Nat.gcd gm 43 == 1 then (if Nat.gcd ge 43 == 1 then pos else pos + dNVal Q 43) else pos + 2 * dNVal Q 43
      if Nat.gcd hm 43 == 1 then (if Nat.gcd he 43 == 1 then a else a + d2PosVal Q 43) else a + 2 * d2PosVal Q 43
    else pos
  )
  if Nat.gcd gAll 8965109 == 1 then pos else
  let pos := (
    if Nat.gcd gAll 2491 == 1 then pos else
    let pos := (
      if 47 ≤ Q then
        let a := if Nat.gcd gm 47 == 1 then (if Nat.gcd ge 47 == 1 then pos else pos + dNVal Q 47) else pos + 2 * dNVal Q 47
        if Nat.gcd hm 47 == 1 then (if Nat.gcd he 47 == 1 then a else a + d2PosVal Q 47) else a + 2 * d2PosVal Q 47
      else pos
    )
    if 53 ≤ Q then
      let a := if Nat.gcd gm 53 == 1 then (if Nat.gcd ge 53 == 1 then pos else pos + dNVal Q 53) else pos + 2 * dNVal Q 53
      if Nat.gcd hm 53 == 1 then (if Nat.gcd he 53 == 1 then a else a + d2PosVal Q 53) else a + 2 * d2PosVal Q 53
    else pos
  )
  if Nat.gcd gAll 3599 == 1 then pos else
  let pos := (
    if 59 ≤ Q then
      let a := if Nat.gcd gm 59 == 1 then (if Nat.gcd ge 59 == 1 then pos else pos + dNVal Q 59) else pos + 2 * dNVal Q 59
      if Nat.gcd hm 59 == 1 then (if Nat.gcd he 59 == 1 then a else a + d2PosVal Q 59) else a + 2 * d2PosVal Q 59
    else pos
  )
  if 61 ≤ Q then
    let a := if Nat.gcd gm 61 == 1 then (if Nat.gcd ge 61 == 1 then pos else pos + dNVal Q 61) else pos + 2 * dNVal Q 61
    if Nat.gcd hm 61 == 1 then (if Nat.gcd he 61 == 1 then a else a + d2PosVal Q 61) else a + 2 * d2PosVal Q 61
  else pos
def addPos_2 (Q gAll gm ge hm he pos : Nat) : Nat :=
  if Nat.gcd gAll 1985383050388741 == 1 then pos else
  let pos := (
    if Nat.gcd gAll 27433619 == 1 then pos else
    let pos := (
      if Nat.gcd gAll 4757 == 1 then pos else
      let pos := (
        if 67 ≤ Q then
          let a := if Nat.gcd gm 67 == 1 then (if Nat.gcd ge 67 == 1 then pos else pos + dNVal Q 67) else pos + 2 * dNVal Q 67
          if Nat.gcd hm 67 == 1 then (if Nat.gcd he 67 == 1 then a else a + d2PosVal Q 67) else a + 2 * d2PosVal Q 67
        else pos
      )
      if 71 ≤ Q then
        let a := if Nat.gcd gm 71 == 1 then (if Nat.gcd ge 71 == 1 then pos else pos + dNVal Q 71) else pos + 2 * dNVal Q 71
        if Nat.gcd hm 71 == 1 then (if Nat.gcd he 71 == 1 then a else a + d2PosVal Q 71) else a + 2 * d2PosVal Q 71
      else pos
    )
    if Nat.gcd gAll 5767 == 1 then pos else
    let pos := (
      if 73 ≤ Q then
        let a := if Nat.gcd gm 73 == 1 then (if Nat.gcd ge 73 == 1 then pos else pos + dNVal Q 73) else pos + 2 * dNVal Q 73
        if Nat.gcd hm 73 == 1 then (if Nat.gcd he 73 == 1 then a else a + d2PosVal Q 73) else a + 2 * d2PosVal Q 73
      else pos
    )
    if 79 ≤ Q then
      let a := if Nat.gcd gm 79 == 1 then (if Nat.gcd ge 79 == 1 then pos else pos + dNVal Q 79) else pos + 2 * dNVal Q 79
      if Nat.gcd hm 79 == 1 then (if Nat.gcd he 79 == 1 then a else a + d2PosVal Q 79) else a + 2 * d2PosVal Q 79
    else pos
  )
  if Nat.gcd gAll 72370439 == 1 then pos else
  let pos := (
    if Nat.gcd gAll 7387 == 1 then pos else
    let pos := (
      if 83 ≤ Q then
        let a := if Nat.gcd gm 83 == 1 then (if Nat.gcd ge 83 == 1 then pos else pos + dNVal Q 83) else pos + 2 * dNVal Q 83
        if Nat.gcd hm 83 == 1 then (if Nat.gcd he 83 == 1 then a else a + d2PosVal Q 83) else a + 2 * d2PosVal Q 83
      else pos
    )
    if 89 ≤ Q then
      let a := if Nat.gcd gm 89 == 1 then (if Nat.gcd ge 89 == 1 then pos else pos + dNVal Q 89) else pos + 2 * dNVal Q 89
      if Nat.gcd hm 89 == 1 then (if Nat.gcd he 89 == 1 then a else a + d2PosVal Q 89) else a + 2 * d2PosVal Q 89
    else pos
  )
  if Nat.gcd gAll 9797 == 1 then pos else
  let pos := (
    if 97 ≤ Q then
      let a := if Nat.gcd gm 97 == 1 then (if Nat.gcd ge 97 == 1 then pos else pos + dNVal Q 97) else pos + 2 * dNVal Q 97
      if Nat.gcd hm 97 == 1 then (if Nat.gcd he 97 == 1 then a else a + d2PosVal Q 97) else a + 2 * d2PosVal Q 97
    else pos
  )
  if 101 ≤ Q then
    let a := if Nat.gcd gm 101 == 1 then (if Nat.gcd ge 101 == 1 then pos else pos + dNVal Q 101) else pos + 2 * dNVal Q 101
    if Nat.gcd hm 101 == 1 then (if Nat.gcd he 101 == 1 then a else a + d2PosVal Q 101) else a + 2 * d2PosVal Q 101
  else pos
def addPos_3 (Q gAll gm ge hm he pos : Nat) : Nat :=
  if Nat.gcd gAll 43006720635977887 == 1 then pos else
  let pos := (
    if Nat.gcd gAll 135745657 == 1 then pos else
    let pos := (
      if Nat.gcd gAll 11021 == 1 then pos else
      let pos := (
        if 103 ≤ Q then
          let a := if Nat.gcd gm 103 == 1 then (if Nat.gcd ge 103 == 1 then pos else pos + dNVal Q 103) else pos + 2 * dNVal Q 103
          if Nat.gcd hm 103 == 1 then (if Nat.gcd he 103 == 1 then a else a + d2PosVal Q 103) else a + 2 * d2PosVal Q 103
        else pos
      )
      if 107 ≤ Q then
        let a := if Nat.gcd gm 107 == 1 then (if Nat.gcd ge 107 == 1 then pos else pos + dNVal Q 107) else pos + 2 * dNVal Q 107
        if Nat.gcd hm 107 == 1 then (if Nat.gcd he 107 == 1 then a else a + d2PosVal Q 107) else a + 2 * d2PosVal Q 107
      else pos
    )
    if Nat.gcd gAll 12317 == 1 then pos else
    let pos := (
      if 109 ≤ Q then
        let a := if Nat.gcd gm 109 == 1 then (if Nat.gcd ge 109 == 1 then pos else pos + dNVal Q 109) else pos + 2 * dNVal Q 109
        if Nat.gcd hm 109 == 1 then (if Nat.gcd he 109 == 1 then a else a + d2PosVal Q 109) else a + 2 * d2PosVal Q 109
      else pos
    )
    if 113 ≤ Q then
      let a := if Nat.gcd gm 113 == 1 then (if Nat.gcd ge 113 == 1 then pos else pos + dNVal Q 113) else pos + 2 * dNVal Q 113
      if Nat.gcd hm 113 == 1 then (if Nat.gcd he 113 == 1 then a else a + d2PosVal Q 113) else a + 2 * d2PosVal Q 113
    else pos
  )
  if Nat.gcd gAll 316818391 == 1 then pos else
  let pos := (
    if Nat.gcd gAll 16637 == 1 then pos else
    let pos := (
      if 127 ≤ Q then
        let a := if Nat.gcd gm 127 == 1 then (if Nat.gcd ge 127 == 1 then pos else pos + dNVal Q 127) else pos + 2 * dNVal Q 127
        if Nat.gcd hm 127 == 1 then (if Nat.gcd he 127 == 1 then a else a + d2PosVal Q 127) else a + 2 * d2PosVal Q 127
      else pos
    )
    if 131 ≤ Q then
      let a := if Nat.gcd gm 131 == 1 then (if Nat.gcd ge 131 == 1 then pos else pos + dNVal Q 131) else pos + 2 * dNVal Q 131
      if Nat.gcd hm 131 == 1 then (if Nat.gcd he 131 == 1 then a else a + d2PosVal Q 131) else a + 2 * d2PosVal Q 131
    else pos
  )
  if Nat.gcd gAll 19043 == 1 then pos else
  let pos := (
    if 137 ≤ Q then
      let a := if Nat.gcd gm 137 == 1 then (if Nat.gcd ge 137 == 1 then pos else pos + dNVal Q 137) else pos + 2 * dNVal Q 137
      if Nat.gcd hm 137 == 1 then (if Nat.gcd he 137 == 1 then a else a + d2PosVal Q 137) else a + 2 * d2PosVal Q 137
    else pos
  )
  if 139 ≤ Q then
    let a := if Nat.gcd gm 139 == 1 then (if Nat.gcd ge 139 == 1 then pos else pos + dNVal Q 139) else pos + 2 * dNVal Q 139
    if Nat.gcd hm 139 == 1 then (if Nat.gcd he 139 == 1 then a else a + d2PosVal Q 139) else a + 2 * d2PosVal Q 139
  else pos
def addPos (Q gm ge hm he pos0 : Nat) : Nat :=
  let gAll := gm * ge * hm * he
  let pos := pos0
  let pos := if Nat.gcd gAll 1078282205 == 1 then pos else addPos_0 Q gAll gm ge hm he pos
  let pos := if Nat.gcd gAll 18128893780549 == 1 then pos else addPos_1 Q gAll gm ge hm he pos
  let pos := if Nat.gcd gAll 1985383050388741 == 1 then pos else addPos_2 Q gAll gm ge hm he pos
  let pos := if Nat.gcd gAll 43006720635977887 == 1 then pos else addPos_3 Q gAll gm ge hm he pos
  pos
def addNeg_0 (Q gH hm he neg : Nat) : Nat :=
  if Nat.gcd gH 1078282205 == 1 then neg else
  let neg := (
    if Nat.gcd gH 5005 == 1 then neg else
    let neg := (
      if Nat.gcd gH 35 == 1 then neg else
      let neg := (
        if 5 ≤ Q then
          if Nat.gcd hm 5 == 1 then (if Nat.gcd he 5 == 1 then neg else neg + d2NegVal Q 5) else neg + 2 * d2NegVal Q 5
        else neg
      )
      if 7 ≤ Q then
        if Nat.gcd hm 7 == 1 then (if Nat.gcd he 7 == 1 then neg else neg + d2NegVal Q 7) else neg + 2 * d2NegVal Q 7
      else neg
    )
    if Nat.gcd gH 143 == 1 then neg else
    let neg := (
      if 11 ≤ Q then
        if Nat.gcd hm 11 == 1 then (if Nat.gcd he 11 == 1 then neg else neg + d2NegVal Q 11) else neg + 2 * d2NegVal Q 11
      else neg
    )
    if 13 ≤ Q then
      if Nat.gcd hm 13 == 1 then (if Nat.gcd he 13 == 1 then neg else neg + d2NegVal Q 13) else neg + 2 * d2NegVal Q 13
    else neg
  )
  if Nat.gcd gH 215441 == 1 then neg else
  let neg := (
    if Nat.gcd gH 323 == 1 then neg else
    let neg := (
      if 17 ≤ Q then
        if Nat.gcd hm 17 == 1 then (if Nat.gcd he 17 == 1 then neg else neg + d2NegVal Q 17) else neg + 2 * d2NegVal Q 17
      else neg
    )
    if 19 ≤ Q then
      if Nat.gcd hm 19 == 1 then (if Nat.gcd he 19 == 1 then neg else neg + d2NegVal Q 19) else neg + 2 * d2NegVal Q 19
    else neg
  )
  if Nat.gcd gH 667 == 1 then neg else
  let neg := (
    if 23 ≤ Q then
      if Nat.gcd hm 23 == 1 then (if Nat.gcd he 23 == 1 then neg else neg + d2NegVal Q 23) else neg + 2 * d2NegVal Q 23
    else neg
  )
  if 29 ≤ Q then
    if Nat.gcd hm 29 == 1 then (if Nat.gcd he 29 == 1 then neg else neg + d2NegVal Q 29) else neg + 2 * d2NegVal Q 29
  else neg
def addNeg_1 (Q gH hm he neg : Nat) : Nat :=
  if Nat.gcd gH 18128893780549 == 1 then neg else
  let neg := (
    if Nat.gcd gH 2022161 == 1 then neg else
    let neg := (
      if Nat.gcd gH 1147 == 1 then neg else
      let neg := (
        if 31 ≤ Q then
          if Nat.gcd hm 31 == 1 then (if Nat.gcd he 31 == 1 then neg else neg + d2NegVal Q 31) else neg + 2 * d2NegVal Q 31
        else neg
      )
      if 37 ≤ Q then
        if Nat.gcd hm 37 == 1 then (if Nat.gcd he 37 == 1 then neg else neg + d2NegVal Q 37) else neg + 2 * d2NegVal Q 37
      else neg
    )
    if Nat.gcd gH 1763 == 1 then neg else
    let neg := (
      if 41 ≤ Q then
        if Nat.gcd hm 41 == 1 then (if Nat.gcd he 41 == 1 then neg else neg + d2NegVal Q 41) else neg + 2 * d2NegVal Q 41
      else neg
    )
    if 43 ≤ Q then
      if Nat.gcd hm 43 == 1 then (if Nat.gcd he 43 == 1 then neg else neg + d2NegVal Q 43) else neg + 2 * d2NegVal Q 43
    else neg
  )
  if Nat.gcd gH 8965109 == 1 then neg else
  let neg := (
    if Nat.gcd gH 2491 == 1 then neg else
    let neg := (
      if 47 ≤ Q then
        if Nat.gcd hm 47 == 1 then (if Nat.gcd he 47 == 1 then neg else neg + d2NegVal Q 47) else neg + 2 * d2NegVal Q 47
      else neg
    )
    if 53 ≤ Q then
      if Nat.gcd hm 53 == 1 then (if Nat.gcd he 53 == 1 then neg else neg + d2NegVal Q 53) else neg + 2 * d2NegVal Q 53
    else neg
  )
  if Nat.gcd gH 3599 == 1 then neg else
  let neg := (
    if 59 ≤ Q then
      if Nat.gcd hm 59 == 1 then (if Nat.gcd he 59 == 1 then neg else neg + d2NegVal Q 59) else neg + 2 * d2NegVal Q 59
    else neg
  )
  if 61 ≤ Q then
    if Nat.gcd hm 61 == 1 then (if Nat.gcd he 61 == 1 then neg else neg + d2NegVal Q 61) else neg + 2 * d2NegVal Q 61
  else neg
def addNeg_2 (Q gH hm he neg : Nat) : Nat :=
  if Nat.gcd gH 1985383050388741 == 1 then neg else
  let neg := (
    if Nat.gcd gH 27433619 == 1 then neg else
    let neg := (
      if Nat.gcd gH 4757 == 1 then neg else
      let neg := (
        if 67 ≤ Q then
          if Nat.gcd hm 67 == 1 then (if Nat.gcd he 67 == 1 then neg else neg + d2NegVal Q 67) else neg + 2 * d2NegVal Q 67
        else neg
      )
      if 71 ≤ Q then
        if Nat.gcd hm 71 == 1 then (if Nat.gcd he 71 == 1 then neg else neg + d2NegVal Q 71) else neg + 2 * d2NegVal Q 71
      else neg
    )
    if Nat.gcd gH 5767 == 1 then neg else
    let neg := (
      if 73 ≤ Q then
        if Nat.gcd hm 73 == 1 then (if Nat.gcd he 73 == 1 then neg else neg + d2NegVal Q 73) else neg + 2 * d2NegVal Q 73
      else neg
    )
    if 79 ≤ Q then
      if Nat.gcd hm 79 == 1 then (if Nat.gcd he 79 == 1 then neg else neg + d2NegVal Q 79) else neg + 2 * d2NegVal Q 79
    else neg
  )
  if Nat.gcd gH 72370439 == 1 then neg else
  let neg := (
    if Nat.gcd gH 7387 == 1 then neg else
    let neg := (
      if 83 ≤ Q then
        if Nat.gcd hm 83 == 1 then (if Nat.gcd he 83 == 1 then neg else neg + d2NegVal Q 83) else neg + 2 * d2NegVal Q 83
      else neg
    )
    if 89 ≤ Q then
      if Nat.gcd hm 89 == 1 then (if Nat.gcd he 89 == 1 then neg else neg + d2NegVal Q 89) else neg + 2 * d2NegVal Q 89
    else neg
  )
  if Nat.gcd gH 9797 == 1 then neg else
  let neg := (
    if 97 ≤ Q then
      if Nat.gcd hm 97 == 1 then (if Nat.gcd he 97 == 1 then neg else neg + d2NegVal Q 97) else neg + 2 * d2NegVal Q 97
    else neg
  )
  if 101 ≤ Q then
    if Nat.gcd hm 101 == 1 then (if Nat.gcd he 101 == 1 then neg else neg + d2NegVal Q 101) else neg + 2 * d2NegVal Q 101
  else neg
def addNeg_3 (Q gH hm he neg : Nat) : Nat :=
  if Nat.gcd gH 43006720635977887 == 1 then neg else
  let neg := (
    if Nat.gcd gH 135745657 == 1 then neg else
    let neg := (
      if Nat.gcd gH 11021 == 1 then neg else
      let neg := (
        if 103 ≤ Q then
          if Nat.gcd hm 103 == 1 then (if Nat.gcd he 103 == 1 then neg else neg + d2NegVal Q 103) else neg + 2 * d2NegVal Q 103
        else neg
      )
      if 107 ≤ Q then
        if Nat.gcd hm 107 == 1 then (if Nat.gcd he 107 == 1 then neg else neg + d2NegVal Q 107) else neg + 2 * d2NegVal Q 107
      else neg
    )
    if Nat.gcd gH 12317 == 1 then neg else
    let neg := (
      if 109 ≤ Q then
        if Nat.gcd hm 109 == 1 then (if Nat.gcd he 109 == 1 then neg else neg + d2NegVal Q 109) else neg + 2 * d2NegVal Q 109
      else neg
    )
    if 113 ≤ Q then
      if Nat.gcd hm 113 == 1 then (if Nat.gcd he 113 == 1 then neg else neg + d2NegVal Q 113) else neg + 2 * d2NegVal Q 113
    else neg
  )
  if Nat.gcd gH 316818391 == 1 then neg else
  let neg := (
    if Nat.gcd gH 16637 == 1 then neg else
    let neg := (
      if 127 ≤ Q then
        if Nat.gcd hm 127 == 1 then (if Nat.gcd he 127 == 1 then neg else neg + d2NegVal Q 127) else neg + 2 * d2NegVal Q 127
      else neg
    )
    if 131 ≤ Q then
      if Nat.gcd hm 131 == 1 then (if Nat.gcd he 131 == 1 then neg else neg + d2NegVal Q 131) else neg + 2 * d2NegVal Q 131
    else neg
  )
  if Nat.gcd gH 19043 == 1 then neg else
  let neg := (
    if 137 ≤ Q then
      if Nat.gcd hm 137 == 1 then (if Nat.gcd he 137 == 1 then neg else neg + d2NegVal Q 137) else neg + 2 * d2NegVal Q 137
    else neg
  )
  if 139 ≤ Q then
    if Nat.gcd hm 139 == 1 then (if Nat.gcd he 139 == 1 then neg else neg + d2NegVal Q 139) else neg + 2 * d2NegVal Q 139
  else neg
def addNeg (Q hm he neg0 : Nat) : Nat :=
  let gH := hm * he
  let neg := neg0
  let neg := if Nat.gcd gH 1078282205 == 1 then neg else addNeg_0 Q gH hm he neg
  let neg := if Nat.gcd gH 18128893780549 == 1 then neg else addNeg_1 Q gH hm he neg
  let neg := if Nat.gcd gH 1985383050388741 == 1 then neg else addNeg_2 Q gH hm he neg
  let neg := if Nat.gcd gH 43006720635977887 == 1 then neg else addNeg_3 Q gH hm he neg
  neg

def addCrossPos (Q gm ge hm he : Nat) : Nat :=
  let k (p : Nat) := if Nat.gcd gm p == 1 then (if Nat.gcd ge p == 1 then 0 else 1) else 2
  let l (p : Nat) := if Nat.gcd hm p == 1 then (if Nat.gcd he p == 1 then 0 else 1) else 2
  let k5 := k 5; let k7 := k 7; let l5 := l 5; let l7 := l 7
  let a5 := if k5 == 0 && l5 == 0 then 0 else
    (k5 * k 7 * dpNVal Q 5 7 + l5 * l 7 * dp2PosVal Q 5 7) +
    (k5 * k 11 * dpNVal Q 5 11 + l5 * l 11 * dp2PosVal Q 5 11) +
    (k5 * k 13 * dpNVal Q 5 13 + l5 * l 13 * dp2PosVal Q 5 13) +
    (k5 * k 17 * dpNVal Q 5 17 + l5 * l 17 * dp2PosVal Q 5 17) +
    (k5 * k 19 * dpNVal Q 5 19 + l5 * l 19 * dp2PosVal Q 5 19) +
    (k5 * k 23 * dpNVal Q 5 23 + l5 * l 23 * dp2PosVal Q 5 23) +
    (k5 * k 29 * dpNVal Q 5 29 + l5 * l 29 * dp2PosVal Q 5 29)
  let a7 := if k7 == 0 && l7 == 0 then 0 else
    (k7 * k 11 * dpNVal Q 7 11 + l7 * l 11 * dp2PosVal Q 7 11) +
    (k7 * k 13 * dpNVal Q 7 13 + l7 * l 13 * dp2PosVal Q 7 13) +
    (k7 * k 17 * dpNVal Q 7 17 + l7 * l 17 * dp2PosVal Q 7 17) +
    (k7 * k 19 * dpNVal Q 7 19 + l7 * l 19 * dp2PosVal Q 7 19)
  let a143 := k 11 * k 13 * dpNVal Q 11 13 + l 11 * l 13 * dp2PosVal Q 11 13
  a5 + a7 + a143

def addCrossNeg (Q hm he : Nat) : Nat :=
  let l (p : Nat) := if Nat.gcd hm p == 1 then (if Nat.gcd he p == 1 then 0 else 1) else 2
  let l5 := l 5; let l7 := l 7
  let a5 := if l5 == 0 then 0 else
    l5 * l 7 * dp2NegVal Q 5 7 + l5 * l 11 * dp2NegVal Q 5 11 +
    l5 * l 13 * dp2NegVal Q 5 13 + l5 * l 17 * dp2NegVal Q 5 17 +
    l5 * l 19 * dp2NegVal Q 5 19 + l5 * l 23 * dp2NegVal Q 5 23 +
    l5 * l 29 * dp2NegVal Q 5 29
  let a7 := if l7 == 0 then 0 else
    l7 * l 11 * dp2NegVal Q 7 11 + l7 * l 13 * dp2NegVal Q 7 13 +
    l7 * l 17 * dp2NegVal Q 7 17 + l7 * l 19 * dp2NegVal Q 7 19
  a5 + a7 + l 11 * l 13 * dp2NegVal Q 11 13

def chkBig (m g f b1 b2 : Nat) : Nat :=
  let c := stripG 7 (s23 m / g) g
  if c > 1 then (f * (if c < 109561 then b1 else b2) + S - 1) / S else f

def chkNQ (N Q lhsC cBase : Nat) : Bool :=
  let gm := Nat.gcd (N + 2) P317
  let g0 := Nat.gcd N P317
  let g4 := Nat.gcd (N + 4) P317
  let ge := g0 * g4
  let hm := Nat.gcd (2 * N + 3) P148
  let he := Nat.gcd ((2 * N + 1) * (2 * N + 5)) P148
  let f1 := mulMid gm f0Hi
  let f2 := mulEnd ge f1
  let f3 := chkBig (N + 2) gm f2 fmBig1 fmBig2
  let f4 := chkBig N g0 f3 feBig1 feBig2
  let f5 := chkBig (N + 4) g4 f4 feBig1 feBig2
  let pos := addPos Q gm ge hm he cBase + addCrossPos Q gm ge hm he
  let neg := addNeg Q hm he 0 + addCrossNeg Q hm he
  lhsC * f5 + neg ≤ pos

def chkTree (hi Q lhsC cBase : Nat) : Nat → Nat → Bool
  | 0, s => if s ≤ hi then chkNQ s Q lhsC cBase else true
  | d + 1, s => chkTree hi Q lhsC cBase d s && chkTree hi Q lhsC cBase d (s + 6 * 2 ^ d)

set_option maxHeartbeats 40000000 in
private theorem chkQ_106 : chkTree 31072 106 84014 2070999453684 8 30004 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_107 : chkTree 32602 107 84527 2089696262787 8 31072 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_108 : chkTree 34210 108 85040 2108772745128 9 32608 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_109 : chkTree 35884 109 85554 2127473332467 9 34216 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_110 : chkTree 37630 110 86067 2165546576690 9 35890 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_111 : chkTree 39454 111 86580 2178768664883 9 37636 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_112 : chkTree 41362 112 87093 2197993864436 9 39460 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_113 : chkTree 43348 113 87607 2216856922832 9 41368 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_114 : chkTree 45424 114 88120 2206509772472 9 43354 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_115 : chkTree 47584 115 88633 2230034047925 9 45424 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_116 : chkTree 49840 116 89146 2249022610280 9 47590 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_117 : chkTree 52192 117 89660 2268011172635 9 49846 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_118 : chkTree 54646 118 90173 2285856368798 9 52198 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_119 : chkTree 57208 119 90686 2308173612341 9 54652 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_120 : chkTree 59872 120 91199 2327178096980 9 57208 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_121 : chkTree 62650 121 91713 2346182581619 9 59878 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_122 : chkTree 65542 122 92226 2364083769384 9 62656 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_123 : chkTree 68560 123 92739 2377661895708 9 65548 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_124 : chkTree 71704 124 93252 2396603124504 10 68566 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_125 : chkTree 74974 125 93765 2415544353300 10 71710 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_126 : chkTree 78388 126 94279 2434485582096 10 74980 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_127 : chkTree 81934 127 94792 2453105917452 10 78388 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_128 : chkTree 85630 128 95305 2472044619528 10 81940 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_129 : chkTree 89476 129 95818 2485844670588 10 85636 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_130 : chkTree 93478 130 96332 2519768091490 10 89482 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_131 : chkTree 97648 131 96845 2538494003275 10 93484 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_132 : chkTree 101980 132 97358 2557528372300 10 97648 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_133 : chkTree 106492 133 97871 2579469737620 10 101986 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_134 : chkTree 111184 134 98385 2597527487416 10 106498 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_135 : chkTree 116062 135 98898 2616574368640 10 111184 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_136 : chkTree 121138 136 99411 2635621249864 10 116068 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_137 : chkTree 126412 137 99924 2654371325383 10 121144 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_138 : chkTree 131902 138 100438 2649959155906 10 126418 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_139 : chkTree 137602 139 100951 2668532327467 10 131908 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_140 : chkTree 143536 140 101464 2687395890220 10 137608 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_141 : chkTree 149698 141 101977 2701596837337 11 143536 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_142 : chkTree 156100 142 102491 2719482448586 11 149698 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_143 : chkTree 162754 143 103004 2740602709853 11 156106 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_144 : chkTree 169666 144 103517 2759435097224 11 162754 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_145 : chkTree 176848 145 104030 2781757486985 11 169672 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_146 : chkTree 184306 146 104544 2799702195968 11 176848 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_147 : chkTree 192052 147 105057 2818550820476 11 184306 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem chkQ_148 : chkTree 199996 148 105570 2837399444984 11 192052 = true := by decide +kernel

/-! ### Part 2: Exact table verification lemmas -/

def goF0 : List Nat → Nat → Nat
  | [], acc => acc
  | p :: rest, acc => goF0 rest ((acc * (p * (p - 4)) + (p - 2) ^ 2 - 1) / (p - 2) ^ 2)

private lemma f0_check : goF0 primes317 (6 * S) = f0Hi := by decide +kernel
private lemma primes317_nodup : primes317.Nodup := by decide +kernel
private lemma pSet317_eq : (range 318).filter (fun p => 5 ≤ p ∧ Nat.Prime p) = primes317.toFinset := by
  decide +kernel
private lemma primes317_ge5 : ∀ p ∈ primes317, 5 ≤ p ∧ p ≤ 317 ∧ p.Prime := by decide +kernel
private lemma no_prime_318_330 : ∀ p ∈ Icc 318 330, ¬ p.Prime := by decide +kernel
private lemma P317_eq : primes317.prod = P317 := by decide +kernel
private lemma P148_eq : p148.prod = P148 := by decide +kernel
private lemma p148_subset : ∀ p ∈ primes317, p ≤ 148 → p ∈ p148 := by decide +kernel
private lemma p148_spec : ∀ p ∈ p148, p ∈ primes317 ∧ p ≤ 148 := by decide +kernel
private lemma fm_big_check :
    331 * S ≤ fmBig1 * 329 ∧ 331 * 331 * S ≤ fmBig2 * (329 * 329) ∧
    330 * S ≤ feBig1 * 329 ∧ 330 * 330 * S ≤ feBig2 * (329 * 329) := by decide +kernel

private lemma isSqf_iff_squarefree (m : ℕ) (hm1 : 1 ≤ m) (hm148 : m ≤ 148) :
    Squarefree m ↔ isSqf m = true := by
  unfold isSqf
  rw [List.all_eq_true]
  constructor
  · intro hsq d hd
    obtain ⟨k, hk, hdk⟩ := List.mem_range'.mp hd
    have hd2 : 2 ≤ d := by omega
    simp only [bne_iff_ne, ne_eq]
    intro hmod
    have hdvd : d * d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    have hu : IsUnit d := hsq d hdvd
    have := Nat.isUnit_iff.mp hu
    omega
  · intro hall d hdvd
    by_contra hnu
    have hd0 : d ≠ 0 := by rintro rfl; simp at hdvd; omega
    have hd1 : d ≠ 1 := fun h => hnu (by simp [h])
    have hd2 : 2 ≤ d := by omega
    have hd_le : d * d ≤ m := Nat.le_of_dvd (by omega) hdvd
    have hd_lt : d < 15 := by nlinarith
    have hmem : d ∈ List.range' 2 13 := List.mem_range'.mpr ⟨d - 2, by omega, by omega⟩
    have hbad := hall d hmem
    simp only [bne_iff_ne, ne_eq, Nat.mod_eq_zero_of_dvd hdvd, not_true_eq_false] at hbad

private lemma sqf_2 : Squarefree (2 : ℕ) := (isSqf_iff_squarefree 2 (by decide) (by decide)).mpr (by decide)
private lemma sqf_3 : Squarefree (3 : ℕ) := (isSqf_iff_squarefree 3 (by decide) (by decide)).mpr (by decide)
private lemma sqf_6 : Squarefree (6 : ℕ) := (isSqf_iff_squarefree 6 (by decide) (by decide)).mpr (by decide)

private lemma mAll_eq : (Icc 2 148).filter (fun m => Squarefree m ∧ Nat.Coprime m 6) = mAll.toFinset := by
  have h1 : (Icc 2 148).filter (fun m => isSqf m = true ∧ Nat.Coprime m 6) = mAll.toFinset := by decide +kernel
  rw [← h1]
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h2, h148⟩, hs, hc⟩
    exact ⟨⟨h2, h148⟩, (isSqf_iff_squarefree m (by omega) h148).mp hs, hc⟩
  · rintro ⟨⟨h2, h148⟩, hs, hc⟩
    exact ⟨⟨h2, h148⟩, (isSqf_iff_squarefree m (by omega) h148).mpr hs, hc⟩

private lemma mAll_classify :
    ∀ m ∈ mAll, m ∈ p148 ∨ (∃ p ∈ p5List, m = 5 * p) ∨ (∃ p ∈ p7List, m = 7 * p) ∨ m = 143 := by
  decide +kernel
private lemma p5List_spec : ∀ p ∈ p5List, p ∈ p148 ∧ 5 * p ≤ 148 := by decide +kernel
private lemma p7List_spec : ∀ p ∈ p7List, p ∈ p148 ∧ 7 * p ≤ 148 := by decide +kernel
private lemma mAll_nodup : mAll.Nodup := by decide +kernel

def cBaseCheck (Q : Nat) : Bool :=
  let D : Int := 987 * (Q : Int)
  let base : Int := (977 * D * (S : Int)) / 1000
    + ((987 * Q - 200 : Int) * 1 + (987 * Q - 300 : Int) * 2 + (987 * Q - 600 : Int) * 2) * (S : Int)
    + (100 * (-1) + 150 * (-1) + 300 * 1) * (S : Int) * 2
  let tot : Int := mAll.foldl (fun acc m =>
    if m > Q then acc else
    let w : Int := (wbNat Q m : Int) + 2 * wcInt Q m
    if m == 5 || m == 7 || m == 11 || m == 13 || (m > 13 && !(m % 5 == 0 || m % 7 == 0 || m % 11 == 0)) then
      acc + w * (if 0 ≤ w then abLo m else abHi m)
    else if m % 5 == 0 then
      acc + w * (if 0 ≤ w then (abHi 5 * abHi (m / 5)) / (S : Int) else ((abLo 5 * abLo (m / 5)) + (S : Int) - 1) / (S : Int))
    else if m % 7 == 0 then
      acc + w * (if 0 ≤ w then (abHi 7 * abHi (m / 7)) / (S : Int) else ((abLo 7 * abLo (m / 7)) + (S : Int) - 1) / (S : Int))
    else
      acc + w * (if 0 ≤ w then (abHi 11 * abHi 13) / (S : Int) else ((abLo 11 * abLo 13) + (S : Int) - 1) / (S : Int))) base
  (cBaseTable.getD (Q - 106) 0 : Int) ≤ tot

private theorem cBase_table_ok : ∀ i : Fin 43, cBaseCheck (106 + i.val) = true := by decide +kernel

private theorem cNLo_nonneg_check : ∀ i : Fin 43, ∀ p ∈ p148,
    p ≤ 106 + i.val →
    let Q := 106 + i.val
    let v0 : Int := (wbNat Q p : Int) * (S : Int)
    let v : Int :=
      match p with
      | 5 => v0
          + (if 35 ≤ Q then (wbNat Q 35 : Int) * abLo 7 else 0)
          + (if 55 ≤ Q then (wbNat Q 55 : Int) * abLo 11 else 0)
          + (if 65 ≤ Q then (wbNat Q 65 : Int) * abLo 13 else 0)
          + (if 85 ≤ Q then (wbNat Q 85 : Int) * abLo 17 else 0)
          + (if 95 ≤ Q then (wbNat Q 95 : Int) * abLo 19 else 0)
          + (if 115 ≤ Q then (wbNat Q 115 : Int) * abLo 23 else 0)
          + (if 145 ≤ Q then (wbNat Q 145 : Int) * abLo 29 else 0)
      | 7 => v0
          + (if 35 ≤ Q then (wbNat Q 35 : Int) * abLo 5 else 0)
          + (if 77 ≤ Q then (wbNat Q 77 : Int) * abLo 11 else 0)
          + (if 91 ≤ Q then (wbNat Q 91 : Int) * abLo 13 else 0)
          + (if 119 ≤ Q then (wbNat Q 119 : Int) * abLo 17 else 0)
          + (if 133 ≤ Q then (wbNat Q 133 : Int) * abLo 19 else 0)
      | 11 => v0
          + (if 55 ≤ Q then (wbNat Q 55 : Int) * abLo 5 else 0)
          + (if 77 ≤ Q then (wbNat Q 77 : Int) * abLo 7 else 0)
          + (if 143 ≤ Q then (wbNat Q 143 : Int) * abLo 13 else 0)
      | 13 => v0
          + (if 65 ≤ Q then (wbNat Q 65 : Int) * abLo 5 else 0)
          + (if 91 ≤ Q then (wbNat Q 91 : Int) * abLo 7 else 0)
          + (if 143 ≤ Q then (wbNat Q 143 : Int) * abLo 11 else 0)
      | 17 => v0
          + (if 85 ≤ Q then (wbNat Q 85 : Int) * abLo 5 else 0)
          + (if 119 ≤ Q then (wbNat Q 119 : Int) * abLo 7 else 0)
      | 19 => v0
          + (if 95 ≤ Q then (wbNat Q 95 : Int) * abLo 5 else 0)
          + (if 133 ≤ Q then (wbNat Q 133 : Int) * abLo 7 else 0)
      | 23 => v0
          + (if 115 ≤ Q then (wbNat Q 115 : Int) * abLo 5 else 0)
      | 29 => v0
          + (if 145 ≤ Q then (wbNat Q 145 : Int) * abLo 5 else 0)
      | _ => v0
    0 ≤ v := by decide +kernel

/-! ### Part 3: Exact bounds on Q = floor((log N)^2) -/

private lemma exp_poly12_le (r : ℝ) (hr : 0 ≤ r) :
    ∑ i ∈ range 12, r ^ i / (i.factorial : ℝ) ≤ Real.exp r :=
  Real.sum_le_exp_of_nonneg hr 12

private lemma exp_le_poly12_add (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r ≤ (∑ i ∈ range 12, r ^ i / (i.factorial : ℝ)) + 1 / 300000000 := by
  have hb := Real.exp_bound (show |r| ≤ 1 by rwa [abs_of_nonneg hr0]) (show 0 < 12 by decide)
  have h1 := (abs_le.mp hb).2
  have hpow : |r| ^ 12 ≤ 1 := by
    rw [abs_of_nonneg hr0]
    exact pow_le_one₀ hr0 hr1
  have hfac : (1 : ℝ) * ((12 : ℕ).succ : ℝ) / ((12 : ℕ).factorial * 12 : ℝ) ≤ 1 / 300000000 := by
    norm_num [Nat.factorial]
  have hmul : |r| ^ 12 * ((12 : ℕ).succ : ℝ) / ((12 : ℕ).factorial * 12 : ℝ) ≤ 1 / 300000000 := by
    calc |r| ^ 12 * ((12 : ℕ).succ : ℝ) / ((12 : ℕ).factorial * 12 : ℝ)
        ≤ 1 * ((12 : ℕ).succ : ℝ) / ((12 : ℕ).factorial * 12 : ℝ) := by gcongr
      _ ≤ 1 / 300000000 := hfac
  linarith

private lemma exp_sqrt_bound (k m : ℕ) (a b : ℚ)
    (ha0 : (m : ℚ) ≤ a) (ha1 : a ≤ m + 1) (ha2 : a ^ 2 ≤ k)
    (hb0 : (m : ℚ) ≤ b) (hb1 : b ≤ m + 1) (hb2 : (k : ℚ) ≤ b ^ 2)
    (L U : ℕ)
    (hL : (L : ℚ) ≤ (27182818283 / 10000000000 : ℚ) ^ m *
      ∑ i ∈ range 12, (a - m) ^ i / (i.factorial : ℚ))
    (hU : (27182818286 / 10000000000 : ℚ) ^ m *
      ((∑ i ∈ range 12, (b - m) ^ i / (i.factorial : ℚ)) + 1 / 300000000) ≤ (U : ℚ)) :
    (L : ℝ) ≤ Real.exp (Real.sqrt k) ∧ Real.exp (Real.sqrt k) ≤ (U : ℝ) := by
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := by
    have : (0 : ℚ) ≤ a := le_trans (by exact_mod_cast Nat.zero_le m) ha0
    exact_mod_cast this
  have ha_le : (a : ℝ) ≤ Real.sqrt k := by
    rw [← Real.sqrt_sq ha_nn]
    exact Real.sqrt_le_sqrt (by exact_mod_cast ha2)
  have hsqrt_le : Real.sqrt k ≤ (b : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by
      have : (0 : ℚ) ≤ b := le_trans (by exact_mod_cast Nat.zero_le m) hb0
      exact_mod_cast this, by exact_mod_cast hb2⟩
  have he1_lo : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9.le; norm_num at h ⊢; linarith
  have he1_hi : Real.exp 1 ≤ (27182818286 / 10000000000 : ℝ) := by
    have h := Real.exp_one_lt_d9.le; norm_num at h ⊢; linarith
  have ha_r : 0 ≤ (a : ℝ) - m := by
    have : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
    linarith
  have hb_r0 : 0 ≤ (b : ℝ) - m := by
    have : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb0
    linarith
  have hb_r1 : (b : ℝ) - m ≤ 1 := by
    have : (b : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hb1
    linarith
  have hL_R : (L : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ m *
      ∑ i ∈ range 12, ((a : ℝ) - m) ^ i / (i.factorial : ℝ) := by
    have h : ((L : ℚ) : ℝ) ≤ (((27182818283 / 10000000000 : ℚ) ^ m *
        ∑ i ∈ range 12, (a - m) ^ i / (i.factorial : ℚ) : ℚ) : ℝ) := by exact_mod_cast hL
    simpa [Rat.cast_sum] using h
  have hU_R : (27182818286 / 10000000000 : ℝ) ^ m *
      ((∑ i ∈ range 12, ((b : ℝ) - m) ^ i / (i.factorial : ℝ)) + 1 / 300000000) ≤ (U : ℝ) := by
    have h : (((27182818286 / 10000000000 : ℚ) ^ m *
        ((∑ i ∈ range 12, (b - m) ^ i / (i.factorial : ℚ)) + 1 / 300000000) : ℚ) : ℝ) ≤ ((U : ℚ) : ℝ) := by
      exact_mod_cast hU
    simpa [Rat.cast_sum] using h
  constructor
  · calc (L : ℝ)
        ≤ (27182818283 / 10000000000 : ℝ) ^ m *
            ∑ i ∈ range 12, ((a : ℝ) - m) ^ i / (i.factorial : ℝ) := hL_R
      _ ≤ (Real.exp 1) ^ m * Real.exp ((a : ℝ) - m) := by
          apply mul_le_mul (pow_le_pow_left₀ (by norm_num) he1_lo m)
            (exp_poly12_le _ ha_r)
            (Finset.sum_nonneg fun i _ => div_nonneg (pow_nonneg ha_r i) (by positivity))
            (by positivity)
      _ = Real.exp (a : ℝ) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.sqrt k) := Real.exp_le_exp.mpr ha_le
  · calc Real.exp (Real.sqrt k)
        ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr hsqrt_le
      _ = (Real.exp 1) ^ m * Real.exp ((b : ℝ) - m) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ (27182818286 / 10000000000 : ℝ) ^ m *
            ((∑ i ∈ range 12, ((b : ℝ) - m) ^ i / (i.factorial : ℝ)) + 1 / 300000000) := by
          apply mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg 1) he1_hi m)
            (exp_le_poly12_add _ hb_r0 hb_r1)
            (Real.exp_nonneg _)
            (by positivity)
      _ ≤ (U : ℝ) := hU_R

private lemma thresh_106 : (29602 : ℝ) ≤ Real.exp (Real.sqrt 106) ∧ Real.exp (Real.sqrt 106) ≤ (29603 : ℝ) :=
  exp_sqrt_bound 106 10 (1029563014/100000000) (1029563015/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 29602 29603 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_107 : (31072 : ℝ) ≤ Real.exp (Real.sqrt 107) ∧ Real.exp (Real.sqrt 107) ≤ (31073 : ℝ) :=
  exp_sqrt_bound 107 10 (1034408043/100000000) (1034408044/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 31072 31073 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_108 : (32607 : ℝ) ≤ Real.exp (Real.sqrt 108) ∧ Real.exp (Real.sqrt 108) ≤ (32608 : ℝ) :=
  exp_sqrt_bound 108 10 (1039230484/100000000) (1039230485/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 32607 32608 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_109 : (34211 : ℝ) ≤ Real.exp (Real.sqrt 109) ∧ Real.exp (Real.sqrt 109) ≤ (34212 : ℝ) :=
  exp_sqrt_bound 109 10 (1044030650/100000000) (1044030651/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 34211 34212 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_110 : (35885 : ℝ) ≤ Real.exp (Real.sqrt 110) ∧ Real.exp (Real.sqrt 110) ≤ (35886 : ℝ) :=
  exp_sqrt_bound 110 10 (1048808848/100000000) (1048808849/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 35885 35886 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_111 : (37633 : ℝ) ≤ Real.exp (Real.sqrt 111) ∧ Real.exp (Real.sqrt 111) ≤ (37634 : ℝ) :=
  exp_sqrt_bound 111 10 (1053565375/100000000) (1053565376/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 37633 37634 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_112 : (39458 : ℝ) ≤ Real.exp (Real.sqrt 112) ∧ Real.exp (Real.sqrt 112) ≤ (39459 : ℝ) :=
  exp_sqrt_bound 112 10 (1058300524/100000000) (1058300525/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 39458 39459 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_113 : (41363 : ℝ) ≤ Real.exp (Real.sqrt 113) ∧ Real.exp (Real.sqrt 113) ≤ (41364 : ℝ) :=
  exp_sqrt_bound 113 10 (1063014581/100000000) (1063014582/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 41363 41364 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_114 : (43350 : ℝ) ≤ Real.exp (Real.sqrt 114) ∧ Real.exp (Real.sqrt 114) ≤ (43351 : ℝ) :=
  exp_sqrt_bound 114 10 (1067707825/100000000) (1067707826/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 43350 43351 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_115 : (45424 : ℝ) ≤ Real.exp (Real.sqrt 115) ∧ Real.exp (Real.sqrt 115) ≤ (45425 : ℝ) :=
  exp_sqrt_bound 115 10 (1072380529/100000000) (1072380530/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 45424 45425 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_116 : (47587 : ℝ) ≤ Real.exp (Real.sqrt 116) ∧ Real.exp (Real.sqrt 116) ≤ (47588 : ℝ) :=
  exp_sqrt_bound 116 10 (1077032961/100000000) (1077032962/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 47587 47588 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_117 : (49844 : ℝ) ≤ Real.exp (Real.sqrt 117) ∧ Real.exp (Real.sqrt 117) ≤ (49845 : ℝ) :=
  exp_sqrt_bound 117 10 (1081665382/100000000) (1081665383/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 49844 49845 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_118 : (52197 : ℝ) ≤ Real.exp (Real.sqrt 118) ∧ Real.exp (Real.sqrt 118) ≤ (52198 : ℝ) :=
  exp_sqrt_bound 118 10 (1086278049/100000000) (1086278050/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 52197 52198 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_119 : (54650 : ℝ) ≤ Real.exp (Real.sqrt 119) ∧ Real.exp (Real.sqrt 119) ≤ (54651 : ℝ) :=
  exp_sqrt_bound 119 10 (1090871211/100000000) (1090871212/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 54650 54651 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_120 : (57208 : ℝ) ≤ Real.exp (Real.sqrt 120) ∧ Real.exp (Real.sqrt 120) ≤ (57209 : ℝ) :=
  exp_sqrt_bound 120 10 (1095445115/100000000) (1095445116/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 57208 57209 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_121 : (59874 : ℝ) ≤ Real.exp (Real.sqrt 121) ∧ Real.exp (Real.sqrt 121) ≤ (59875 : ℝ) :=
  exp_sqrt_bound 121 11 (1100000000/100000000) (1100000000/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 59874 59875 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_122 : (62652 : ℝ) ≤ Real.exp (Real.sqrt 122) ∧ Real.exp (Real.sqrt 122) ≤ (62653 : ℝ) :=
  exp_sqrt_bound 122 11 (1104536101/100000000) (1104536102/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 62652 62653 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_123 : (65547 : ℝ) ≤ Real.exp (Real.sqrt 123) ∧ Real.exp (Real.sqrt 123) ≤ (65548 : ℝ) :=
  exp_sqrt_bound 123 11 (1109053650/100000000) (1109053651/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 65547 65548 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_124 : (68564 : ℝ) ≤ Real.exp (Real.sqrt 124) ∧ Real.exp (Real.sqrt 124) ≤ (68565 : ℝ) :=
  exp_sqrt_bound 124 11 (1113552872/100000000) (1113552873/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 68564 68565 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_125 : (71706 : ℝ) ≤ Real.exp (Real.sqrt 125) ∧ Real.exp (Real.sqrt 125) ≤ (71707 : ℝ) :=
  exp_sqrt_bound 125 11 (1118033988/100000000) (1118033989/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 71706 71707 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_126 : (74979 : ℝ) ≤ Real.exp (Real.sqrt 126) ∧ Real.exp (Real.sqrt 126) ≤ (74980 : ℝ) :=
  exp_sqrt_bound 126 11 (1122497216/100000000) (1122497217/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 74979 74980 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_127 : (78388 : ℝ) ≤ Real.exp (Real.sqrt 127) ∧ Real.exp (Real.sqrt 127) ≤ (78389 : ℝ) :=
  exp_sqrt_bound 127 11 (1126942766/100000000) (1126942767/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 78388 78389 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_128 : (81937 : ℝ) ≤ Real.exp (Real.sqrt 128) ∧ Real.exp (Real.sqrt 128) ≤ (81938 : ℝ) :=
  exp_sqrt_bound 128 11 (1131370849/100000000) (1131370850/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 81937 81938 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_129 : (85632 : ℝ) ≤ Real.exp (Real.sqrt 129) ∧ Real.exp (Real.sqrt 129) ≤ (85633 : ℝ) :=
  exp_sqrt_bound 129 11 (1135781669/100000000) (1135781670/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 85632 85633 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_130 : (89478 : ℝ) ≤ Real.exp (Real.sqrt 130) ∧ Real.exp (Real.sqrt 130) ≤ (89479 : ℝ) :=
  exp_sqrt_bound 130 11 (1140175425/100000000) (1140175426/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 89478 89479 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_131 : (93481 : ℝ) ≤ Real.exp (Real.sqrt 131) ∧ Real.exp (Real.sqrt 131) ≤ (93482 : ℝ) :=
  exp_sqrt_bound 131 11 (1144552314/100000000) (1144552315/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 93481 93482 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_132 : (97648 : ℝ) ≤ Real.exp (Real.sqrt 132) ∧ Real.exp (Real.sqrt 132) ≤ (97649 : ℝ) :=
  exp_sqrt_bound 132 11 (1148912529/100000000) (1148912530/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 97648 97649 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_133 : (101983 : ℝ) ≤ Real.exp (Real.sqrt 133) ∧ Real.exp (Real.sqrt 133) ≤ (101984 : ℝ) :=
  exp_sqrt_bound 133 11 (1153256259/100000000) (1153256260/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 101983 101984 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_134 : (106493 : ℝ) ≤ Real.exp (Real.sqrt 134) ∧ Real.exp (Real.sqrt 134) ≤ (106494 : ℝ) :=
  exp_sqrt_bound 134 11 (1157583690/100000000) (1157583691/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 106493 106494 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_135 : (111184 : ℝ) ≤ Real.exp (Real.sqrt 135) ∧ Real.exp (Real.sqrt 135) ≤ (111185 : ℝ) :=
  exp_sqrt_bound 135 11 (1161895003/100000000) (1161895004/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 111184 111185 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_136 : (116064 : ℝ) ≤ Real.exp (Real.sqrt 136) ∧ Real.exp (Real.sqrt 136) ≤ (116065 : ℝ) :=
  exp_sqrt_bound 136 11 (1166190378/100000000) (1166190379/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 116064 116065 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_137 : (121139 : ℝ) ≤ Real.exp (Real.sqrt 137) ∧ Real.exp (Real.sqrt 137) ≤ (121140 : ℝ) :=
  exp_sqrt_bound 137 11 (1170469991/100000000) (1170469992/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 121139 121140 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_138 : (126416 : ℝ) ≤ Real.exp (Real.sqrt 138) ∧ Real.exp (Real.sqrt 138) ≤ (126417 : ℝ) :=
  exp_sqrt_bound 138 11 (1174734012/100000000) (1174734013/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 126416 126417 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_139 : (131903 : ℝ) ≤ Real.exp (Real.sqrt 139) ∧ Real.exp (Real.sqrt 139) ≤ (131904 : ℝ) :=
  exp_sqrt_bound 139 11 (1178982612/100000000) (1178982613/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 131903 131904 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_140 : (137607 : ℝ) ≤ Real.exp (Real.sqrt 140) ∧ Real.exp (Real.sqrt 140) ≤ (137608 : ℝ) :=
  exp_sqrt_bound 140 11 (1183215956/100000000) (1183215957/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 137607 137608 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_141 : (143536 : ℝ) ≤ Real.exp (Real.sqrt 141) ∧ Real.exp (Real.sqrt 141) ≤ (143537 : ℝ) :=
  exp_sqrt_bound 141 11 (1187434208/100000000) (1187434209/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 143536 143537 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_142 : (149698 : ℝ) ≤ Real.exp (Real.sqrt 142) ∧ Real.exp (Real.sqrt 142) ≤ (149699 : ℝ) :=
  exp_sqrt_bound 142 11 (1191637528/100000000) (1191637529/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 149698 149699 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_143 : (156101 : ℝ) ≤ Real.exp (Real.sqrt 143) ∧ Real.exp (Real.sqrt 143) ≤ (156102 : ℝ) :=
  exp_sqrt_bound 143 11 (1195826074/100000000) (1195826075/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 156101 156102 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_144 : (162754 : ℝ) ≤ Real.exp (Real.sqrt 144) ∧ Real.exp (Real.sqrt 144) ≤ (162755 : ℝ) :=
  exp_sqrt_bound 144 12 (1200000000/100000000) (1200000000/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 162754 162755 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_145 : (169667 : ℝ) ≤ Real.exp (Real.sqrt 145) ∧ Real.exp (Real.sqrt 145) ≤ (169668 : ℝ) :=
  exp_sqrt_bound 145 12 (1204159457/100000000) (1204159458/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 169667 169668 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_146 : (176848 : ℝ) ≤ Real.exp (Real.sqrt 146) ∧ Real.exp (Real.sqrt 146) ≤ (176849 : ℝ) :=
  exp_sqrt_bound 146 12 (1208304597/100000000) (1208304598/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 176848 176849 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_147 : (184306 : ℝ) ≤ Real.exp (Real.sqrt 147) ∧ Real.exp (Real.sqrt 147) ≤ (184307 : ℝ) :=
  exp_sqrt_bound 147 12 (1212435565/100000000) (1212435566/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 184306 184307 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_148 : (192052 : ℝ) ≤ Real.exp (Real.sqrt 148) ∧ Real.exp (Real.sqrt 148) ≤ (192053 : ℝ) :=
  exp_sqrt_bound 148 12 (1216552506/100000000) (1216552507/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 192052 192053 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma thresh_149 : (200096 : ℝ) ≤ Real.exp (Real.sqrt 149) ∧ Real.exp (Real.sqrt 149) ≤ (200097 : ℝ) :=
  exp_sqrt_bound 149 12 (1220655561/100000000) (1220655562/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 200096 200097 (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma thresh_get (i : Nat) (hi : i < 44) :
    (threshL.getD i 0 : ℝ) ≤ Real.exp (Real.sqrt (106 + i)) ∧
    Real.exp (Real.sqrt (106 + i)) ≤ (threshU.getD i 0 : ℝ) := by
  interval_cases i
  · rw [show threshL.getD 0 0 = 29602 by decide, show threshU.getD 0 0 = 29603 by decide, show (106 : ℝ) + ((0 : ℕ) : ℝ) = 106 by norm_num]
    exact_mod_cast thresh_106
  · rw [show threshL.getD 1 0 = 31072 by decide, show threshU.getD 1 0 = 31073 by decide, show (106 : ℝ) + ((1 : ℕ) : ℝ) = 107 by norm_num]
    exact_mod_cast thresh_107
  · rw [show threshL.getD 2 0 = 32607 by decide, show threshU.getD 2 0 = 32608 by decide, show (106 : ℝ) + ((2 : ℕ) : ℝ) = 108 by norm_num]
    exact_mod_cast thresh_108
  · rw [show threshL.getD 3 0 = 34211 by decide, show threshU.getD 3 0 = 34212 by decide, show (106 : ℝ) + ((3 : ℕ) : ℝ) = 109 by norm_num]
    exact_mod_cast thresh_109
  · rw [show threshL.getD 4 0 = 35885 by decide, show threshU.getD 4 0 = 35886 by decide, show (106 : ℝ) + ((4 : ℕ) : ℝ) = 110 by norm_num]
    exact_mod_cast thresh_110
  · rw [show threshL.getD 5 0 = 37633 by decide, show threshU.getD 5 0 = 37634 by decide, show (106 : ℝ) + ((5 : ℕ) : ℝ) = 111 by norm_num]
    exact_mod_cast thresh_111
  · rw [show threshL.getD 6 0 = 39458 by decide, show threshU.getD 6 0 = 39459 by decide, show (106 : ℝ) + ((6 : ℕ) : ℝ) = 112 by norm_num]
    exact_mod_cast thresh_112
  · rw [show threshL.getD 7 0 = 41363 by decide, show threshU.getD 7 0 = 41364 by decide, show (106 : ℝ) + ((7 : ℕ) : ℝ) = 113 by norm_num]
    exact_mod_cast thresh_113
  · rw [show threshL.getD 8 0 = 43350 by decide, show threshU.getD 8 0 = 43351 by decide, show (106 : ℝ) + ((8 : ℕ) : ℝ) = 114 by norm_num]
    exact_mod_cast thresh_114
  · rw [show threshL.getD 9 0 = 45424 by decide, show threshU.getD 9 0 = 45425 by decide, show (106 : ℝ) + ((9 : ℕ) : ℝ) = 115 by norm_num]
    exact_mod_cast thresh_115
  · rw [show threshL.getD 10 0 = 47587 by decide, show threshU.getD 10 0 = 47588 by decide, show (106 : ℝ) + ((10 : ℕ) : ℝ) = 116 by norm_num]
    exact_mod_cast thresh_116
  · rw [show threshL.getD 11 0 = 49844 by decide, show threshU.getD 11 0 = 49845 by decide, show (106 : ℝ) + ((11 : ℕ) : ℝ) = 117 by norm_num]
    exact_mod_cast thresh_117
  · rw [show threshL.getD 12 0 = 52197 by decide, show threshU.getD 12 0 = 52198 by decide, show (106 : ℝ) + ((12 : ℕ) : ℝ) = 118 by norm_num]
    exact_mod_cast thresh_118
  · rw [show threshL.getD 13 0 = 54650 by decide, show threshU.getD 13 0 = 54651 by decide, show (106 : ℝ) + ((13 : ℕ) : ℝ) = 119 by norm_num]
    exact_mod_cast thresh_119
  · rw [show threshL.getD 14 0 = 57208 by decide, show threshU.getD 14 0 = 57209 by decide, show (106 : ℝ) + ((14 : ℕ) : ℝ) = 120 by norm_num]
    exact_mod_cast thresh_120
  · rw [show threshL.getD 15 0 = 59874 by decide, show threshU.getD 15 0 = 59875 by decide, show (106 : ℝ) + ((15 : ℕ) : ℝ) = 121 by norm_num]
    exact_mod_cast thresh_121
  · rw [show threshL.getD 16 0 = 62652 by decide, show threshU.getD 16 0 = 62653 by decide, show (106 : ℝ) + ((16 : ℕ) : ℝ) = 122 by norm_num]
    exact_mod_cast thresh_122
  · rw [show threshL.getD 17 0 = 65547 by decide, show threshU.getD 17 0 = 65548 by decide, show (106 : ℝ) + ((17 : ℕ) : ℝ) = 123 by norm_num]
    exact_mod_cast thresh_123
  · rw [show threshL.getD 18 0 = 68564 by decide, show threshU.getD 18 0 = 68565 by decide, show (106 : ℝ) + ((18 : ℕ) : ℝ) = 124 by norm_num]
    exact_mod_cast thresh_124
  · rw [show threshL.getD 19 0 = 71706 by decide, show threshU.getD 19 0 = 71707 by decide, show (106 : ℝ) + ((19 : ℕ) : ℝ) = 125 by norm_num]
    exact_mod_cast thresh_125
  · rw [show threshL.getD 20 0 = 74979 by decide, show threshU.getD 20 0 = 74980 by decide, show (106 : ℝ) + ((20 : ℕ) : ℝ) = 126 by norm_num]
    exact_mod_cast thresh_126
  · rw [show threshL.getD 21 0 = 78388 by decide, show threshU.getD 21 0 = 78389 by decide, show (106 : ℝ) + ((21 : ℕ) : ℝ) = 127 by norm_num]
    exact_mod_cast thresh_127
  · rw [show threshL.getD 22 0 = 81937 by decide, show threshU.getD 22 0 = 81938 by decide, show (106 : ℝ) + ((22 : ℕ) : ℝ) = 128 by norm_num]
    exact_mod_cast thresh_128
  · rw [show threshL.getD 23 0 = 85632 by decide, show threshU.getD 23 0 = 85633 by decide, show (106 : ℝ) + ((23 : ℕ) : ℝ) = 129 by norm_num]
    exact_mod_cast thresh_129
  · rw [show threshL.getD 24 0 = 89478 by decide, show threshU.getD 24 0 = 89479 by decide, show (106 : ℝ) + ((24 : ℕ) : ℝ) = 130 by norm_num]
    exact_mod_cast thresh_130
  · rw [show threshL.getD 25 0 = 93481 by decide, show threshU.getD 25 0 = 93482 by decide, show (106 : ℝ) + ((25 : ℕ) : ℝ) = 131 by norm_num]
    exact_mod_cast thresh_131
  · rw [show threshL.getD 26 0 = 97648 by decide, show threshU.getD 26 0 = 97649 by decide, show (106 : ℝ) + ((26 : ℕ) : ℝ) = 132 by norm_num]
    exact_mod_cast thresh_132
  · rw [show threshL.getD 27 0 = 101983 by decide, show threshU.getD 27 0 = 101984 by decide, show (106 : ℝ) + ((27 : ℕ) : ℝ) = 133 by norm_num]
    exact_mod_cast thresh_133
  · rw [show threshL.getD 28 0 = 106493 by decide, show threshU.getD 28 0 = 106494 by decide, show (106 : ℝ) + ((28 : ℕ) : ℝ) = 134 by norm_num]
    exact_mod_cast thresh_134
  · rw [show threshL.getD 29 0 = 111184 by decide, show threshU.getD 29 0 = 111185 by decide, show (106 : ℝ) + ((29 : ℕ) : ℝ) = 135 by norm_num]
    exact_mod_cast thresh_135
  · rw [show threshL.getD 30 0 = 116064 by decide, show threshU.getD 30 0 = 116065 by decide, show (106 : ℝ) + ((30 : ℕ) : ℝ) = 136 by norm_num]
    exact_mod_cast thresh_136
  · rw [show threshL.getD 31 0 = 121139 by decide, show threshU.getD 31 0 = 121140 by decide, show (106 : ℝ) + ((31 : ℕ) : ℝ) = 137 by norm_num]
    exact_mod_cast thresh_137
  · rw [show threshL.getD 32 0 = 126416 by decide, show threshU.getD 32 0 = 126417 by decide, show (106 : ℝ) + ((32 : ℕ) : ℝ) = 138 by norm_num]
    exact_mod_cast thresh_138
  · rw [show threshL.getD 33 0 = 131903 by decide, show threshU.getD 33 0 = 131904 by decide, show (106 : ℝ) + ((33 : ℕ) : ℝ) = 139 by norm_num]
    exact_mod_cast thresh_139
  · rw [show threshL.getD 34 0 = 137607 by decide, show threshU.getD 34 0 = 137608 by decide, show (106 : ℝ) + ((34 : ℕ) : ℝ) = 140 by norm_num]
    exact_mod_cast thresh_140
  · rw [show threshL.getD 35 0 = 143536 by decide, show threshU.getD 35 0 = 143537 by decide, show (106 : ℝ) + ((35 : ℕ) : ℝ) = 141 by norm_num]
    exact_mod_cast thresh_141
  · rw [show threshL.getD 36 0 = 149698 by decide, show threshU.getD 36 0 = 149699 by decide, show (106 : ℝ) + ((36 : ℕ) : ℝ) = 142 by norm_num]
    exact_mod_cast thresh_142
  · rw [show threshL.getD 37 0 = 156101 by decide, show threshU.getD 37 0 = 156102 by decide, show (106 : ℝ) + ((37 : ℕ) : ℝ) = 143 by norm_num]
    exact_mod_cast thresh_143
  · rw [show threshL.getD 38 0 = 162754 by decide, show threshU.getD 38 0 = 162755 by decide, show (106 : ℝ) + ((38 : ℕ) : ℝ) = 144 by norm_num]
    exact_mod_cast thresh_144
  · rw [show threshL.getD 39 0 = 169667 by decide, show threshU.getD 39 0 = 169668 by decide, show (106 : ℝ) + ((39 : ℕ) : ℝ) = 145 by norm_num]
    exact_mod_cast thresh_145
  · rw [show threshL.getD 40 0 = 176848 by decide, show threshU.getD 40 0 = 176849 by decide, show (106 : ℝ) + ((40 : ℕ) : ℝ) = 146 by norm_num]
    exact_mod_cast thresh_146
  · rw [show threshL.getD 41 0 = 184306 by decide, show threshU.getD 41 0 = 184307 by decide, show (106 : ℝ) + ((41 : ℕ) : ℝ) = 147 by norm_num]
    exact_mod_cast thresh_147
  · rw [show threshL.getD 42 0 = 192052 by decide, show threshU.getD 42 0 = 192053 by decide, show (106 : ℝ) + ((42 : ℕ) : ℝ) = 148 by norm_num]
    exact_mod_cast thresh_148
  · rw [show threshL.getD 43 0 = 200096 by decide, show threshU.getD 43 0 = 200097 by decide, show (106 : ℝ) + ((43 : ℕ) : ℝ) = 149 by norm_num]
    exact_mod_cast thresh_149

private lemma threshU_succ_eq_L (i : Nat) (hi : i < 44) :
    threshU.getD i 0 = threshL.getD i 0 + 1 := by
  have : ∀ j : Fin 44, threshU.getD j.val 0 = threshL.getD j.val 0 + 1 := by decide
  exact this ⟨i, hi⟩

private lemma Q_bracket (N : Nat) (hlo : 30004 ≤ N) (hhi : N < 200000) :
    let Q := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
    106 ≤ Q ∧ Q ≤ 148 ∧
    threshL.getD (Q - 106) 0 ≤ N ∧ N < threshU.getD (Q - 106 + 1) 0 := by
  intro Q
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hle_iff (k : ℕ) : (k : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 ↔ Real.exp (Real.sqrt k) ≤ (N : ℝ) := by
    rw [← Real.le_log_iff_exp_le hNpos, Real.sqrt_le_left hlog_nn]
  have hQ_ge : 106 ≤ Q := by
    apply Nat.le_floor
    rw [hle_iff]
    exact thresh_106.2.trans (by exact_mod_cast (show 29603 ≤ N by omega))
  have hQ_le : Q ≤ 148 := by
    by_contra hgt
    have h149 : (149 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 :=
      (show (149 : ℝ) ≤ (Q : ℝ) by exact_mod_cast (show 149 ≤ Q by omega)).trans (Nat.floor_le (sq_nonneg _))
    have h149' : ((149 : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by simpa using h149
    rw [hle_iff] at h149'
    have hL : (200096 : ℝ) ≤ (N : ℝ) := thresh_149.1.trans h149'
    have hN' : (N : ℝ) < (200000 : ℝ) := by exact_mod_cast hhi
    linarith
  have hQ_lo : (Q : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := Nat.floor_le (sq_nonneg _)
  rw [hle_iff] at hQ_lo
  have htbL := thresh_get (Q - 106) (by omega)
  rw [show (106 : ℝ) + ((Q - 106 : ℕ) : ℝ) = (Q : ℝ) by rw [Nat.cast_sub (by omega : 106 ≤ Q)]; ring] at htbL
  have hNlo_R : (threshL.getD (Q - 106) 0 : ℝ) ≤ (N : ℝ) := htbL.1.trans hQ_lo
  have hQ_hi : (Real.log (N : ℝ)) ^ 2 < ((Q + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ 2)
    push_cast; linarith
  have hlt_exp : (N : ℝ) < Real.exp (Real.sqrt ((Q + 1 : ℕ) : ℝ)) := by
    by_contra hge; push Not at hge
    have := (hle_iff (Q + 1)).mpr hge; linarith
  have htbU := thresh_get (Q - 106 + 1) (by omega)
  rw [show (106 : ℝ) + ((Q - 106 + 1 : ℕ) : ℝ) = ((Q + 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub (by omega : 106 ≤ Q)]; ring] at htbU
  have hNhi_R : (N : ℝ) < (threshU.getD (Q - 106 + 1) 0 : ℝ) := hlt_exp.trans_le htbU.2
  exact ⟨hQ_ge, hQ_le, by exact_mod_cast hNlo_R, by exact_mod_cast hNhi_R⟩

private lemma chkTree_sound (hi Q0 lhsC cBase d start k : Nat) (hk : k < 2 ^ d)
    (ht : chkTree hi Q0 lhsC cBase d start = true) (hle : start + 6 * k ≤ hi) :
    chkNQ (start + 6 * k) Q0 lhsC cBase = true := by
  induction d generalizing start k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp only [chkTree, mul_zero, add_zero] at ht hle ⊢
    rwa [if_pos hle] at ht
  | succ d ih =>
    simp only [chkTree, Bool.and_eq_true] at ht
    by_cases hh : k < 2 ^ d
    · exact ih start k hh ht.1 hle
    · have hs : k - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      have heq : start + 6 * 2 ^ d + 6 * (k - 2 ^ d) = start + 6 * k := by omega
      rw [← heq] at hle ⊢
      exact ih (start + 6 * 2 ^ d) (k - 2 ^ d) hs ht.2 hle

private lemma chkNQ_of_range (N Q : Nat) (hlo : 30004 ≤ N) (hhi : N < 200000) (hmod : N % 6 = 4)
    (hQlo : 106 ≤ Q) (hQhi : Q ≤ 148)
    (hNlo : threshL.getD (Q - 106) 0 ≤ N) (hNhi : N < threshU.getD (Q - 106 + 1) 0) :
    chkNQ N Q (((51324 * Q + 2961000) + 99) / 100) (cBaseTable.getD (Q - 106) 0) = true := by
  set i := Q - 106 with hi_def
  have hQi : Q = 106 + i := by omega
  have hi : i < 43 := by omega
  interval_cases i
  · have hQ : Q = 106 := by omega
    subst hQ
    have hL : 29602 ≤ N := by simpa only [threshL, show 106 - 106 = 0 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 31073 := by simpa only [threshU, show 106 - 106 + 1 = 1 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 31072 106 84014 2070999453684 8 30004 ((N - 30004) / 6) (by omega) chkQ_106 (by omega)
    have hN' : 30004 + 6 * ((N - 30004) / 6) = N := by omega
    have hlhs : ((51324 * 106 + 2961000) + 99) / 100 = 84014 := by decide
    have hcb : cBaseTable.getD (106 - 106) 0 = 2070999453684 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 107 := by omega
    subst hQ
    have hL : 31072 ≤ N := by simpa only [threshL, show 107 - 106 = 1 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 32608 := by simpa only [threshU, show 107 - 106 + 1 = 2 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 32602 107 84527 2089696262787 8 31072 ((N - 31072) / 6) (by omega) chkQ_107 (by omega)
    have hN' : 31072 + 6 * ((N - 31072) / 6) = N := by omega
    have hlhs : ((51324 * 107 + 2961000) + 99) / 100 = 84527 := by decide
    have hcb : cBaseTable.getD (107 - 106) 0 = 2089696262787 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 108 := by omega
    subst hQ
    have hL : 32607 ≤ N := by simpa only [threshL, show 108 - 106 = 2 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 34212 := by simpa only [threshU, show 108 - 106 + 1 = 3 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 34210 108 85040 2108772745128 9 32608 ((N - 32608) / 6) (by omega) chkQ_108 (by omega)
    have hN' : 32608 + 6 * ((N - 32608) / 6) = N := by omega
    have hlhs : ((51324 * 108 + 2961000) + 99) / 100 = 85040 := by decide
    have hcb : cBaseTable.getD (108 - 106) 0 = 2108772745128 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 109 := by omega
    subst hQ
    have hL : 34211 ≤ N := by simpa only [threshL, show 109 - 106 = 3 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 35886 := by simpa only [threshU, show 109 - 106 + 1 = 4 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 35884 109 85554 2127473332467 9 34216 ((N - 34216) / 6) (by omega) chkQ_109 (by omega)
    have hN' : 34216 + 6 * ((N - 34216) / 6) = N := by omega
    have hlhs : ((51324 * 109 + 2961000) + 99) / 100 = 85554 := by decide
    have hcb : cBaseTable.getD (109 - 106) 0 = 2127473332467 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 110 := by omega
    subst hQ
    have hL : 35885 ≤ N := by simpa only [threshL, show 110 - 106 = 4 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 37634 := by simpa only [threshU, show 110 - 106 + 1 = 5 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 37630 110 86067 2165546576690 9 35890 ((N - 35890) / 6) (by omega) chkQ_110 (by omega)
    have hN' : 35890 + 6 * ((N - 35890) / 6) = N := by omega
    have hlhs : ((51324 * 110 + 2961000) + 99) / 100 = 86067 := by decide
    have hcb : cBaseTable.getD (110 - 106) 0 = 2165546576690 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 111 := by omega
    subst hQ
    have hL : 37633 ≤ N := by simpa only [threshL, show 111 - 106 = 5 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 39459 := by simpa only [threshU, show 111 - 106 + 1 = 6 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 39454 111 86580 2178768664883 9 37636 ((N - 37636) / 6) (by omega) chkQ_111 (by omega)
    have hN' : 37636 + 6 * ((N - 37636) / 6) = N := by omega
    have hlhs : ((51324 * 111 + 2961000) + 99) / 100 = 86580 := by decide
    have hcb : cBaseTable.getD (111 - 106) 0 = 2178768664883 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 112 := by omega
    subst hQ
    have hL : 39458 ≤ N := by simpa only [threshL, show 112 - 106 = 6 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 41364 := by simpa only [threshU, show 112 - 106 + 1 = 7 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 41362 112 87093 2197993864436 9 39460 ((N - 39460) / 6) (by omega) chkQ_112 (by omega)
    have hN' : 39460 + 6 * ((N - 39460) / 6) = N := by omega
    have hlhs : ((51324 * 112 + 2961000) + 99) / 100 = 87093 := by decide
    have hcb : cBaseTable.getD (112 - 106) 0 = 2197993864436 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 113 := by omega
    subst hQ
    have hL : 41363 ≤ N := by simpa only [threshL, show 113 - 106 = 7 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 43351 := by simpa only [threshU, show 113 - 106 + 1 = 8 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 43348 113 87607 2216856922832 9 41368 ((N - 41368) / 6) (by omega) chkQ_113 (by omega)
    have hN' : 41368 + 6 * ((N - 41368) / 6) = N := by omega
    have hlhs : ((51324 * 113 + 2961000) + 99) / 100 = 87607 := by decide
    have hcb : cBaseTable.getD (113 - 106) 0 = 2216856922832 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 114 := by omega
    subst hQ
    have hL : 43350 ≤ N := by simpa only [threshL, show 114 - 106 = 8 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 45425 := by simpa only [threshU, show 114 - 106 + 1 = 9 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 45424 114 88120 2206509772472 9 43354 ((N - 43354) / 6) (by omega) chkQ_114 (by omega)
    have hN' : 43354 + 6 * ((N - 43354) / 6) = N := by omega
    have hlhs : ((51324 * 114 + 2961000) + 99) / 100 = 88120 := by decide
    have hcb : cBaseTable.getD (114 - 106) 0 = 2206509772472 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 115 := by omega
    subst hQ
    have hL : 45424 ≤ N := by simpa only [threshL, show 115 - 106 = 9 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 47588 := by simpa only [threshU, show 115 - 106 + 1 = 10 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 47584 115 88633 2230034047925 9 45424 ((N - 45424) / 6) (by omega) chkQ_115 (by omega)
    have hN' : 45424 + 6 * ((N - 45424) / 6) = N := by omega
    have hlhs : ((51324 * 115 + 2961000) + 99) / 100 = 88633 := by decide
    have hcb : cBaseTable.getD (115 - 106) 0 = 2230034047925 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 116 := by omega
    subst hQ
    have hL : 47587 ≤ N := by simpa only [threshL, show 116 - 106 = 10 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 49845 := by simpa only [threshU, show 116 - 106 + 1 = 11 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 49840 116 89146 2249022610280 9 47590 ((N - 47590) / 6) (by omega) chkQ_116 (by omega)
    have hN' : 47590 + 6 * ((N - 47590) / 6) = N := by omega
    have hlhs : ((51324 * 116 + 2961000) + 99) / 100 = 89146 := by decide
    have hcb : cBaseTable.getD (116 - 106) 0 = 2249022610280 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 117 := by omega
    subst hQ
    have hL : 49844 ≤ N := by simpa only [threshL, show 117 - 106 = 11 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 52198 := by simpa only [threshU, show 117 - 106 + 1 = 12 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 52192 117 89660 2268011172635 9 49846 ((N - 49846) / 6) (by omega) chkQ_117 (by omega)
    have hN' : 49846 + 6 * ((N - 49846) / 6) = N := by omega
    have hlhs : ((51324 * 117 + 2961000) + 99) / 100 = 89660 := by decide
    have hcb : cBaseTable.getD (117 - 106) 0 = 2268011172635 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 118 := by omega
    subst hQ
    have hL : 52197 ≤ N := by simpa only [threshL, show 118 - 106 = 12 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 54651 := by simpa only [threshU, show 118 - 106 + 1 = 13 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 54646 118 90173 2285856368798 9 52198 ((N - 52198) / 6) (by omega) chkQ_118 (by omega)
    have hN' : 52198 + 6 * ((N - 52198) / 6) = N := by omega
    have hlhs : ((51324 * 118 + 2961000) + 99) / 100 = 90173 := by decide
    have hcb : cBaseTable.getD (118 - 106) 0 = 2285856368798 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 119 := by omega
    subst hQ
    have hL : 54650 ≤ N := by simpa only [threshL, show 119 - 106 = 13 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 57209 := by simpa only [threshU, show 119 - 106 + 1 = 14 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 57208 119 90686 2308173612341 9 54652 ((N - 54652) / 6) (by omega) chkQ_119 (by omega)
    have hN' : 54652 + 6 * ((N - 54652) / 6) = N := by omega
    have hlhs : ((51324 * 119 + 2961000) + 99) / 100 = 90686 := by decide
    have hcb : cBaseTable.getD (119 - 106) 0 = 2308173612341 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 120 := by omega
    subst hQ
    have hL : 57208 ≤ N := by simpa only [threshL, show 120 - 106 = 14 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 59875 := by simpa only [threshU, show 120 - 106 + 1 = 15 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 59872 120 91199 2327178096980 9 57208 ((N - 57208) / 6) (by omega) chkQ_120 (by omega)
    have hN' : 57208 + 6 * ((N - 57208) / 6) = N := by omega
    have hlhs : ((51324 * 120 + 2961000) + 99) / 100 = 91199 := by decide
    have hcb : cBaseTable.getD (120 - 106) 0 = 2327178096980 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 121 := by omega
    subst hQ
    have hL : 59874 ≤ N := by simpa only [threshL, show 121 - 106 = 15 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 62653 := by simpa only [threshU, show 121 - 106 + 1 = 16 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 62650 121 91713 2346182581619 9 59878 ((N - 59878) / 6) (by omega) chkQ_121 (by omega)
    have hN' : 59878 + 6 * ((N - 59878) / 6) = N := by omega
    have hlhs : ((51324 * 121 + 2961000) + 99) / 100 = 91713 := by decide
    have hcb : cBaseTable.getD (121 - 106) 0 = 2346182581619 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 122 := by omega
    subst hQ
    have hL : 62652 ≤ N := by simpa only [threshL, show 122 - 106 = 16 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 65548 := by simpa only [threshU, show 122 - 106 + 1 = 17 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 65542 122 92226 2364083769384 9 62656 ((N - 62656) / 6) (by omega) chkQ_122 (by omega)
    have hN' : 62656 + 6 * ((N - 62656) / 6) = N := by omega
    have hlhs : ((51324 * 122 + 2961000) + 99) / 100 = 92226 := by decide
    have hcb : cBaseTable.getD (122 - 106) 0 = 2364083769384 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 123 := by omega
    subst hQ
    have hL : 65547 ≤ N := by simpa only [threshL, show 123 - 106 = 17 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 68565 := by simpa only [threshU, show 123 - 106 + 1 = 18 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 68560 123 92739 2377661895708 9 65548 ((N - 65548) / 6) (by omega) chkQ_123 (by omega)
    have hN' : 65548 + 6 * ((N - 65548) / 6) = N := by omega
    have hlhs : ((51324 * 123 + 2961000) + 99) / 100 = 92739 := by decide
    have hcb : cBaseTable.getD (123 - 106) 0 = 2377661895708 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 124 := by omega
    subst hQ
    have hL : 68564 ≤ N := by simpa only [threshL, show 124 - 106 = 18 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 71707 := by simpa only [threshU, show 124 - 106 + 1 = 19 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 71704 124 93252 2396603124504 10 68566 ((N - 68566) / 6) (by omega) chkQ_124 (by omega)
    have hN' : 68566 + 6 * ((N - 68566) / 6) = N := by omega
    have hlhs : ((51324 * 124 + 2961000) + 99) / 100 = 93252 := by decide
    have hcb : cBaseTable.getD (124 - 106) 0 = 2396603124504 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 125 := by omega
    subst hQ
    have hL : 71706 ≤ N := by simpa only [threshL, show 125 - 106 = 19 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 74980 := by simpa only [threshU, show 125 - 106 + 1 = 20 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 74974 125 93765 2415544353300 10 71710 ((N - 71710) / 6) (by omega) chkQ_125 (by omega)
    have hN' : 71710 + 6 * ((N - 71710) / 6) = N := by omega
    have hlhs : ((51324 * 125 + 2961000) + 99) / 100 = 93765 := by decide
    have hcb : cBaseTable.getD (125 - 106) 0 = 2415544353300 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 126 := by omega
    subst hQ
    have hL : 74979 ≤ N := by simpa only [threshL, show 126 - 106 = 20 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 78389 := by simpa only [threshU, show 126 - 106 + 1 = 21 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 78388 126 94279 2434485582096 10 74980 ((N - 74980) / 6) (by omega) chkQ_126 (by omega)
    have hN' : 74980 + 6 * ((N - 74980) / 6) = N := by omega
    have hlhs : ((51324 * 126 + 2961000) + 99) / 100 = 94279 := by decide
    have hcb : cBaseTable.getD (126 - 106) 0 = 2434485582096 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 127 := by omega
    subst hQ
    have hL : 78388 ≤ N := by simpa only [threshL, show 127 - 106 = 21 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 81938 := by simpa only [threshU, show 127 - 106 + 1 = 22 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 81934 127 94792 2453105917452 10 78388 ((N - 78388) / 6) (by omega) chkQ_127 (by omega)
    have hN' : 78388 + 6 * ((N - 78388) / 6) = N := by omega
    have hlhs : ((51324 * 127 + 2961000) + 99) / 100 = 94792 := by decide
    have hcb : cBaseTable.getD (127 - 106) 0 = 2453105917452 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 128 := by omega
    subst hQ
    have hL : 81937 ≤ N := by simpa only [threshL, show 128 - 106 = 22 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 85633 := by simpa only [threshU, show 128 - 106 + 1 = 23 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 85630 128 95305 2472044619528 10 81940 ((N - 81940) / 6) (by omega) chkQ_128 (by omega)
    have hN' : 81940 + 6 * ((N - 81940) / 6) = N := by omega
    have hlhs : ((51324 * 128 + 2961000) + 99) / 100 = 95305 := by decide
    have hcb : cBaseTable.getD (128 - 106) 0 = 2472044619528 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 129 := by omega
    subst hQ
    have hL : 85632 ≤ N := by simpa only [threshL, show 129 - 106 = 23 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 89479 := by simpa only [threshU, show 129 - 106 + 1 = 24 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 89476 129 95818 2485844670588 10 85636 ((N - 85636) / 6) (by omega) chkQ_129 (by omega)
    have hN' : 85636 + 6 * ((N - 85636) / 6) = N := by omega
    have hlhs : ((51324 * 129 + 2961000) + 99) / 100 = 95818 := by decide
    have hcb : cBaseTable.getD (129 - 106) 0 = 2485844670588 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 130 := by omega
    subst hQ
    have hL : 89478 ≤ N := by simpa only [threshL, show 130 - 106 = 24 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 93482 := by simpa only [threshU, show 130 - 106 + 1 = 25 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 93478 130 96332 2519768091490 10 89482 ((N - 89482) / 6) (by omega) chkQ_130 (by omega)
    have hN' : 89482 + 6 * ((N - 89482) / 6) = N := by omega
    have hlhs : ((51324 * 130 + 2961000) + 99) / 100 = 96332 := by decide
    have hcb : cBaseTable.getD (130 - 106) 0 = 2519768091490 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 131 := by omega
    subst hQ
    have hL : 93481 ≤ N := by simpa only [threshL, show 131 - 106 = 25 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 97649 := by simpa only [threshU, show 131 - 106 + 1 = 26 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 97648 131 96845 2538494003275 10 93484 ((N - 93484) / 6) (by omega) chkQ_131 (by omega)
    have hN' : 93484 + 6 * ((N - 93484) / 6) = N := by omega
    have hlhs : ((51324 * 131 + 2961000) + 99) / 100 = 96845 := by decide
    have hcb : cBaseTable.getD (131 - 106) 0 = 2538494003275 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 132 := by omega
    subst hQ
    have hL : 97648 ≤ N := by simpa only [threshL, show 132 - 106 = 26 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 101984 := by simpa only [threshU, show 132 - 106 + 1 = 27 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 101980 132 97358 2557528372300 10 97648 ((N - 97648) / 6) (by omega) chkQ_132 (by omega)
    have hN' : 97648 + 6 * ((N - 97648) / 6) = N := by omega
    have hlhs : ((51324 * 132 + 2961000) + 99) / 100 = 97358 := by decide
    have hcb : cBaseTable.getD (132 - 106) 0 = 2557528372300 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 133 := by omega
    subst hQ
    have hL : 101983 ≤ N := by simpa only [threshL, show 133 - 106 = 27 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 106494 := by simpa only [threshU, show 133 - 106 + 1 = 28 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 106492 133 97871 2579469737620 10 101986 ((N - 101986) / 6) (by omega) chkQ_133 (by omega)
    have hN' : 101986 + 6 * ((N - 101986) / 6) = N := by omega
    have hlhs : ((51324 * 133 + 2961000) + 99) / 100 = 97871 := by decide
    have hcb : cBaseTable.getD (133 - 106) 0 = 2579469737620 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 134 := by omega
    subst hQ
    have hL : 106493 ≤ N := by simpa only [threshL, show 134 - 106 = 28 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 111185 := by simpa only [threshU, show 134 - 106 + 1 = 29 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 111184 134 98385 2597527487416 10 106498 ((N - 106498) / 6) (by omega) chkQ_134 (by omega)
    have hN' : 106498 + 6 * ((N - 106498) / 6) = N := by omega
    have hlhs : ((51324 * 134 + 2961000) + 99) / 100 = 98385 := by decide
    have hcb : cBaseTable.getD (134 - 106) 0 = 2597527487416 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 135 := by omega
    subst hQ
    have hL : 111184 ≤ N := by simpa only [threshL, show 135 - 106 = 29 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 116065 := by simpa only [threshU, show 135 - 106 + 1 = 30 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 116062 135 98898 2616574368640 10 111184 ((N - 111184) / 6) (by omega) chkQ_135 (by omega)
    have hN' : 111184 + 6 * ((N - 111184) / 6) = N := by omega
    have hlhs : ((51324 * 135 + 2961000) + 99) / 100 = 98898 := by decide
    have hcb : cBaseTable.getD (135 - 106) 0 = 2616574368640 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 136 := by omega
    subst hQ
    have hL : 116064 ≤ N := by simpa only [threshL, show 136 - 106 = 30 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 121140 := by simpa only [threshU, show 136 - 106 + 1 = 31 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 121138 136 99411 2635621249864 10 116068 ((N - 116068) / 6) (by omega) chkQ_136 (by omega)
    have hN' : 116068 + 6 * ((N - 116068) / 6) = N := by omega
    have hlhs : ((51324 * 136 + 2961000) + 99) / 100 = 99411 := by decide
    have hcb : cBaseTable.getD (136 - 106) 0 = 2635621249864 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 137 := by omega
    subst hQ
    have hL : 121139 ≤ N := by simpa only [threshL, show 137 - 106 = 31 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 126417 := by simpa only [threshU, show 137 - 106 + 1 = 32 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 126412 137 99924 2654371325383 10 121144 ((N - 121144) / 6) (by omega) chkQ_137 (by omega)
    have hN' : 121144 + 6 * ((N - 121144) / 6) = N := by omega
    have hlhs : ((51324 * 137 + 2961000) + 99) / 100 = 99924 := by decide
    have hcb : cBaseTable.getD (137 - 106) 0 = 2654371325383 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 138 := by omega
    subst hQ
    have hL : 126416 ≤ N := by simpa only [threshL, show 138 - 106 = 32 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 131904 := by simpa only [threshU, show 138 - 106 + 1 = 33 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 131902 138 100438 2649959155906 10 126418 ((N - 126418) / 6) (by omega) chkQ_138 (by omega)
    have hN' : 126418 + 6 * ((N - 126418) / 6) = N := by omega
    have hlhs : ((51324 * 138 + 2961000) + 99) / 100 = 100438 := by decide
    have hcb : cBaseTable.getD (138 - 106) 0 = 2649959155906 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 139 := by omega
    subst hQ
    have hL : 131903 ≤ N := by simpa only [threshL, show 139 - 106 = 33 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 137608 := by simpa only [threshU, show 139 - 106 + 1 = 34 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 137602 139 100951 2668532327467 10 131908 ((N - 131908) / 6) (by omega) chkQ_139 (by omega)
    have hN' : 131908 + 6 * ((N - 131908) / 6) = N := by omega
    have hlhs : ((51324 * 139 + 2961000) + 99) / 100 = 100951 := by decide
    have hcb : cBaseTable.getD (139 - 106) 0 = 2668532327467 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 140 := by omega
    subst hQ
    have hL : 137607 ≤ N := by simpa only [threshL, show 140 - 106 = 34 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 143537 := by simpa only [threshU, show 140 - 106 + 1 = 35 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 143536 140 101464 2687395890220 10 137608 ((N - 137608) / 6) (by omega) chkQ_140 (by omega)
    have hN' : 137608 + 6 * ((N - 137608) / 6) = N := by omega
    have hlhs : ((51324 * 140 + 2961000) + 99) / 100 = 101464 := by decide
    have hcb : cBaseTable.getD (140 - 106) 0 = 2687395890220 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 141 := by omega
    subst hQ
    have hL : 143536 ≤ N := by simpa only [threshL, show 141 - 106 = 35 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 149699 := by simpa only [threshU, show 141 - 106 + 1 = 36 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 149698 141 101977 2701596837337 11 143536 ((N - 143536) / 6) (by omega) chkQ_141 (by omega)
    have hN' : 143536 + 6 * ((N - 143536) / 6) = N := by omega
    have hlhs : ((51324 * 141 + 2961000) + 99) / 100 = 101977 := by decide
    have hcb : cBaseTable.getD (141 - 106) 0 = 2701596837337 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 142 := by omega
    subst hQ
    have hL : 149698 ≤ N := by simpa only [threshL, show 142 - 106 = 36 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 156102 := by simpa only [threshU, show 142 - 106 + 1 = 37 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 156100 142 102491 2719482448586 11 149698 ((N - 149698) / 6) (by omega) chkQ_142 (by omega)
    have hN' : 149698 + 6 * ((N - 149698) / 6) = N := by omega
    have hlhs : ((51324 * 142 + 2961000) + 99) / 100 = 102491 := by decide
    have hcb : cBaseTable.getD (142 - 106) 0 = 2719482448586 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 143 := by omega
    subst hQ
    have hL : 156101 ≤ N := by simpa only [threshL, show 143 - 106 = 37 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 162755 := by simpa only [threshU, show 143 - 106 + 1 = 38 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 162754 143 103004 2740602709853 11 156106 ((N - 156106) / 6) (by omega) chkQ_143 (by omega)
    have hN' : 156106 + 6 * ((N - 156106) / 6) = N := by omega
    have hlhs : ((51324 * 143 + 2961000) + 99) / 100 = 103004 := by decide
    have hcb : cBaseTable.getD (143 - 106) 0 = 2740602709853 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 144 := by omega
    subst hQ
    have hL : 162754 ≤ N := by simpa only [threshL, show 144 - 106 = 38 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 169668 := by simpa only [threshU, show 144 - 106 + 1 = 39 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 169666 144 103517 2759435097224 11 162754 ((N - 162754) / 6) (by omega) chkQ_144 (by omega)
    have hN' : 162754 + 6 * ((N - 162754) / 6) = N := by omega
    have hlhs : ((51324 * 144 + 2961000) + 99) / 100 = 103517 := by decide
    have hcb : cBaseTable.getD (144 - 106) 0 = 2759435097224 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 145 := by omega
    subst hQ
    have hL : 169667 ≤ N := by simpa only [threshL, show 145 - 106 = 39 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 176849 := by simpa only [threshU, show 145 - 106 + 1 = 40 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 176848 145 104030 2781757486985 11 169672 ((N - 169672) / 6) (by omega) chkQ_145 (by omega)
    have hN' : 169672 + 6 * ((N - 169672) / 6) = N := by omega
    have hlhs : ((51324 * 145 + 2961000) + 99) / 100 = 104030 := by decide
    have hcb : cBaseTable.getD (145 - 106) 0 = 2781757486985 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 146 := by omega
    subst hQ
    have hL : 176848 ≤ N := by simpa only [threshL, show 146 - 106 = 40 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 184307 := by simpa only [threshU, show 146 - 106 + 1 = 41 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 184306 146 104544 2799702195968 11 176848 ((N - 176848) / 6) (by omega) chkQ_146 (by omega)
    have hN' : 176848 + 6 * ((N - 176848) / 6) = N := by omega
    have hlhs : ((51324 * 146 + 2961000) + 99) / 100 = 104544 := by decide
    have hcb : cBaseTable.getD (146 - 106) 0 = 2799702195968 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 147 := by omega
    subst hQ
    have hL : 184306 ≤ N := by simpa only [threshL, show 147 - 106 = 41 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 192053 := by simpa only [threshU, show 147 - 106 + 1 = 42 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 192052 147 105057 2818550820476 11 184306 ((N - 184306) / 6) (by omega) chkQ_147 (by omega)
    have hN' : 184306 + 6 * ((N - 184306) / 6) = N := by omega
    have hlhs : ((51324 * 147 + 2961000) + 99) / 100 = 105057 := by decide
    have hcb : cBaseTable.getD (147 - 106) 0 = 2818550820476 := by decide
    simpa only [hlhs, hcb, hN'] using h
  · have hQ : Q = 148 := by omega
    subst hQ
    have hL : 192052 ≤ N := by simpa only [threshL, show 148 - 106 = 42 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNlo
    have hU : N < 200097 := by simpa only [threshU, show 148 - 106 + 1 = 43 by decide, List.getD_cons_zero, List.getD_cons_succ] using hNhi
    have h := chkTree_sound 199996 148 105570 2837399444984 11 192052 ((N - 192052) / 6) (by omega) chkQ_148 (by omega)
    have hN' : 192052 + 6 * ((N - 192052) / 6) = N := by omega
    have hlhs : ((51324 * 148 + 2961000) + 99) / 100 = 105570 := by decide
    have hcb : cBaseTable.getD (148 - 106) 0 = 2837399444984 := by decide
    simpa only [hlhs, hcb, hN'] using h

private lemma stripStep_spec (m d : ℕ) (hd : 0 < d) :
    let m' := if m % d == 0 then m / d else m
    m' ∣ m ∧ (0 < m → 0 < m') ∧ (∀ q : ℕ, q.Prime → Nat.Coprime q d → q ∣ m → q ∣ m') := by
  intro m'
  by_cases h : m % d = 0
  · have hdv : d ∣ m := Nat.dvd_of_mod_eq_zero h
    simp only [m', h, beq_self_eq_true, ↓reduceIte]
    refine ⟨Nat.div_dvd_of_dvd hdv, fun hm => Nat.div_pos (Nat.le_of_dvd hm hdv) hd, ?_⟩
    intro q hq hcop hqm
    exact hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hdv).symm ▸ hqm)
  · simp only [m', h, beq_iff_eq, ↓reduceIte]
    exact ⟨dvd_rfl, id, fun _ _ _ hq => hq⟩

private lemma s23_spec (m : ℕ) (hm : 0 < m) :
    0 < s23 m ∧ s23 m ∣ m ∧ (∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ m → q ∣ s23 m) := by
  have hc (q d : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) (hd : d = 2^16 ∨ d = 2^8 ∨ d = 2^4 ∨ d = 2^2 ∨ d = 2 ∨ d = 3^8 ∨ d = 3^4 ∨ d = 3^2 ∨ d = 3) :
      Nat.Coprime q d := by
    have h2 : Nat.Coprime q 2 := (hq.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    have h3 : Nat.Coprime q 3 := (hq.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2.pow_right 16
    · exact h2.pow_right 8
    · exact h2.pow_right 4
    · exact h2.pow_right 2
    · exact h2
    · exact h3.pow_right 8
    · exact h3.pow_right 4
    · exact h3.pow_right 2
    · exact h3
  unfold s23
  have s1 := stripStep_spec m 65536 (by decide)
  set m1 := if m % 65536 == 0 then m / 65536 else m
  have s2 := stripStep_spec m1 256 (by decide)
  set m2 := if m1 % 256 == 0 then m1 / 256 else m1
  have s3 := stripStep_spec m2 16 (by decide)
  set m3 := if m2 % 16 == 0 then m2 / 16 else m2
  have s4 := stripStep_spec m3 4 (by decide)
  set m4 := if m3 % 4 == 0 then m3 / 4 else m3
  have s5 := stripStep_spec m4 2 (by decide)
  set m5 := if m4 % 2 == 0 then m4 / 2 else m4
  have s6 := stripStep_spec m5 6561 (by decide)
  set m6 := if m5 % 6561 == 0 then m5 / 6561 else m5
  have s7 := stripStep_spec m6 81 (by decide)
  set m7 := if m6 % 81 == 0 then m6 / 81 else m6
  have s8 := stripStep_spec m7 9 (by decide)
  set m8 := if m7 % 9 == 0 then m7 / 9 else m7
  have s9 := stripStep_spec m8 3 (by decide)
  refine ⟨s9.2.1 (s8.2.1 (s7.2.1 (s6.2.1 (s5.2.1 (s4.2.1 (s3.2.1 (s2.2.1 (s1.2.1 hm)))))))),
    s9.1.trans (s8.1.trans (s7.1.trans (s6.1.trans (s5.1.trans (s4.1.trans (s3.1.trans (s2.1.trans s1.1))))))), ?_⟩
  intro q hq h5 hqm
  exact s9.2.2 q hq (hc q 3 hq h5 (by omega))
    (s8.2.2 q hq (hc q 9 hq h5 (by omega))
      (s7.2.2 q hq (hc q 81 hq h5 (by omega))
        (s6.2.2 q hq (hc q 6561 hq h5 (by omega))
          (s5.2.2 q hq (hc q 2 hq h5 (by omega))
            (s4.2.2 q hq (hc q 4 hq h5 (by omega))
              (s3.2.2 q hq (hc q 16 hq h5 (by omega))
                (s2.2.2 q hq (hc q 256 hq h5 (by omega))
                  (s1.2.2 q hq (hc q 65536 hq h5 (by omega)) hqm))))))))

private lemma stripG_spec (fuel c g : ℕ) (hc : 0 < c) (hg : 0 < g) :
    0 < stripG fuel c g ∧ stripG fuel c g ∣ c ∧
    (∀ q : ℕ, q.Prime → Nat.Coprime q g → q ∣ c → q ∣ stripG fuel c g) := by
  induction fuel generalizing c with
  | zero => exact ⟨hc, dvd_rfl, fun _ _ _ h => h⟩
  | succ k ih =>
    simp only [stripG]
    set d := Nat.gcd c g
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left g hc
    have hd_c : d ∣ c := Nat.gcd_dvd_left c g
    have hd_g : d ∣ g := Nat.gcd_dvd_right c g
    split_ifs with h1
    · exact ⟨hc, dvd_rfl, fun _ _ _ h => h⟩
    · have hrec := ih (c / d) (Nat.div_pos (Nat.le_of_dvd hc hd_c) hd_pos)
      refine ⟨hrec.1, hrec.2.1.trans (Nat.div_dvd_of_dvd hd_c), ?_⟩
      intro q hq hcop hqc
      apply hrec.2.2 q hq hcop
      have hqd : q ∣ d * (c / d) := (Nat.mul_div_cancel' hd_c).symm ▸ hqc
      exact (hcop.coprime_dvd_right hd_g).dvd_of_dvd_mul_left hqd

private lemma prod_dvd_of_primeFactors_subset {s : Finset ℕ} {c : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ c) : (∏ p ∈ s, p) ∣ c := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p := (hs a (Finset.mem_insert_self a s)).1
    have ha_d := (hs a (Finset.mem_insert_self a s)).2
    have hrest := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_p (hs p (Finset.mem_insert_of_mem hp)).1).mpr fun heq => ha (heq ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hrest

private lemma prime_dvd_list_prod {l : List ℕ} {q : ℕ} (hq : q.Prime)
    (hl : ∀ p ∈ l, p.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => simp at hd; exact absurd hd hq.ne_one
  | cons a rest ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqa | hqr
    · have := (Nat.prime_dvd_prime_iff_eq hq (hl a (by simp))).mp hqa
      subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (fun p hp => hl p (by simp [hp])) hqr)

private lemma nodup_prod_squarefree {l : List ℕ} (hnd : l.Nodup) (hp : ∀ p ∈ l, p.Prime) :
    Squarefree l.prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hnd
    have hpr : ∀ p ∈ rest, p.Prime := fun p h => hp p (by simp [h])
    rw [List.prod_cons, Nat.squarefree_mul_iff]
    refine ⟨?_, (hp a (by simp)).squarefree, ih hnd' hpr⟩
    exact (hp a (by simp)).coprime_iff_not_dvd.mpr fun hdiv =>
      hn (prime_dvd_list_prod (hp a (by simp)) hpr hdiv)

private lemma P317_squarefree : Squarefree P317 := by
  rw [← P317_eq]
  exact nodup_prod_squarefree primes317_nodup (fun p hp => (primes317_ge5 p hp).2.2)

private lemma prime_dvd_P317_mem {q : ℕ} (hq : q.Prime) (hd : q ∣ P317) : q ∈ primes317 := by
  rw [← P317_eq] at hd
  exact prime_dvd_list_prod hq (fun p hp => (primes317_ge5 p hp).2.2) hd

private lemma prime_dvd_gcd_P317_iff {m p : ℕ} (hp : p ∈ primes317) :
    p ∣ Nat.gcd m P317 ↔ p ∣ m := by
  have hpP := (primes317_ge5 p hp).2.2
  have hp_dvd_P : p ∣ P317 := by rw [← P317_eq]; exact List.dvd_prod hp
  constructor
  · exact fun h => h.trans (Nat.gcd_dvd_left m P317)
  · exact fun h => Nat.dvd_gcd h hp_dvd_P

private lemma prime_dvd_gcd_P148_iff {m p : ℕ} (hp : p ∈ p148) :
    p ∣ Nat.gcd m P148 ↔ p ∣ m := by
  have hp_dvd_P : p ∣ P148 := by rw [← P148_eq]; exact List.dvd_prod hp
  constructor
  · exact fun h => h.trans (Nat.gcd_dvd_left m P148)
  · exact fun h => Nat.dvd_gcd h hp_dvd_P

private lemma ceil_mul_sound (f mul : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : x * (S : ℝ) ≤ (f : ℝ)) (hmul : y * (S : ℝ) ≤ (mul : ℝ)) :
    (x * y) * (S : ℝ) ≤ (((f * mul + S - 1) / S : ℕ) : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Spos
  have h1 : (x * y) * (S : ℝ) * (S : ℝ) ≤ ((f * mul : ℕ) : ℝ) := by
    push_cast
    have hxy : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ (f : ℝ) * (mul : ℝ) :=
      mul_le_mul hf hmul (mul_nonneg hy hSR.le) (le_trans (mul_nonneg hx hSR.le) hf)
    linarith
  have hdiv : ((f * mul : ℕ) : ℝ) ≤ (((f * mul + S - 1) / S : ℕ) : ℝ) * (S : ℝ) := by
    have hnat : f * mul ≤ ((f * mul + S - 1) / S) * S := by
      have hS : S = 10000000 := rfl
      have hdm := Nat.div_add_mod (f * mul + S - 1) S
      have hmd := Nat.mod_lt (f * mul + S - 1) Spos
      rw [hS] at hdm hmd ⊢
      omega
    exact_mod_cast hnat
  exact le_of_mul_le_mul_right (h1.trans hdiv) hSR

private lemma chkBig_sound (N m g f b1 b2 : ℕ) (hm : 0 < m) (hm_lt : m < 200005)
    (hg_eq : g = Nat.gcd m P317)
    (isMid : Bool) (hrel : if isMid then m = N + 2 else m = N ∨ m = N + 4)
    (hb1 : (if isMid then 331 * S ≤ b1 * 329 else 330 * S ≤ b1 * 329))
    (hb2 : (if isMid then 331 * 331 * S ≤ b2 * (329 * 329) else 330 * 330 * S ≤ b2 * (329 * 329)))
    (x : ℝ) (hx : 0 ≤ x) (hxf : x * (S : ℝ) ≤ (f : ℝ)) :
    let aLoc (p : ℕ) : ℝ :=
      if p = 2 then 1 else if p = 3 then 2
      else if p ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
      else if p ∣ N ∨ p ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
    (x * ∏ p ∈ m.primeFactors.filter (fun p => 317 < p), (1 + aLoc p)) * (S : ℝ) ≤
      (chkBig m g f b1 b2 : ℝ) := by
  intro aLoc
  have hP317_pos : 0 < P317 := by rw [← P317_eq]; exact List.prod_pos fun p hp => (primes317_ge5 p hp).2.2.pos
  have hg_pos : 0 < g := by rw [hg_eq]; exact Nat.gcd_pos_of_pos_right m hP317_pos
  have hg_m : g ∣ m := by rw [hg_eq]; exact Nat.gcd_dvd_left m P317
  have hs23 := s23_spec m hm
  have hsq_g : Squarefree g := P317_squarefree.squarefree_of_dvd (by rw [hg_eq]; exact Nat.gcd_dvd_right m P317)
  have hg_s23 : g ∣ s23 m := by
    rw [(Nat.prod_primeFactors_of_squarefree hsq_g).symm]
    apply prod_dvd_of_primeFactors_subset
    intro p hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hpg := (Nat.mem_primeFactors.mp hp).2.1
    have hmem := prime_dvd_P317_mem hpp (hpg.trans (by rw [hg_eq]; exact Nat.gcd_dvd_right m P317))
    exact ⟨hpp, hs23.2.2 p hpp (primes317_ge5 p hmem).1 (hpg.trans hg_m)⟩
  have hdiv_pos : 0 < s23 m / g := Nat.div_pos (Nat.le_of_dvd hs23.1 hg_s23) hg_pos
  have hc_spec := stripG_spec 7 (s23 m / g) g hdiv_pos hg_pos
  set c := stripG 7 (s23 m / g) g
  have hc_dvd : c ∣ m := hc_spec.2.1.trans ((Nat.div_dvd_of_dvd hg_s23).trans hs23.2.1)
  have hc_big : ∀ q : ℕ, q.Prime → 317 < q → q ∣ m → q ∣ c := by
    intro q hq hq317 hqm
    have hcop_g : Nat.Coprime q g :=
      hq.coprime_iff_not_dvd.mpr fun hqg =>
        have hmem := prime_dvd_P317_mem hq (hqg.trans (by rw [hg_eq]; exact Nat.gcd_dvd_right m P317))
        by have := (primes317_ge5 q hmem).2.1; omega
    have hqs23 : q ∣ s23 m := hs23.2.2 q hq (by omega) hqm
    have hqdiv : q ∣ s23 m / g := hcop_g.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hg_s23).symm ▸ hqs23)
    exact hc_spec.2.2 q hq hcop_g hqdiv
  set pf := m.primeFactors.filter (fun p => 317 < p)
  have hge331 : ∀ p ∈ pf, 331 ≤ p := by
    intro p hp; simp only [pf, Finset.mem_filter, Nat.mem_primeFactors] at hp
    by_contra hlt; exact no_prime_318_330 p (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hp.1.1
  have hprod_dvd : (∏ p ∈ pf, p) ∣ c := prod_dvd_of_primeFactors_subset fun p hp => by
    simp only [pf, Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact ⟨hp.1.1, hc_big p hp.1.1 hp.2 hp.1.2.1⟩
  have hpow_le : 331 ^ pf.card ≤ c := by
    rw [show (331 : ℕ) ^ pf.card = ∏ _p ∈ pf, 331 by simp]
    exact (Finset.prod_le_prod (fun _ _ => by omega) hge331).trans (Nat.le_of_dvd hc_spec.1 hprod_dvd)
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Spos
  have hnn : ∀ p ∈ pf, 0 ≤ 1 + aLoc p := by
    intro p hp; have hp331 := hge331 p hp; have hp_r : (331 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp331
    simp only [aLoc, show p ≠ 2 by omega, show p ≠ 3 by omega, if_false]
    have hpm2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    split_ifs
    · exact add_nonneg zero_le_one (div_nonneg (by norm_num) hpm2.le)
    · have : 0 ≤ ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2 := div_nonneg (by linarith) (sq_nonneg _); linarith
    · have h4 : (4 : ℝ) / ((p : ℝ) - 2) ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hpm2)]; nlinarith
      rw [neg_div]; linarith
  have hprod_nn : 0 ≤ ∏ p ∈ pf, (1 + aLoc p) := Finset.prod_nonneg hnn
  have hb_each : ∀ p ∈ pf, 1 + aLoc p ≤ (if isMid then (331 : ℝ) / 329 else (330 : ℝ) / 329) := by
    intro p hp; have hp331 := hge331 p hp; have hp_r : (331 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp331
    have hp_dm : p ∣ m := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
    simp only [aLoc, show p ≠ 2 by omega, show p ≠ 3 by omega, if_false]
    cases isMid
    · simp only [Bool.false_eq_true, if_false] at hrel ⊢
      have hnm : ¬ p ∣ N + 2 := by
        intro hm2; rcases hrel with hm_eq | hm_eq
        · rw [hm_eq] at hp_dm
          have h2 : p ∣ 2 := (Nat.dvd_add_right hp_dm).mp hm2
          have := Nat.le_of_dvd (by decide) h2; omega
        · rw [hm_eq] at hp_dm
          have h2 : p ∣ 2 := (Nat.dvd_add_right hm2).mp (by rwa [show N + 4 = N + 2 + 2 by omega] at hp_dm)
          have := Nat.le_of_dvd (by decide) h2; omega
      rw [if_neg hnm, if_pos (by rcases hrel with hm_eq | hm_eq; exact Or.inl (hm_eq ▸ hp_dm); exact Or.inr (hm_eq ▸ hp_dm))]
      have : ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2 ≤ 1 / 329 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 2)) (by norm_num : (0 : ℝ) < 329)]; nlinarith
      linarith
    · simp only [if_true] at hrel ⊢; rw [if_pos (hrel ▸ hp_dm)]
      have : (2 : ℝ) / ((p : ℝ) - 2) ≤ 2 / 329 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
  have hprod_le : ∏ p ∈ pf, (1 + aLoc p) ≤
      (if isMid then (331 : ℝ) / 329 else (330 : ℝ) / 329) ^ pf.card :=
    (Finset.prod_le_prod hnn hb_each).trans (by rw [Finset.prod_const])
  have hge1 : (1 : ℝ) ≤ (if isMid then (331 : ℝ) / 329 else (330 : ℝ) / 329) := by cases isMid <;> norm_num
  unfold chkBig
  change (x * ∏ p ∈ pf, (1 + aLoc p)) * (S : ℝ) ≤ (if c > 1 then (f * (if c < 109561 then b1 else b2) + S - 1) / S else f : ℕ)
  by_cases hc1 : c > 1
  · rw [if_pos hc1]
    by_cases hclt : c < 109561
    · rw [if_pos hclt]
      have hcard1 : pf.card ≤ 1 := by by_contra h; have := (Nat.pow_le_pow_right (by norm_num) (show 2 ≤ pf.card by omega)).trans hpow_le; omega
      have hy : ∏ p ∈ pf, (1 + aLoc p) ≤ (b1 : ℝ) / (S : ℝ) := by
        refine (hprod_le.trans (pow_le_pow_right₀ hge1 hcard1)).trans ?_
        rw [pow_one]; cases isMid
        · simp only [Bool.false_eq_true, if_false] at hb1 ⊢; rw [div_le_div_iff₀ (by norm_num) hSR]; exact_mod_cast hb1
        · simp only [if_true] at hb1 ⊢; rw [div_le_div_iff₀ (by norm_num) hSR]; exact_mod_cast hb1
      exact ceil_mul_sound f b1 x _ hx hprod_nn hxf ((le_div_iff₀ hSR).mp hy)
    · rw [if_neg hclt]
      have hcard2 : pf.card ≤ 2 := by
        by_contra h
        have h3 := (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ pf.card by omega)).trans hpow_le
        have := Nat.le_of_dvd hm hc_dvd; omega
      have hy : ∏ p ∈ pf, (1 + aLoc p) ≤ (b2 : ℝ) / (S : ℝ) := by
        refine (hprod_le.trans (pow_le_pow_right₀ hge1 hcard2)).trans ?_
        cases isMid
        · simp only [Bool.false_eq_true, if_false] at hb2 ⊢
          rw [show ((330 : ℝ) / 329) ^ 2 = (330 * 330 : ℝ) / (329 * 329) by norm_num, div_le_div_iff₀ (by norm_num) hSR]
          exact_mod_cast hb2
        · simp only [if_true] at hb2 ⊢
          rw [show ((331 : ℝ) / 329) ^ 2 = (331 * 331 : ℝ) / (329 * 329) by norm_num, div_le_div_iff₀ (by norm_num) hSR]
          exact_mod_cast hb2
      exact ceil_mul_sound f b2 x _ hx hprod_nn hxf ((le_div_iff₀ hSR).mp hy)
  · rw [if_neg hc1]
    have hcard0 : pf.card = 0 := by
      by_contra hne
      have := (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ pf.card by omega)).trans hpow_le
      omega
    rw [Finset.card_eq_zero.mp hcard0, Finset.prod_empty, mul_one]
    exact hxf

/-! ### Part 5: Generic primorial-tree branch helpers -/

private lemma gcd_eq_one_of_gcd_mul_left {g a b : ℕ} (h : Nat.gcd g (a * b) = 1) :
    Nat.gcd g a = 1 :=
  (Nat.coprime_mul_iff_right.mp h).1

private lemma gcd_eq_one_of_gcd_mul_right {g a b : ℕ} (h : Nat.gcd g (a * b) = 1) :
    Nat.gcd g b = 1 :=
  (Nat.coprime_mul_iff_right.mp h).2

private lemma fLeaf_sound (g f : ℕ) (x : ℝ) (p mul num : ℕ) (hp5 : 5 ≤ p)
    (hmul : num * S ≤ mul * (p - 4)) (hnum_nn : 0 ≤ (num : ℝ))
    (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * (if Nat.gcd g p == 1 then (1 : ℝ) else (num : ℝ) / ((p : ℝ) - 4))) * (S : ℝ) ≤
      (if Nat.gcd g p == 1 then f else (f * mul + 9999999) / 10000000 : ℕ) := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Spos
  by_cases h : Nat.gcd g p = 1
  · simp only [h, beq_self_eq_true, ↓reduceIte, mul_one]; exact hf
  · simp only [h, beq_iff_eq, ↓reduceIte]
    have hmulR : (num : ℝ) / ((p : ℝ) - 4) * (S : ℝ) ≤ (mul : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 4)]
      have h0 : ((num * S : ℕ) : ℝ) ≤ ((mul * (p - 4) : ℕ) : ℝ) := by exact_mod_cast hmul
      push_cast [Nat.cast_sub (show 4 ≤ p by omega)] at h0
      exact h0
    have hcm := ceil_mul_sound f mul x ((num : ℝ) / ((p : ℝ) - 4)) hx (div_nonneg hnum_nn (by linarith)) hf hmulR
    have heqS : (f * mul + S - 1) / S = (f * mul + 9999999) / 10000000 := by
      have hS : S = 10000000 := rfl
      rw [hS, show f * mul + 10000000 - 1 = f * mul + 9999999 by omega]
    rwa [heqS] at hcm

private lemma fNode_sound (g f : ℕ) (x rL rR : ℝ) (pL pR : ℕ) (fL fR : ℕ)
    (hrL_nn : 0 ≤ rL) (hrR_nn : 0 ≤ rR)
    (hskipL : Nat.gcd g pL = 1 → rL = 1) (hskipR : Nat.gcd g pR = 1 → rR = 1)
    (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ))
    (hL : (x * rL) * (S : ℝ) ≤ (fL : ℝ))
    (hR : (x * rL) * (S : ℝ) ≤ (fL : ℝ) → ((x * rL) * rR) * (S : ℝ) ≤ (fR : ℝ)) :
    (x * (rL * rR)) * (S : ℝ) ≤
      ((if Nat.gcd g (pL * pR) == 1 then f else fR : ℕ) : ℝ) := by
  by_cases h1 : Nat.gcd g (pL * pR) = 1
  · rw [if_pos (by simp [h1])]
    rw [hskipL (gcd_eq_one_of_gcd_mul_left h1), hskipR (gcd_eq_one_of_gcd_mul_right h1), mul_one, mul_one]
    exact hf
  · rw [if_neg (by simp [h1]), ← mul_assoc]
    exact hR hL

private lemma gcd_prime_eq_one_iff_not_dvd {g p : ℕ} (hp : p.Prime) :
    Nat.gcd g p = 1 ↔ ¬ p ∣ g := by
  rw [Nat.gcd_comm]
  exact hp.coprime_iff_not_dvd

private lemma fLeaf_eq_factor {g p : ℕ} (hp : p.Prime) (val : ℝ) :
    (if Nat.gcd g p == 1 then (1 : ℝ) else val) = (if p ∣ g then val else 1) := by
  by_cases hd : p ∣ g
  · have hne : Nat.gcd g p ≠ 1 := mt (gcd_prime_eq_one_iff_not_dvd hp).mp (not_not.mpr hd)
    simp [hd, hne]
  · have heq : Nat.gcd g p = 1 := (gcd_prime_eq_one_iff_not_dvd hp).mpr hd
    simp [hd, heq]

private lemma prod_skip_of_gcd {g : ℕ} {ps : List ℕ} (hnd : ∀ p ∈ ps, p.Prime)
    (hg : Nat.gcd g ps.prod = 1) (val : ℕ → ℝ) :
    ∏ p ∈ ps.toFinset, (if p ∣ g then val p else 1) = 1 := by
  apply Finset.prod_eq_one
  intro p hp
  have hm := List.mem_toFinset.mp hp
  have hp_dvd : p ∣ ps.prod := List.dvd_prod hm
  have h1 : Nat.gcd g p = 1 :=
    Nat.eq_one_of_dvd_one (hg ▸ Nat.dvd_gcd (Nat.gcd_dvd_left g p) ((Nat.gcd_dvd_right g p).trans hp_dvd))
  have hndvd : ¬ p ∣ g := (gcd_prime_eq_one_iff_not_dvd (hnd p hm)).mp h1
  simp [hndvd]

private lemma list_prod_union_disj {l1 l2 : List ℕ} (hd : ∀ x ∈ l1, x ∉ l2) (f : ℕ → ℝ) :
    ∏ x ∈ (l1 ++ l2).toFinset, f x = (∏ x ∈ l1.toFinset, f x) * (∏ x ∈ l2.toFinset, f x) := by
  rw [List.toFinset_append, Finset.prod_union]
  rw [Finset.disjoint_left]; intro x h1 h2
  exact hd x (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)

private lemma list_sum_union_disj {l1 l2 : List ℕ} (hd : ∀ x ∈ l1, x ∉ l2) (f : ℕ → ℝ) :
    ∑ x ∈ (l1 ++ l2).toFinset, f x = (∑ x ∈ l1.toFinset, f x) + (∑ x ∈ l2.toFinset, f x) := by
  rw [List.toFinset_append, Finset.sum_union]
  rw [Finset.disjoint_left]; intro x h1 h2
  exact hd x (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)

private lemma mulMid_0_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulMid_0 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([5] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 5 == 1 then f0 else (f0 * 30000000 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 5 30000000 3 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 5)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (5 : ℝ) - 2 = 3 by norm_num, show (5 : ℝ) - 3 = 2 by norm_num, show (5 : ℝ) - 4 = 1 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([7] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 7 == 1 then f0 else (f0 * 16666667 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 7 16666667 5 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 7)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (7 : ℝ) - 2 = 5 by norm_num, show (7 : ℝ) - 3 = 4 by norm_num, show (7 : ℝ) - 4 = 3 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([5, 7] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 35 == 1 then f0 else let f0 := (if Nat.gcd g 5 == 1 then f0 else (f0 * 30000000 + 9999999) / 10000000); (if Nat.gcd g 7 == 1 then f0 else (f0 * 16666667 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([5, 7] : List ℕ) = [5] ++ [7] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 35 = 1
    · have hsk' : Nat.gcd g (([5] : List ℕ).prod * ([7] : List ℕ).prod) = 1 := by
        rwa [show ([5] : List ℕ).prod * ([7] : List ℕ).prod = 35 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [5] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([11] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 11 == 1 then f0 else (f0 * 12857143 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 11 12857143 9 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 11)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (11 : ℝ) - 2 = 9 by norm_num, show (11 : ℝ) - 3 = 8 by norm_num, show (11 : ℝ) - 4 = 7 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([13] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 13 == 1 then f0 else (f0 * 12222223 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 13 12222223 11 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 13)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (13 : ℝ) - 2 = 11 by norm_num, show (13 : ℝ) - 3 = 10 by norm_num, show (13 : ℝ) - 4 = 9 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([11, 13] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 143 == 1 then f0 else let f0 := (if Nat.gcd g 11 == 1 then f0 else (f0 * 12857143 + 9999999) / 10000000); (if Nat.gcd g 13 == 1 then f0 else (f0 * 12222223 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([11, 13] : List ℕ) = [11] ++ [13] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 143 = 1
    · have hsk' : Nat.gcd g (([11] : List ℕ).prod * ([13] : List ℕ).prod) = 1 := by
        rwa [show ([11] : List ℕ).prod * ([13] : List ℕ).prod = 143 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [11] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([5, 7, 11, 13] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 5005 == 1 then f0 else let f0 := (if Nat.gcd g 35 == 1 then f0 else let f0 := (if Nat.gcd g 5 == 1 then f0 else (f0 * 30000000 + 9999999) / 10000000); (if Nat.gcd g 7 == 1 then f0 else (f0 * 16666667 + 9999999) / 10000000)); (if Nat.gcd g 143 == 1 then f0 else let f0 := (if Nat.gcd g 11 == 1 then f0 else (f0 * 12857143 + 9999999) / 10000000); (if Nat.gcd g 13 == 1 then f0 else (f0 * 12222223 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([5, 7, 11, 13] : List ℕ) = [5, 7] ++ [11, 13] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 5005 = 1
    · have hsk' : Nat.gcd g (([5, 7] : List ℕ).prod * ([11, 13] : List ℕ).prod) = 1 := by
        rwa [show ([5, 7] : List ℕ).prod * ([11, 13] : List ℕ).prod = 5005 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [5, 7] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([17] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 17 == 1 then f0 else (f0 * 11538462 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 17 11538462 15 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 17)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (17 : ℝ) - 2 = 15 by norm_num, show (17 : ℝ) - 3 = 14 by norm_num, show (17 : ℝ) - 4 = 13 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([19] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 19 == 1 then f0 else (f0 * 11333334 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 19 11333334 17 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 19)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (19 : ℝ) - 2 = 17 by norm_num, show (19 : ℝ) - 3 = 16 by norm_num, show (19 : ℝ) - 4 = 15 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([17, 19] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 323 == 1 then f0 else let f0 := (if Nat.gcd g 17 == 1 then f0 else (f0 * 11538462 + 9999999) / 10000000); (if Nat.gcd g 19 == 1 then f0 else (f0 * 11333334 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([17, 19] : List ℕ) = [17] ++ [19] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 323 = 1
    · have hsk' : Nat.gcd g (([17] : List ℕ).prod * ([19] : List ℕ).prod) = 1 := by
        rwa [show ([17] : List ℕ).prod * ([19] : List ℕ).prod = 323 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [17] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([23] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 23 == 1 then f0 else (f0 * 11052632 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 23 11052632 21 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 23)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (23 : ℝ) - 2 = 21 by norm_num, show (23 : ℝ) - 3 = 20 by norm_num, show (23 : ℝ) - 4 = 19 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 29 == 1 then f0 else (f0 * 10800000 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 29 10800000 27 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 29)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (29 : ℝ) - 2 = 27 by norm_num, show (29 : ℝ) - 3 = 26 by norm_num, show (29 : ℝ) - 4 = 25 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 667 == 1 then f0 else let f0 := (if Nat.gcd g 23 == 1 then f0 else (f0 * 11052632 + 9999999) / 10000000); (if Nat.gcd g 29 == 1 then f0 else (f0 * 10800000 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([23, 29] : List ℕ) = [23] ++ [29] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 667 = 1
    · have hsk' : Nat.gcd g (([23] : List ℕ).prod * ([29] : List ℕ).prod) = 1 := by
        rwa [show ([23] : List ℕ).prod * ([29] : List ℕ).prod = 667 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [23] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 215441 == 1 then f0 else let f0 := (if Nat.gcd g 323 == 1 then f0 else let f0 := (if Nat.gcd g 17 == 1 then f0 else (f0 * 11538462 + 9999999) / 10000000); (if Nat.gcd g 19 == 1 then f0 else (f0 * 11333334 + 9999999) / 10000000)); (if Nat.gcd g 667 == 1 then f0 else let f0 := (if Nat.gcd g 23 == 1 then f0 else (f0 * 11052632 + 9999999) / 10000000); (if Nat.gcd g 29 == 1 then f0 else (f0 * 10800000 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([17, 19, 23, 29] : List ℕ) = [17, 19] ++ [23, 29] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 215441 = 1
    · have hsk' : Nat.gcd g (([17, 19] : List ℕ).prod * ([23, 29] : List ℕ).prod) = 1 := by
        rwa [show ([17, 19] : List ℕ).prod * ([23, 29] : List ℕ).prod = 215441 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [17, 19] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 1078282205 == 1 then f0 else let f0 := (if Nat.gcd g 5005 == 1 then f0 else let f0 := (if Nat.gcd g 35 == 1 then f0 else let f0 := (if Nat.gcd g 5 == 1 then f0 else (f0 * 30000000 + 9999999) / 10000000); (if Nat.gcd g 7 == 1 then f0 else (f0 * 16666667 + 9999999) / 10000000)); (if Nat.gcd g 143 == 1 then f0 else let f0 := (if Nat.gcd g 11 == 1 then f0 else (f0 * 12857143 + 9999999) / 10000000); (if Nat.gcd g 13 == 1 then f0 else (f0 * 12222223 + 9999999) / 10000000))); (if Nat.gcd g 215441 == 1 then f0 else let f0 := (if Nat.gcd g 323 == 1 then f0 else let f0 := (if Nat.gcd g 17 == 1 then f0 else (f0 * 11538462 + 9999999) / 10000000); (if Nat.gcd g 19 == 1 then f0 else (f0 * 11333334 + 9999999) / 10000000)); (if Nat.gcd g 667 == 1 then f0 else let f0 := (if Nat.gcd g 23 == 1 then f0 else (f0 * 11052632 + 9999999) / 10000000); (if Nat.gcd g 29 == 1 then f0 else (f0 * 10800000 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ) = [5, 7, 11, 13] ++ [17, 19, 23, 29] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 1078282205 = 1
    · have hsk' : Nat.gcd g (([5, 7, 11, 13] : List ℕ).prod * ([17, 19, 23, 29] : List ℕ).prod) = 1 := by
        rwa [show ([5, 7, 11, 13] : List ℕ).prod * ([17, 19, 23, 29] : List ℕ).prod = 1078282205 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [5, 7, 11, 13] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulMid_1_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulMid_1 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([31] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 31 == 1 then f0 else (f0 * 10740741 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 31 10740741 29 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 31)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (31 : ℝ) - 2 = 29 by norm_num, show (31 : ℝ) - 3 = 28 by norm_num, show (31 : ℝ) - 4 = 27 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([37] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 37 == 1 then f0 else (f0 * 10606061 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 37 10606061 35 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 37)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (37 : ℝ) - 2 = 35 by norm_num, show (37 : ℝ) - 3 = 34 by norm_num, show (37 : ℝ) - 4 = 33 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([31, 37] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 1147 == 1 then f0 else let f0 := (if Nat.gcd g 31 == 1 then f0 else (f0 * 10740741 + 9999999) / 10000000); (if Nat.gcd g 37 == 1 then f0 else (f0 * 10606061 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([31, 37] : List ℕ) = [31] ++ [37] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 1147 = 1
    · have hsk' : Nat.gcd g (([31] : List ℕ).prod * ([37] : List ℕ).prod) = 1 := by
        rwa [show ([31] : List ℕ).prod * ([37] : List ℕ).prod = 1147 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [31] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([41] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 41 == 1 then f0 else (f0 * 10540541 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 41 10540541 39 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 41)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (41 : ℝ) - 2 = 39 by norm_num, show (41 : ℝ) - 3 = 38 by norm_num, show (41 : ℝ) - 4 = 37 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([43] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 43 == 1 then f0 else (f0 * 10512821 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 43 10512821 41 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 43)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (43 : ℝ) - 2 = 41 by norm_num, show (43 : ℝ) - 3 = 40 by norm_num, show (43 : ℝ) - 4 = 39 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([41, 43] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 1763 == 1 then f0 else let f0 := (if Nat.gcd g 41 == 1 then f0 else (f0 * 10540541 + 9999999) / 10000000); (if Nat.gcd g 43 == 1 then f0 else (f0 * 10512821 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([41, 43] : List ℕ) = [41] ++ [43] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 1763 = 1
    · have hsk' : Nat.gcd g (([41] : List ℕ).prod * ([43] : List ℕ).prod) = 1 := by
        rwa [show ([41] : List ℕ).prod * ([43] : List ℕ).prod = 1763 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [41] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([31, 37, 41, 43] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 2022161 == 1 then f0 else let f0 := (if Nat.gcd g 1147 == 1 then f0 else let f0 := (if Nat.gcd g 31 == 1 then f0 else (f0 * 10740741 + 9999999) / 10000000); (if Nat.gcd g 37 == 1 then f0 else (f0 * 10606061 + 9999999) / 10000000)); (if Nat.gcd g 1763 == 1 then f0 else let f0 := (if Nat.gcd g 41 == 1 then f0 else (f0 * 10540541 + 9999999) / 10000000); (if Nat.gcd g 43 == 1 then f0 else (f0 * 10512821 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([31, 37, 41, 43] : List ℕ) = [31, 37] ++ [41, 43] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 2022161 = 1
    · have hsk' : Nat.gcd g (([31, 37] : List ℕ).prod * ([41, 43] : List ℕ).prod) = 1 := by
        rwa [show ([31, 37] : List ℕ).prod * ([41, 43] : List ℕ).prod = 2022161 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [31, 37] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([47] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 47 == 1 then f0 else (f0 * 10465117 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 47 10465117 45 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 47)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (47 : ℝ) - 2 = 45 by norm_num, show (47 : ℝ) - 3 = 44 by norm_num, show (47 : ℝ) - 4 = 43 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([53] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 53 == 1 then f0 else (f0 * 10408164 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 53 10408164 51 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 53)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (53 : ℝ) - 2 = 51 by norm_num, show (53 : ℝ) - 3 = 50 by norm_num, show (53 : ℝ) - 4 = 49 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([47, 53] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 2491 == 1 then f0 else let f0 := (if Nat.gcd g 47 == 1 then f0 else (f0 * 10465117 + 9999999) / 10000000); (if Nat.gcd g 53 == 1 then f0 else (f0 * 10408164 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([47, 53] : List ℕ) = [47] ++ [53] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 2491 = 1
    · have hsk' : Nat.gcd g (([47] : List ℕ).prod * ([53] : List ℕ).prod) = 1 := by
        rwa [show ([47] : List ℕ).prod * ([53] : List ℕ).prod = 2491 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [47] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([59] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 59 == 1 then f0 else (f0 * 10363637 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 59 10363637 57 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 59)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (59 : ℝ) - 2 = 57 by norm_num, show (59 : ℝ) - 3 = 56 by norm_num, show (59 : ℝ) - 4 = 55 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 61 == 1 then f0 else (f0 * 10350878 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 61 10350878 59 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 61)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (61 : ℝ) - 2 = 59 by norm_num, show (61 : ℝ) - 3 = 58 by norm_num, show (61 : ℝ) - 4 = 57 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 3599 == 1 then f0 else let f0 := (if Nat.gcd g 59 == 1 then f0 else (f0 * 10363637 + 9999999) / 10000000); (if Nat.gcd g 61 == 1 then f0 else (f0 * 10350878 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([59, 61] : List ℕ) = [59] ++ [61] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 3599 = 1
    · have hsk' : Nat.gcd g (([59] : List ℕ).prod * ([61] : List ℕ).prod) = 1 := by
        rwa [show ([59] : List ℕ).prod * ([61] : List ℕ).prod = 3599 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [59] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 8965109 == 1 then f0 else let f0 := (if Nat.gcd g 2491 == 1 then f0 else let f0 := (if Nat.gcd g 47 == 1 then f0 else (f0 * 10465117 + 9999999) / 10000000); (if Nat.gcd g 53 == 1 then f0 else (f0 * 10408164 + 9999999) / 10000000)); (if Nat.gcd g 3599 == 1 then f0 else let f0 := (if Nat.gcd g 59 == 1 then f0 else (f0 * 10363637 + 9999999) / 10000000); (if Nat.gcd g 61 == 1 then f0 else (f0 * 10350878 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([47, 53, 59, 61] : List ℕ) = [47, 53] ++ [59, 61] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 8965109 = 1
    · have hsk' : Nat.gcd g (([47, 53] : List ℕ).prod * ([59, 61] : List ℕ).prod) = 1 := by
        rwa [show ([47, 53] : List ℕ).prod * ([59, 61] : List ℕ).prod = 8965109 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [47, 53] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 18128893780549 == 1 then f0 else let f0 := (if Nat.gcd g 2022161 == 1 then f0 else let f0 := (if Nat.gcd g 1147 == 1 then f0 else let f0 := (if Nat.gcd g 31 == 1 then f0 else (f0 * 10740741 + 9999999) / 10000000); (if Nat.gcd g 37 == 1 then f0 else (f0 * 10606061 + 9999999) / 10000000)); (if Nat.gcd g 1763 == 1 then f0 else let f0 := (if Nat.gcd g 41 == 1 then f0 else (f0 * 10540541 + 9999999) / 10000000); (if Nat.gcd g 43 == 1 then f0 else (f0 * 10512821 + 9999999) / 10000000))); (if Nat.gcd g 8965109 == 1 then f0 else let f0 := (if Nat.gcd g 2491 == 1 then f0 else let f0 := (if Nat.gcd g 47 == 1 then f0 else (f0 * 10465117 + 9999999) / 10000000); (if Nat.gcd g 53 == 1 then f0 else (f0 * 10408164 + 9999999) / 10000000)); (if Nat.gcd g 3599 == 1 then f0 else let f0 := (if Nat.gcd g 59 == 1 then f0 else (f0 * 10363637 + 9999999) / 10000000); (if Nat.gcd g 61 == 1 then f0 else (f0 * 10350878 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ) = [31, 37, 41, 43] ++ [47, 53, 59, 61] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 18128893780549 = 1
    · have hsk' : Nat.gcd g (([31, 37, 41, 43] : List ℕ).prod * ([47, 53, 59, 61] : List ℕ).prod) = 1 := by
        rwa [show ([31, 37, 41, 43] : List ℕ).prod * ([47, 53, 59, 61] : List ℕ).prod = 18128893780549 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [31, 37, 41, 43] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulMid_2_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulMid_2 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([67] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 67 == 1 then f0 else (f0 * 10317461 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 67 10317461 65 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 67)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (67 : ℝ) - 2 = 65 by norm_num, show (67 : ℝ) - 3 = 64 by norm_num, show (67 : ℝ) - 4 = 63 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([71] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 71 == 1 then f0 else (f0 * 10298508 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 71 10298508 69 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 71)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (71 : ℝ) - 2 = 69 by norm_num, show (71 : ℝ) - 3 = 68 by norm_num, show (71 : ℝ) - 4 = 67 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([67, 71] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 4757 == 1 then f0 else let f0 := (if Nat.gcd g 67 == 1 then f0 else (f0 * 10317461 + 9999999) / 10000000); (if Nat.gcd g 71 == 1 then f0 else (f0 * 10298508 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([67, 71] : List ℕ) = [67] ++ [71] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 4757 = 1
    · have hsk' : Nat.gcd g (([67] : List ℕ).prod * ([71] : List ℕ).prod) = 1 := by
        rwa [show ([67] : List ℕ).prod * ([71] : List ℕ).prod = 4757 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [67] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([73] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 73 == 1 then f0 else (f0 * 10289856 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 73 10289856 71 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 73)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (73 : ℝ) - 2 = 71 by norm_num, show (73 : ℝ) - 3 = 70 by norm_num, show (73 : ℝ) - 4 = 69 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([79] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 79 == 1 then f0 else (f0 * 10266667 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 79 10266667 77 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 79)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (79 : ℝ) - 2 = 77 by norm_num, show (79 : ℝ) - 3 = 76 by norm_num, show (79 : ℝ) - 4 = 75 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([73, 79] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 5767 == 1 then f0 else let f0 := (if Nat.gcd g 73 == 1 then f0 else (f0 * 10289856 + 9999999) / 10000000); (if Nat.gcd g 79 == 1 then f0 else (f0 * 10266667 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([73, 79] : List ℕ) = [73] ++ [79] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 5767 = 1
    · have hsk' : Nat.gcd g (([73] : List ℕ).prod * ([79] : List ℕ).prod) = 1 := by
        rwa [show ([73] : List ℕ).prod * ([79] : List ℕ).prod = 5767 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [73] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([67, 71, 73, 79] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 27433619 == 1 then f0 else let f0 := (if Nat.gcd g 4757 == 1 then f0 else let f0 := (if Nat.gcd g 67 == 1 then f0 else (f0 * 10317461 + 9999999) / 10000000); (if Nat.gcd g 71 == 1 then f0 else (f0 * 10298508 + 9999999) / 10000000)); (if Nat.gcd g 5767 == 1 then f0 else let f0 := (if Nat.gcd g 73 == 1 then f0 else (f0 * 10289856 + 9999999) / 10000000); (if Nat.gcd g 79 == 1 then f0 else (f0 * 10266667 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([67, 71, 73, 79] : List ℕ) = [67, 71] ++ [73, 79] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 27433619 = 1
    · have hsk' : Nat.gcd g (([67, 71] : List ℕ).prod * ([73, 79] : List ℕ).prod) = 1 := by
        rwa [show ([67, 71] : List ℕ).prod * ([73, 79] : List ℕ).prod = 27433619 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [67, 71] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([83] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 83 == 1 then f0 else (f0 * 10253165 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 83 10253165 81 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 83)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (83 : ℝ) - 2 = 81 by norm_num, show (83 : ℝ) - 3 = 80 by norm_num, show (83 : ℝ) - 4 = 79 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([89] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 89 == 1 then f0 else (f0 * 10235295 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 89 10235295 87 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 89)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (89 : ℝ) - 2 = 87 by norm_num, show (89 : ℝ) - 3 = 86 by norm_num, show (89 : ℝ) - 4 = 85 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([83, 89] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 7387 == 1 then f0 else let f0 := (if Nat.gcd g 83 == 1 then f0 else (f0 * 10253165 + 9999999) / 10000000); (if Nat.gcd g 89 == 1 then f0 else (f0 * 10235295 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([83, 89] : List ℕ) = [83] ++ [89] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 7387 = 1
    · have hsk' : Nat.gcd g (([83] : List ℕ).prod * ([89] : List ℕ).prod) = 1 := by
        rwa [show ([83] : List ℕ).prod * ([89] : List ℕ).prod = 7387 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [83] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([97] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 97 == 1 then f0 else (f0 * 10215054 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 97 10215054 95 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 97)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (97 : ℝ) - 2 = 95 by norm_num, show (97 : ℝ) - 3 = 94 by norm_num, show (97 : ℝ) - 4 = 93 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 101 == 1 then f0 else (f0 * 10206186 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 101 10206186 99 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 101)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (101 : ℝ) - 2 = 99 by norm_num, show (101 : ℝ) - 3 = 98 by norm_num, show (101 : ℝ) - 4 = 97 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 9797 == 1 then f0 else let f0 := (if Nat.gcd g 97 == 1 then f0 else (f0 * 10215054 + 9999999) / 10000000); (if Nat.gcd g 101 == 1 then f0 else (f0 * 10206186 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([97, 101] : List ℕ) = [97] ++ [101] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 9797 = 1
    · have hsk' : Nat.gcd g (([97] : List ℕ).prod * ([101] : List ℕ).prod) = 1 := by
        rwa [show ([97] : List ℕ).prod * ([101] : List ℕ).prod = 9797 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [97] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 72370439 == 1 then f0 else let f0 := (if Nat.gcd g 7387 == 1 then f0 else let f0 := (if Nat.gcd g 83 == 1 then f0 else (f0 * 10253165 + 9999999) / 10000000); (if Nat.gcd g 89 == 1 then f0 else (f0 * 10235295 + 9999999) / 10000000)); (if Nat.gcd g 9797 == 1 then f0 else let f0 := (if Nat.gcd g 97 == 1 then f0 else (f0 * 10215054 + 9999999) / 10000000); (if Nat.gcd g 101 == 1 then f0 else (f0 * 10206186 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([83, 89, 97, 101] : List ℕ) = [83, 89] ++ [97, 101] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 72370439 = 1
    · have hsk' : Nat.gcd g (([83, 89] : List ℕ).prod * ([97, 101] : List ℕ).prod) = 1 := by
        rwa [show ([83, 89] : List ℕ).prod * ([97, 101] : List ℕ).prod = 72370439 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [83, 89] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 1985383050388741 == 1 then f0 else let f0 := (if Nat.gcd g 27433619 == 1 then f0 else let f0 := (if Nat.gcd g 4757 == 1 then f0 else let f0 := (if Nat.gcd g 67 == 1 then f0 else (f0 * 10317461 + 9999999) / 10000000); (if Nat.gcd g 71 == 1 then f0 else (f0 * 10298508 + 9999999) / 10000000)); (if Nat.gcd g 5767 == 1 then f0 else let f0 := (if Nat.gcd g 73 == 1 then f0 else (f0 * 10289856 + 9999999) / 10000000); (if Nat.gcd g 79 == 1 then f0 else (f0 * 10266667 + 9999999) / 10000000))); (if Nat.gcd g 72370439 == 1 then f0 else let f0 := (if Nat.gcd g 7387 == 1 then f0 else let f0 := (if Nat.gcd g 83 == 1 then f0 else (f0 * 10253165 + 9999999) / 10000000); (if Nat.gcd g 89 == 1 then f0 else (f0 * 10235295 + 9999999) / 10000000)); (if Nat.gcd g 9797 == 1 then f0 else let f0 := (if Nat.gcd g 97 == 1 then f0 else (f0 * 10215054 + 9999999) / 10000000); (if Nat.gcd g 101 == 1 then f0 else (f0 * 10206186 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ) = [67, 71, 73, 79] ++ [83, 89, 97, 101] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 1985383050388741 = 1
    · have hsk' : Nat.gcd g (([67, 71, 73, 79] : List ℕ).prod * ([83, 89, 97, 101] : List ℕ).prod) = 1 := by
        rwa [show ([67, 71, 73, 79] : List ℕ).prod * ([83, 89, 97, 101] : List ℕ).prod = 1985383050388741 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [67, 71, 73, 79] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulMid_3_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulMid_3 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([103] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 103 == 1 then f0 else (f0 * 10202021 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 103 10202021 101 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 103)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (103 : ℝ) - 2 = 101 by norm_num, show (103 : ℝ) - 3 = 100 by norm_num, show (103 : ℝ) - 4 = 99 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([107] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 107 == 1 then f0 else (f0 * 10194175 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 107 10194175 105 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 107)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (107 : ℝ) - 2 = 105 by norm_num, show (107 : ℝ) - 3 = 104 by norm_num, show (107 : ℝ) - 4 = 103 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([103, 107] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 11021 == 1 then f0 else let f0 := (if Nat.gcd g 103 == 1 then f0 else (f0 * 10202021 + 9999999) / 10000000); (if Nat.gcd g 107 == 1 then f0 else (f0 * 10194175 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([103, 107] : List ℕ) = [103] ++ [107] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 11021 = 1
    · have hsk' : Nat.gcd g (([103] : List ℕ).prod * ([107] : List ℕ).prod) = 1 := by
        rwa [show ([103] : List ℕ).prod * ([107] : List ℕ).prod = 11021 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [103] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([109] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 109 == 1 then f0 else (f0 * 10190477 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 109 10190477 107 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 109)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (109 : ℝ) - 2 = 107 by norm_num, show (109 : ℝ) - 3 = 106 by norm_num, show (109 : ℝ) - 4 = 105 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([113] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 113 == 1 then f0 else (f0 * 10183487 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 113 10183487 111 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 113)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (113 : ℝ) - 2 = 111 by norm_num, show (113 : ℝ) - 3 = 110 by norm_num, show (113 : ℝ) - 4 = 109 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([109, 113] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 12317 == 1 then f0 else let f0 := (if Nat.gcd g 109 == 1 then f0 else (f0 * 10190477 + 9999999) / 10000000); (if Nat.gcd g 113 == 1 then f0 else (f0 * 10183487 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([109, 113] : List ℕ) = [109] ++ [113] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 12317 = 1
    · have hsk' : Nat.gcd g (([109] : List ℕ).prod * ([113] : List ℕ).prod) = 1 := by
        rwa [show ([109] : List ℕ).prod * ([113] : List ℕ).prod = 12317 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [109] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([103, 107, 109, 113] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 135745657 == 1 then f0 else let f0 := (if Nat.gcd g 11021 == 1 then f0 else let f0 := (if Nat.gcd g 103 == 1 then f0 else (f0 * 10202021 + 9999999) / 10000000); (if Nat.gcd g 107 == 1 then f0 else (f0 * 10194175 + 9999999) / 10000000)); (if Nat.gcd g 12317 == 1 then f0 else let f0 := (if Nat.gcd g 109 == 1 then f0 else (f0 * 10190477 + 9999999) / 10000000); (if Nat.gcd g 113 == 1 then f0 else (f0 * 10183487 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([103, 107, 109, 113] : List ℕ) = [103, 107] ++ [109, 113] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 135745657 = 1
    · have hsk' : Nat.gcd g (([103, 107] : List ℕ).prod * ([109, 113] : List ℕ).prod) = 1 := by
        rwa [show ([103, 107] : List ℕ).prod * ([109, 113] : List ℕ).prod = 135745657 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [103, 107] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([127] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 127 == 1 then f0 else (f0 * 10162602 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 127 10162602 125 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 127)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (127 : ℝ) - 2 = 125 by norm_num, show (127 : ℝ) - 3 = 124 by norm_num, show (127 : ℝ) - 4 = 123 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([131] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 131 == 1 then f0 else (f0 * 10157481 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 131 10157481 129 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 131)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (131 : ℝ) - 2 = 129 by norm_num, show (131 : ℝ) - 3 = 128 by norm_num, show (131 : ℝ) - 4 = 127 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([127, 131] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 16637 == 1 then f0 else let f0 := (if Nat.gcd g 127 == 1 then f0 else (f0 * 10162602 + 9999999) / 10000000); (if Nat.gcd g 131 == 1 then f0 else (f0 * 10157481 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([127, 131] : List ℕ) = [127] ++ [131] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 16637 = 1
    · have hsk' : Nat.gcd g (([127] : List ℕ).prod * ([131] : List ℕ).prod) = 1 := by
        rwa [show ([127] : List ℕ).prod * ([131] : List ℕ).prod = 16637 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [127] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([137] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 137 == 1 then f0 else (f0 * 10150376 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 137 10150376 135 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 137)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (137 : ℝ) - 2 = 135 by norm_num, show (137 : ℝ) - 3 = 134 by norm_num, show (137 : ℝ) - 4 = 133 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 139 == 1 then f0 else (f0 * 10148149 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 139 10148149 137 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 139)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (139 : ℝ) - 2 = 137 by norm_num, show (139 : ℝ) - 3 = 136 by norm_num, show (139 : ℝ) - 4 = 135 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 19043 == 1 then f0 else let f0 := (if Nat.gcd g 137 == 1 then f0 else (f0 * 10150376 + 9999999) / 10000000); (if Nat.gcd g 139 == 1 then f0 else (f0 * 10148149 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([137, 139] : List ℕ) = [137] ++ [139] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 19043 = 1
    · have hsk' : Nat.gcd g (([137] : List ℕ).prod * ([139] : List ℕ).prod) = 1 := by
        rwa [show ([137] : List ℕ).prod * ([139] : List ℕ).prod = 19043 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [137] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 316818391 == 1 then f0 else let f0 := (if Nat.gcd g 16637 == 1 then f0 else let f0 := (if Nat.gcd g 127 == 1 then f0 else (f0 * 10162602 + 9999999) / 10000000); (if Nat.gcd g 131 == 1 then f0 else (f0 * 10157481 + 9999999) / 10000000)); (if Nat.gcd g 19043 == 1 then f0 else let f0 := (if Nat.gcd g 137 == 1 then f0 else (f0 * 10150376 + 9999999) / 10000000); (if Nat.gcd g 139 == 1 then f0 else (f0 * 10148149 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([127, 131, 137, 139] : List ℕ) = [127, 131] ++ [137, 139] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 316818391 = 1
    · have hsk' : Nat.gcd g (([127, 131] : List ℕ).prod * ([137, 139] : List ℕ).prod) = 1 := by
        rwa [show ([127, 131] : List ℕ).prod * ([137, 139] : List ℕ).prod = 316818391 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [127, 131] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 43006720635977887 == 1 then f0 else let f0 := (if Nat.gcd g 135745657 == 1 then f0 else let f0 := (if Nat.gcd g 11021 == 1 then f0 else let f0 := (if Nat.gcd g 103 == 1 then f0 else (f0 * 10202021 + 9999999) / 10000000); (if Nat.gcd g 107 == 1 then f0 else (f0 * 10194175 + 9999999) / 10000000)); (if Nat.gcd g 12317 == 1 then f0 else let f0 := (if Nat.gcd g 109 == 1 then f0 else (f0 * 10190477 + 9999999) / 10000000); (if Nat.gcd g 113 == 1 then f0 else (f0 * 10183487 + 9999999) / 10000000))); (if Nat.gcd g 316818391 == 1 then f0 else let f0 := (if Nat.gcd g 16637 == 1 then f0 else let f0 := (if Nat.gcd g 127 == 1 then f0 else (f0 * 10162602 + 9999999) / 10000000); (if Nat.gcd g 131 == 1 then f0 else (f0 * 10157481 + 9999999) / 10000000)); (if Nat.gcd g 19043 == 1 then f0 else let f0 := (if Nat.gcd g 137 == 1 then f0 else (f0 * 10150376 + 9999999) / 10000000); (if Nat.gcd g 139 == 1 then f0 else (f0 * 10148149 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ) = [103, 107, 109, 113] ++ [127, 131, 137, 139] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 43006720635977887 = 1
    · have hsk' : Nat.gcd g (([103, 107, 109, 113] : List ℕ).prod * ([127, 131, 137, 139] : List ℕ).prod) = 1 := by
        rwa [show ([103, 107, 109, 113] : List ℕ).prod * ([127, 131, 137, 139] : List ℕ).prod = 43006720635977887 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [103, 107, 109, 113] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulMid_4_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulMid_4 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([149] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 149 == 1 then f0 else (f0 * 10137932 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 149 10137932 147 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 149)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (149 : ℝ) - 2 = 147 by norm_num, show (149 : ℝ) - 3 = 146 by norm_num, show (149 : ℝ) - 4 = 145 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([151] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 151 == 1 then f0 else (f0 * 10136055 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 151 10136055 149 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 151)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (151 : ℝ) - 2 = 149 by norm_num, show (151 : ℝ) - 3 = 148 by norm_num, show (151 : ℝ) - 4 = 147 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([149, 151] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 22499 == 1 then f0 else let f0 := (if Nat.gcd g 149 == 1 then f0 else (f0 * 10137932 + 9999999) / 10000000); (if Nat.gcd g 151 == 1 then f0 else (f0 * 10136055 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([149, 151] : List ℕ) = [149] ++ [151] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 22499 = 1
    · have hsk' : Nat.gcd g (([149] : List ℕ).prod * ([151] : List ℕ).prod) = 1 := by
        rwa [show ([149] : List ℕ).prod * ([151] : List ℕ).prod = 22499 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [149] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([157] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 157 == 1 then f0 else (f0 * 10130719 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 157 10130719 155 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 157)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (157 : ℝ) - 2 = 155 by norm_num, show (157 : ℝ) - 3 = 154 by norm_num, show (157 : ℝ) - 4 = 153 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([163] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 163 == 1 then f0 else (f0 * 10125787 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 163 10125787 161 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 163)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (163 : ℝ) - 2 = 161 by norm_num, show (163 : ℝ) - 3 = 160 by norm_num, show (163 : ℝ) - 4 = 159 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([157, 163] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 25591 == 1 then f0 else let f0 := (if Nat.gcd g 157 == 1 then f0 else (f0 * 10130719 + 9999999) / 10000000); (if Nat.gcd g 163 == 1 then f0 else (f0 * 10125787 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([157, 163] : List ℕ) = [157] ++ [163] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 25591 = 1
    · have hsk' : Nat.gcd g (([157] : List ℕ).prod * ([163] : List ℕ).prod) = 1 := by
        rwa [show ([157] : List ℕ).prod * ([163] : List ℕ).prod = 25591 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [157] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([149, 151, 157, 163] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 575771909 == 1 then f0 else let f0 := (if Nat.gcd g 22499 == 1 then f0 else let f0 := (if Nat.gcd g 149 == 1 then f0 else (f0 * 10137932 + 9999999) / 10000000); (if Nat.gcd g 151 == 1 then f0 else (f0 * 10136055 + 9999999) / 10000000)); (if Nat.gcd g 25591 == 1 then f0 else let f0 := (if Nat.gcd g 157 == 1 then f0 else (f0 * 10130719 + 9999999) / 10000000); (if Nat.gcd g 163 == 1 then f0 else (f0 * 10125787 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([149, 151, 157, 163] : List ℕ) = [149, 151] ++ [157, 163] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 575771909 = 1
    · have hsk' : Nat.gcd g (([149, 151] : List ℕ).prod * ([157, 163] : List ℕ).prod) = 1 := by
        rwa [show ([149, 151] : List ℕ).prod * ([157, 163] : List ℕ).prod = 575771909 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [149, 151] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([167] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 167 == 1 then f0 else (f0 * 10122700 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 167 10122700 165 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 167)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (167 : ℝ) - 2 = 165 by norm_num, show (167 : ℝ) - 3 = 164 by norm_num, show (167 : ℝ) - 4 = 163 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([173] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 173 == 1 then f0 else (f0 * 10118344 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 173 10118344 171 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 173)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (173 : ℝ) - 2 = 171 by norm_num, show (173 : ℝ) - 3 = 170 by norm_num, show (173 : ℝ) - 4 = 169 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([167, 173] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 28891 == 1 then f0 else let f0 := (if Nat.gcd g 167 == 1 then f0 else (f0 * 10122700 + 9999999) / 10000000); (if Nat.gcd g 173 == 1 then f0 else (f0 * 10118344 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([167, 173] : List ℕ) = [167] ++ [173] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 28891 = 1
    · have hsk' : Nat.gcd g (([167] : List ℕ).prod * ([173] : List ℕ).prod) = 1 := by
        rwa [show ([167] : List ℕ).prod * ([173] : List ℕ).prod = 28891 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [167] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([179] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 179 == 1 then f0 else (f0 * 10114286 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 179 10114286 177 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 179)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (179 : ℝ) - 2 = 177 by norm_num, show (179 : ℝ) - 3 = 176 by norm_num, show (179 : ℝ) - 4 = 175 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 181 == 1 then f0 else (f0 * 10112995 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 181 10112995 179 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 181)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (181 : ℝ) - 2 = 179 by norm_num, show (181 : ℝ) - 3 = 178 by norm_num, show (181 : ℝ) - 4 = 177 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 32399 == 1 then f0 else let f0 := (if Nat.gcd g 179 == 1 then f0 else (f0 * 10114286 + 9999999) / 10000000); (if Nat.gcd g 181 == 1 then f0 else (f0 * 10112995 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([179, 181] : List ℕ) = [179] ++ [181] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 32399 = 1
    · have hsk' : Nat.gcd g (([179] : List ℕ).prod * ([181] : List ℕ).prod) = 1 := by
        rwa [show ([179] : List ℕ).prod * ([181] : List ℕ).prod = 32399 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [179] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 936039509 == 1 then f0 else let f0 := (if Nat.gcd g 28891 == 1 then f0 else let f0 := (if Nat.gcd g 167 == 1 then f0 else (f0 * 10122700 + 9999999) / 10000000); (if Nat.gcd g 173 == 1 then f0 else (f0 * 10118344 + 9999999) / 10000000)); (if Nat.gcd g 32399 == 1 then f0 else let f0 := (if Nat.gcd g 179 == 1 then f0 else (f0 * 10114286 + 9999999) / 10000000); (if Nat.gcd g 181 == 1 then f0 else (f0 * 10112995 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([167, 173, 179, 181] : List ℕ) = [167, 173] ++ [179, 181] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 936039509 = 1
    · have hsk' : Nat.gcd g (([167, 173] : List ℕ).prod * ([179, 181] : List ℕ).prod) = 1 := by
        rwa [show ([167, 173] : List ℕ).prod * ([179, 181] : List ℕ).prod = 936039509 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [167, 173] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 538945254996352681 == 1 then f0 else let f0 := (if Nat.gcd g 575771909 == 1 then f0 else let f0 := (if Nat.gcd g 22499 == 1 then f0 else let f0 := (if Nat.gcd g 149 == 1 then f0 else (f0 * 10137932 + 9999999) / 10000000); (if Nat.gcd g 151 == 1 then f0 else (f0 * 10136055 + 9999999) / 10000000)); (if Nat.gcd g 25591 == 1 then f0 else let f0 := (if Nat.gcd g 157 == 1 then f0 else (f0 * 10130719 + 9999999) / 10000000); (if Nat.gcd g 163 == 1 then f0 else (f0 * 10125787 + 9999999) / 10000000))); (if Nat.gcd g 936039509 == 1 then f0 else let f0 := (if Nat.gcd g 28891 == 1 then f0 else let f0 := (if Nat.gcd g 167 == 1 then f0 else (f0 * 10122700 + 9999999) / 10000000); (if Nat.gcd g 173 == 1 then f0 else (f0 * 10118344 + 9999999) / 10000000)); (if Nat.gcd g 32399 == 1 then f0 else let f0 := (if Nat.gcd g 179 == 1 then f0 else (f0 * 10114286 + 9999999) / 10000000); (if Nat.gcd g 181 == 1 then f0 else (f0 * 10112995 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ) = [149, 151, 157, 163] ++ [167, 173, 179, 181] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 538945254996352681 = 1
    · have hsk' : Nat.gcd g (([149, 151, 157, 163] : List ℕ).prod * ([167, 173, 179, 181] : List ℕ).prod) = 1 := by
        rwa [show ([149, 151, 157, 163] : List ℕ).prod * ([167, 173, 179, 181] : List ℕ).prod = 538945254996352681 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [149, 151, 157, 163] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulMid_5_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulMid_5 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([191] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 191 == 1 then f0 else (f0 * 10106952 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 191 10106952 189 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 191)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (191 : ℝ) - 2 = 189 by norm_num, show (191 : ℝ) - 3 = 188 by norm_num, show (191 : ℝ) - 4 = 187 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([193] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 193 == 1 then f0 else (f0 * 10105821 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 193 10105821 191 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 193)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (193 : ℝ) - 2 = 191 by norm_num, show (193 : ℝ) - 3 = 190 by norm_num, show (193 : ℝ) - 4 = 189 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([191, 193] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 36863 == 1 then f0 else let f0 := (if Nat.gcd g 191 == 1 then f0 else (f0 * 10106952 + 9999999) / 10000000); (if Nat.gcd g 193 == 1 then f0 else (f0 * 10105821 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([191, 193] : List ℕ) = [191] ++ [193] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 36863 = 1
    · have hsk' : Nat.gcd g (([191] : List ℕ).prod * ([193] : List ℕ).prod) = 1 := by
        rwa [show ([191] : List ℕ).prod * ([193] : List ℕ).prod = 36863 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [191] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([197] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 197 == 1 then f0 else (f0 * 10103627 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 197 10103627 195 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 197)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (197 : ℝ) - 2 = 195 by norm_num, show (197 : ℝ) - 3 = 194 by norm_num, show (197 : ℝ) - 4 = 193 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([199] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 199 == 1 then f0 else (f0 * 10102565 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 199 10102565 197 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 199)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (199 : ℝ) - 2 = 197 by norm_num, show (199 : ℝ) - 3 = 196 by norm_num, show (199 : ℝ) - 4 = 195 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([197, 199] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 39203 == 1 then f0 else let f0 := (if Nat.gcd g 197 == 1 then f0 else (f0 * 10103627 + 9999999) / 10000000); (if Nat.gcd g 199 == 1 then f0 else (f0 * 10102565 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([197, 199] : List ℕ) = [197] ++ [199] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 39203 = 1
    · have hsk' : Nat.gcd g (([197] : List ℕ).prod * ([199] : List ℕ).prod) = 1 := by
        rwa [show ([197] : List ℕ).prod * ([199] : List ℕ).prod = 39203 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [197] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([191, 193, 197, 199] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 1445140189 == 1 then f0 else let f0 := (if Nat.gcd g 36863 == 1 then f0 else let f0 := (if Nat.gcd g 191 == 1 then f0 else (f0 * 10106952 + 9999999) / 10000000); (if Nat.gcd g 193 == 1 then f0 else (f0 * 10105821 + 9999999) / 10000000)); (if Nat.gcd g 39203 == 1 then f0 else let f0 := (if Nat.gcd g 197 == 1 then f0 else (f0 * 10103627 + 9999999) / 10000000); (if Nat.gcd g 199 == 1 then f0 else (f0 * 10102565 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([191, 193, 197, 199] : List ℕ) = [191, 193] ++ [197, 199] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 1445140189 = 1
    · have hsk' : Nat.gcd g (([191, 193] : List ℕ).prod * ([197, 199] : List ℕ).prod) = 1 := by
        rwa [show ([191, 193] : List ℕ).prod * ([197, 199] : List ℕ).prod = 1445140189 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [191, 193] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([211] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 211 == 1 then f0 else (f0 * 10096619 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 211 10096619 209 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 211)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (211 : ℝ) - 2 = 209 by norm_num, show (211 : ℝ) - 3 = 208 by norm_num, show (211 : ℝ) - 4 = 207 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([223] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 223 == 1 then f0 else (f0 * 10091325 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 223 10091325 221 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 223)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (223 : ℝ) - 2 = 221 by norm_num, show (223 : ℝ) - 3 = 220 by norm_num, show (223 : ℝ) - 4 = 219 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([211, 223] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 47053 == 1 then f0 else let f0 := (if Nat.gcd g 211 == 1 then f0 else (f0 * 10096619 + 9999999) / 10000000); (if Nat.gcd g 223 == 1 then f0 else (f0 * 10091325 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([211, 223] : List ℕ) = [211] ++ [223] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 47053 = 1
    · have hsk' : Nat.gcd g (([211] : List ℕ).prod * ([223] : List ℕ).prod) = 1 := by
        rwa [show ([211] : List ℕ).prod * ([223] : List ℕ).prod = 47053 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [211] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([227] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 227 == 1 then f0 else (f0 * 10089687 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 227 10089687 225 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 227)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (227 : ℝ) - 2 = 225 by norm_num, show (227 : ℝ) - 3 = 224 by norm_num, show (227 : ℝ) - 4 = 223 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 229 == 1 then f0 else (f0 * 10088889 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 229 10088889 227 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 229)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (229 : ℝ) - 2 = 227 by norm_num, show (229 : ℝ) - 3 = 226 by norm_num, show (229 : ℝ) - 4 = 225 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 51983 == 1 then f0 else let f0 := (if Nat.gcd g 227 == 1 then f0 else (f0 * 10089687 + 9999999) / 10000000); (if Nat.gcd g 229 == 1 then f0 else (f0 * 10088889 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([227, 229] : List ℕ) = [227] ++ [229] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 51983 = 1
    · have hsk' : Nat.gcd g (([227] : List ℕ).prod * ([229] : List ℕ).prod) = 1 := by
        rwa [show ([227] : List ℕ).prod * ([229] : List ℕ).prod = 51983 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [227] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 2445956099 == 1 then f0 else let f0 := (if Nat.gcd g 47053 == 1 then f0 else let f0 := (if Nat.gcd g 211 == 1 then f0 else (f0 * 10096619 + 9999999) / 10000000); (if Nat.gcd g 223 == 1 then f0 else (f0 * 10091325 + 9999999) / 10000000)); (if Nat.gcd g 51983 == 1 then f0 else let f0 := (if Nat.gcd g 227 == 1 then f0 else (f0 * 10089687 + 9999999) / 10000000); (if Nat.gcd g 229 == 1 then f0 else (f0 * 10088889 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([211, 223, 227, 229] : List ℕ) = [211, 223] ++ [227, 229] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 2445956099 = 1
    · have hsk' : Nat.gcd g (([211, 223] : List ℕ).prod * ([227, 229] : List ℕ).prod) = 1 := by
        rwa [show ([211, 223] : List ℕ).prod * ([227, 229] : List ℕ).prod = 2445956099 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [211, 223] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 3534749459194562711 == 1 then f0 else let f0 := (if Nat.gcd g 1445140189 == 1 then f0 else let f0 := (if Nat.gcd g 36863 == 1 then f0 else let f0 := (if Nat.gcd g 191 == 1 then f0 else (f0 * 10106952 + 9999999) / 10000000); (if Nat.gcd g 193 == 1 then f0 else (f0 * 10105821 + 9999999) / 10000000)); (if Nat.gcd g 39203 == 1 then f0 else let f0 := (if Nat.gcd g 197 == 1 then f0 else (f0 * 10103627 + 9999999) / 10000000); (if Nat.gcd g 199 == 1 then f0 else (f0 * 10102565 + 9999999) / 10000000))); (if Nat.gcd g 2445956099 == 1 then f0 else let f0 := (if Nat.gcd g 47053 == 1 then f0 else let f0 := (if Nat.gcd g 211 == 1 then f0 else (f0 * 10096619 + 9999999) / 10000000); (if Nat.gcd g 223 == 1 then f0 else (f0 * 10091325 + 9999999) / 10000000)); (if Nat.gcd g 51983 == 1 then f0 else let f0 := (if Nat.gcd g 227 == 1 then f0 else (f0 * 10089687 + 9999999) / 10000000); (if Nat.gcd g 229 == 1 then f0 else (f0 * 10088889 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ) = [191, 193, 197, 199] ++ [211, 223, 227, 229] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 3534749459194562711 = 1
    · have hsk' : Nat.gcd g (([191, 193, 197, 199] : List ℕ).prod * ([211, 223, 227, 229] : List ℕ).prod) = 1 := by
        rwa [show ([191, 193, 197, 199] : List ℕ).prod * ([211, 223, 227, 229] : List ℕ).prod = 3534749459194562711 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [191, 193, 197, 199] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulMid_6_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulMid_6 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([233] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 233 == 1 then f0 else (f0 * 10087337 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 233 10087337 231 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 233)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (233 : ℝ) - 2 = 231 by norm_num, show (233 : ℝ) - 3 = 230 by norm_num, show (233 : ℝ) - 4 = 229 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([239] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 239 == 1 then f0 else (f0 * 10085107 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 239 10085107 237 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 239)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (239 : ℝ) - 2 = 237 by norm_num, show (239 : ℝ) - 3 = 236 by norm_num, show (239 : ℝ) - 4 = 235 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([233, 239] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 55687 == 1 then f0 else let f0 := (if Nat.gcd g 233 == 1 then f0 else (f0 * 10087337 + 9999999) / 10000000); (if Nat.gcd g 239 == 1 then f0 else (f0 * 10085107 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([233, 239] : List ℕ) = [233] ++ [239] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 55687 = 1
    · have hsk' : Nat.gcd g (([233] : List ℕ).prod * ([239] : List ℕ).prod) = 1 := by
        rwa [show ([233] : List ℕ).prod * ([239] : List ℕ).prod = 55687 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [233] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([241] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 241 == 1 then f0 else (f0 * 10084389 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 241 10084389 239 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 241)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (241 : ℝ) - 2 = 239 by norm_num, show (241 : ℝ) - 3 = 238 by norm_num, show (241 : ℝ) - 4 = 237 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([251] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 251 == 1 then f0 else (f0 * 10080972 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 251 10080972 249 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 251)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (251 : ℝ) - 2 = 249 by norm_num, show (251 : ℝ) - 3 = 248 by norm_num, show (251 : ℝ) - 4 = 247 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([241, 251] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 60491 == 1 then f0 else let f0 := (if Nat.gcd g 241 == 1 then f0 else (f0 * 10084389 + 9999999) / 10000000); (if Nat.gcd g 251 == 1 then f0 else (f0 * 10080972 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([241, 251] : List ℕ) = [241] ++ [251] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 60491 = 1
    · have hsk' : Nat.gcd g (([241] : List ℕ).prod * ([251] : List ℕ).prod) = 1 := by
        rwa [show ([241] : List ℕ).prod * ([251] : List ℕ).prod = 60491 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [241] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([233, 239, 241, 251] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 3368562317 == 1 then f0 else let f0 := (if Nat.gcd g 55687 == 1 then f0 else let f0 := (if Nat.gcd g 233 == 1 then f0 else (f0 * 10087337 + 9999999) / 10000000); (if Nat.gcd g 239 == 1 then f0 else (f0 * 10085107 + 9999999) / 10000000)); (if Nat.gcd g 60491 == 1 then f0 else let f0 := (if Nat.gcd g 241 == 1 then f0 else (f0 * 10084389 + 9999999) / 10000000); (if Nat.gcd g 251 == 1 then f0 else (f0 * 10080972 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([233, 239, 241, 251] : List ℕ) = [233, 239] ++ [241, 251] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 3368562317 = 1
    · have hsk' : Nat.gcd g (([233, 239] : List ℕ).prod * ([241, 251] : List ℕ).prod) = 1 := by
        rwa [show ([233, 239] : List ℕ).prod * ([241, 251] : List ℕ).prod = 3368562317 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [233, 239] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([257] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 257 == 1 then f0 else (f0 * 10079052 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 257 10079052 255 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 257)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (257 : ℝ) - 2 = 255 by norm_num, show (257 : ℝ) - 3 = 254 by norm_num, show (257 : ℝ) - 4 = 253 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([263] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 263 == 1 then f0 else (f0 * 10077221 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 263 10077221 261 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 263)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (263 : ℝ) - 2 = 261 by norm_num, show (263 : ℝ) - 3 = 260 by norm_num, show (263 : ℝ) - 4 = 259 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([257, 263] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 67591 == 1 then f0 else let f0 := (if Nat.gcd g 257 == 1 then f0 else (f0 * 10079052 + 9999999) / 10000000); (if Nat.gcd g 263 == 1 then f0 else (f0 * 10077221 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([257, 263] : List ℕ) = [257] ++ [263] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 67591 = 1
    · have hsk' : Nat.gcd g (([257] : List ℕ).prod * ([263] : List ℕ).prod) = 1 := by
        rwa [show ([257] : List ℕ).prod * ([263] : List ℕ).prod = 67591 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [257] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([269] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 269 == 1 then f0 else (f0 * 10075472 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 269 10075472 267 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 269)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (269 : ℝ) - 2 = 267 by norm_num, show (269 : ℝ) - 3 = 266 by norm_num, show (269 : ℝ) - 4 = 265 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 271 == 1 then f0 else (f0 * 10074907 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 271 10074907 269 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 271)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (271 : ℝ) - 2 = 269 by norm_num, show (271 : ℝ) - 3 = 268 by norm_num, show (271 : ℝ) - 4 = 267 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 72899 == 1 then f0 else let f0 := (if Nat.gcd g 269 == 1 then f0 else (f0 * 10075472 + 9999999) / 10000000); (if Nat.gcd g 271 == 1 then f0 else (f0 * 10074907 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([269, 271] : List ℕ) = [269] ++ [271] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 72899 = 1
    · have hsk' : Nat.gcd g (([269] : List ℕ).prod * ([271] : List ℕ).prod) = 1 := by
        rwa [show ([269] : List ℕ).prod * ([271] : List ℕ).prod = 72899 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [269] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 4927316309 == 1 then f0 else let f0 := (if Nat.gcd g 67591 == 1 then f0 else let f0 := (if Nat.gcd g 257 == 1 then f0 else (f0 * 10079052 + 9999999) / 10000000); (if Nat.gcd g 263 == 1 then f0 else (f0 * 10077221 + 9999999) / 10000000)); (if Nat.gcd g 72899 == 1 then f0 else let f0 := (if Nat.gcd g 269 == 1 then f0 else (f0 * 10075472 + 9999999) / 10000000); (if Nat.gcd g 271 == 1 then f0 else (f0 * 10074907 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([257, 263, 269, 271] : List ℕ) = [257, 263] ++ [269, 271] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 4927316309 = 1
    · have hsk' : Nat.gcd g (([257, 263] : List ℕ).prod * ([269, 271] : List ℕ).prod) = 1 := by
        rwa [show ([257, 263] : List ℕ).prod * ([269, 271] : List ℕ).prod = 4927316309 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [257, 263] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 16597972042436927953 == 1 then f0 else let f0 := (if Nat.gcd g 3368562317 == 1 then f0 else let f0 := (if Nat.gcd g 55687 == 1 then f0 else let f0 := (if Nat.gcd g 233 == 1 then f0 else (f0 * 10087337 + 9999999) / 10000000); (if Nat.gcd g 239 == 1 then f0 else (f0 * 10085107 + 9999999) / 10000000)); (if Nat.gcd g 60491 == 1 then f0 else let f0 := (if Nat.gcd g 241 == 1 then f0 else (f0 * 10084389 + 9999999) / 10000000); (if Nat.gcd g 251 == 1 then f0 else (f0 * 10080972 + 9999999) / 10000000))); (if Nat.gcd g 4927316309 == 1 then f0 else let f0 := (if Nat.gcd g 67591 == 1 then f0 else let f0 := (if Nat.gcd g 257 == 1 then f0 else (f0 * 10079052 + 9999999) / 10000000); (if Nat.gcd g 263 == 1 then f0 else (f0 * 10077221 + 9999999) / 10000000)); (if Nat.gcd g 72899 == 1 then f0 else let f0 := (if Nat.gcd g 269 == 1 then f0 else (f0 * 10075472 + 9999999) / 10000000); (if Nat.gcd g 271 == 1 then f0 else (f0 * 10074907 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ) = [233, 239, 241, 251] ++ [257, 263, 269, 271] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 16597972042436927953 = 1
    · have hsk' : Nat.gcd g (([233, 239, 241, 251] : List ℕ).prod * ([257, 263, 269, 271] : List ℕ).prod) = 1 := by
        rwa [show ([233, 239, 241, 251] : List ℕ).prod * ([257, 263, 269, 271] : List ℕ).prod = 16597972042436927953 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [233, 239, 241, 251] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulMid_7_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulMid_7 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([277] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 277 == 1 then f0 else (f0 * 10073261 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 277 10073261 275 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 277)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (277 : ℝ) - 2 = 275 by norm_num, show (277 : ℝ) - 3 = 274 by norm_num, show (277 : ℝ) - 4 = 273 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([281] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 281 == 1 then f0 else (f0 * 10072203 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 281 10072203 279 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 281)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (281 : ℝ) - 2 = 279 by norm_num, show (281 : ℝ) - 3 = 278 by norm_num, show (281 : ℝ) - 4 = 277 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([277, 281] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 77837 == 1 then f0 else let f0 := (if Nat.gcd g 277 == 1 then f0 else (f0 * 10073261 + 9999999) / 10000000); (if Nat.gcd g 281 == 1 then f0 else (f0 * 10072203 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([277, 281] : List ℕ) = [277] ++ [281] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 77837 = 1
    · have hsk' : Nat.gcd g (([277] : List ℕ).prod * ([281] : List ℕ).prod) = 1 := by
        rwa [show ([277] : List ℕ).prod * ([281] : List ℕ).prod = 77837 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [277] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([283] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 283 == 1 then f0 else (f0 * 10071685 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 283 10071685 281 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 283)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (283 : ℝ) - 2 = 281 by norm_num, show (283 : ℝ) - 3 = 280 by norm_num, show (283 : ℝ) - 4 = 279 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([293] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 293 == 1 then f0 else (f0 * 10069205 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 293 10069205 291 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 293)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (293 : ℝ) - 2 = 291 by norm_num, show (293 : ℝ) - 3 = 290 by norm_num, show (293 : ℝ) - 4 = 289 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([283, 293] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 82919 == 1 then f0 else let f0 := (if Nat.gcd g 283 == 1 then f0 else (f0 * 10071685 + 9999999) / 10000000); (if Nat.gcd g 293 == 1 then f0 else (f0 * 10069205 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([283, 293] : List ℕ) = [283] ++ [293] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 82919 = 1
    · have hsk' : Nat.gcd g (([283] : List ℕ).prod * ([293] : List ℕ).prod) = 1 := by
        rwa [show ([283] : List ℕ).prod * ([293] : List ℕ).prod = 82919 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [283] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([277, 281, 283, 293] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 6454166203 == 1 then f0 else let f0 := (if Nat.gcd g 77837 == 1 then f0 else let f0 := (if Nat.gcd g 277 == 1 then f0 else (f0 * 10073261 + 9999999) / 10000000); (if Nat.gcd g 281 == 1 then f0 else (f0 * 10072203 + 9999999) / 10000000)); (if Nat.gcd g 82919 == 1 then f0 else let f0 := (if Nat.gcd g 283 == 1 then f0 else (f0 * 10071685 + 9999999) / 10000000); (if Nat.gcd g 293 == 1 then f0 else (f0 * 10069205 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([277, 281, 283, 293] : List ℕ) = [277, 281] ++ [283, 293] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 6454166203 = 1
    · have hsk' : Nat.gcd g (([277, 281] : List ℕ).prod * ([283, 293] : List ℕ).prod) = 1 := by
        rwa [show ([277, 281] : List ℕ).prod * ([283, 293] : List ℕ).prod = 6454166203 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [277, 281] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([307] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 307 == 1 then f0 else (f0 * 10066007 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 307 10066007 305 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 307)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (307 : ℝ) - 2 = 305 by norm_num, show (307 : ℝ) - 3 = 304 by norm_num, show (307 : ℝ) - 4 = 303 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([311] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 311 == 1 then f0 else (f0 * 10065147 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 311 10065147 309 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 311)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (311 : ℝ) - 2 = 309 by norm_num, show (311 : ℝ) - 3 = 308 by norm_num, show (311 : ℝ) - 4 = 307 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([307, 311] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 95477 == 1 then f0 else let f0 := (if Nat.gcd g 307 == 1 then f0 else (f0 * 10066007 + 9999999) / 10000000); (if Nat.gcd g 311 == 1 then f0 else (f0 * 10065147 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([307, 311] : List ℕ) = [307] ++ [311] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 95477 = 1
    · have hsk' : Nat.gcd g (([307] : List ℕ).prod * ([311] : List ℕ).prod) = 1 := by
        rwa [show ([307] : List ℕ).prod * ([311] : List ℕ).prod = 95477 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [307] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([313] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 313 == 1 then f0 else (f0 * 10064725 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 313 10064725 311 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 313)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (313 : ℝ) - 2 = 311 by norm_num, show (313 : ℝ) - 3 = 310 by norm_num, show (313 : ℝ) - 4 = 309 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 317 == 1 then f0 else (f0 * 10063898 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 317 10063898 315 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 317)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (317 : ℝ) - 2 = 315 by norm_num, show (317 : ℝ) - 3 = 314 by norm_num, show (317 : ℝ) - 4 = 313 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 99221 == 1 then f0 else let f0 := (if Nat.gcd g 313 == 1 then f0 else (f0 * 10064725 + 9999999) / 10000000); (if Nat.gcd g 317 == 1 then f0 else (f0 * 10063898 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([313, 317] : List ℕ) = [313] ++ [317] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 99221 = 1
    · have hsk' : Nat.gcd g (([313] : List ℕ).prod * ([317] : List ℕ).prod) = 1 := by
        rwa [show ([313] : List ℕ).prod * ([317] : List ℕ).prod = 99221 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [313] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 9473323417 == 1 then f0 else let f0 := (if Nat.gcd g 95477 == 1 then f0 else let f0 := (if Nat.gcd g 307 == 1 then f0 else (f0 * 10066007 + 9999999) / 10000000); (if Nat.gcd g 311 == 1 then f0 else (f0 * 10065147 + 9999999) / 10000000)); (if Nat.gcd g 99221 == 1 then f0 else let f0 := (if Nat.gcd g 313 == 1 then f0 else (f0 * 10064725 + 9999999) / 10000000); (if Nat.gcd g 317 == 1 then f0 else (f0 * 10063898 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([307, 311, 313, 317] : List ℕ) = [307, 311] ++ [313, 317] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 9473323417 = 1
    · have hsk' : Nat.gcd g (([307, 311] : List ℕ).prod * ([313, 317] : List ℕ).prod) = 1 := by
        rwa [show ([307, 311] : List ℕ).prod * ([313, 317] : List ℕ).prod = 9473323417 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [307, 311] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 61142403828089875651 == 1 then f0 else let f0 := (if Nat.gcd g 6454166203 == 1 then f0 else let f0 := (if Nat.gcd g 77837 == 1 then f0 else let f0 := (if Nat.gcd g 277 == 1 then f0 else (f0 * 10073261 + 9999999) / 10000000); (if Nat.gcd g 281 == 1 then f0 else (f0 * 10072203 + 9999999) / 10000000)); (if Nat.gcd g 82919 == 1 then f0 else let f0 := (if Nat.gcd g 283 == 1 then f0 else (f0 * 10071685 + 9999999) / 10000000); (if Nat.gcd g 293 == 1 then f0 else (f0 * 10069205 + 9999999) / 10000000))); (if Nat.gcd g 9473323417 == 1 then f0 else let f0 := (if Nat.gcd g 95477 == 1 then f0 else let f0 := (if Nat.gcd g 307 == 1 then f0 else (f0 * 10066007 + 9999999) / 10000000); (if Nat.gcd g 311 == 1 then f0 else (f0 * 10065147 + 9999999) / 10000000)); (if Nat.gcd g 99221 == 1 then f0 else let f0 := (if Nat.gcd g 313 == 1 then f0 else (f0 * 10064725 + 9999999) / 10000000); (if Nat.gcd g 317 == 1 then f0 else (f0 * 10063898 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ) = [277, 281, 283, 293] ++ [307, 311, 313, 317] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 61142403828089875651 = 1
    · have hsk' : Nat.gcd g (([277, 281, 283, 293] : List ℕ).prod * ([307, 311, 313, 317] : List ℕ).prod) = 1 := by
        rwa [show ([277, 281, 283, 293] : List ℕ).prod * ([307, 311, 313, 317] : List ℕ).prod = 61142403828089875651 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [277, 281, 283, 293] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulEnd_0_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulEnd_0 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([5] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 5 == 1 then f0 else (f0 * 20000000 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 5 20000000 2 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 5)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (5 : ℝ) - 2 = 3 by norm_num, show (5 : ℝ) - 3 = 2 by norm_num, show (5 : ℝ) - 4 = 1 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([7] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 7 == 1 then f0 else (f0 * 13333334 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 7 13333334 4 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 7)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (7 : ℝ) - 2 = 5 by norm_num, show (7 : ℝ) - 3 = 4 by norm_num, show (7 : ℝ) - 4 = 3 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([5, 7] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 35 == 1 then f0 else let f0 := (if Nat.gcd g 5 == 1 then f0 else (f0 * 20000000 + 9999999) / 10000000); (if Nat.gcd g 7 == 1 then f0 else (f0 * 13333334 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([5, 7] : List ℕ) = [5] ++ [7] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 35 = 1
    · have hsk' : Nat.gcd g (([5] : List ℕ).prod * ([7] : List ℕ).prod) = 1 := by
        rwa [show ([5] : List ℕ).prod * ([7] : List ℕ).prod = 35 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [5] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([11] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 11 == 1 then f0 else (f0 * 11428572 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 11 11428572 8 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 11)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (11 : ℝ) - 2 = 9 by norm_num, show (11 : ℝ) - 3 = 8 by norm_num, show (11 : ℝ) - 4 = 7 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([13] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 13 == 1 then f0 else (f0 * 11111112 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 13 11111112 10 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 13)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (13 : ℝ) - 2 = 11 by norm_num, show (13 : ℝ) - 3 = 10 by norm_num, show (13 : ℝ) - 4 = 9 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([11, 13] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 143 == 1 then f0 else let f0 := (if Nat.gcd g 11 == 1 then f0 else (f0 * 11428572 + 9999999) / 10000000); (if Nat.gcd g 13 == 1 then f0 else (f0 * 11111112 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([11, 13] : List ℕ) = [11] ++ [13] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 143 = 1
    · have hsk' : Nat.gcd g (([11] : List ℕ).prod * ([13] : List ℕ).prod) = 1 := by
        rwa [show ([11] : List ℕ).prod * ([13] : List ℕ).prod = 143 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [11] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([5, 7, 11, 13] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 5005 == 1 then f0 else let f0 := (if Nat.gcd g 35 == 1 then f0 else let f0 := (if Nat.gcd g 5 == 1 then f0 else (f0 * 20000000 + 9999999) / 10000000); (if Nat.gcd g 7 == 1 then f0 else (f0 * 13333334 + 9999999) / 10000000)); (if Nat.gcd g 143 == 1 then f0 else let f0 := (if Nat.gcd g 11 == 1 then f0 else (f0 * 11428572 + 9999999) / 10000000); (if Nat.gcd g 13 == 1 then f0 else (f0 * 11111112 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([5, 7, 11, 13] : List ℕ) = [5, 7] ++ [11, 13] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 5005 = 1
    · have hsk' : Nat.gcd g (([5, 7] : List ℕ).prod * ([11, 13] : List ℕ).prod) = 1 := by
        rwa [show ([5, 7] : List ℕ).prod * ([11, 13] : List ℕ).prod = 5005 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [5, 7] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([17] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 17 == 1 then f0 else (f0 * 10769231 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 17 10769231 14 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 17)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (17 : ℝ) - 2 = 15 by norm_num, show (17 : ℝ) - 3 = 14 by norm_num, show (17 : ℝ) - 4 = 13 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([19] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 19 == 1 then f0 else (f0 * 10666667 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 19 10666667 16 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 19)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (19 : ℝ) - 2 = 17 by norm_num, show (19 : ℝ) - 3 = 16 by norm_num, show (19 : ℝ) - 4 = 15 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([17, 19] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 323 == 1 then f0 else let f0 := (if Nat.gcd g 17 == 1 then f0 else (f0 * 10769231 + 9999999) / 10000000); (if Nat.gcd g 19 == 1 then f0 else (f0 * 10666667 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([17, 19] : List ℕ) = [17] ++ [19] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 323 = 1
    · have hsk' : Nat.gcd g (([17] : List ℕ).prod * ([19] : List ℕ).prod) = 1 := by
        rwa [show ([17] : List ℕ).prod * ([19] : List ℕ).prod = 323 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [17] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([23] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 23 == 1 then f0 else (f0 * 10526316 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 23 10526316 20 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 23)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (23 : ℝ) - 2 = 21 by norm_num, show (23 : ℝ) - 3 = 20 by norm_num, show (23 : ℝ) - 4 = 19 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 29 == 1 then f0 else (f0 * 10400000 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 29 10400000 26 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 29)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (29 : ℝ) - 2 = 27 by norm_num, show (29 : ℝ) - 3 = 26 by norm_num, show (29 : ℝ) - 4 = 25 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 667 == 1 then f0 else let f0 := (if Nat.gcd g 23 == 1 then f0 else (f0 * 10526316 + 9999999) / 10000000); (if Nat.gcd g 29 == 1 then f0 else (f0 * 10400000 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([23, 29] : List ℕ) = [23] ++ [29] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 667 = 1
    · have hsk' : Nat.gcd g (([23] : List ℕ).prod * ([29] : List ℕ).prod) = 1 := by
        rwa [show ([23] : List ℕ).prod * ([29] : List ℕ).prod = 667 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [23] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 215441 == 1 then f0 else let f0 := (if Nat.gcd g 323 == 1 then f0 else let f0 := (if Nat.gcd g 17 == 1 then f0 else (f0 * 10769231 + 9999999) / 10000000); (if Nat.gcd g 19 == 1 then f0 else (f0 * 10666667 + 9999999) / 10000000)); (if Nat.gcd g 667 == 1 then f0 else let f0 := (if Nat.gcd g 23 == 1 then f0 else (f0 * 10526316 + 9999999) / 10000000); (if Nat.gcd g 29 == 1 then f0 else (f0 * 10400000 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([17, 19, 23, 29] : List ℕ) = [17, 19] ++ [23, 29] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 215441 = 1
    · have hsk' : Nat.gcd g (([17, 19] : List ℕ).prod * ([23, 29] : List ℕ).prod) = 1 := by
        rwa [show ([17, 19] : List ℕ).prod * ([23, 29] : List ℕ).prod = 215441 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [17, 19] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 1078282205 == 1 then f0 else let f0 := (if Nat.gcd g 5005 == 1 then f0 else let f0 := (if Nat.gcd g 35 == 1 then f0 else let f0 := (if Nat.gcd g 5 == 1 then f0 else (f0 * 20000000 + 9999999) / 10000000); (if Nat.gcd g 7 == 1 then f0 else (f0 * 13333334 + 9999999) / 10000000)); (if Nat.gcd g 143 == 1 then f0 else let f0 := (if Nat.gcd g 11 == 1 then f0 else (f0 * 11428572 + 9999999) / 10000000); (if Nat.gcd g 13 == 1 then f0 else (f0 * 11111112 + 9999999) / 10000000))); (if Nat.gcd g 215441 == 1 then f0 else let f0 := (if Nat.gcd g 323 == 1 then f0 else let f0 := (if Nat.gcd g 17 == 1 then f0 else (f0 * 10769231 + 9999999) / 10000000); (if Nat.gcd g 19 == 1 then f0 else (f0 * 10666667 + 9999999) / 10000000)); (if Nat.gcd g 667 == 1 then f0 else let f0 := (if Nat.gcd g 23 == 1 then f0 else (f0 * 10526316 + 9999999) / 10000000); (if Nat.gcd g 29 == 1 then f0 else (f0 * 10400000 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ) = [5, 7, 11, 13] ++ [17, 19, 23, 29] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 1078282205 = 1
    · have hsk' : Nat.gcd g (([5, 7, 11, 13] : List ℕ).prod * ([17, 19, 23, 29] : List ℕ).prod) = 1 := by
        rwa [show ([5, 7, 11, 13] : List ℕ).prod * ([17, 19, 23, 29] : List ℕ).prod = 1078282205 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [5, 7, 11, 13] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulEnd_1_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulEnd_1 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([31] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 31 == 1 then f0 else (f0 * 10370371 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 31 10370371 28 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 31)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (31 : ℝ) - 2 = 29 by norm_num, show (31 : ℝ) - 3 = 28 by norm_num, show (31 : ℝ) - 4 = 27 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([37] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 37 == 1 then f0 else (f0 * 10303031 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 37 10303031 34 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 37)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (37 : ℝ) - 2 = 35 by norm_num, show (37 : ℝ) - 3 = 34 by norm_num, show (37 : ℝ) - 4 = 33 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([31, 37] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 1147 == 1 then f0 else let f0 := (if Nat.gcd g 31 == 1 then f0 else (f0 * 10370371 + 9999999) / 10000000); (if Nat.gcd g 37 == 1 then f0 else (f0 * 10303031 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([31, 37] : List ℕ) = [31] ++ [37] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 1147 = 1
    · have hsk' : Nat.gcd g (([31] : List ℕ).prod * ([37] : List ℕ).prod) = 1 := by
        rwa [show ([31] : List ℕ).prod * ([37] : List ℕ).prod = 1147 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [31] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([41] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 41 == 1 then f0 else (f0 * 10270271 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 41 10270271 38 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 41)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (41 : ℝ) - 2 = 39 by norm_num, show (41 : ℝ) - 3 = 38 by norm_num, show (41 : ℝ) - 4 = 37 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([43] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 43 == 1 then f0 else (f0 * 10256411 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 43 10256411 40 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 43)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (43 : ℝ) - 2 = 41 by norm_num, show (43 : ℝ) - 3 = 40 by norm_num, show (43 : ℝ) - 4 = 39 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([41, 43] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 1763 == 1 then f0 else let f0 := (if Nat.gcd g 41 == 1 then f0 else (f0 * 10270271 + 9999999) / 10000000); (if Nat.gcd g 43 == 1 then f0 else (f0 * 10256411 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([41, 43] : List ℕ) = [41] ++ [43] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 1763 = 1
    · have hsk' : Nat.gcd g (([41] : List ℕ).prod * ([43] : List ℕ).prod) = 1 := by
        rwa [show ([41] : List ℕ).prod * ([43] : List ℕ).prod = 1763 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [41] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([31, 37, 41, 43] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 2022161 == 1 then f0 else let f0 := (if Nat.gcd g 1147 == 1 then f0 else let f0 := (if Nat.gcd g 31 == 1 then f0 else (f0 * 10370371 + 9999999) / 10000000); (if Nat.gcd g 37 == 1 then f0 else (f0 * 10303031 + 9999999) / 10000000)); (if Nat.gcd g 1763 == 1 then f0 else let f0 := (if Nat.gcd g 41 == 1 then f0 else (f0 * 10270271 + 9999999) / 10000000); (if Nat.gcd g 43 == 1 then f0 else (f0 * 10256411 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([31, 37, 41, 43] : List ℕ) = [31, 37] ++ [41, 43] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 2022161 = 1
    · have hsk' : Nat.gcd g (([31, 37] : List ℕ).prod * ([41, 43] : List ℕ).prod) = 1 := by
        rwa [show ([31, 37] : List ℕ).prod * ([41, 43] : List ℕ).prod = 2022161 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [31, 37] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([47] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 47 == 1 then f0 else (f0 * 10232559 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 47 10232559 44 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 47)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (47 : ℝ) - 2 = 45 by norm_num, show (47 : ℝ) - 3 = 44 by norm_num, show (47 : ℝ) - 4 = 43 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([53] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 53 == 1 then f0 else (f0 * 10204082 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 53 10204082 50 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 53)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (53 : ℝ) - 2 = 51 by norm_num, show (53 : ℝ) - 3 = 50 by norm_num, show (53 : ℝ) - 4 = 49 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([47, 53] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 2491 == 1 then f0 else let f0 := (if Nat.gcd g 47 == 1 then f0 else (f0 * 10232559 + 9999999) / 10000000); (if Nat.gcd g 53 == 1 then f0 else (f0 * 10204082 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([47, 53] : List ℕ) = [47] ++ [53] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 2491 = 1
    · have hsk' : Nat.gcd g (([47] : List ℕ).prod * ([53] : List ℕ).prod) = 1 := by
        rwa [show ([47] : List ℕ).prod * ([53] : List ℕ).prod = 2491 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [47] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([59] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 59 == 1 then f0 else (f0 * 10181819 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 59 10181819 56 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 59)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (59 : ℝ) - 2 = 57 by norm_num, show (59 : ℝ) - 3 = 56 by norm_num, show (59 : ℝ) - 4 = 55 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 61 == 1 then f0 else (f0 * 10175439 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 61 10175439 58 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 61)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (61 : ℝ) - 2 = 59 by norm_num, show (61 : ℝ) - 3 = 58 by norm_num, show (61 : ℝ) - 4 = 57 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 3599 == 1 then f0 else let f0 := (if Nat.gcd g 59 == 1 then f0 else (f0 * 10181819 + 9999999) / 10000000); (if Nat.gcd g 61 == 1 then f0 else (f0 * 10175439 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([59, 61] : List ℕ) = [59] ++ [61] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 3599 = 1
    · have hsk' : Nat.gcd g (([59] : List ℕ).prod * ([61] : List ℕ).prod) = 1 := by
        rwa [show ([59] : List ℕ).prod * ([61] : List ℕ).prod = 3599 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [59] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 8965109 == 1 then f0 else let f0 := (if Nat.gcd g 2491 == 1 then f0 else let f0 := (if Nat.gcd g 47 == 1 then f0 else (f0 * 10232559 + 9999999) / 10000000); (if Nat.gcd g 53 == 1 then f0 else (f0 * 10204082 + 9999999) / 10000000)); (if Nat.gcd g 3599 == 1 then f0 else let f0 := (if Nat.gcd g 59 == 1 then f0 else (f0 * 10181819 + 9999999) / 10000000); (if Nat.gcd g 61 == 1 then f0 else (f0 * 10175439 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([47, 53, 59, 61] : List ℕ) = [47, 53] ++ [59, 61] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 8965109 = 1
    · have hsk' : Nat.gcd g (([47, 53] : List ℕ).prod * ([59, 61] : List ℕ).prod) = 1 := by
        rwa [show ([47, 53] : List ℕ).prod * ([59, 61] : List ℕ).prod = 8965109 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [47, 53] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 18128893780549 == 1 then f0 else let f0 := (if Nat.gcd g 2022161 == 1 then f0 else let f0 := (if Nat.gcd g 1147 == 1 then f0 else let f0 := (if Nat.gcd g 31 == 1 then f0 else (f0 * 10370371 + 9999999) / 10000000); (if Nat.gcd g 37 == 1 then f0 else (f0 * 10303031 + 9999999) / 10000000)); (if Nat.gcd g 1763 == 1 then f0 else let f0 := (if Nat.gcd g 41 == 1 then f0 else (f0 * 10270271 + 9999999) / 10000000); (if Nat.gcd g 43 == 1 then f0 else (f0 * 10256411 + 9999999) / 10000000))); (if Nat.gcd g 8965109 == 1 then f0 else let f0 := (if Nat.gcd g 2491 == 1 then f0 else let f0 := (if Nat.gcd g 47 == 1 then f0 else (f0 * 10232559 + 9999999) / 10000000); (if Nat.gcd g 53 == 1 then f0 else (f0 * 10204082 + 9999999) / 10000000)); (if Nat.gcd g 3599 == 1 then f0 else let f0 := (if Nat.gcd g 59 == 1 then f0 else (f0 * 10181819 + 9999999) / 10000000); (if Nat.gcd g 61 == 1 then f0 else (f0 * 10175439 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ) = [31, 37, 41, 43] ++ [47, 53, 59, 61] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 18128893780549 = 1
    · have hsk' : Nat.gcd g (([31, 37, 41, 43] : List ℕ).prod * ([47, 53, 59, 61] : List ℕ).prod) = 1 := by
        rwa [show ([31, 37, 41, 43] : List ℕ).prod * ([47, 53, 59, 61] : List ℕ).prod = 18128893780549 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [31, 37, 41, 43] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulEnd_2_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulEnd_2 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([67] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 67 == 1 then f0 else (f0 * 10158731 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 67 10158731 64 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 67)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (67 : ℝ) - 2 = 65 by norm_num, show (67 : ℝ) - 3 = 64 by norm_num, show (67 : ℝ) - 4 = 63 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([71] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 71 == 1 then f0 else (f0 * 10149254 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 71 10149254 68 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 71)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (71 : ℝ) - 2 = 69 by norm_num, show (71 : ℝ) - 3 = 68 by norm_num, show (71 : ℝ) - 4 = 67 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([67, 71] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 4757 == 1 then f0 else let f0 := (if Nat.gcd g 67 == 1 then f0 else (f0 * 10158731 + 9999999) / 10000000); (if Nat.gcd g 71 == 1 then f0 else (f0 * 10149254 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([67, 71] : List ℕ) = [67] ++ [71] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 4757 = 1
    · have hsk' : Nat.gcd g (([67] : List ℕ).prod * ([71] : List ℕ).prod) = 1 := by
        rwa [show ([67] : List ℕ).prod * ([71] : List ℕ).prod = 4757 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [67] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([73] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 73 == 1 then f0 else (f0 * 10144928 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 73 10144928 70 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 73)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (73 : ℝ) - 2 = 71 by norm_num, show (73 : ℝ) - 3 = 70 by norm_num, show (73 : ℝ) - 4 = 69 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([79] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 79 == 1 then f0 else (f0 * 10133334 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 79 10133334 76 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 79)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (79 : ℝ) - 2 = 77 by norm_num, show (79 : ℝ) - 3 = 76 by norm_num, show (79 : ℝ) - 4 = 75 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([73, 79] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 5767 == 1 then f0 else let f0 := (if Nat.gcd g 73 == 1 then f0 else (f0 * 10144928 + 9999999) / 10000000); (if Nat.gcd g 79 == 1 then f0 else (f0 * 10133334 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([73, 79] : List ℕ) = [73] ++ [79] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 5767 = 1
    · have hsk' : Nat.gcd g (([73] : List ℕ).prod * ([79] : List ℕ).prod) = 1 := by
        rwa [show ([73] : List ℕ).prod * ([79] : List ℕ).prod = 5767 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [73] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([67, 71, 73, 79] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 27433619 == 1 then f0 else let f0 := (if Nat.gcd g 4757 == 1 then f0 else let f0 := (if Nat.gcd g 67 == 1 then f0 else (f0 * 10158731 + 9999999) / 10000000); (if Nat.gcd g 71 == 1 then f0 else (f0 * 10149254 + 9999999) / 10000000)); (if Nat.gcd g 5767 == 1 then f0 else let f0 := (if Nat.gcd g 73 == 1 then f0 else (f0 * 10144928 + 9999999) / 10000000); (if Nat.gcd g 79 == 1 then f0 else (f0 * 10133334 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([67, 71, 73, 79] : List ℕ) = [67, 71] ++ [73, 79] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 27433619 = 1
    · have hsk' : Nat.gcd g (([67, 71] : List ℕ).prod * ([73, 79] : List ℕ).prod) = 1 := by
        rwa [show ([67, 71] : List ℕ).prod * ([73, 79] : List ℕ).prod = 27433619 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [67, 71] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([83] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 83 == 1 then f0 else (f0 * 10126583 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 83 10126583 80 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 83)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (83 : ℝ) - 2 = 81 by norm_num, show (83 : ℝ) - 3 = 80 by norm_num, show (83 : ℝ) - 4 = 79 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([89] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 89 == 1 then f0 else (f0 * 10117648 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 89 10117648 86 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 89)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (89 : ℝ) - 2 = 87 by norm_num, show (89 : ℝ) - 3 = 86 by norm_num, show (89 : ℝ) - 4 = 85 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([83, 89] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 7387 == 1 then f0 else let f0 := (if Nat.gcd g 83 == 1 then f0 else (f0 * 10126583 + 9999999) / 10000000); (if Nat.gcd g 89 == 1 then f0 else (f0 * 10117648 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([83, 89] : List ℕ) = [83] ++ [89] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 7387 = 1
    · have hsk' : Nat.gcd g (([83] : List ℕ).prod * ([89] : List ℕ).prod) = 1 := by
        rwa [show ([83] : List ℕ).prod * ([89] : List ℕ).prod = 7387 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [83] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([97] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 97 == 1 then f0 else (f0 * 10107527 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 97 10107527 94 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 97)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (97 : ℝ) - 2 = 95 by norm_num, show (97 : ℝ) - 3 = 94 by norm_num, show (97 : ℝ) - 4 = 93 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 101 == 1 then f0 else (f0 * 10103093 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 101 10103093 98 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 101)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (101 : ℝ) - 2 = 99 by norm_num, show (101 : ℝ) - 3 = 98 by norm_num, show (101 : ℝ) - 4 = 97 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 9797 == 1 then f0 else let f0 := (if Nat.gcd g 97 == 1 then f0 else (f0 * 10107527 + 9999999) / 10000000); (if Nat.gcd g 101 == 1 then f0 else (f0 * 10103093 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([97, 101] : List ℕ) = [97] ++ [101] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 9797 = 1
    · have hsk' : Nat.gcd g (([97] : List ℕ).prod * ([101] : List ℕ).prod) = 1 := by
        rwa [show ([97] : List ℕ).prod * ([101] : List ℕ).prod = 9797 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [97] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 72370439 == 1 then f0 else let f0 := (if Nat.gcd g 7387 == 1 then f0 else let f0 := (if Nat.gcd g 83 == 1 then f0 else (f0 * 10126583 + 9999999) / 10000000); (if Nat.gcd g 89 == 1 then f0 else (f0 * 10117648 + 9999999) / 10000000)); (if Nat.gcd g 9797 == 1 then f0 else let f0 := (if Nat.gcd g 97 == 1 then f0 else (f0 * 10107527 + 9999999) / 10000000); (if Nat.gcd g 101 == 1 then f0 else (f0 * 10103093 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([83, 89, 97, 101] : List ℕ) = [83, 89] ++ [97, 101] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 72370439 = 1
    · have hsk' : Nat.gcd g (([83, 89] : List ℕ).prod * ([97, 101] : List ℕ).prod) = 1 := by
        rwa [show ([83, 89] : List ℕ).prod * ([97, 101] : List ℕ).prod = 72370439 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [83, 89] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 1985383050388741 == 1 then f0 else let f0 := (if Nat.gcd g 27433619 == 1 then f0 else let f0 := (if Nat.gcd g 4757 == 1 then f0 else let f0 := (if Nat.gcd g 67 == 1 then f0 else (f0 * 10158731 + 9999999) / 10000000); (if Nat.gcd g 71 == 1 then f0 else (f0 * 10149254 + 9999999) / 10000000)); (if Nat.gcd g 5767 == 1 then f0 else let f0 := (if Nat.gcd g 73 == 1 then f0 else (f0 * 10144928 + 9999999) / 10000000); (if Nat.gcd g 79 == 1 then f0 else (f0 * 10133334 + 9999999) / 10000000))); (if Nat.gcd g 72370439 == 1 then f0 else let f0 := (if Nat.gcd g 7387 == 1 then f0 else let f0 := (if Nat.gcd g 83 == 1 then f0 else (f0 * 10126583 + 9999999) / 10000000); (if Nat.gcd g 89 == 1 then f0 else (f0 * 10117648 + 9999999) / 10000000)); (if Nat.gcd g 9797 == 1 then f0 else let f0 := (if Nat.gcd g 97 == 1 then f0 else (f0 * 10107527 + 9999999) / 10000000); (if Nat.gcd g 101 == 1 then f0 else (f0 * 10103093 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ) = [67, 71, 73, 79] ++ [83, 89, 97, 101] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 1985383050388741 = 1
    · have hsk' : Nat.gcd g (([67, 71, 73, 79] : List ℕ).prod * ([83, 89, 97, 101] : List ℕ).prod) = 1 := by
        rwa [show ([67, 71, 73, 79] : List ℕ).prod * ([83, 89, 97, 101] : List ℕ).prod = 1985383050388741 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [67, 71, 73, 79] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulEnd_3_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulEnd_3 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([103] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 103 == 1 then f0 else (f0 * 10101011 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 103 10101011 100 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 103)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (103 : ℝ) - 2 = 101 by norm_num, show (103 : ℝ) - 3 = 100 by norm_num, show (103 : ℝ) - 4 = 99 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([107] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 107 == 1 then f0 else (f0 * 10097088 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 107 10097088 104 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 107)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (107 : ℝ) - 2 = 105 by norm_num, show (107 : ℝ) - 3 = 104 by norm_num, show (107 : ℝ) - 4 = 103 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([103, 107] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 11021 == 1 then f0 else let f0 := (if Nat.gcd g 103 == 1 then f0 else (f0 * 10101011 + 9999999) / 10000000); (if Nat.gcd g 107 == 1 then f0 else (f0 * 10097088 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([103, 107] : List ℕ) = [103] ++ [107] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 11021 = 1
    · have hsk' : Nat.gcd g (([103] : List ℕ).prod * ([107] : List ℕ).prod) = 1 := by
        rwa [show ([103] : List ℕ).prod * ([107] : List ℕ).prod = 11021 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [103] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([109] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 109 == 1 then f0 else (f0 * 10095239 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 109 10095239 106 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 109)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (109 : ℝ) - 2 = 107 by norm_num, show (109 : ℝ) - 3 = 106 by norm_num, show (109 : ℝ) - 4 = 105 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([113] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 113 == 1 then f0 else (f0 * 10091744 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 113 10091744 110 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 113)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (113 : ℝ) - 2 = 111 by norm_num, show (113 : ℝ) - 3 = 110 by norm_num, show (113 : ℝ) - 4 = 109 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([109, 113] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 12317 == 1 then f0 else let f0 := (if Nat.gcd g 109 == 1 then f0 else (f0 * 10095239 + 9999999) / 10000000); (if Nat.gcd g 113 == 1 then f0 else (f0 * 10091744 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([109, 113] : List ℕ) = [109] ++ [113] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 12317 = 1
    · have hsk' : Nat.gcd g (([109] : List ℕ).prod * ([113] : List ℕ).prod) = 1 := by
        rwa [show ([109] : List ℕ).prod * ([113] : List ℕ).prod = 12317 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [109] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([103, 107, 109, 113] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 135745657 == 1 then f0 else let f0 := (if Nat.gcd g 11021 == 1 then f0 else let f0 := (if Nat.gcd g 103 == 1 then f0 else (f0 * 10101011 + 9999999) / 10000000); (if Nat.gcd g 107 == 1 then f0 else (f0 * 10097088 + 9999999) / 10000000)); (if Nat.gcd g 12317 == 1 then f0 else let f0 := (if Nat.gcd g 109 == 1 then f0 else (f0 * 10095239 + 9999999) / 10000000); (if Nat.gcd g 113 == 1 then f0 else (f0 * 10091744 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([103, 107, 109, 113] : List ℕ) = [103, 107] ++ [109, 113] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 135745657 = 1
    · have hsk' : Nat.gcd g (([103, 107] : List ℕ).prod * ([109, 113] : List ℕ).prod) = 1 := by
        rwa [show ([103, 107] : List ℕ).prod * ([109, 113] : List ℕ).prod = 135745657 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [103, 107] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([127] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 127 == 1 then f0 else (f0 * 10081301 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 127 10081301 124 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 127)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (127 : ℝ) - 2 = 125 by norm_num, show (127 : ℝ) - 3 = 124 by norm_num, show (127 : ℝ) - 4 = 123 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([131] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 131 == 1 then f0 else (f0 * 10078741 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 131 10078741 128 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 131)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (131 : ℝ) - 2 = 129 by norm_num, show (131 : ℝ) - 3 = 128 by norm_num, show (131 : ℝ) - 4 = 127 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([127, 131] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 16637 == 1 then f0 else let f0 := (if Nat.gcd g 127 == 1 then f0 else (f0 * 10081301 + 9999999) / 10000000); (if Nat.gcd g 131 == 1 then f0 else (f0 * 10078741 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([127, 131] : List ℕ) = [127] ++ [131] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 16637 = 1
    · have hsk' : Nat.gcd g (([127] : List ℕ).prod * ([131] : List ℕ).prod) = 1 := by
        rwa [show ([127] : List ℕ).prod * ([131] : List ℕ).prod = 16637 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [127] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([137] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 137 == 1 then f0 else (f0 * 10075188 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 137 10075188 134 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 137)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (137 : ℝ) - 2 = 135 by norm_num, show (137 : ℝ) - 3 = 134 by norm_num, show (137 : ℝ) - 4 = 133 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 139 == 1 then f0 else (f0 * 10074075 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 139 10074075 136 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 139)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (139 : ℝ) - 2 = 137 by norm_num, show (139 : ℝ) - 3 = 136 by norm_num, show (139 : ℝ) - 4 = 135 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 19043 == 1 then f0 else let f0 := (if Nat.gcd g 137 == 1 then f0 else (f0 * 10075188 + 9999999) / 10000000); (if Nat.gcd g 139 == 1 then f0 else (f0 * 10074075 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([137, 139] : List ℕ) = [137] ++ [139] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 19043 = 1
    · have hsk' : Nat.gcd g (([137] : List ℕ).prod * ([139] : List ℕ).prod) = 1 := by
        rwa [show ([137] : List ℕ).prod * ([139] : List ℕ).prod = 19043 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [137] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 316818391 == 1 then f0 else let f0 := (if Nat.gcd g 16637 == 1 then f0 else let f0 := (if Nat.gcd g 127 == 1 then f0 else (f0 * 10081301 + 9999999) / 10000000); (if Nat.gcd g 131 == 1 then f0 else (f0 * 10078741 + 9999999) / 10000000)); (if Nat.gcd g 19043 == 1 then f0 else let f0 := (if Nat.gcd g 137 == 1 then f0 else (f0 * 10075188 + 9999999) / 10000000); (if Nat.gcd g 139 == 1 then f0 else (f0 * 10074075 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([127, 131, 137, 139] : List ℕ) = [127, 131] ++ [137, 139] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 316818391 = 1
    · have hsk' : Nat.gcd g (([127, 131] : List ℕ).prod * ([137, 139] : List ℕ).prod) = 1 := by
        rwa [show ([127, 131] : List ℕ).prod * ([137, 139] : List ℕ).prod = 316818391 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [127, 131] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 43006720635977887 == 1 then f0 else let f0 := (if Nat.gcd g 135745657 == 1 then f0 else let f0 := (if Nat.gcd g 11021 == 1 then f0 else let f0 := (if Nat.gcd g 103 == 1 then f0 else (f0 * 10101011 + 9999999) / 10000000); (if Nat.gcd g 107 == 1 then f0 else (f0 * 10097088 + 9999999) / 10000000)); (if Nat.gcd g 12317 == 1 then f0 else let f0 := (if Nat.gcd g 109 == 1 then f0 else (f0 * 10095239 + 9999999) / 10000000); (if Nat.gcd g 113 == 1 then f0 else (f0 * 10091744 + 9999999) / 10000000))); (if Nat.gcd g 316818391 == 1 then f0 else let f0 := (if Nat.gcd g 16637 == 1 then f0 else let f0 := (if Nat.gcd g 127 == 1 then f0 else (f0 * 10081301 + 9999999) / 10000000); (if Nat.gcd g 131 == 1 then f0 else (f0 * 10078741 + 9999999) / 10000000)); (if Nat.gcd g 19043 == 1 then f0 else let f0 := (if Nat.gcd g 137 == 1 then f0 else (f0 * 10075188 + 9999999) / 10000000); (if Nat.gcd g 139 == 1 then f0 else (f0 * 10074075 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ) = [103, 107, 109, 113] ++ [127, 131, 137, 139] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 43006720635977887 = 1
    · have hsk' : Nat.gcd g (([103, 107, 109, 113] : List ℕ).prod * ([127, 131, 137, 139] : List ℕ).prod) = 1 := by
        rwa [show ([103, 107, 109, 113] : List ℕ).prod * ([127, 131, 137, 139] : List ℕ).prod = 43006720635977887 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [103, 107, 109, 113] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulEnd_4_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulEnd_4 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([149] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 149 == 1 then f0 else (f0 * 10068966 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 149 10068966 146 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 149)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (149 : ℝ) - 2 = 147 by norm_num, show (149 : ℝ) - 3 = 146 by norm_num, show (149 : ℝ) - 4 = 145 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([151] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 151 == 1 then f0 else (f0 * 10068028 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 151 10068028 148 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 151)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (151 : ℝ) - 2 = 149 by norm_num, show (151 : ℝ) - 3 = 148 by norm_num, show (151 : ℝ) - 4 = 147 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([149, 151] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 22499 == 1 then f0 else let f0 := (if Nat.gcd g 149 == 1 then f0 else (f0 * 10068966 + 9999999) / 10000000); (if Nat.gcd g 151 == 1 then f0 else (f0 * 10068028 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([149, 151] : List ℕ) = [149] ++ [151] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 22499 = 1
    · have hsk' : Nat.gcd g (([149] : List ℕ).prod * ([151] : List ℕ).prod) = 1 := by
        rwa [show ([149] : List ℕ).prod * ([151] : List ℕ).prod = 22499 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [149] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([157] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 157 == 1 then f0 else (f0 * 10065360 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 157 10065360 154 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 157)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (157 : ℝ) - 2 = 155 by norm_num, show (157 : ℝ) - 3 = 154 by norm_num, show (157 : ℝ) - 4 = 153 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([163] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 163 == 1 then f0 else (f0 * 10062894 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 163 10062894 160 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 163)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (163 : ℝ) - 2 = 161 by norm_num, show (163 : ℝ) - 3 = 160 by norm_num, show (163 : ℝ) - 4 = 159 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([157, 163] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 25591 == 1 then f0 else let f0 := (if Nat.gcd g 157 == 1 then f0 else (f0 * 10065360 + 9999999) / 10000000); (if Nat.gcd g 163 == 1 then f0 else (f0 * 10062894 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([157, 163] : List ℕ) = [157] ++ [163] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 25591 = 1
    · have hsk' : Nat.gcd g (([157] : List ℕ).prod * ([163] : List ℕ).prod) = 1 := by
        rwa [show ([157] : List ℕ).prod * ([163] : List ℕ).prod = 25591 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [157] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([149, 151, 157, 163] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 575771909 == 1 then f0 else let f0 := (if Nat.gcd g 22499 == 1 then f0 else let f0 := (if Nat.gcd g 149 == 1 then f0 else (f0 * 10068966 + 9999999) / 10000000); (if Nat.gcd g 151 == 1 then f0 else (f0 * 10068028 + 9999999) / 10000000)); (if Nat.gcd g 25591 == 1 then f0 else let f0 := (if Nat.gcd g 157 == 1 then f0 else (f0 * 10065360 + 9999999) / 10000000); (if Nat.gcd g 163 == 1 then f0 else (f0 * 10062894 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([149, 151, 157, 163] : List ℕ) = [149, 151] ++ [157, 163] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 575771909 = 1
    · have hsk' : Nat.gcd g (([149, 151] : List ℕ).prod * ([157, 163] : List ℕ).prod) = 1 := by
        rwa [show ([149, 151] : List ℕ).prod * ([157, 163] : List ℕ).prod = 575771909 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [149, 151] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([167] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 167 == 1 then f0 else (f0 * 10061350 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 167 10061350 164 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 167)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (167 : ℝ) - 2 = 165 by norm_num, show (167 : ℝ) - 3 = 164 by norm_num, show (167 : ℝ) - 4 = 163 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([173] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 173 == 1 then f0 else (f0 * 10059172 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 173 10059172 170 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 173)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (173 : ℝ) - 2 = 171 by norm_num, show (173 : ℝ) - 3 = 170 by norm_num, show (173 : ℝ) - 4 = 169 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([167, 173] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 28891 == 1 then f0 else let f0 := (if Nat.gcd g 167 == 1 then f0 else (f0 * 10061350 + 9999999) / 10000000); (if Nat.gcd g 173 == 1 then f0 else (f0 * 10059172 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([167, 173] : List ℕ) = [167] ++ [173] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 28891 = 1
    · have hsk' : Nat.gcd g (([167] : List ℕ).prod * ([173] : List ℕ).prod) = 1 := by
        rwa [show ([167] : List ℕ).prod * ([173] : List ℕ).prod = 28891 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [167] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([179] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 179 == 1 then f0 else (f0 * 10057143 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 179 10057143 176 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 179)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (179 : ℝ) - 2 = 177 by norm_num, show (179 : ℝ) - 3 = 176 by norm_num, show (179 : ℝ) - 4 = 175 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 181 == 1 then f0 else (f0 * 10056498 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 181 10056498 178 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 181)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (181 : ℝ) - 2 = 179 by norm_num, show (181 : ℝ) - 3 = 178 by norm_num, show (181 : ℝ) - 4 = 177 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 32399 == 1 then f0 else let f0 := (if Nat.gcd g 179 == 1 then f0 else (f0 * 10057143 + 9999999) / 10000000); (if Nat.gcd g 181 == 1 then f0 else (f0 * 10056498 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([179, 181] : List ℕ) = [179] ++ [181] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 32399 = 1
    · have hsk' : Nat.gcd g (([179] : List ℕ).prod * ([181] : List ℕ).prod) = 1 := by
        rwa [show ([179] : List ℕ).prod * ([181] : List ℕ).prod = 32399 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [179] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 936039509 == 1 then f0 else let f0 := (if Nat.gcd g 28891 == 1 then f0 else let f0 := (if Nat.gcd g 167 == 1 then f0 else (f0 * 10061350 + 9999999) / 10000000); (if Nat.gcd g 173 == 1 then f0 else (f0 * 10059172 + 9999999) / 10000000)); (if Nat.gcd g 32399 == 1 then f0 else let f0 := (if Nat.gcd g 179 == 1 then f0 else (f0 * 10057143 + 9999999) / 10000000); (if Nat.gcd g 181 == 1 then f0 else (f0 * 10056498 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([167, 173, 179, 181] : List ℕ) = [167, 173] ++ [179, 181] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 936039509 = 1
    · have hsk' : Nat.gcd g (([167, 173] : List ℕ).prod * ([179, 181] : List ℕ).prod) = 1 := by
        rwa [show ([167, 173] : List ℕ).prod * ([179, 181] : List ℕ).prod = 936039509 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [167, 173] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 538945254996352681 == 1 then f0 else let f0 := (if Nat.gcd g 575771909 == 1 then f0 else let f0 := (if Nat.gcd g 22499 == 1 then f0 else let f0 := (if Nat.gcd g 149 == 1 then f0 else (f0 * 10068966 + 9999999) / 10000000); (if Nat.gcd g 151 == 1 then f0 else (f0 * 10068028 + 9999999) / 10000000)); (if Nat.gcd g 25591 == 1 then f0 else let f0 := (if Nat.gcd g 157 == 1 then f0 else (f0 * 10065360 + 9999999) / 10000000); (if Nat.gcd g 163 == 1 then f0 else (f0 * 10062894 + 9999999) / 10000000))); (if Nat.gcd g 936039509 == 1 then f0 else let f0 := (if Nat.gcd g 28891 == 1 then f0 else let f0 := (if Nat.gcd g 167 == 1 then f0 else (f0 * 10061350 + 9999999) / 10000000); (if Nat.gcd g 173 == 1 then f0 else (f0 * 10059172 + 9999999) / 10000000)); (if Nat.gcd g 32399 == 1 then f0 else let f0 := (if Nat.gcd g 179 == 1 then f0 else (f0 * 10057143 + 9999999) / 10000000); (if Nat.gcd g 181 == 1 then f0 else (f0 * 10056498 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ) = [149, 151, 157, 163] ++ [167, 173, 179, 181] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 538945254996352681 = 1
    · have hsk' : Nat.gcd g (([149, 151, 157, 163] : List ℕ).prod * ([167, 173, 179, 181] : List ℕ).prod) = 1 := by
        rwa [show ([149, 151, 157, 163] : List ℕ).prod * ([167, 173, 179, 181] : List ℕ).prod = 538945254996352681 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [149, 151, 157, 163] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulEnd_5_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulEnd_5 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([191] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 191 == 1 then f0 else (f0 * 10053476 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 191 10053476 188 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 191)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (191 : ℝ) - 2 = 189 by norm_num, show (191 : ℝ) - 3 = 188 by norm_num, show (191 : ℝ) - 4 = 187 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([193] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 193 == 1 then f0 else (f0 * 10052911 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 193 10052911 190 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 193)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (193 : ℝ) - 2 = 191 by norm_num, show (193 : ℝ) - 3 = 190 by norm_num, show (193 : ℝ) - 4 = 189 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([191, 193] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 36863 == 1 then f0 else let f0 := (if Nat.gcd g 191 == 1 then f0 else (f0 * 10053476 + 9999999) / 10000000); (if Nat.gcd g 193 == 1 then f0 else (f0 * 10052911 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([191, 193] : List ℕ) = [191] ++ [193] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 36863 = 1
    · have hsk' : Nat.gcd g (([191] : List ℕ).prod * ([193] : List ℕ).prod) = 1 := by
        rwa [show ([191] : List ℕ).prod * ([193] : List ℕ).prod = 36863 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [191] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([197] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 197 == 1 then f0 else (f0 * 10051814 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 197 10051814 194 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 197)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (197 : ℝ) - 2 = 195 by norm_num, show (197 : ℝ) - 3 = 194 by norm_num, show (197 : ℝ) - 4 = 193 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([199] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 199 == 1 then f0 else (f0 * 10051283 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 199 10051283 196 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 199)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (199 : ℝ) - 2 = 197 by norm_num, show (199 : ℝ) - 3 = 196 by norm_num, show (199 : ℝ) - 4 = 195 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([197, 199] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 39203 == 1 then f0 else let f0 := (if Nat.gcd g 197 == 1 then f0 else (f0 * 10051814 + 9999999) / 10000000); (if Nat.gcd g 199 == 1 then f0 else (f0 * 10051283 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([197, 199] : List ℕ) = [197] ++ [199] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 39203 = 1
    · have hsk' : Nat.gcd g (([197] : List ℕ).prod * ([199] : List ℕ).prod) = 1 := by
        rwa [show ([197] : List ℕ).prod * ([199] : List ℕ).prod = 39203 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [197] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([191, 193, 197, 199] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 1445140189 == 1 then f0 else let f0 := (if Nat.gcd g 36863 == 1 then f0 else let f0 := (if Nat.gcd g 191 == 1 then f0 else (f0 * 10053476 + 9999999) / 10000000); (if Nat.gcd g 193 == 1 then f0 else (f0 * 10052911 + 9999999) / 10000000)); (if Nat.gcd g 39203 == 1 then f0 else let f0 := (if Nat.gcd g 197 == 1 then f0 else (f0 * 10051814 + 9999999) / 10000000); (if Nat.gcd g 199 == 1 then f0 else (f0 * 10051283 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([191, 193, 197, 199] : List ℕ) = [191, 193] ++ [197, 199] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 1445140189 = 1
    · have hsk' : Nat.gcd g (([191, 193] : List ℕ).prod * ([197, 199] : List ℕ).prod) = 1 := by
        rwa [show ([191, 193] : List ℕ).prod * ([197, 199] : List ℕ).prod = 1445140189 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [191, 193] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([211] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 211 == 1 then f0 else (f0 * 10048310 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 211 10048310 208 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 211)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (211 : ℝ) - 2 = 209 by norm_num, show (211 : ℝ) - 3 = 208 by norm_num, show (211 : ℝ) - 4 = 207 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([223] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 223 == 1 then f0 else (f0 * 10045663 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 223 10045663 220 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 223)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (223 : ℝ) - 2 = 221 by norm_num, show (223 : ℝ) - 3 = 220 by norm_num, show (223 : ℝ) - 4 = 219 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([211, 223] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 47053 == 1 then f0 else let f0 := (if Nat.gcd g 211 == 1 then f0 else (f0 * 10048310 + 9999999) / 10000000); (if Nat.gcd g 223 == 1 then f0 else (f0 * 10045663 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([211, 223] : List ℕ) = [211] ++ [223] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 47053 = 1
    · have hsk' : Nat.gcd g (([211] : List ℕ).prod * ([223] : List ℕ).prod) = 1 := by
        rwa [show ([211] : List ℕ).prod * ([223] : List ℕ).prod = 47053 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [211] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([227] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 227 == 1 then f0 else (f0 * 10044844 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 227 10044844 224 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 227)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (227 : ℝ) - 2 = 225 by norm_num, show (227 : ℝ) - 3 = 224 by norm_num, show (227 : ℝ) - 4 = 223 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 229 == 1 then f0 else (f0 * 10044445 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 229 10044445 226 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 229)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (229 : ℝ) - 2 = 227 by norm_num, show (229 : ℝ) - 3 = 226 by norm_num, show (229 : ℝ) - 4 = 225 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 51983 == 1 then f0 else let f0 := (if Nat.gcd g 227 == 1 then f0 else (f0 * 10044844 + 9999999) / 10000000); (if Nat.gcd g 229 == 1 then f0 else (f0 * 10044445 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([227, 229] : List ℕ) = [227] ++ [229] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 51983 = 1
    · have hsk' : Nat.gcd g (([227] : List ℕ).prod * ([229] : List ℕ).prod) = 1 := by
        rwa [show ([227] : List ℕ).prod * ([229] : List ℕ).prod = 51983 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [227] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 2445956099 == 1 then f0 else let f0 := (if Nat.gcd g 47053 == 1 then f0 else let f0 := (if Nat.gcd g 211 == 1 then f0 else (f0 * 10048310 + 9999999) / 10000000); (if Nat.gcd g 223 == 1 then f0 else (f0 * 10045663 + 9999999) / 10000000)); (if Nat.gcd g 51983 == 1 then f0 else let f0 := (if Nat.gcd g 227 == 1 then f0 else (f0 * 10044844 + 9999999) / 10000000); (if Nat.gcd g 229 == 1 then f0 else (f0 * 10044445 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([211, 223, 227, 229] : List ℕ) = [211, 223] ++ [227, 229] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 2445956099 = 1
    · have hsk' : Nat.gcd g (([211, 223] : List ℕ).prod * ([227, 229] : List ℕ).prod) = 1 := by
        rwa [show ([211, 223] : List ℕ).prod * ([227, 229] : List ℕ).prod = 2445956099 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [211, 223] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 3534749459194562711 == 1 then f0 else let f0 := (if Nat.gcd g 1445140189 == 1 then f0 else let f0 := (if Nat.gcd g 36863 == 1 then f0 else let f0 := (if Nat.gcd g 191 == 1 then f0 else (f0 * 10053476 + 9999999) / 10000000); (if Nat.gcd g 193 == 1 then f0 else (f0 * 10052911 + 9999999) / 10000000)); (if Nat.gcd g 39203 == 1 then f0 else let f0 := (if Nat.gcd g 197 == 1 then f0 else (f0 * 10051814 + 9999999) / 10000000); (if Nat.gcd g 199 == 1 then f0 else (f0 * 10051283 + 9999999) / 10000000))); (if Nat.gcd g 2445956099 == 1 then f0 else let f0 := (if Nat.gcd g 47053 == 1 then f0 else let f0 := (if Nat.gcd g 211 == 1 then f0 else (f0 * 10048310 + 9999999) / 10000000); (if Nat.gcd g 223 == 1 then f0 else (f0 * 10045663 + 9999999) / 10000000)); (if Nat.gcd g 51983 == 1 then f0 else let f0 := (if Nat.gcd g 227 == 1 then f0 else (f0 * 10044844 + 9999999) / 10000000); (if Nat.gcd g 229 == 1 then f0 else (f0 * 10044445 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ) = [191, 193, 197, 199] ++ [211, 223, 227, 229] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 3534749459194562711 = 1
    · have hsk' : Nat.gcd g (([191, 193, 197, 199] : List ℕ).prod * ([211, 223, 227, 229] : List ℕ).prod) = 1 := by
        rwa [show ([191, 193, 197, 199] : List ℕ).prod * ([211, 223, 227, 229] : List ℕ).prod = 3534749459194562711 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [191, 193, 197, 199] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulEnd_6_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulEnd_6 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([233] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 233 == 1 then f0 else (f0 * 10043669 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 233 10043669 230 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 233)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (233 : ℝ) - 2 = 231 by norm_num, show (233 : ℝ) - 3 = 230 by norm_num, show (233 : ℝ) - 4 = 229 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([239] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 239 == 1 then f0 else (f0 * 10042554 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 239 10042554 236 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 239)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (239 : ℝ) - 2 = 237 by norm_num, show (239 : ℝ) - 3 = 236 by norm_num, show (239 : ℝ) - 4 = 235 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([233, 239] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 55687 == 1 then f0 else let f0 := (if Nat.gcd g 233 == 1 then f0 else (f0 * 10043669 + 9999999) / 10000000); (if Nat.gcd g 239 == 1 then f0 else (f0 * 10042554 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([233, 239] : List ℕ) = [233] ++ [239] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 55687 = 1
    · have hsk' : Nat.gcd g (([233] : List ℕ).prod * ([239] : List ℕ).prod) = 1 := by
        rwa [show ([233] : List ℕ).prod * ([239] : List ℕ).prod = 55687 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [233] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([241] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 241 == 1 then f0 else (f0 * 10042195 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 241 10042195 238 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 241)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (241 : ℝ) - 2 = 239 by norm_num, show (241 : ℝ) - 3 = 238 by norm_num, show (241 : ℝ) - 4 = 237 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([251] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 251 == 1 then f0 else (f0 * 10040486 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 251 10040486 248 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 251)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (251 : ℝ) - 2 = 249 by norm_num, show (251 : ℝ) - 3 = 248 by norm_num, show (251 : ℝ) - 4 = 247 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([241, 251] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 60491 == 1 then f0 else let f0 := (if Nat.gcd g 241 == 1 then f0 else (f0 * 10042195 + 9999999) / 10000000); (if Nat.gcd g 251 == 1 then f0 else (f0 * 10040486 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([241, 251] : List ℕ) = [241] ++ [251] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 60491 = 1
    · have hsk' : Nat.gcd g (([241] : List ℕ).prod * ([251] : List ℕ).prod) = 1 := by
        rwa [show ([241] : List ℕ).prod * ([251] : List ℕ).prod = 60491 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [241] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([233, 239, 241, 251] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 3368562317 == 1 then f0 else let f0 := (if Nat.gcd g 55687 == 1 then f0 else let f0 := (if Nat.gcd g 233 == 1 then f0 else (f0 * 10043669 + 9999999) / 10000000); (if Nat.gcd g 239 == 1 then f0 else (f0 * 10042554 + 9999999) / 10000000)); (if Nat.gcd g 60491 == 1 then f0 else let f0 := (if Nat.gcd g 241 == 1 then f0 else (f0 * 10042195 + 9999999) / 10000000); (if Nat.gcd g 251 == 1 then f0 else (f0 * 10040486 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([233, 239, 241, 251] : List ℕ) = [233, 239] ++ [241, 251] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 3368562317 = 1
    · have hsk' : Nat.gcd g (([233, 239] : List ℕ).prod * ([241, 251] : List ℕ).prod) = 1 := by
        rwa [show ([233, 239] : List ℕ).prod * ([241, 251] : List ℕ).prod = 3368562317 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [233, 239] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([257] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 257 == 1 then f0 else (f0 * 10039526 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 257 10039526 254 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 257)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (257 : ℝ) - 2 = 255 by norm_num, show (257 : ℝ) - 3 = 254 by norm_num, show (257 : ℝ) - 4 = 253 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([263] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 263 == 1 then f0 else (f0 * 10038611 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 263 10038611 260 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 263)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (263 : ℝ) - 2 = 261 by norm_num, show (263 : ℝ) - 3 = 260 by norm_num, show (263 : ℝ) - 4 = 259 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([257, 263] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 67591 == 1 then f0 else let f0 := (if Nat.gcd g 257 == 1 then f0 else (f0 * 10039526 + 9999999) / 10000000); (if Nat.gcd g 263 == 1 then f0 else (f0 * 10038611 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([257, 263] : List ℕ) = [257] ++ [263] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 67591 = 1
    · have hsk' : Nat.gcd g (([257] : List ℕ).prod * ([263] : List ℕ).prod) = 1 := by
        rwa [show ([257] : List ℕ).prod * ([263] : List ℕ).prod = 67591 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [257] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([269] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 269 == 1 then f0 else (f0 * 10037736 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 269 10037736 266 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 269)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (269 : ℝ) - 2 = 267 by norm_num, show (269 : ℝ) - 3 = 266 by norm_num, show (269 : ℝ) - 4 = 265 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 271 == 1 then f0 else (f0 * 10037454 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 271 10037454 268 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 271)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (271 : ℝ) - 2 = 269 by norm_num, show (271 : ℝ) - 3 = 268 by norm_num, show (271 : ℝ) - 4 = 267 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 72899 == 1 then f0 else let f0 := (if Nat.gcd g 269 == 1 then f0 else (f0 * 10037736 + 9999999) / 10000000); (if Nat.gcd g 271 == 1 then f0 else (f0 * 10037454 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([269, 271] : List ℕ) = [269] ++ [271] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 72899 = 1
    · have hsk' : Nat.gcd g (([269] : List ℕ).prod * ([271] : List ℕ).prod) = 1 := by
        rwa [show ([269] : List ℕ).prod * ([271] : List ℕ).prod = 72899 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [269] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 4927316309 == 1 then f0 else let f0 := (if Nat.gcd g 67591 == 1 then f0 else let f0 := (if Nat.gcd g 257 == 1 then f0 else (f0 * 10039526 + 9999999) / 10000000); (if Nat.gcd g 263 == 1 then f0 else (f0 * 10038611 + 9999999) / 10000000)); (if Nat.gcd g 72899 == 1 then f0 else let f0 := (if Nat.gcd g 269 == 1 then f0 else (f0 * 10037736 + 9999999) / 10000000); (if Nat.gcd g 271 == 1 then f0 else (f0 * 10037454 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([257, 263, 269, 271] : List ℕ) = [257, 263] ++ [269, 271] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 4927316309 = 1
    · have hsk' : Nat.gcd g (([257, 263] : List ℕ).prod * ([269, 271] : List ℕ).prod) = 1 := by
        rwa [show ([257, 263] : List ℕ).prod * ([269, 271] : List ℕ).prod = 4927316309 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [257, 263] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 16597972042436927953 == 1 then f0 else let f0 := (if Nat.gcd g 3368562317 == 1 then f0 else let f0 := (if Nat.gcd g 55687 == 1 then f0 else let f0 := (if Nat.gcd g 233 == 1 then f0 else (f0 * 10043669 + 9999999) / 10000000); (if Nat.gcd g 239 == 1 then f0 else (f0 * 10042554 + 9999999) / 10000000)); (if Nat.gcd g 60491 == 1 then f0 else let f0 := (if Nat.gcd g 241 == 1 then f0 else (f0 * 10042195 + 9999999) / 10000000); (if Nat.gcd g 251 == 1 then f0 else (f0 * 10040486 + 9999999) / 10000000))); (if Nat.gcd g 4927316309 == 1 then f0 else let f0 := (if Nat.gcd g 67591 == 1 then f0 else let f0 := (if Nat.gcd g 257 == 1 then f0 else (f0 * 10039526 + 9999999) / 10000000); (if Nat.gcd g 263 == 1 then f0 else (f0 * 10038611 + 9999999) / 10000000)); (if Nat.gcd g 72899 == 1 then f0 else let f0 := (if Nat.gcd g 269 == 1 then f0 else (f0 * 10037736 + 9999999) / 10000000); (if Nat.gcd g 271 == 1 then f0 else (f0 * 10037454 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ) = [233, 239, 241, 251] ++ [257, 263, 269, 271] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 16597972042436927953 = 1
    · have hsk' : Nat.gcd g (([233, 239, 241, 251] : List ℕ).prod * ([257, 263, 269, 271] : List ℕ).prod) = 1 := by
        rwa [show ([233, 239, 241, 251] : List ℕ).prod * ([257, 263, 269, 271] : List ℕ).prod = 16597972042436927953 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [233, 239, 241, 251] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulEnd_7_sound (g f : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f : ℝ)) :
    (x * ∏ p ∈ ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulEnd_7 g f : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have h_n3 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([277] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 277 == 1 then f0 else (f0 * 10036631 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 277 10036631 274 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 277)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (277 : ℝ) - 2 = 275 by norm_num, show (277 : ℝ) - 3 = 274 by norm_num, show (277 : ℝ) - 4 = 273 by norm_num] using _fl
  have h_n4 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([281] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 281 == 1 then f0 else (f0 * 10036102 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 281 10036102 278 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 281)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (281 : ℝ) - 2 = 279 by norm_num, show (281 : ℝ) - 3 = 278 by norm_num, show (281 : ℝ) - 4 = 277 by norm_num] using _fl
  have h_n2 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([277, 281] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 77837 == 1 then f0 else let f0 := (if Nat.gcd g 277 == 1 then f0 else (f0 * 10036631 + 9999999) / 10000000); (if Nat.gcd g 281 == 1 then f0 else (f0 * 10036102 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([277, 281] : List ℕ) = [277] ++ [281] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 77837 = 1
    · have hsk' : Nat.gcd g (([277] : List ℕ).prod * ([281] : List ℕ).prod) = 1 := by
        rwa [show ([277] : List ℕ).prod * ([281] : List ℕ).prod = 77837 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n4 _ _ (mul_nonneg hx0 (hnn [277] (by decide))) (h_n3 f0 x0 hx0 hf0)
  have h_n6 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([283] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 283 == 1 then f0 else (f0 * 10035843 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 283 10035843 280 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 283)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (283 : ℝ) - 2 = 281 by norm_num, show (283 : ℝ) - 3 = 280 by norm_num, show (283 : ℝ) - 4 = 279 by norm_num] using _fl
  have h_n7 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([293] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 293 == 1 then f0 else (f0 * 10034603 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 293 10034603 290 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 293)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (293 : ℝ) - 2 = 291 by norm_num, show (293 : ℝ) - 3 = 290 by norm_num, show (293 : ℝ) - 4 = 289 by norm_num] using _fl
  have h_n5 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([283, 293] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 82919 == 1 then f0 else let f0 := (if Nat.gcd g 283 == 1 then f0 else (f0 * 10035843 + 9999999) / 10000000); (if Nat.gcd g 293 == 1 then f0 else (f0 * 10034603 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([283, 293] : List ℕ) = [283] ++ [293] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 82919 = 1
    · have hsk' : Nat.gcd g (([283] : List ℕ).prod * ([293] : List ℕ).prod) = 1 := by
        rwa [show ([283] : List ℕ).prod * ([293] : List ℕ).prod = 82919 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n7 _ _ (mul_nonneg hx0 (hnn [283] (by decide))) (h_n6 f0 x0 hx0 hf0)
  have h_n1 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([277, 281, 283, 293] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 6454166203 == 1 then f0 else let f0 := (if Nat.gcd g 77837 == 1 then f0 else let f0 := (if Nat.gcd g 277 == 1 then f0 else (f0 * 10036631 + 9999999) / 10000000); (if Nat.gcd g 281 == 1 then f0 else (f0 * 10036102 + 9999999) / 10000000)); (if Nat.gcd g 82919 == 1 then f0 else let f0 := (if Nat.gcd g 283 == 1 then f0 else (f0 * 10035843 + 9999999) / 10000000); (if Nat.gcd g 293 == 1 then f0 else (f0 * 10034603 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([277, 281, 283, 293] : List ℕ) = [277, 281] ++ [283, 293] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 6454166203 = 1
    · have hsk' : Nat.gcd g (([277, 281] : List ℕ).prod * ([283, 293] : List ℕ).prod) = 1 := by
        rwa [show ([277, 281] : List ℕ).prod * ([283, 293] : List ℕ).prod = 6454166203 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n5 _ _ (mul_nonneg hx0 (hnn [277, 281] (by decide))) (h_n2 f0 x0 hx0 hf0)
  have h_n10 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([307] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 307 == 1 then f0 else (f0 * 10033004 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 307 10033004 304 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 307)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (307 : ℝ) - 2 = 305 by norm_num, show (307 : ℝ) - 3 = 304 by norm_num, show (307 : ℝ) - 4 = 303 by norm_num] using _fl
  have h_n11 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([311] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 311 == 1 then f0 else (f0 * 10032574 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 311 10032574 308 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 311)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (311 : ℝ) - 2 = 309 by norm_num, show (311 : ℝ) - 3 = 308 by norm_num, show (311 : ℝ) - 4 = 307 by norm_num] using _fl
  have h_n9 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([307, 311] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 95477 == 1 then f0 else let f0 := (if Nat.gcd g 307 == 1 then f0 else (f0 * 10033004 + 9999999) / 10000000); (if Nat.gcd g 311 == 1 then f0 else (f0 * 10032574 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([307, 311] : List ℕ) = [307] ++ [311] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 95477 = 1
    · have hsk' : Nat.gcd g (([307] : List ℕ).prod * ([311] : List ℕ).prod) = 1 := by
        rwa [show ([307] : List ℕ).prod * ([311] : List ℕ).prod = 95477 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n11 _ _ (mul_nonneg hx0 (hnn [307] (by decide))) (h_n10 f0 x0 hx0 hf0)
  have h_n13 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([313] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 313 == 1 then f0 else (f0 * 10032363 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 313 10032363 310 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 313)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (313 : ℝ) - 2 = 311 by norm_num, show (313 : ℝ) - 3 = 310 by norm_num, show (313 : ℝ) - 4 = 309 by norm_num] using _fl
  have h_n14 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 317 == 1 then f0 else (f0 * 10031949 + 9999999) / 10000000) : ℕ) := by
    intro f0 x0 hx0 hf0
    have _fl := fLeaf_sound g f0 x0 317 10031949 314 (by decide) (by decide) (by positivity) hx0 hf0
    rw [fLeaf_eq_factor (by norm_num : Nat.Prime 317)] at _fl
    rw [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
    simpa only [Nat.cast_ofNat, show (317 : ℝ) - 2 = 315 by norm_num, show (317 : ℝ) - 3 = 314 by norm_num, show (317 : ℝ) - 4 = 313 by norm_num] using _fl
  have h_n12 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 99221 == 1 then f0 else let f0 := (if Nat.gcd g 313 == 1 then f0 else (f0 * 10032363 + 9999999) / 10000000); (if Nat.gcd g 317 == 1 then f0 else (f0 * 10031949 + 9999999) / 10000000)) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([313, 317] : List ℕ) = [313] ++ [317] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 99221 = 1
    · have hsk' : Nat.gcd g (([313] : List ℕ).prod * ([317] : List ℕ).prod) = 1 := by
        rwa [show ([313] : List ℕ).prod * ([317] : List ℕ).prod = 99221 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n14 _ _ (mul_nonneg hx0 (hnn [313] (by decide))) (h_n13 f0 x0 hx0 hf0)
  have h_n8 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 9473323417 == 1 then f0 else let f0 := (if Nat.gcd g 95477 == 1 then f0 else let f0 := (if Nat.gcd g 307 == 1 then f0 else (f0 * 10033004 + 9999999) / 10000000); (if Nat.gcd g 311 == 1 then f0 else (f0 * 10032574 + 9999999) / 10000000)); (if Nat.gcd g 99221 == 1 then f0 else let f0 := (if Nat.gcd g 313 == 1 then f0 else (f0 * 10032363 + 9999999) / 10000000); (if Nat.gcd g 317 == 1 then f0 else (f0 * 10031949 + 9999999) / 10000000))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([307, 311, 313, 317] : List ℕ) = [307, 311] ++ [313, 317] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 9473323417 = 1
    · have hsk' : Nat.gcd g (([307, 311] : List ℕ).prod * ([313, 317] : List ℕ).prod) = 1 := by
        rwa [show ([307, 311] : List ℕ).prod * ([313, 317] : List ℕ).prod = 9473323417 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n12 _ _ (mul_nonneg hx0 (hnn [307, 311] (by decide))) (h_n9 f0 x0 hx0 hf0)
  have h_n0 : ∀ (f0 : ℕ) (x0 : ℝ), 0 ≤ x0 → x0 * (S : ℝ) ≤ (f0 : ℝ) →
      (x0 * ∏ p ∈ ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ ((if Nat.gcd g 61142403828089875651 == 1 then f0 else let f0 := (if Nat.gcd g 6454166203 == 1 then f0 else let f0 := (if Nat.gcd g 77837 == 1 then f0 else let f0 := (if Nat.gcd g 277 == 1 then f0 else (f0 * 10036631 + 9999999) / 10000000); (if Nat.gcd g 281 == 1 then f0 else (f0 * 10036102 + 9999999) / 10000000)); (if Nat.gcd g 82919 == 1 then f0 else let f0 := (if Nat.gcd g 283 == 1 then f0 else (f0 * 10035843 + 9999999) / 10000000); (if Nat.gcd g 293 == 1 then f0 else (f0 * 10034603 + 9999999) / 10000000))); (if Nat.gcd g 9473323417 == 1 then f0 else let f0 := (if Nat.gcd g 95477 == 1 then f0 else let f0 := (if Nat.gcd g 307 == 1 then f0 else (f0 * 10033004 + 9999999) / 10000000); (if Nat.gcd g 311 == 1 then f0 else (f0 * 10032574 + 9999999) / 10000000)); (if Nat.gcd g 99221 == 1 then f0 else let f0 := (if Nat.gcd g 313 == 1 then f0 else (f0 * 10032363 + 9999999) / 10000000); (if Nat.gcd g 317 == 1 then f0 else (f0 * 10031949 + 9999999) / 10000000)))) : ℕ) := by
    intro f0 x0 hx0 hf0
    rw [show ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ) = [277, 281, 283, 293] ++ [307, 311, 313, 317] from rfl, list_prod_union_disj (by decide)]
    by_cases hsk : Nat.gcd g 61142403828089875651 = 1
    · have hsk' : Nat.gcd g (([277, 281, 283, 293] : List ℕ).prod * ([307, 311, 313, 317] : List ℕ).prod) = 1 := by
        rwa [show ([277, 281, 283, 293] : List ℕ).prod * ([307, 311, 313, 317] : List ℕ).prod = 61142403828089875651 by norm_num]
      rw [if_pos (by simp [hsk]), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk'), prod_skip_of_gcd (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk'), mul_one, mul_one]
      exact hf0
    · rw [if_neg (by simp [hsk])]; dsimp only; rw [← mul_assoc]
      exact h_n8 _ _ (mul_nonneg hx0 (hnn [277, 281, 283, 293] (by decide))) (h_n1 f0 x0 hx0 hf0)
  exact h_n0 f x hx hf
private lemma mulMid_sound (g f0 : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f0 : ℝ)) :
    (x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulMid g f0 : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  unfold mulMid
  dsimp only
  have hx_0 : 0 ≤ x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := mul_nonneg hx (hnn [5, 7, 11, 13, 17, 19, 23, 29] (by decide))
  have hf_0 : (x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0 : ℕ) := by
    by_cases hg : Nat.gcd g 1078282205 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [5, 7, 11, 13, 17, 19, 23, 29]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).prod = 1078282205 by norm_num]; exact hg), mul_one]; exact hf
    · rw [if_neg (by simp [hg])]; exact mulMid_0_sound g f0 x hx hf
  have hx_1 : 0 ≤ (x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_0 (hnn [31, 37, 41, 43, 47, 53, 59, 61] (by decide))
  have hf_1 : ((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) : ℕ) := by
    by_cases hg : Nat.gcd g 18128893780549 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [31, 37, 41, 43, 47, 53, 59, 61]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).prod = 18128893780549 by norm_num]; exact hg), mul_one]; exact hf_0
    · rw [if_neg (by simp [hg])]; exact mulMid_1_sound g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) (x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) hx_0 hf_0
  have hx_2 : 0 ≤ ((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_1 (hnn [67, 71, 73, 79, 83, 89, 97, 101] (by decide))
  have hf_2 : (((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) : ℕ) := by
    by_cases hg : Nat.gcd g 1985383050388741 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [67, 71, 73, 79, 83, 89, 97, 101]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).prod = 1985383050388741 by norm_num]; exact hg), mul_one]; exact hf_1
    · rw [if_neg (by simp [hg])]; exact mulMid_2_sound g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) ((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) hx_1 hf_1
  have hx_3 : 0 ≤ (((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_2 (hnn [103, 107, 109, 113, 127, 131, 137, 139] (by decide))
  have hf_3 : ((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) : ℕ) := by
    by_cases hg : Nat.gcd g 43006720635977887 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [103, 107, 109, 113, 127, 131, 137, 139]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).prod = 43006720635977887 by norm_num]; exact hg), mul_one]; exact hf_2
    · rw [if_neg (by simp [hg])]; exact mulMid_3_sound g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) (((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) hx_2 hf_2
  have hx_4 : 0 ≤ ((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_3 (hnn [149, 151, 157, 163, 167, 173, 179, 181] (by decide))
  have hf_4 : (((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) : ℕ) := by
    by_cases hg : Nat.gcd g 538945254996352681 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [149, 151, 157, 163, 167, 173, 179, 181]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).prod = 538945254996352681 by norm_num]; exact hg), mul_one]; exact hf_3
    · rw [if_neg (by simp [hg])]; exact mulMid_4_sound g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) ((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) hx_3 hf_3
  have hx_5 : 0 ≤ (((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_4 (hnn [191, 193, 197, 199, 211, 223, 227, 229] (by decide))
  have hf_5 : ((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) else mulMid_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) : ℕ) := by
    by_cases hg : Nat.gcd g 3534749459194562711 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [191, 193, 197, 199, 211, 223, 227, 229]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).prod = 3534749459194562711 by norm_num]; exact hg), mul_one]; exact hf_4
    · rw [if_neg (by simp [hg])]; exact mulMid_5_sound g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) (((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) hx_4 hf_4
  have hx_6 : 0 ≤ ((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_5 (hnn [233, 239, 241, 251, 257, 263, 269, 271] (by decide))
  have hf_6 : (((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 16597972042436927953 == 1 then (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) else mulMid_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))))) else mulMid_6 g (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) else mulMid_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))))) : ℕ) := by
    by_cases hg : Nat.gcd g 16597972042436927953 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [233, 239, 241, 251, 257, 263, 269, 271]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).prod = 16597972042436927953 by norm_num]; exact hg), mul_one]; exact hf_5
    · rw [if_neg (by simp [hg])]; exact mulMid_6_sound g (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) else mulMid_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))))) ((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) hx_5 hf_5
  have hx_7 : 0 ≤ (((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_6 (hnn [277, 281, 283, 293, 307, 311, 313, 317] (by decide))
  have hf_7 : ((((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 61142403828089875651 == 1 then (if Nat.gcd g 16597972042436927953 == 1 then (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) else mulMid_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))))) else mulMid_6 g (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) else mulMid_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))))) else mulMid_7 g (if Nat.gcd g 16597972042436927953 == 1 then (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) else mulMid_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))))) else mulMid_6 g (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) else mulMid_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))))) : ℕ) := by
    by_cases hg : Nat.gcd g 61142403828089875651 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [277, 281, 283, 293, 307, 311, 313, 317]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).prod = 61142403828089875651 by norm_num]; exact hg), mul_one]; exact hf_6
    · rw [if_neg (by simp [hg])]; exact mulMid_7_sound g (if Nat.gcd g 16597972042436927953 == 1 then (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) else mulMid_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))))) else mulMid_6 g (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))) else mulMid_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)))) else mulMid_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))) else mulMid_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0)) else mulMid_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0) else mulMid_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulMid_0 g f0))))))) (((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) hx_6 hf_6
  have hpeq : ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) = (∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) := by
    rw [show ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ) = [5, 7, 11, 13, 17, 19, 23, 29] ++ [31, 37, 41, 43, 47, 53, 59, 61] ++ [67, 71, 73, 79, 83, 89, 97, 101] ++ [103, 107, 109, 113, 127, 131, 137, 139] ++ [149, 151, 157, 163, 167, 173, 179, 181] ++ [191, 193, 197, 199, 211, 223, 227, 229] ++ [233, 239, 241, 251, 257, 263, 269, 271] ++ [277, 281, 283, 293, 307, 311, 313, 317] from rfl]
    repeat rw [list_prod_union_disj (by decide)]
  rw [hpeq]
  simpa only [mul_assoc] using hf_7
private lemma mulEnd_sound (g f0 : ℕ) (x : ℝ) (hx : 0 ≤ x) (hf : x * (S : ℝ) ≤ (f0 : ℝ)) :
    (x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (mulEnd g f0 : ℝ) := by
  have hnn (l : List ℕ) (hl : ∀ q ∈ l, 5 ≤ q) : 0 ≤ ∏ p ∈ l.toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := by
    apply Finset.prod_nonneg; intro p hp; have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hl p (List.mem_toFinset.mp hp)
    split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  unfold mulEnd
  dsimp only
  have hx_0 : 0 ≤ x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := mul_nonneg hx (hnn [5, 7, 11, 13, 17, 19, 23, 29] (by decide))
  have hf_0 : (x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0 : ℕ) := by
    by_cases hg : Nat.gcd g 1078282205 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [5, 7, 11, 13, 17, 19, 23, 29]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).prod = 1078282205 by norm_num]; exact hg), mul_one]; exact hf
    · rw [if_neg (by simp [hg])]; exact mulEnd_0_sound g f0 x hx hf
  have hx_1 : 0 ≤ (x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_0 (hnn [31, 37, 41, 43, 47, 53, 59, 61] (by decide))
  have hf_1 : ((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) : ℕ) := by
    by_cases hg : Nat.gcd g 18128893780549 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [31, 37, 41, 43, 47, 53, 59, 61]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).prod = 18128893780549 by norm_num]; exact hg), mul_one]; exact hf_0
    · rw [if_neg (by simp [hg])]; exact mulEnd_1_sound g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) (x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) hx_0 hf_0
  have hx_2 : 0 ≤ ((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_1 (hnn [67, 71, 73, 79, 83, 89, 97, 101] (by decide))
  have hf_2 : (((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) : ℕ) := by
    by_cases hg : Nat.gcd g 1985383050388741 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [67, 71, 73, 79, 83, 89, 97, 101]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).prod = 1985383050388741 by norm_num]; exact hg), mul_one]; exact hf_1
    · rw [if_neg (by simp [hg])]; exact mulEnd_2_sound g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) ((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) hx_1 hf_1
  have hx_3 : 0 ≤ (((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_2 (hnn [103, 107, 109, 113, 127, 131, 137, 139] (by decide))
  have hf_3 : ((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) : ℕ) := by
    by_cases hg : Nat.gcd g 43006720635977887 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [103, 107, 109, 113, 127, 131, 137, 139]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).prod = 43006720635977887 by norm_num]; exact hg), mul_one]; exact hf_2
    · rw [if_neg (by simp [hg])]; exact mulEnd_3_sound g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) (((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) hx_2 hf_2
  have hx_4 : 0 ≤ ((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_3 (hnn [149, 151, 157, 163, 167, 173, 179, 181] (by decide))
  have hf_4 : (((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) : ℕ) := by
    by_cases hg : Nat.gcd g 538945254996352681 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [149, 151, 157, 163, 167, 173, 179, 181]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).prod = 538945254996352681 by norm_num]; exact hg), mul_one]; exact hf_3
    · rw [if_neg (by simp [hg])]; exact mulEnd_4_sound g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) ((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) hx_3 hf_3
  have hx_5 : 0 ≤ (((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_4 (hnn [191, 193, 197, 199, 211, 223, 227, 229] (by decide))
  have hf_5 : ((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) else mulEnd_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) : ℕ) := by
    by_cases hg : Nat.gcd g 3534749459194562711 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [191, 193, 197, 199, 211, 223, 227, 229]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).prod = 3534749459194562711 by norm_num]; exact hg), mul_one]; exact hf_4
    · rw [if_neg (by simp [hg])]; exact mulEnd_5_sound g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) (((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) hx_4 hf_4
  have hx_6 : 0 ≤ ((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_5 (hnn [233, 239, 241, 251, 257, 263, 269, 271] (by decide))
  have hf_6 : (((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 16597972042436927953 == 1 then (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) else mulEnd_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))))) else mulEnd_6 g (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) else mulEnd_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))))) : ℕ) := by
    by_cases hg : Nat.gcd g 16597972042436927953 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [233, 239, 241, 251, 257, 263, 269, 271]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).prod = 16597972042436927953 by norm_num]; exact hg), mul_one]; exact hf_5
    · rw [if_neg (by simp [hg])]; exact mulEnd_6_sound g (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) else mulEnd_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))))) ((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) hx_5 hf_5
  have hx_7 : 0 ≤ (((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := mul_nonneg hx_6 (hnn [277, 281, 283, 293, 307, 311, 313, 317] (by decide))
  have hf_7 : ((((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (S : ℝ) ≤ (if Nat.gcd g 61142403828089875651 == 1 then (if Nat.gcd g 16597972042436927953 == 1 then (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) else mulEnd_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))))) else mulEnd_6 g (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) else mulEnd_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))))) else mulEnd_7 g (if Nat.gcd g 16597972042436927953 == 1 then (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) else mulEnd_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))))) else mulEnd_6 g (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) else mulEnd_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))))) : ℕ) := by
    by_cases hg : Nat.gcd g 61142403828089875651 = 1
    · rw [if_pos (by simp [hg]), prod_skip_of_gcd (ps := [277, 281, 283, 293, 307, 311, 313, 317]) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by rw [show ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).prod = 61142403828089875651 by norm_num]; exact hg), mul_one]; exact hf_6
    · rw [if_neg (by simp [hg])]; exact mulEnd_7_sound g (if Nat.gcd g 16597972042436927953 == 1 then (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) else mulEnd_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))))) else mulEnd_6 g (if Nat.gcd g 3534749459194562711 == 1 then (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))) else mulEnd_5 g (if Nat.gcd g 538945254996352681 == 1 then (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)))) else mulEnd_4 g (if Nat.gcd g 43006720635977887 == 1 then (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))) else mulEnd_3 g (if Nat.gcd g 1985383050388741 == 1 then (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0)) else mulEnd_2 g (if Nat.gcd g 18128893780549 == 1 then (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0) else mulEnd_1 g (if Nat.gcd g 1078282205 == 1 then f0 else mulEnd_0 g f0))))))) (((((((x * ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * ∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) hx_6 hf_6
  have hpeq : ∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) = (∏ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([191, 193, 197, 199, 211, 223, 227, 229] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) * (∏ p ∈ ([277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).toFinset, (if p ∣ g then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) := by
    rw [show ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ) = [5, 7, 11, 13, 17, 19, 23, 29] ++ [31, 37, 41, 43, 47, 53, 59, 61] ++ [67, 71, 73, 79, 83, 89, 97, 101] ++ [103, 107, 109, 113, 127, 131, 137, 139] ++ [149, 151, 157, 163, 167, 173, 179, 181] ++ [191, 193, 197, 199, 211, 223, 227, 229] ++ [233, 239, 241, 251, 257, 263, 269, 271] ++ [277, 281, 283, 293, 307, 311, 313, 317] from rfl]
    repeat rw [list_prod_union_disj (by decide)]
  rw [hpeq]
  simpa only [mul_assoc] using hf_7





private lemma posLeaf_eq (Q gm ge hm he p : ℕ) (hp : p ∈ p148) :
    (if p ≤ Q then
      (if Nat.gcd gm p == 1 then (if Nat.gcd ge p == 1 then 0 else dNVal Q p) else 2 * dNVal Q p) +
      (if Nat.gcd hm p == 1 then (if Nat.gcd he p == 1 then 0 else d2PosVal Q p) else 2 * d2PosVal Q p)
     else 0) =
    (if p ≤ Q then
      (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p +
      (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p
     else 0) := by
  have hpP := (primes317_ge5 p (p148_spec p hp).1).2.2
  have hk (a b : ℕ) (v : ℕ) : (if Nat.gcd a p == 1 then (if Nat.gcd b p == 1 then 0 else v) else 2 * v) =
      (if p ∣ a then 2 else if p ∣ b then 1 else 0) * v := by
    by_cases ha : p ∣ a
    · have hna : Nat.gcd a p ≠ 1 := mt (gcd_prime_eq_one_iff_not_dvd hpP).mp (not_not.mpr ha)
      simp [ha, hna]
    · have hea : Nat.gcd a p = 1 := (gcd_prime_eq_one_iff_not_dvd hpP).mpr ha
      by_cases hb : p ∣ b
      · have hnb : Nat.gcd b p ≠ 1 := mt (gcd_prime_eq_one_iff_not_dvd hpP).mp (not_not.mpr hb)
        simp [ha, hea, hb, hnb]
      · have heb : Nat.gcd b p = 1 := (gcd_prime_eq_one_iff_not_dvd hpP).mpr hb
        simp [ha, hea, hb, heb]
  by_cases hQ : p ≤ Q
  · rw [if_pos hQ, if_pos hQ, hk gm ge (dNVal Q p), hk hm he (d2PosVal Q p)]
  · rw [if_neg hQ, if_neg hQ]

private lemma posLeaf_eq_add (Q gm ge hm he p p0 : ℕ) (hp : p ∈ p148) :
    (if p ≤ Q then let a := if Nat.gcd gm p == 1 then (if Nat.gcd ge p == 1 then p0 else p0 + dNVal Q p) else p0 + 2 * dNVal Q p;
     if Nat.gcd hm p == 1 then (if Nat.gcd he p == 1 then a else a + d2PosVal Q p) else a + 2 * d2PosVal Q p else p0) =
    p0 + (if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) := by
  have _pe := posLeaf_eq Q gm ge hm he p hp
  rw [← _pe]
  by_cases hq : p ≤ Q
  · rw [if_pos hq, if_pos hq]; dsimp only
    by_cases h1 : Nat.gcd gm p = 1 <;> by_cases h2 : Nat.gcd ge p = 1 <;> by_cases h3 : Nat.gcd hm p = 1 <;> by_cases h4 : Nat.gcd he p = 1 <;>
      simp only [h1, h2, h3, h4, beq_self_eq_true, beq_iff_eq, ↓reduceIte] <;> ring
  · rw [if_neg hq, if_neg hq, add_zero]

private lemma negLeaf_eq (Q hm he p : ℕ) (hp : p ∈ p148) :
    (if p ≤ Q then
      (if Nat.gcd hm p == 1 then (if Nat.gcd he p == 1 then 0 else d2NegVal Q p) else 2 * d2NegVal Q p)
     else 0) =
    (if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) := by
  have hpP := (primes317_ge5 p (p148_spec p hp).1).2.2
  by_cases hQ : p ≤ Q
  · rw [if_pos hQ, if_pos hQ]
    by_cases ha : p ∣ hm
    · have hna : Nat.gcd hm p ≠ 1 := mt (gcd_prime_eq_one_iff_not_dvd hpP).mp (not_not.mpr ha)
      simp [ha, hna]
    · have hea : Nat.gcd hm p = 1 := (gcd_prime_eq_one_iff_not_dvd hpP).mpr ha
      by_cases hb : p ∣ he
      · have hnb : Nat.gcd he p ≠ 1 := mt (gcd_prime_eq_one_iff_not_dvd hpP).mp (not_not.mpr hb)
        simp [ha, hea, hb, hnb]
      · have heb : Nat.gcd he p = 1 := (gcd_prime_eq_one_iff_not_dvd hpP).mpr hb
        simp [ha, hea, hb, heb]
  · rw [if_neg hQ, if_neg hQ]

private lemma negLeaf_eq_add (Q hm he p n0 : ℕ) (hp : p ∈ p148) :
    (if p ≤ Q then if Nat.gcd hm p == 1 then (if Nat.gcd he p == 1 then n0 else n0 + d2NegVal Q p) else n0 + 2 * d2NegVal Q p else n0) =
    n0 + (if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) := by
  have _ne := negLeaf_eq Q hm he p hp
  rw [← _ne]
  by_cases hq : p ≤ Q
  · rw [if_pos hq, if_pos hq]
    by_cases h3 : Nat.gcd hm p = 1 <;> by_cases h4 : Nat.gcd he p = 1 <;>
      simp only [h3, h4, beq_self_eq_true, beq_iff_eq, ↓reduceIte] <;> ring
  · rw [if_neg hq, if_neg hq, add_zero]

private lemma sum_skip_of_gcd_all {gm ge hm he : ℕ} {ps : List ℕ} (hpP : ∀ p ∈ ps, p.Prime)
    (hg : Nat.gcd (gm * ge * hm * he) ps.prod = 1) (f : ℕ → ℕ)
    (hf : ∀ p ∈ ps, ¬ p ∣ gm → ¬ p ∣ ge → ¬ p ∣ hm → ¬ p ∣ he → f p = 0) :
    ∑ p ∈ ps.toFinset, f p = 0 := by
  apply Finset.sum_eq_zero; intro p hp
  have hmem := List.mem_toFinset.mp hp
  have h1 : Nat.gcd (gm * ge * hm * he) p = 1 :=
    Nat.eq_one_of_dvd_one (hg ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ p) ((Nat.gcd_dvd_right _ p).trans (List.dvd_prod hmem)))
  have hc := Nat.coprime_mul_iff_left.mp h1
  have hc2 := Nat.coprime_mul_iff_left.mp hc.1
  have hc3 := Nat.coprime_mul_iff_left.mp hc2.1
  exact hf p hmem
    ((gcd_prime_eq_one_iff_not_dvd (hpP p hmem)).mp hc3.1)
    ((gcd_prime_eq_one_iff_not_dvd (hpP p hmem)).mp hc3.2)
    ((gcd_prime_eq_one_iff_not_dvd (hpP p hmem)).mp hc2.2)
    ((gcd_prime_eq_one_iff_not_dvd (hpP p hmem)).mp hc.2)

private lemma sum_skip_of_gcd_H {hm he : ℕ} {ps : List ℕ} (hpP : ∀ p ∈ ps, p.Prime)
    (hg : Nat.gcd (hm * he) ps.prod = 1) (f : ℕ → ℕ)
    (hf : ∀ p ∈ ps, ¬ p ∣ hm → ¬ p ∣ he → f p = 0) :
    ∑ p ∈ ps.toFinset, f p = 0 := by
  apply Finset.sum_eq_zero; intro p hp
  have hmem := List.mem_toFinset.mp hp
  have h1 : Nat.gcd (hm * he) p = 1 :=
    Nat.eq_one_of_dvd_one (hg ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ p) ((Nat.gcd_dvd_right _ p).trans (List.dvd_prod hmem)))
  have hc := Nat.coprime_mul_iff_left.mp h1
  exact hf p hmem
    ((gcd_prime_eq_one_iff_not_dvd (hpP p hmem)).mp hc.1)
    ((gcd_prime_eq_one_iff_not_dvd (hpP p hmem)).mp hc.2)

private lemma list_sum_union_disj_nat {l1 l2 : List ℕ} (hd : ∀ x ∈ l1, x ∉ l2) (f : ℕ → ℕ) :
    ∑ x ∈ (l1 ++ l2).toFinset, f x = (∑ x ∈ l1.toFinset, f x) + (∑ x ∈ l2.toFinset, f x) := by
  rw [List.toFinset_append, Finset.sum_union]
  rw [Finset.disjoint_left]; intro x h1 h2
  exact hd x (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)

set_option maxHeartbeats 800000 in
private lemma addPos_0_eq (Q gAll gm ge hm he pos : ℕ) (hga : gAll = gm * ge * hm * he) :
    addPos_0 Q gAll gm ge hm he pos = pos + ∑ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
  have h_p3 : ∀ (p0 : ℕ), (if 5 ≤ Q then let a := if Nat.gcd gm 5 == 1 then (if Nat.gcd ge 5 == 1 then p0 else p0 + dNVal Q 5) else p0 + 2 * dNVal Q 5; if Nat.gcd hm 5 == 1 then (if Nat.gcd he 5 == 1 then a else a + d2PosVal Q 5) else a + 2 * d2PosVal Q 5 else p0) = p0 + ∑ p ∈ ([5] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 5 p0 (by decide)
  have h_p4 : ∀ (p0 : ℕ), (if 7 ≤ Q then let a := if Nat.gcd gm 7 == 1 then (if Nat.gcd ge 7 == 1 then p0 else p0 + dNVal Q 7) else p0 + 2 * dNVal Q 7; if Nat.gcd hm 7 == 1 then (if Nat.gcd he 7 == 1 then a else a + d2PosVal Q 7) else a + 2 * d2PosVal Q 7 else p0) = p0 + ∑ p ∈ ([7] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 7 p0 (by decide)
  have h_p2 : ∀ (p0 : ℕ), (if Nat.gcd gAll 35 == 1 then p0 else let p0 := (if 5 ≤ Q then let a := if Nat.gcd gm 5 == 1 then (if Nat.gcd ge 5 == 1 then p0 else p0 + dNVal Q 5) else p0 + 2 * dNVal Q 5; if Nat.gcd hm 5 == 1 then (if Nat.gcd he 5 == 1 then a else a + d2PosVal Q 5) else a + 2 * d2PosVal Q 5 else p0); (if 7 ≤ Q then let a := if Nat.gcd gm 7 == 1 then (if Nat.gcd ge 7 == 1 then p0 else p0 + dNVal Q 7) else p0 + 2 * dNVal Q 7; if Nat.gcd hm 7 == 1 then (if Nat.gcd he 7 == 1 then a else a + d2PosVal Q 7) else a + 2 * d2PosVal Q 7 else p0)) = p0 + ∑ p ∈ ([5, 7] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([5, 7] : List ℕ) = [5] ++ [7] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 35 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([5] : List ℕ).prod * ([7] : List ℕ).prod) = 1 := by
        rwa [show ([5] : List ℕ).prod * ([7] : List ℕ).prod = 35 by norm_num]
      have hs1 : ∑ p ∈ ([5] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([7] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p3 p0]; dsimp only; exact (h_p4 _).trans (Nat.add_assoc _ _ _)
  have h_p6 : ∀ (p0 : ℕ), (if 11 ≤ Q then let a := if Nat.gcd gm 11 == 1 then (if Nat.gcd ge 11 == 1 then p0 else p0 + dNVal Q 11) else p0 + 2 * dNVal Q 11; if Nat.gcd hm 11 == 1 then (if Nat.gcd he 11 == 1 then a else a + d2PosVal Q 11) else a + 2 * d2PosVal Q 11 else p0) = p0 + ∑ p ∈ ([11] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 11 p0 (by decide)
  have h_p7 : ∀ (p0 : ℕ), (if 13 ≤ Q then let a := if Nat.gcd gm 13 == 1 then (if Nat.gcd ge 13 == 1 then p0 else p0 + dNVal Q 13) else p0 + 2 * dNVal Q 13; if Nat.gcd hm 13 == 1 then (if Nat.gcd he 13 == 1 then a else a + d2PosVal Q 13) else a + 2 * d2PosVal Q 13 else p0) = p0 + ∑ p ∈ ([13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 13 p0 (by decide)
  have h_p5 : ∀ (p0 : ℕ), (if Nat.gcd gAll 143 == 1 then p0 else let p0 := (if 11 ≤ Q then let a := if Nat.gcd gm 11 == 1 then (if Nat.gcd ge 11 == 1 then p0 else p0 + dNVal Q 11) else p0 + 2 * dNVal Q 11; if Nat.gcd hm 11 == 1 then (if Nat.gcd he 11 == 1 then a else a + d2PosVal Q 11) else a + 2 * d2PosVal Q 11 else p0); (if 13 ≤ Q then let a := if Nat.gcd gm 13 == 1 then (if Nat.gcd ge 13 == 1 then p0 else p0 + dNVal Q 13) else p0 + 2 * dNVal Q 13; if Nat.gcd hm 13 == 1 then (if Nat.gcd he 13 == 1 then a else a + d2PosVal Q 13) else a + 2 * d2PosVal Q 13 else p0)) = p0 + ∑ p ∈ ([11, 13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([11, 13] : List ℕ) = [11] ++ [13] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 143 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([11] : List ℕ).prod * ([13] : List ℕ).prod) = 1 := by
        rwa [show ([11] : List ℕ).prod * ([13] : List ℕ).prod = 143 by norm_num]
      have hs1 : ∑ p ∈ ([11] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p6 p0]; dsimp only; exact (h_p7 _).trans (Nat.add_assoc _ _ _)
  have h_p1 : ∀ (p0 : ℕ), (if Nat.gcd gAll 5005 == 1 then p0 else let p0 := (if Nat.gcd gAll 35 == 1 then p0 else let p0 := (if 5 ≤ Q then let a := if Nat.gcd gm 5 == 1 then (if Nat.gcd ge 5 == 1 then p0 else p0 + dNVal Q 5) else p0 + 2 * dNVal Q 5; if Nat.gcd hm 5 == 1 then (if Nat.gcd he 5 == 1 then a else a + d2PosVal Q 5) else a + 2 * d2PosVal Q 5 else p0); (if 7 ≤ Q then let a := if Nat.gcd gm 7 == 1 then (if Nat.gcd ge 7 == 1 then p0 else p0 + dNVal Q 7) else p0 + 2 * dNVal Q 7; if Nat.gcd hm 7 == 1 then (if Nat.gcd he 7 == 1 then a else a + d2PosVal Q 7) else a + 2 * d2PosVal Q 7 else p0)); (if Nat.gcd gAll 143 == 1 then p0 else let p0 := (if 11 ≤ Q then let a := if Nat.gcd gm 11 == 1 then (if Nat.gcd ge 11 == 1 then p0 else p0 + dNVal Q 11) else p0 + 2 * dNVal Q 11; if Nat.gcd hm 11 == 1 then (if Nat.gcd he 11 == 1 then a else a + d2PosVal Q 11) else a + 2 * d2PosVal Q 11 else p0); (if 13 ≤ Q then let a := if Nat.gcd gm 13 == 1 then (if Nat.gcd ge 13 == 1 then p0 else p0 + dNVal Q 13) else p0 + 2 * dNVal Q 13; if Nat.gcd hm 13 == 1 then (if Nat.gcd he 13 == 1 then a else a + d2PosVal Q 13) else a + 2 * d2PosVal Q 13 else p0))) = p0 + ∑ p ∈ ([5, 7, 11, 13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([5, 7, 11, 13] : List ℕ) = [5, 7] ++ [11, 13] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 5005 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([5, 7] : List ℕ).prod * ([11, 13] : List ℕ).prod) = 1 := by
        rwa [show ([5, 7] : List ℕ).prod * ([11, 13] : List ℕ).prod = 5005 by norm_num]
      have hs1 : ∑ p ∈ ([5, 7] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([11, 13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p2 p0]; dsimp only; exact (h_p5 _).trans (Nat.add_assoc _ _ _)
  have h_p10 : ∀ (p0 : ℕ), (if 17 ≤ Q then let a := if Nat.gcd gm 17 == 1 then (if Nat.gcd ge 17 == 1 then p0 else p0 + dNVal Q 17) else p0 + 2 * dNVal Q 17; if Nat.gcd hm 17 == 1 then (if Nat.gcd he 17 == 1 then a else a + d2PosVal Q 17) else a + 2 * d2PosVal Q 17 else p0) = p0 + ∑ p ∈ ([17] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 17 p0 (by decide)
  have h_p11 : ∀ (p0 : ℕ), (if 19 ≤ Q then let a := if Nat.gcd gm 19 == 1 then (if Nat.gcd ge 19 == 1 then p0 else p0 + dNVal Q 19) else p0 + 2 * dNVal Q 19; if Nat.gcd hm 19 == 1 then (if Nat.gcd he 19 == 1 then a else a + d2PosVal Q 19) else a + 2 * d2PosVal Q 19 else p0) = p0 + ∑ p ∈ ([19] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 19 p0 (by decide)
  have h_p9 : ∀ (p0 : ℕ), (if Nat.gcd gAll 323 == 1 then p0 else let p0 := (if 17 ≤ Q then let a := if Nat.gcd gm 17 == 1 then (if Nat.gcd ge 17 == 1 then p0 else p0 + dNVal Q 17) else p0 + 2 * dNVal Q 17; if Nat.gcd hm 17 == 1 then (if Nat.gcd he 17 == 1 then a else a + d2PosVal Q 17) else a + 2 * d2PosVal Q 17 else p0); (if 19 ≤ Q then let a := if Nat.gcd gm 19 == 1 then (if Nat.gcd ge 19 == 1 then p0 else p0 + dNVal Q 19) else p0 + 2 * dNVal Q 19; if Nat.gcd hm 19 == 1 then (if Nat.gcd he 19 == 1 then a else a + d2PosVal Q 19) else a + 2 * d2PosVal Q 19 else p0)) = p0 + ∑ p ∈ ([17, 19] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([17, 19] : List ℕ) = [17] ++ [19] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 323 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([17] : List ℕ).prod * ([19] : List ℕ).prod) = 1 := by
        rwa [show ([17] : List ℕ).prod * ([19] : List ℕ).prod = 323 by norm_num]
      have hs1 : ∑ p ∈ ([17] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([19] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p10 p0]; dsimp only; exact (h_p11 _).trans (Nat.add_assoc _ _ _)
  have h_p13 : ∀ (p0 : ℕ), (if 23 ≤ Q then let a := if Nat.gcd gm 23 == 1 then (if Nat.gcd ge 23 == 1 then p0 else p0 + dNVal Q 23) else p0 + 2 * dNVal Q 23; if Nat.gcd hm 23 == 1 then (if Nat.gcd he 23 == 1 then a else a + d2PosVal Q 23) else a + 2 * d2PosVal Q 23 else p0) = p0 + ∑ p ∈ ([23] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 23 p0 (by decide)
  have h_p14 : ∀ (p0 : ℕ), (if 29 ≤ Q then let a := if Nat.gcd gm 29 == 1 then (if Nat.gcd ge 29 == 1 then p0 else p0 + dNVal Q 29) else p0 + 2 * dNVal Q 29; if Nat.gcd hm 29 == 1 then (if Nat.gcd he 29 == 1 then a else a + d2PosVal Q 29) else a + 2 * d2PosVal Q 29 else p0) = p0 + ∑ p ∈ ([29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 29 p0 (by decide)
  have h_p12 : ∀ (p0 : ℕ), (if Nat.gcd gAll 667 == 1 then p0 else let p0 := (if 23 ≤ Q then let a := if Nat.gcd gm 23 == 1 then (if Nat.gcd ge 23 == 1 then p0 else p0 + dNVal Q 23) else p0 + 2 * dNVal Q 23; if Nat.gcd hm 23 == 1 then (if Nat.gcd he 23 == 1 then a else a + d2PosVal Q 23) else a + 2 * d2PosVal Q 23 else p0); (if 29 ≤ Q then let a := if Nat.gcd gm 29 == 1 then (if Nat.gcd ge 29 == 1 then p0 else p0 + dNVal Q 29) else p0 + 2 * dNVal Q 29; if Nat.gcd hm 29 == 1 then (if Nat.gcd he 29 == 1 then a else a + d2PosVal Q 29) else a + 2 * d2PosVal Q 29 else p0)) = p0 + ∑ p ∈ ([23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([23, 29] : List ℕ) = [23] ++ [29] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 667 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([23] : List ℕ).prod * ([29] : List ℕ).prod) = 1 := by
        rwa [show ([23] : List ℕ).prod * ([29] : List ℕ).prod = 667 by norm_num]
      have hs1 : ∑ p ∈ ([23] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p13 p0]; dsimp only; exact (h_p14 _).trans (Nat.add_assoc _ _ _)
  have h_p8 : ∀ (p0 : ℕ), (if Nat.gcd gAll 215441 == 1 then p0 else let p0 := (if Nat.gcd gAll 323 == 1 then p0 else let p0 := (if 17 ≤ Q then let a := if Nat.gcd gm 17 == 1 then (if Nat.gcd ge 17 == 1 then p0 else p0 + dNVal Q 17) else p0 + 2 * dNVal Q 17; if Nat.gcd hm 17 == 1 then (if Nat.gcd he 17 == 1 then a else a + d2PosVal Q 17) else a + 2 * d2PosVal Q 17 else p0); (if 19 ≤ Q then let a := if Nat.gcd gm 19 == 1 then (if Nat.gcd ge 19 == 1 then p0 else p0 + dNVal Q 19) else p0 + 2 * dNVal Q 19; if Nat.gcd hm 19 == 1 then (if Nat.gcd he 19 == 1 then a else a + d2PosVal Q 19) else a + 2 * d2PosVal Q 19 else p0)); (if Nat.gcd gAll 667 == 1 then p0 else let p0 := (if 23 ≤ Q then let a := if Nat.gcd gm 23 == 1 then (if Nat.gcd ge 23 == 1 then p0 else p0 + dNVal Q 23) else p0 + 2 * dNVal Q 23; if Nat.gcd hm 23 == 1 then (if Nat.gcd he 23 == 1 then a else a + d2PosVal Q 23) else a + 2 * d2PosVal Q 23 else p0); (if 29 ≤ Q then let a := if Nat.gcd gm 29 == 1 then (if Nat.gcd ge 29 == 1 then p0 else p0 + dNVal Q 29) else p0 + 2 * dNVal Q 29; if Nat.gcd hm 29 == 1 then (if Nat.gcd he 29 == 1 then a else a + d2PosVal Q 29) else a + 2 * d2PosVal Q 29 else p0))) = p0 + ∑ p ∈ ([17, 19, 23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([17, 19, 23, 29] : List ℕ) = [17, 19] ++ [23, 29] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 215441 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([17, 19] : List ℕ).prod * ([23, 29] : List ℕ).prod) = 1 := by
        rwa [show ([17, 19] : List ℕ).prod * ([23, 29] : List ℕ).prod = 215441 by norm_num]
      have hs1 : ∑ p ∈ ([17, 19] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p9 p0]; dsimp only; exact (h_p12 _).trans (Nat.add_assoc _ _ _)
  rw [addPos_0]
  rw [show ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ) = [5, 7, 11, 13] ++ [17, 19, 23, 29] from rfl, list_sum_union_disj_nat (by decide)]
  by_cases hsk : Nat.gcd gAll 1078282205 = 1
  · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
    have hsk' : Nat.gcd (gm * ge * hm * he) (([5, 7, 11, 13] : List ℕ).prod * ([17, 19, 23, 29] : List ℕ).prod) = 1 := by
      rwa [show ([5, 7, 11, 13] : List ℕ).prod * ([17, 19, 23, 29] : List ℕ).prod = 1078282205 by norm_num]
    have hs1 : ∑ p ∈ ([5, 7, 11, 13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
    have hs2 : ∑ p ∈ ([17, 19, 23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
    rw [hs1, hs2, add_zero, add_zero]
  · rw [if_neg (by simp [hsk]), h_p1 pos]; dsimp only; exact (h_p8 _).trans (Nat.add_assoc _ _ _)
set_option maxHeartbeats 800000 in
private lemma addPos_1_eq (Q gAll gm ge hm he pos : ℕ) (hga : gAll = gm * ge * hm * he) :
    addPos_1 Q gAll gm ge hm he pos = pos + ∑ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
  have h_p3 : ∀ (p0 : ℕ), (if 31 ≤ Q then let a := if Nat.gcd gm 31 == 1 then (if Nat.gcd ge 31 == 1 then p0 else p0 + dNVal Q 31) else p0 + 2 * dNVal Q 31; if Nat.gcd hm 31 == 1 then (if Nat.gcd he 31 == 1 then a else a + d2PosVal Q 31) else a + 2 * d2PosVal Q 31 else p0) = p0 + ∑ p ∈ ([31] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 31 p0 (by decide)
  have h_p4 : ∀ (p0 : ℕ), (if 37 ≤ Q then let a := if Nat.gcd gm 37 == 1 then (if Nat.gcd ge 37 == 1 then p0 else p0 + dNVal Q 37) else p0 + 2 * dNVal Q 37; if Nat.gcd hm 37 == 1 then (if Nat.gcd he 37 == 1 then a else a + d2PosVal Q 37) else a + 2 * d2PosVal Q 37 else p0) = p0 + ∑ p ∈ ([37] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 37 p0 (by decide)
  have h_p2 : ∀ (p0 : ℕ), (if Nat.gcd gAll 1147 == 1 then p0 else let p0 := (if 31 ≤ Q then let a := if Nat.gcd gm 31 == 1 then (if Nat.gcd ge 31 == 1 then p0 else p0 + dNVal Q 31) else p0 + 2 * dNVal Q 31; if Nat.gcd hm 31 == 1 then (if Nat.gcd he 31 == 1 then a else a + d2PosVal Q 31) else a + 2 * d2PosVal Q 31 else p0); (if 37 ≤ Q then let a := if Nat.gcd gm 37 == 1 then (if Nat.gcd ge 37 == 1 then p0 else p0 + dNVal Q 37) else p0 + 2 * dNVal Q 37; if Nat.gcd hm 37 == 1 then (if Nat.gcd he 37 == 1 then a else a + d2PosVal Q 37) else a + 2 * d2PosVal Q 37 else p0)) = p0 + ∑ p ∈ ([31, 37] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([31, 37] : List ℕ) = [31] ++ [37] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 1147 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([31] : List ℕ).prod * ([37] : List ℕ).prod) = 1 := by
        rwa [show ([31] : List ℕ).prod * ([37] : List ℕ).prod = 1147 by norm_num]
      have hs1 : ∑ p ∈ ([31] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([37] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p3 p0]; dsimp only; exact (h_p4 _).trans (Nat.add_assoc _ _ _)
  have h_p6 : ∀ (p0 : ℕ), (if 41 ≤ Q then let a := if Nat.gcd gm 41 == 1 then (if Nat.gcd ge 41 == 1 then p0 else p0 + dNVal Q 41) else p0 + 2 * dNVal Q 41; if Nat.gcd hm 41 == 1 then (if Nat.gcd he 41 == 1 then a else a + d2PosVal Q 41) else a + 2 * d2PosVal Q 41 else p0) = p0 + ∑ p ∈ ([41] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 41 p0 (by decide)
  have h_p7 : ∀ (p0 : ℕ), (if 43 ≤ Q then let a := if Nat.gcd gm 43 == 1 then (if Nat.gcd ge 43 == 1 then p0 else p0 + dNVal Q 43) else p0 + 2 * dNVal Q 43; if Nat.gcd hm 43 == 1 then (if Nat.gcd he 43 == 1 then a else a + d2PosVal Q 43) else a + 2 * d2PosVal Q 43 else p0) = p0 + ∑ p ∈ ([43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 43 p0 (by decide)
  have h_p5 : ∀ (p0 : ℕ), (if Nat.gcd gAll 1763 == 1 then p0 else let p0 := (if 41 ≤ Q then let a := if Nat.gcd gm 41 == 1 then (if Nat.gcd ge 41 == 1 then p0 else p0 + dNVal Q 41) else p0 + 2 * dNVal Q 41; if Nat.gcd hm 41 == 1 then (if Nat.gcd he 41 == 1 then a else a + d2PosVal Q 41) else a + 2 * d2PosVal Q 41 else p0); (if 43 ≤ Q then let a := if Nat.gcd gm 43 == 1 then (if Nat.gcd ge 43 == 1 then p0 else p0 + dNVal Q 43) else p0 + 2 * dNVal Q 43; if Nat.gcd hm 43 == 1 then (if Nat.gcd he 43 == 1 then a else a + d2PosVal Q 43) else a + 2 * d2PosVal Q 43 else p0)) = p0 + ∑ p ∈ ([41, 43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([41, 43] : List ℕ) = [41] ++ [43] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 1763 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([41] : List ℕ).prod * ([43] : List ℕ).prod) = 1 := by
        rwa [show ([41] : List ℕ).prod * ([43] : List ℕ).prod = 1763 by norm_num]
      have hs1 : ∑ p ∈ ([41] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p6 p0]; dsimp only; exact (h_p7 _).trans (Nat.add_assoc _ _ _)
  have h_p1 : ∀ (p0 : ℕ), (if Nat.gcd gAll 2022161 == 1 then p0 else let p0 := (if Nat.gcd gAll 1147 == 1 then p0 else let p0 := (if 31 ≤ Q then let a := if Nat.gcd gm 31 == 1 then (if Nat.gcd ge 31 == 1 then p0 else p0 + dNVal Q 31) else p0 + 2 * dNVal Q 31; if Nat.gcd hm 31 == 1 then (if Nat.gcd he 31 == 1 then a else a + d2PosVal Q 31) else a + 2 * d2PosVal Q 31 else p0); (if 37 ≤ Q then let a := if Nat.gcd gm 37 == 1 then (if Nat.gcd ge 37 == 1 then p0 else p0 + dNVal Q 37) else p0 + 2 * dNVal Q 37; if Nat.gcd hm 37 == 1 then (if Nat.gcd he 37 == 1 then a else a + d2PosVal Q 37) else a + 2 * d2PosVal Q 37 else p0)); (if Nat.gcd gAll 1763 == 1 then p0 else let p0 := (if 41 ≤ Q then let a := if Nat.gcd gm 41 == 1 then (if Nat.gcd ge 41 == 1 then p0 else p0 + dNVal Q 41) else p0 + 2 * dNVal Q 41; if Nat.gcd hm 41 == 1 then (if Nat.gcd he 41 == 1 then a else a + d2PosVal Q 41) else a + 2 * d2PosVal Q 41 else p0); (if 43 ≤ Q then let a := if Nat.gcd gm 43 == 1 then (if Nat.gcd ge 43 == 1 then p0 else p0 + dNVal Q 43) else p0 + 2 * dNVal Q 43; if Nat.gcd hm 43 == 1 then (if Nat.gcd he 43 == 1 then a else a + d2PosVal Q 43) else a + 2 * d2PosVal Q 43 else p0))) = p0 + ∑ p ∈ ([31, 37, 41, 43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([31, 37, 41, 43] : List ℕ) = [31, 37] ++ [41, 43] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 2022161 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([31, 37] : List ℕ).prod * ([41, 43] : List ℕ).prod) = 1 := by
        rwa [show ([31, 37] : List ℕ).prod * ([41, 43] : List ℕ).prod = 2022161 by norm_num]
      have hs1 : ∑ p ∈ ([31, 37] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([41, 43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p2 p0]; dsimp only; exact (h_p5 _).trans (Nat.add_assoc _ _ _)
  have h_p10 : ∀ (p0 : ℕ), (if 47 ≤ Q then let a := if Nat.gcd gm 47 == 1 then (if Nat.gcd ge 47 == 1 then p0 else p0 + dNVal Q 47) else p0 + 2 * dNVal Q 47; if Nat.gcd hm 47 == 1 then (if Nat.gcd he 47 == 1 then a else a + d2PosVal Q 47) else a + 2 * d2PosVal Q 47 else p0) = p0 + ∑ p ∈ ([47] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 47 p0 (by decide)
  have h_p11 : ∀ (p0 : ℕ), (if 53 ≤ Q then let a := if Nat.gcd gm 53 == 1 then (if Nat.gcd ge 53 == 1 then p0 else p0 + dNVal Q 53) else p0 + 2 * dNVal Q 53; if Nat.gcd hm 53 == 1 then (if Nat.gcd he 53 == 1 then a else a + d2PosVal Q 53) else a + 2 * d2PosVal Q 53 else p0) = p0 + ∑ p ∈ ([53] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 53 p0 (by decide)
  have h_p9 : ∀ (p0 : ℕ), (if Nat.gcd gAll 2491 == 1 then p0 else let p0 := (if 47 ≤ Q then let a := if Nat.gcd gm 47 == 1 then (if Nat.gcd ge 47 == 1 then p0 else p0 + dNVal Q 47) else p0 + 2 * dNVal Q 47; if Nat.gcd hm 47 == 1 then (if Nat.gcd he 47 == 1 then a else a + d2PosVal Q 47) else a + 2 * d2PosVal Q 47 else p0); (if 53 ≤ Q then let a := if Nat.gcd gm 53 == 1 then (if Nat.gcd ge 53 == 1 then p0 else p0 + dNVal Q 53) else p0 + 2 * dNVal Q 53; if Nat.gcd hm 53 == 1 then (if Nat.gcd he 53 == 1 then a else a + d2PosVal Q 53) else a + 2 * d2PosVal Q 53 else p0)) = p0 + ∑ p ∈ ([47, 53] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([47, 53] : List ℕ) = [47] ++ [53] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 2491 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([47] : List ℕ).prod * ([53] : List ℕ).prod) = 1 := by
        rwa [show ([47] : List ℕ).prod * ([53] : List ℕ).prod = 2491 by norm_num]
      have hs1 : ∑ p ∈ ([47] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([53] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p10 p0]; dsimp only; exact (h_p11 _).trans (Nat.add_assoc _ _ _)
  have h_p13 : ∀ (p0 : ℕ), (if 59 ≤ Q then let a := if Nat.gcd gm 59 == 1 then (if Nat.gcd ge 59 == 1 then p0 else p0 + dNVal Q 59) else p0 + 2 * dNVal Q 59; if Nat.gcd hm 59 == 1 then (if Nat.gcd he 59 == 1 then a else a + d2PosVal Q 59) else a + 2 * d2PosVal Q 59 else p0) = p0 + ∑ p ∈ ([59] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 59 p0 (by decide)
  have h_p14 : ∀ (p0 : ℕ), (if 61 ≤ Q then let a := if Nat.gcd gm 61 == 1 then (if Nat.gcd ge 61 == 1 then p0 else p0 + dNVal Q 61) else p0 + 2 * dNVal Q 61; if Nat.gcd hm 61 == 1 then (if Nat.gcd he 61 == 1 then a else a + d2PosVal Q 61) else a + 2 * d2PosVal Q 61 else p0) = p0 + ∑ p ∈ ([61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 61 p0 (by decide)
  have h_p12 : ∀ (p0 : ℕ), (if Nat.gcd gAll 3599 == 1 then p0 else let p0 := (if 59 ≤ Q then let a := if Nat.gcd gm 59 == 1 then (if Nat.gcd ge 59 == 1 then p0 else p0 + dNVal Q 59) else p0 + 2 * dNVal Q 59; if Nat.gcd hm 59 == 1 then (if Nat.gcd he 59 == 1 then a else a + d2PosVal Q 59) else a + 2 * d2PosVal Q 59 else p0); (if 61 ≤ Q then let a := if Nat.gcd gm 61 == 1 then (if Nat.gcd ge 61 == 1 then p0 else p0 + dNVal Q 61) else p0 + 2 * dNVal Q 61; if Nat.gcd hm 61 == 1 then (if Nat.gcd he 61 == 1 then a else a + d2PosVal Q 61) else a + 2 * d2PosVal Q 61 else p0)) = p0 + ∑ p ∈ ([59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([59, 61] : List ℕ) = [59] ++ [61] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 3599 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([59] : List ℕ).prod * ([61] : List ℕ).prod) = 1 := by
        rwa [show ([59] : List ℕ).prod * ([61] : List ℕ).prod = 3599 by norm_num]
      have hs1 : ∑ p ∈ ([59] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p13 p0]; dsimp only; exact (h_p14 _).trans (Nat.add_assoc _ _ _)
  have h_p8 : ∀ (p0 : ℕ), (if Nat.gcd gAll 8965109 == 1 then p0 else let p0 := (if Nat.gcd gAll 2491 == 1 then p0 else let p0 := (if 47 ≤ Q then let a := if Nat.gcd gm 47 == 1 then (if Nat.gcd ge 47 == 1 then p0 else p0 + dNVal Q 47) else p0 + 2 * dNVal Q 47; if Nat.gcd hm 47 == 1 then (if Nat.gcd he 47 == 1 then a else a + d2PosVal Q 47) else a + 2 * d2PosVal Q 47 else p0); (if 53 ≤ Q then let a := if Nat.gcd gm 53 == 1 then (if Nat.gcd ge 53 == 1 then p0 else p0 + dNVal Q 53) else p0 + 2 * dNVal Q 53; if Nat.gcd hm 53 == 1 then (if Nat.gcd he 53 == 1 then a else a + d2PosVal Q 53) else a + 2 * d2PosVal Q 53 else p0)); (if Nat.gcd gAll 3599 == 1 then p0 else let p0 := (if 59 ≤ Q then let a := if Nat.gcd gm 59 == 1 then (if Nat.gcd ge 59 == 1 then p0 else p0 + dNVal Q 59) else p0 + 2 * dNVal Q 59; if Nat.gcd hm 59 == 1 then (if Nat.gcd he 59 == 1 then a else a + d2PosVal Q 59) else a + 2 * d2PosVal Q 59 else p0); (if 61 ≤ Q then let a := if Nat.gcd gm 61 == 1 then (if Nat.gcd ge 61 == 1 then p0 else p0 + dNVal Q 61) else p0 + 2 * dNVal Q 61; if Nat.gcd hm 61 == 1 then (if Nat.gcd he 61 == 1 then a else a + d2PosVal Q 61) else a + 2 * d2PosVal Q 61 else p0))) = p0 + ∑ p ∈ ([47, 53, 59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([47, 53, 59, 61] : List ℕ) = [47, 53] ++ [59, 61] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 8965109 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([47, 53] : List ℕ).prod * ([59, 61] : List ℕ).prod) = 1 := by
        rwa [show ([47, 53] : List ℕ).prod * ([59, 61] : List ℕ).prod = 8965109 by norm_num]
      have hs1 : ∑ p ∈ ([47, 53] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p9 p0]; dsimp only; exact (h_p12 _).trans (Nat.add_assoc _ _ _)
  rw [addPos_1]
  rw [show ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ) = [31, 37, 41, 43] ++ [47, 53, 59, 61] from rfl, list_sum_union_disj_nat (by decide)]
  by_cases hsk : Nat.gcd gAll 18128893780549 = 1
  · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
    have hsk' : Nat.gcd (gm * ge * hm * he) (([31, 37, 41, 43] : List ℕ).prod * ([47, 53, 59, 61] : List ℕ).prod) = 1 := by
      rwa [show ([31, 37, 41, 43] : List ℕ).prod * ([47, 53, 59, 61] : List ℕ).prod = 18128893780549 by norm_num]
    have hs1 : ∑ p ∈ ([31, 37, 41, 43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
    have hs2 : ∑ p ∈ ([47, 53, 59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
    rw [hs1, hs2, add_zero, add_zero]
  · rw [if_neg (by simp [hsk]), h_p1 pos]; dsimp only; exact (h_p8 _).trans (Nat.add_assoc _ _ _)
set_option maxHeartbeats 800000 in
private lemma addPos_2_eq (Q gAll gm ge hm he pos : ℕ) (hga : gAll = gm * ge * hm * he) :
    addPos_2 Q gAll gm ge hm he pos = pos + ∑ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
  have h_p3 : ∀ (p0 : ℕ), (if 67 ≤ Q then let a := if Nat.gcd gm 67 == 1 then (if Nat.gcd ge 67 == 1 then p0 else p0 + dNVal Q 67) else p0 + 2 * dNVal Q 67; if Nat.gcd hm 67 == 1 then (if Nat.gcd he 67 == 1 then a else a + d2PosVal Q 67) else a + 2 * d2PosVal Q 67 else p0) = p0 + ∑ p ∈ ([67] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 67 p0 (by decide)
  have h_p4 : ∀ (p0 : ℕ), (if 71 ≤ Q then let a := if Nat.gcd gm 71 == 1 then (if Nat.gcd ge 71 == 1 then p0 else p0 + dNVal Q 71) else p0 + 2 * dNVal Q 71; if Nat.gcd hm 71 == 1 then (if Nat.gcd he 71 == 1 then a else a + d2PosVal Q 71) else a + 2 * d2PosVal Q 71 else p0) = p0 + ∑ p ∈ ([71] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 71 p0 (by decide)
  have h_p2 : ∀ (p0 : ℕ), (if Nat.gcd gAll 4757 == 1 then p0 else let p0 := (if 67 ≤ Q then let a := if Nat.gcd gm 67 == 1 then (if Nat.gcd ge 67 == 1 then p0 else p0 + dNVal Q 67) else p0 + 2 * dNVal Q 67; if Nat.gcd hm 67 == 1 then (if Nat.gcd he 67 == 1 then a else a + d2PosVal Q 67) else a + 2 * d2PosVal Q 67 else p0); (if 71 ≤ Q then let a := if Nat.gcd gm 71 == 1 then (if Nat.gcd ge 71 == 1 then p0 else p0 + dNVal Q 71) else p0 + 2 * dNVal Q 71; if Nat.gcd hm 71 == 1 then (if Nat.gcd he 71 == 1 then a else a + d2PosVal Q 71) else a + 2 * d2PosVal Q 71 else p0)) = p0 + ∑ p ∈ ([67, 71] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([67, 71] : List ℕ) = [67] ++ [71] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 4757 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([67] : List ℕ).prod * ([71] : List ℕ).prod) = 1 := by
        rwa [show ([67] : List ℕ).prod * ([71] : List ℕ).prod = 4757 by norm_num]
      have hs1 : ∑ p ∈ ([67] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([71] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p3 p0]; dsimp only; exact (h_p4 _).trans (Nat.add_assoc _ _ _)
  have h_p6 : ∀ (p0 : ℕ), (if 73 ≤ Q then let a := if Nat.gcd gm 73 == 1 then (if Nat.gcd ge 73 == 1 then p0 else p0 + dNVal Q 73) else p0 + 2 * dNVal Q 73; if Nat.gcd hm 73 == 1 then (if Nat.gcd he 73 == 1 then a else a + d2PosVal Q 73) else a + 2 * d2PosVal Q 73 else p0) = p0 + ∑ p ∈ ([73] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 73 p0 (by decide)
  have h_p7 : ∀ (p0 : ℕ), (if 79 ≤ Q then let a := if Nat.gcd gm 79 == 1 then (if Nat.gcd ge 79 == 1 then p0 else p0 + dNVal Q 79) else p0 + 2 * dNVal Q 79; if Nat.gcd hm 79 == 1 then (if Nat.gcd he 79 == 1 then a else a + d2PosVal Q 79) else a + 2 * d2PosVal Q 79 else p0) = p0 + ∑ p ∈ ([79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 79 p0 (by decide)
  have h_p5 : ∀ (p0 : ℕ), (if Nat.gcd gAll 5767 == 1 then p0 else let p0 := (if 73 ≤ Q then let a := if Nat.gcd gm 73 == 1 then (if Nat.gcd ge 73 == 1 then p0 else p0 + dNVal Q 73) else p0 + 2 * dNVal Q 73; if Nat.gcd hm 73 == 1 then (if Nat.gcd he 73 == 1 then a else a + d2PosVal Q 73) else a + 2 * d2PosVal Q 73 else p0); (if 79 ≤ Q then let a := if Nat.gcd gm 79 == 1 then (if Nat.gcd ge 79 == 1 then p0 else p0 + dNVal Q 79) else p0 + 2 * dNVal Q 79; if Nat.gcd hm 79 == 1 then (if Nat.gcd he 79 == 1 then a else a + d2PosVal Q 79) else a + 2 * d2PosVal Q 79 else p0)) = p0 + ∑ p ∈ ([73, 79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([73, 79] : List ℕ) = [73] ++ [79] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 5767 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([73] : List ℕ).prod * ([79] : List ℕ).prod) = 1 := by
        rwa [show ([73] : List ℕ).prod * ([79] : List ℕ).prod = 5767 by norm_num]
      have hs1 : ∑ p ∈ ([73] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p6 p0]; dsimp only; exact (h_p7 _).trans (Nat.add_assoc _ _ _)
  have h_p1 : ∀ (p0 : ℕ), (if Nat.gcd gAll 27433619 == 1 then p0 else let p0 := (if Nat.gcd gAll 4757 == 1 then p0 else let p0 := (if 67 ≤ Q then let a := if Nat.gcd gm 67 == 1 then (if Nat.gcd ge 67 == 1 then p0 else p0 + dNVal Q 67) else p0 + 2 * dNVal Q 67; if Nat.gcd hm 67 == 1 then (if Nat.gcd he 67 == 1 then a else a + d2PosVal Q 67) else a + 2 * d2PosVal Q 67 else p0); (if 71 ≤ Q then let a := if Nat.gcd gm 71 == 1 then (if Nat.gcd ge 71 == 1 then p0 else p0 + dNVal Q 71) else p0 + 2 * dNVal Q 71; if Nat.gcd hm 71 == 1 then (if Nat.gcd he 71 == 1 then a else a + d2PosVal Q 71) else a + 2 * d2PosVal Q 71 else p0)); (if Nat.gcd gAll 5767 == 1 then p0 else let p0 := (if 73 ≤ Q then let a := if Nat.gcd gm 73 == 1 then (if Nat.gcd ge 73 == 1 then p0 else p0 + dNVal Q 73) else p0 + 2 * dNVal Q 73; if Nat.gcd hm 73 == 1 then (if Nat.gcd he 73 == 1 then a else a + d2PosVal Q 73) else a + 2 * d2PosVal Q 73 else p0); (if 79 ≤ Q then let a := if Nat.gcd gm 79 == 1 then (if Nat.gcd ge 79 == 1 then p0 else p0 + dNVal Q 79) else p0 + 2 * dNVal Q 79; if Nat.gcd hm 79 == 1 then (if Nat.gcd he 79 == 1 then a else a + d2PosVal Q 79) else a + 2 * d2PosVal Q 79 else p0))) = p0 + ∑ p ∈ ([67, 71, 73, 79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([67, 71, 73, 79] : List ℕ) = [67, 71] ++ [73, 79] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 27433619 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([67, 71] : List ℕ).prod * ([73, 79] : List ℕ).prod) = 1 := by
        rwa [show ([67, 71] : List ℕ).prod * ([73, 79] : List ℕ).prod = 27433619 by norm_num]
      have hs1 : ∑ p ∈ ([67, 71] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([73, 79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p2 p0]; dsimp only; exact (h_p5 _).trans (Nat.add_assoc _ _ _)
  have h_p10 : ∀ (p0 : ℕ), (if 83 ≤ Q then let a := if Nat.gcd gm 83 == 1 then (if Nat.gcd ge 83 == 1 then p0 else p0 + dNVal Q 83) else p0 + 2 * dNVal Q 83; if Nat.gcd hm 83 == 1 then (if Nat.gcd he 83 == 1 then a else a + d2PosVal Q 83) else a + 2 * d2PosVal Q 83 else p0) = p0 + ∑ p ∈ ([83] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 83 p0 (by decide)
  have h_p11 : ∀ (p0 : ℕ), (if 89 ≤ Q then let a := if Nat.gcd gm 89 == 1 then (if Nat.gcd ge 89 == 1 then p0 else p0 + dNVal Q 89) else p0 + 2 * dNVal Q 89; if Nat.gcd hm 89 == 1 then (if Nat.gcd he 89 == 1 then a else a + d2PosVal Q 89) else a + 2 * d2PosVal Q 89 else p0) = p0 + ∑ p ∈ ([89] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 89 p0 (by decide)
  have h_p9 : ∀ (p0 : ℕ), (if Nat.gcd gAll 7387 == 1 then p0 else let p0 := (if 83 ≤ Q then let a := if Nat.gcd gm 83 == 1 then (if Nat.gcd ge 83 == 1 then p0 else p0 + dNVal Q 83) else p0 + 2 * dNVal Q 83; if Nat.gcd hm 83 == 1 then (if Nat.gcd he 83 == 1 then a else a + d2PosVal Q 83) else a + 2 * d2PosVal Q 83 else p0); (if 89 ≤ Q then let a := if Nat.gcd gm 89 == 1 then (if Nat.gcd ge 89 == 1 then p0 else p0 + dNVal Q 89) else p0 + 2 * dNVal Q 89; if Nat.gcd hm 89 == 1 then (if Nat.gcd he 89 == 1 then a else a + d2PosVal Q 89) else a + 2 * d2PosVal Q 89 else p0)) = p0 + ∑ p ∈ ([83, 89] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([83, 89] : List ℕ) = [83] ++ [89] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 7387 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([83] : List ℕ).prod * ([89] : List ℕ).prod) = 1 := by
        rwa [show ([83] : List ℕ).prod * ([89] : List ℕ).prod = 7387 by norm_num]
      have hs1 : ∑ p ∈ ([83] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([89] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p10 p0]; dsimp only; exact (h_p11 _).trans (Nat.add_assoc _ _ _)
  have h_p13 : ∀ (p0 : ℕ), (if 97 ≤ Q then let a := if Nat.gcd gm 97 == 1 then (if Nat.gcd ge 97 == 1 then p0 else p0 + dNVal Q 97) else p0 + 2 * dNVal Q 97; if Nat.gcd hm 97 == 1 then (if Nat.gcd he 97 == 1 then a else a + d2PosVal Q 97) else a + 2 * d2PosVal Q 97 else p0) = p0 + ∑ p ∈ ([97] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 97 p0 (by decide)
  have h_p14 : ∀ (p0 : ℕ), (if 101 ≤ Q then let a := if Nat.gcd gm 101 == 1 then (if Nat.gcd ge 101 == 1 then p0 else p0 + dNVal Q 101) else p0 + 2 * dNVal Q 101; if Nat.gcd hm 101 == 1 then (if Nat.gcd he 101 == 1 then a else a + d2PosVal Q 101) else a + 2 * d2PosVal Q 101 else p0) = p0 + ∑ p ∈ ([101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 101 p0 (by decide)
  have h_p12 : ∀ (p0 : ℕ), (if Nat.gcd gAll 9797 == 1 then p0 else let p0 := (if 97 ≤ Q then let a := if Nat.gcd gm 97 == 1 then (if Nat.gcd ge 97 == 1 then p0 else p0 + dNVal Q 97) else p0 + 2 * dNVal Q 97; if Nat.gcd hm 97 == 1 then (if Nat.gcd he 97 == 1 then a else a + d2PosVal Q 97) else a + 2 * d2PosVal Q 97 else p0); (if 101 ≤ Q then let a := if Nat.gcd gm 101 == 1 then (if Nat.gcd ge 101 == 1 then p0 else p0 + dNVal Q 101) else p0 + 2 * dNVal Q 101; if Nat.gcd hm 101 == 1 then (if Nat.gcd he 101 == 1 then a else a + d2PosVal Q 101) else a + 2 * d2PosVal Q 101 else p0)) = p0 + ∑ p ∈ ([97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([97, 101] : List ℕ) = [97] ++ [101] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 9797 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([97] : List ℕ).prod * ([101] : List ℕ).prod) = 1 := by
        rwa [show ([97] : List ℕ).prod * ([101] : List ℕ).prod = 9797 by norm_num]
      have hs1 : ∑ p ∈ ([97] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p13 p0]; dsimp only; exact (h_p14 _).trans (Nat.add_assoc _ _ _)
  have h_p8 : ∀ (p0 : ℕ), (if Nat.gcd gAll 72370439 == 1 then p0 else let p0 := (if Nat.gcd gAll 7387 == 1 then p0 else let p0 := (if 83 ≤ Q then let a := if Nat.gcd gm 83 == 1 then (if Nat.gcd ge 83 == 1 then p0 else p0 + dNVal Q 83) else p0 + 2 * dNVal Q 83; if Nat.gcd hm 83 == 1 then (if Nat.gcd he 83 == 1 then a else a + d2PosVal Q 83) else a + 2 * d2PosVal Q 83 else p0); (if 89 ≤ Q then let a := if Nat.gcd gm 89 == 1 then (if Nat.gcd ge 89 == 1 then p0 else p0 + dNVal Q 89) else p0 + 2 * dNVal Q 89; if Nat.gcd hm 89 == 1 then (if Nat.gcd he 89 == 1 then a else a + d2PosVal Q 89) else a + 2 * d2PosVal Q 89 else p0)); (if Nat.gcd gAll 9797 == 1 then p0 else let p0 := (if 97 ≤ Q then let a := if Nat.gcd gm 97 == 1 then (if Nat.gcd ge 97 == 1 then p0 else p0 + dNVal Q 97) else p0 + 2 * dNVal Q 97; if Nat.gcd hm 97 == 1 then (if Nat.gcd he 97 == 1 then a else a + d2PosVal Q 97) else a + 2 * d2PosVal Q 97 else p0); (if 101 ≤ Q then let a := if Nat.gcd gm 101 == 1 then (if Nat.gcd ge 101 == 1 then p0 else p0 + dNVal Q 101) else p0 + 2 * dNVal Q 101; if Nat.gcd hm 101 == 1 then (if Nat.gcd he 101 == 1 then a else a + d2PosVal Q 101) else a + 2 * d2PosVal Q 101 else p0))) = p0 + ∑ p ∈ ([83, 89, 97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([83, 89, 97, 101] : List ℕ) = [83, 89] ++ [97, 101] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 72370439 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([83, 89] : List ℕ).prod * ([97, 101] : List ℕ).prod) = 1 := by
        rwa [show ([83, 89] : List ℕ).prod * ([97, 101] : List ℕ).prod = 72370439 by norm_num]
      have hs1 : ∑ p ∈ ([83, 89] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p9 p0]; dsimp only; exact (h_p12 _).trans (Nat.add_assoc _ _ _)
  rw [addPos_2]
  rw [show ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ) = [67, 71, 73, 79] ++ [83, 89, 97, 101] from rfl, list_sum_union_disj_nat (by decide)]
  by_cases hsk : Nat.gcd gAll 1985383050388741 = 1
  · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
    have hsk' : Nat.gcd (gm * ge * hm * he) (([67, 71, 73, 79] : List ℕ).prod * ([83, 89, 97, 101] : List ℕ).prod) = 1 := by
      rwa [show ([67, 71, 73, 79] : List ℕ).prod * ([83, 89, 97, 101] : List ℕ).prod = 1985383050388741 by norm_num]
    have hs1 : ∑ p ∈ ([67, 71, 73, 79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
    have hs2 : ∑ p ∈ ([83, 89, 97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
    rw [hs1, hs2, add_zero, add_zero]
  · rw [if_neg (by simp [hsk]), h_p1 pos]; dsimp only; exact (h_p8 _).trans (Nat.add_assoc _ _ _)
set_option maxHeartbeats 800000 in
private lemma addPos_3_eq (Q gAll gm ge hm he pos : ℕ) (hga : gAll = gm * ge * hm * he) :
    addPos_3 Q gAll gm ge hm he pos = pos + ∑ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
  have h_p3 : ∀ (p0 : ℕ), (if 103 ≤ Q then let a := if Nat.gcd gm 103 == 1 then (if Nat.gcd ge 103 == 1 then p0 else p0 + dNVal Q 103) else p0 + 2 * dNVal Q 103; if Nat.gcd hm 103 == 1 then (if Nat.gcd he 103 == 1 then a else a + d2PosVal Q 103) else a + 2 * d2PosVal Q 103 else p0) = p0 + ∑ p ∈ ([103] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 103 p0 (by decide)
  have h_p4 : ∀ (p0 : ℕ), (if 107 ≤ Q then let a := if Nat.gcd gm 107 == 1 then (if Nat.gcd ge 107 == 1 then p0 else p0 + dNVal Q 107) else p0 + 2 * dNVal Q 107; if Nat.gcd hm 107 == 1 then (if Nat.gcd he 107 == 1 then a else a + d2PosVal Q 107) else a + 2 * d2PosVal Q 107 else p0) = p0 + ∑ p ∈ ([107] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 107 p0 (by decide)
  have h_p2 : ∀ (p0 : ℕ), (if Nat.gcd gAll 11021 == 1 then p0 else let p0 := (if 103 ≤ Q then let a := if Nat.gcd gm 103 == 1 then (if Nat.gcd ge 103 == 1 then p0 else p0 + dNVal Q 103) else p0 + 2 * dNVal Q 103; if Nat.gcd hm 103 == 1 then (if Nat.gcd he 103 == 1 then a else a + d2PosVal Q 103) else a + 2 * d2PosVal Q 103 else p0); (if 107 ≤ Q then let a := if Nat.gcd gm 107 == 1 then (if Nat.gcd ge 107 == 1 then p0 else p0 + dNVal Q 107) else p0 + 2 * dNVal Q 107; if Nat.gcd hm 107 == 1 then (if Nat.gcd he 107 == 1 then a else a + d2PosVal Q 107) else a + 2 * d2PosVal Q 107 else p0)) = p0 + ∑ p ∈ ([103, 107] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([103, 107] : List ℕ) = [103] ++ [107] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 11021 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([103] : List ℕ).prod * ([107] : List ℕ).prod) = 1 := by
        rwa [show ([103] : List ℕ).prod * ([107] : List ℕ).prod = 11021 by norm_num]
      have hs1 : ∑ p ∈ ([103] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([107] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p3 p0]; dsimp only; exact (h_p4 _).trans (Nat.add_assoc _ _ _)
  have h_p6 : ∀ (p0 : ℕ), (if 109 ≤ Q then let a := if Nat.gcd gm 109 == 1 then (if Nat.gcd ge 109 == 1 then p0 else p0 + dNVal Q 109) else p0 + 2 * dNVal Q 109; if Nat.gcd hm 109 == 1 then (if Nat.gcd he 109 == 1 then a else a + d2PosVal Q 109) else a + 2 * d2PosVal Q 109 else p0) = p0 + ∑ p ∈ ([109] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 109 p0 (by decide)
  have h_p7 : ∀ (p0 : ℕ), (if 113 ≤ Q then let a := if Nat.gcd gm 113 == 1 then (if Nat.gcd ge 113 == 1 then p0 else p0 + dNVal Q 113) else p0 + 2 * dNVal Q 113; if Nat.gcd hm 113 == 1 then (if Nat.gcd he 113 == 1 then a else a + d2PosVal Q 113) else a + 2 * d2PosVal Q 113 else p0) = p0 + ∑ p ∈ ([113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 113 p0 (by decide)
  have h_p5 : ∀ (p0 : ℕ), (if Nat.gcd gAll 12317 == 1 then p0 else let p0 := (if 109 ≤ Q then let a := if Nat.gcd gm 109 == 1 then (if Nat.gcd ge 109 == 1 then p0 else p0 + dNVal Q 109) else p0 + 2 * dNVal Q 109; if Nat.gcd hm 109 == 1 then (if Nat.gcd he 109 == 1 then a else a + d2PosVal Q 109) else a + 2 * d2PosVal Q 109 else p0); (if 113 ≤ Q then let a := if Nat.gcd gm 113 == 1 then (if Nat.gcd ge 113 == 1 then p0 else p0 + dNVal Q 113) else p0 + 2 * dNVal Q 113; if Nat.gcd hm 113 == 1 then (if Nat.gcd he 113 == 1 then a else a + d2PosVal Q 113) else a + 2 * d2PosVal Q 113 else p0)) = p0 + ∑ p ∈ ([109, 113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([109, 113] : List ℕ) = [109] ++ [113] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 12317 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([109] : List ℕ).prod * ([113] : List ℕ).prod) = 1 := by
        rwa [show ([109] : List ℕ).prod * ([113] : List ℕ).prod = 12317 by norm_num]
      have hs1 : ∑ p ∈ ([109] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p6 p0]; dsimp only; exact (h_p7 _).trans (Nat.add_assoc _ _ _)
  have h_p1 : ∀ (p0 : ℕ), (if Nat.gcd gAll 135745657 == 1 then p0 else let p0 := (if Nat.gcd gAll 11021 == 1 then p0 else let p0 := (if 103 ≤ Q then let a := if Nat.gcd gm 103 == 1 then (if Nat.gcd ge 103 == 1 then p0 else p0 + dNVal Q 103) else p0 + 2 * dNVal Q 103; if Nat.gcd hm 103 == 1 then (if Nat.gcd he 103 == 1 then a else a + d2PosVal Q 103) else a + 2 * d2PosVal Q 103 else p0); (if 107 ≤ Q then let a := if Nat.gcd gm 107 == 1 then (if Nat.gcd ge 107 == 1 then p0 else p0 + dNVal Q 107) else p0 + 2 * dNVal Q 107; if Nat.gcd hm 107 == 1 then (if Nat.gcd he 107 == 1 then a else a + d2PosVal Q 107) else a + 2 * d2PosVal Q 107 else p0)); (if Nat.gcd gAll 12317 == 1 then p0 else let p0 := (if 109 ≤ Q then let a := if Nat.gcd gm 109 == 1 then (if Nat.gcd ge 109 == 1 then p0 else p0 + dNVal Q 109) else p0 + 2 * dNVal Q 109; if Nat.gcd hm 109 == 1 then (if Nat.gcd he 109 == 1 then a else a + d2PosVal Q 109) else a + 2 * d2PosVal Q 109 else p0); (if 113 ≤ Q then let a := if Nat.gcd gm 113 == 1 then (if Nat.gcd ge 113 == 1 then p0 else p0 + dNVal Q 113) else p0 + 2 * dNVal Q 113; if Nat.gcd hm 113 == 1 then (if Nat.gcd he 113 == 1 then a else a + d2PosVal Q 113) else a + 2 * d2PosVal Q 113 else p0))) = p0 + ∑ p ∈ ([103, 107, 109, 113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([103, 107, 109, 113] : List ℕ) = [103, 107] ++ [109, 113] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 135745657 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([103, 107] : List ℕ).prod * ([109, 113] : List ℕ).prod) = 1 := by
        rwa [show ([103, 107] : List ℕ).prod * ([109, 113] : List ℕ).prod = 135745657 by norm_num]
      have hs1 : ∑ p ∈ ([103, 107] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([109, 113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p2 p0]; dsimp only; exact (h_p5 _).trans (Nat.add_assoc _ _ _)
  have h_p10 : ∀ (p0 : ℕ), (if 127 ≤ Q then let a := if Nat.gcd gm 127 == 1 then (if Nat.gcd ge 127 == 1 then p0 else p0 + dNVal Q 127) else p0 + 2 * dNVal Q 127; if Nat.gcd hm 127 == 1 then (if Nat.gcd he 127 == 1 then a else a + d2PosVal Q 127) else a + 2 * d2PosVal Q 127 else p0) = p0 + ∑ p ∈ ([127] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 127 p0 (by decide)
  have h_p11 : ∀ (p0 : ℕ), (if 131 ≤ Q then let a := if Nat.gcd gm 131 == 1 then (if Nat.gcd ge 131 == 1 then p0 else p0 + dNVal Q 131) else p0 + 2 * dNVal Q 131; if Nat.gcd hm 131 == 1 then (if Nat.gcd he 131 == 1 then a else a + d2PosVal Q 131) else a + 2 * d2PosVal Q 131 else p0) = p0 + ∑ p ∈ ([131] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 131 p0 (by decide)
  have h_p9 : ∀ (p0 : ℕ), (if Nat.gcd gAll 16637 == 1 then p0 else let p0 := (if 127 ≤ Q then let a := if Nat.gcd gm 127 == 1 then (if Nat.gcd ge 127 == 1 then p0 else p0 + dNVal Q 127) else p0 + 2 * dNVal Q 127; if Nat.gcd hm 127 == 1 then (if Nat.gcd he 127 == 1 then a else a + d2PosVal Q 127) else a + 2 * d2PosVal Q 127 else p0); (if 131 ≤ Q then let a := if Nat.gcd gm 131 == 1 then (if Nat.gcd ge 131 == 1 then p0 else p0 + dNVal Q 131) else p0 + 2 * dNVal Q 131; if Nat.gcd hm 131 == 1 then (if Nat.gcd he 131 == 1 then a else a + d2PosVal Q 131) else a + 2 * d2PosVal Q 131 else p0)) = p0 + ∑ p ∈ ([127, 131] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([127, 131] : List ℕ) = [127] ++ [131] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 16637 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([127] : List ℕ).prod * ([131] : List ℕ).prod) = 1 := by
        rwa [show ([127] : List ℕ).prod * ([131] : List ℕ).prod = 16637 by norm_num]
      have hs1 : ∑ p ∈ ([127] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([131] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p10 p0]; dsimp only; exact (h_p11 _).trans (Nat.add_assoc _ _ _)
  have h_p13 : ∀ (p0 : ℕ), (if 137 ≤ Q then let a := if Nat.gcd gm 137 == 1 then (if Nat.gcd ge 137 == 1 then p0 else p0 + dNVal Q 137) else p0 + 2 * dNVal Q 137; if Nat.gcd hm 137 == 1 then (if Nat.gcd he 137 == 1 then a else a + d2PosVal Q 137) else a + 2 * d2PosVal Q 137 else p0) = p0 + ∑ p ∈ ([137] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 137 p0 (by decide)
  have h_p14 : ∀ (p0 : ℕ), (if 139 ≤ Q then let a := if Nat.gcd gm 139 == 1 then (if Nat.gcd ge 139 == 1 then p0 else p0 + dNVal Q 139) else p0 + 2 * dNVal Q 139; if Nat.gcd hm 139 == 1 then (if Nat.gcd he 139 == 1 then a else a + d2PosVal Q 139) else a + 2 * d2PosVal Q 139 else p0) = p0 + ∑ p ∈ ([139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact posLeaf_eq_add Q gm ge hm he 139 p0 (by decide)
  have h_p12 : ∀ (p0 : ℕ), (if Nat.gcd gAll 19043 == 1 then p0 else let p0 := (if 137 ≤ Q then let a := if Nat.gcd gm 137 == 1 then (if Nat.gcd ge 137 == 1 then p0 else p0 + dNVal Q 137) else p0 + 2 * dNVal Q 137; if Nat.gcd hm 137 == 1 then (if Nat.gcd he 137 == 1 then a else a + d2PosVal Q 137) else a + 2 * d2PosVal Q 137 else p0); (if 139 ≤ Q then let a := if Nat.gcd gm 139 == 1 then (if Nat.gcd ge 139 == 1 then p0 else p0 + dNVal Q 139) else p0 + 2 * dNVal Q 139; if Nat.gcd hm 139 == 1 then (if Nat.gcd he 139 == 1 then a else a + d2PosVal Q 139) else a + 2 * d2PosVal Q 139 else p0)) = p0 + ∑ p ∈ ([137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([137, 139] : List ℕ) = [137] ++ [139] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 19043 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([137] : List ℕ).prod * ([139] : List ℕ).prod) = 1 := by
        rwa [show ([137] : List ℕ).prod * ([139] : List ℕ).prod = 19043 by norm_num]
      have hs1 : ∑ p ∈ ([137] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p13 p0]; dsimp only; exact (h_p14 _).trans (Nat.add_assoc _ _ _)
  have h_p8 : ∀ (p0 : ℕ), (if Nat.gcd gAll 316818391 == 1 then p0 else let p0 := (if Nat.gcd gAll 16637 == 1 then p0 else let p0 := (if 127 ≤ Q then let a := if Nat.gcd gm 127 == 1 then (if Nat.gcd ge 127 == 1 then p0 else p0 + dNVal Q 127) else p0 + 2 * dNVal Q 127; if Nat.gcd hm 127 == 1 then (if Nat.gcd he 127 == 1 then a else a + d2PosVal Q 127) else a + 2 * d2PosVal Q 127 else p0); (if 131 ≤ Q then let a := if Nat.gcd gm 131 == 1 then (if Nat.gcd ge 131 == 1 then p0 else p0 + dNVal Q 131) else p0 + 2 * dNVal Q 131; if Nat.gcd hm 131 == 1 then (if Nat.gcd he 131 == 1 then a else a + d2PosVal Q 131) else a + 2 * d2PosVal Q 131 else p0)); (if Nat.gcd gAll 19043 == 1 then p0 else let p0 := (if 137 ≤ Q then let a := if Nat.gcd gm 137 == 1 then (if Nat.gcd ge 137 == 1 then p0 else p0 + dNVal Q 137) else p0 + 2 * dNVal Q 137; if Nat.gcd hm 137 == 1 then (if Nat.gcd he 137 == 1 then a else a + d2PosVal Q 137) else a + 2 * d2PosVal Q 137 else p0); (if 139 ≤ Q then let a := if Nat.gcd gm 139 == 1 then (if Nat.gcd ge 139 == 1 then p0 else p0 + dNVal Q 139) else p0 + 2 * dNVal Q 139; if Nat.gcd hm 139 == 1 then (if Nat.gcd he 139 == 1 then a else a + d2PosVal Q 139) else a + 2 * d2PosVal Q 139 else p0))) = p0 + ∑ p ∈ ([127, 131, 137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p := by
    intro p0
    rw [show ([127, 131, 137, 139] : List ℕ) = [127, 131] ++ [137, 139] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gAll 316818391 = 1
    · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
      have hsk' : Nat.gcd (gm * ge * hm * he) (([127, 131] : List ℕ).prod * ([137, 139] : List ℕ).prod) = 1 := by
        rwa [show ([127, 131] : List ℕ).prod * ([137, 139] : List ℕ).prod = 316818391 by norm_num]
      have hs1 : ∑ p ∈ ([127, 131] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      have hs2 : ∑ p ∈ ([137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_p9 p0]; dsimp only; exact (h_p12 _).trans (Nat.add_assoc _ _ _)
  rw [addPos_3]
  rw [show ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ) = [103, 107, 109, 113] ++ [127, 131, 137, 139] from rfl, list_sum_union_disj_nat (by decide)]
  by_cases hsk : Nat.gcd gAll 43006720635977887 = 1
  · rw [if_pos (by simp [hsk])]; rw [hga] at hsk
    have hsk' : Nat.gcd (gm * ge * hm * he) (([103, 107, 109, 113] : List ℕ).prod * ([127, 131, 137, 139] : List ℕ).prod) = 1 := by
      rwa [show ([103, 107, 109, 113] : List ℕ).prod * ([127, 131, 137, 139] : List ℕ).prod = 43006720635977887 by norm_num]
    have hs1 : ∑ p ∈ ([103, 107, 109, 113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
    have hs2 : ∑ p ∈ ([127, 131, 137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p + (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0) p = 0 := sum_skip_of_gcd_all (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ a b c d => by simp [a,b,c,d])
    rw [hs1, hs2, add_zero, add_zero]
  · rw [if_neg (by simp [hsk]), h_p1 pos]; dsimp only; exact (h_p8 _).trans (Nat.add_assoc _ _ _)
private lemma addNeg_0_eq (Q gH hm he neg : ℕ) (hgh : gH = hm * he) :
    addNeg_0 Q gH hm he neg = neg + ∑ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
  have h_n3 : ∀ (n0 : ℕ), (if 5 ≤ Q then if Nat.gcd hm 5 == 1 then (if Nat.gcd he 5 == 1 then n0 else n0 + d2NegVal Q 5) else n0 + 2 * d2NegVal Q 5 else n0) = n0 + ∑ p ∈ ([5] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 5 n0 (by decide)
  have h_n4 : ∀ (n0 : ℕ), (if 7 ≤ Q then if Nat.gcd hm 7 == 1 then (if Nat.gcd he 7 == 1 then n0 else n0 + d2NegVal Q 7) else n0 + 2 * d2NegVal Q 7 else n0) = n0 + ∑ p ∈ ([7] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 7 n0 (by decide)
  have h_n2 : ∀ (n0 : ℕ), (if Nat.gcd gH 35 == 1 then n0 else let n0 := (if 5 ≤ Q then if Nat.gcd hm 5 == 1 then (if Nat.gcd he 5 == 1 then n0 else n0 + d2NegVal Q 5) else n0 + 2 * d2NegVal Q 5 else n0); (if 7 ≤ Q then if Nat.gcd hm 7 == 1 then (if Nat.gcd he 7 == 1 then n0 else n0 + d2NegVal Q 7) else n0 + 2 * d2NegVal Q 7 else n0)) = n0 + ∑ p ∈ ([5, 7] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([5, 7] : List ℕ) = [5] ++ [7] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 35 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([5] : List ℕ).prod * ([7] : List ℕ).prod) = 1 := by
        rwa [show ([5] : List ℕ).prod * ([7] : List ℕ).prod = 35 by norm_num]
      have hs1 : ∑ p ∈ ([5] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([7] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n3 n0]; dsimp only; exact (h_n4 _).trans (Nat.add_assoc _ _ _)
  have h_n6 : ∀ (n0 : ℕ), (if 11 ≤ Q then if Nat.gcd hm 11 == 1 then (if Nat.gcd he 11 == 1 then n0 else n0 + d2NegVal Q 11) else n0 + 2 * d2NegVal Q 11 else n0) = n0 + ∑ p ∈ ([11] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 11 n0 (by decide)
  have h_n7 : ∀ (n0 : ℕ), (if 13 ≤ Q then if Nat.gcd hm 13 == 1 then (if Nat.gcd he 13 == 1 then n0 else n0 + d2NegVal Q 13) else n0 + 2 * d2NegVal Q 13 else n0) = n0 + ∑ p ∈ ([13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 13 n0 (by decide)
  have h_n5 : ∀ (n0 : ℕ), (if Nat.gcd gH 143 == 1 then n0 else let n0 := (if 11 ≤ Q then if Nat.gcd hm 11 == 1 then (if Nat.gcd he 11 == 1 then n0 else n0 + d2NegVal Q 11) else n0 + 2 * d2NegVal Q 11 else n0); (if 13 ≤ Q then if Nat.gcd hm 13 == 1 then (if Nat.gcd he 13 == 1 then n0 else n0 + d2NegVal Q 13) else n0 + 2 * d2NegVal Q 13 else n0)) = n0 + ∑ p ∈ ([11, 13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([11, 13] : List ℕ) = [11] ++ [13] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 143 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([11] : List ℕ).prod * ([13] : List ℕ).prod) = 1 := by
        rwa [show ([11] : List ℕ).prod * ([13] : List ℕ).prod = 143 by norm_num]
      have hs1 : ∑ p ∈ ([11] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n6 n0]; dsimp only; exact (h_n7 _).trans (Nat.add_assoc _ _ _)
  have h_n1 : ∀ (n0 : ℕ), (if Nat.gcd gH 5005 == 1 then n0 else let n0 := (if Nat.gcd gH 35 == 1 then n0 else let n0 := (if 5 ≤ Q then if Nat.gcd hm 5 == 1 then (if Nat.gcd he 5 == 1 then n0 else n0 + d2NegVal Q 5) else n0 + 2 * d2NegVal Q 5 else n0); (if 7 ≤ Q then if Nat.gcd hm 7 == 1 then (if Nat.gcd he 7 == 1 then n0 else n0 + d2NegVal Q 7) else n0 + 2 * d2NegVal Q 7 else n0)); (if Nat.gcd gH 143 == 1 then n0 else let n0 := (if 11 ≤ Q then if Nat.gcd hm 11 == 1 then (if Nat.gcd he 11 == 1 then n0 else n0 + d2NegVal Q 11) else n0 + 2 * d2NegVal Q 11 else n0); (if 13 ≤ Q then if Nat.gcd hm 13 == 1 then (if Nat.gcd he 13 == 1 then n0 else n0 + d2NegVal Q 13) else n0 + 2 * d2NegVal Q 13 else n0))) = n0 + ∑ p ∈ ([5, 7, 11, 13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([5, 7, 11, 13] : List ℕ) = [5, 7] ++ [11, 13] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 5005 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([5, 7] : List ℕ).prod * ([11, 13] : List ℕ).prod) = 1 := by
        rwa [show ([5, 7] : List ℕ).prod * ([11, 13] : List ℕ).prod = 5005 by norm_num]
      have hs1 : ∑ p ∈ ([5, 7] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([11, 13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n2 n0]; dsimp only; exact (h_n5 _).trans (Nat.add_assoc _ _ _)
  have h_n10 : ∀ (n0 : ℕ), (if 17 ≤ Q then if Nat.gcd hm 17 == 1 then (if Nat.gcd he 17 == 1 then n0 else n0 + d2NegVal Q 17) else n0 + 2 * d2NegVal Q 17 else n0) = n0 + ∑ p ∈ ([17] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 17 n0 (by decide)
  have h_n11 : ∀ (n0 : ℕ), (if 19 ≤ Q then if Nat.gcd hm 19 == 1 then (if Nat.gcd he 19 == 1 then n0 else n0 + d2NegVal Q 19) else n0 + 2 * d2NegVal Q 19 else n0) = n0 + ∑ p ∈ ([19] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 19 n0 (by decide)
  have h_n9 : ∀ (n0 : ℕ), (if Nat.gcd gH 323 == 1 then n0 else let n0 := (if 17 ≤ Q then if Nat.gcd hm 17 == 1 then (if Nat.gcd he 17 == 1 then n0 else n0 + d2NegVal Q 17) else n0 + 2 * d2NegVal Q 17 else n0); (if 19 ≤ Q then if Nat.gcd hm 19 == 1 then (if Nat.gcd he 19 == 1 then n0 else n0 + d2NegVal Q 19) else n0 + 2 * d2NegVal Q 19 else n0)) = n0 + ∑ p ∈ ([17, 19] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([17, 19] : List ℕ) = [17] ++ [19] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 323 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([17] : List ℕ).prod * ([19] : List ℕ).prod) = 1 := by
        rwa [show ([17] : List ℕ).prod * ([19] : List ℕ).prod = 323 by norm_num]
      have hs1 : ∑ p ∈ ([17] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([19] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n10 n0]; dsimp only; exact (h_n11 _).trans (Nat.add_assoc _ _ _)
  have h_n13 : ∀ (n0 : ℕ), (if 23 ≤ Q then if Nat.gcd hm 23 == 1 then (if Nat.gcd he 23 == 1 then n0 else n0 + d2NegVal Q 23) else n0 + 2 * d2NegVal Q 23 else n0) = n0 + ∑ p ∈ ([23] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 23 n0 (by decide)
  have h_n14 : ∀ (n0 : ℕ), (if 29 ≤ Q then if Nat.gcd hm 29 == 1 then (if Nat.gcd he 29 == 1 then n0 else n0 + d2NegVal Q 29) else n0 + 2 * d2NegVal Q 29 else n0) = n0 + ∑ p ∈ ([29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 29 n0 (by decide)
  have h_n12 : ∀ (n0 : ℕ), (if Nat.gcd gH 667 == 1 then n0 else let n0 := (if 23 ≤ Q then if Nat.gcd hm 23 == 1 then (if Nat.gcd he 23 == 1 then n0 else n0 + d2NegVal Q 23) else n0 + 2 * d2NegVal Q 23 else n0); (if 29 ≤ Q then if Nat.gcd hm 29 == 1 then (if Nat.gcd he 29 == 1 then n0 else n0 + d2NegVal Q 29) else n0 + 2 * d2NegVal Q 29 else n0)) = n0 + ∑ p ∈ ([23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([23, 29] : List ℕ) = [23] ++ [29] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 667 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([23] : List ℕ).prod * ([29] : List ℕ).prod) = 1 := by
        rwa [show ([23] : List ℕ).prod * ([29] : List ℕ).prod = 667 by norm_num]
      have hs1 : ∑ p ∈ ([23] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n13 n0]; dsimp only; exact (h_n14 _).trans (Nat.add_assoc _ _ _)
  have h_n8 : ∀ (n0 : ℕ), (if Nat.gcd gH 215441 == 1 then n0 else let n0 := (if Nat.gcd gH 323 == 1 then n0 else let n0 := (if 17 ≤ Q then if Nat.gcd hm 17 == 1 then (if Nat.gcd he 17 == 1 then n0 else n0 + d2NegVal Q 17) else n0 + 2 * d2NegVal Q 17 else n0); (if 19 ≤ Q then if Nat.gcd hm 19 == 1 then (if Nat.gcd he 19 == 1 then n0 else n0 + d2NegVal Q 19) else n0 + 2 * d2NegVal Q 19 else n0)); (if Nat.gcd gH 667 == 1 then n0 else let n0 := (if 23 ≤ Q then if Nat.gcd hm 23 == 1 then (if Nat.gcd he 23 == 1 then n0 else n0 + d2NegVal Q 23) else n0 + 2 * d2NegVal Q 23 else n0); (if 29 ≤ Q then if Nat.gcd hm 29 == 1 then (if Nat.gcd he 29 == 1 then n0 else n0 + d2NegVal Q 29) else n0 + 2 * d2NegVal Q 29 else n0))) = n0 + ∑ p ∈ ([17, 19, 23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([17, 19, 23, 29] : List ℕ) = [17, 19] ++ [23, 29] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 215441 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([17, 19] : List ℕ).prod * ([23, 29] : List ℕ).prod) = 1 := by
        rwa [show ([17, 19] : List ℕ).prod * ([23, 29] : List ℕ).prod = 215441 by norm_num]
      have hs1 : ∑ p ∈ ([17, 19] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n9 n0]; dsimp only; exact (h_n12 _).trans (Nat.add_assoc _ _ _)
  have h_n0 : ∀ (n0 : ℕ), (if Nat.gcd gH 1078282205 == 1 then n0 else let n0 := (if Nat.gcd gH 5005 == 1 then n0 else let n0 := (if Nat.gcd gH 35 == 1 then n0 else let n0 := (if 5 ≤ Q then if Nat.gcd hm 5 == 1 then (if Nat.gcd he 5 == 1 then n0 else n0 + d2NegVal Q 5) else n0 + 2 * d2NegVal Q 5 else n0); (if 7 ≤ Q then if Nat.gcd hm 7 == 1 then (if Nat.gcd he 7 == 1 then n0 else n0 + d2NegVal Q 7) else n0 + 2 * d2NegVal Q 7 else n0)); (if Nat.gcd gH 143 == 1 then n0 else let n0 := (if 11 ≤ Q then if Nat.gcd hm 11 == 1 then (if Nat.gcd he 11 == 1 then n0 else n0 + d2NegVal Q 11) else n0 + 2 * d2NegVal Q 11 else n0); (if 13 ≤ Q then if Nat.gcd hm 13 == 1 then (if Nat.gcd he 13 == 1 then n0 else n0 + d2NegVal Q 13) else n0 + 2 * d2NegVal Q 13 else n0))); (if Nat.gcd gH 215441 == 1 then n0 else let n0 := (if Nat.gcd gH 323 == 1 then n0 else let n0 := (if 17 ≤ Q then if Nat.gcd hm 17 == 1 then (if Nat.gcd he 17 == 1 then n0 else n0 + d2NegVal Q 17) else n0 + 2 * d2NegVal Q 17 else n0); (if 19 ≤ Q then if Nat.gcd hm 19 == 1 then (if Nat.gcd he 19 == 1 then n0 else n0 + d2NegVal Q 19) else n0 + 2 * d2NegVal Q 19 else n0)); (if Nat.gcd gH 667 == 1 then n0 else let n0 := (if 23 ≤ Q then if Nat.gcd hm 23 == 1 then (if Nat.gcd he 23 == 1 then n0 else n0 + d2NegVal Q 23) else n0 + 2 * d2NegVal Q 23 else n0); (if 29 ≤ Q then if Nat.gcd hm 29 == 1 then (if Nat.gcd he 29 == 1 then n0 else n0 + d2NegVal Q 29) else n0 + 2 * d2NegVal Q 29 else n0)))) = n0 + ∑ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ) = [5, 7, 11, 13] ++ [17, 19, 23, 29] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 1078282205 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([5, 7, 11, 13] : List ℕ).prod * ([17, 19, 23, 29] : List ℕ).prod) = 1 := by
        rwa [show ([5, 7, 11, 13] : List ℕ).prod * ([17, 19, 23, 29] : List ℕ).prod = 1078282205 by norm_num]
      have hs1 : ∑ p ∈ ([5, 7, 11, 13] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([17, 19, 23, 29] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n1 n0]; dsimp only; exact (h_n8 _).trans (Nat.add_assoc _ _ _)
  rw [addNeg_0]
  exact h_n0 neg
private lemma addNeg_1_eq (Q gH hm he neg : ℕ) (hgh : gH = hm * he) :
    addNeg_1 Q gH hm he neg = neg + ∑ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
  have h_n3 : ∀ (n0 : ℕ), (if 31 ≤ Q then if Nat.gcd hm 31 == 1 then (if Nat.gcd he 31 == 1 then n0 else n0 + d2NegVal Q 31) else n0 + 2 * d2NegVal Q 31 else n0) = n0 + ∑ p ∈ ([31] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 31 n0 (by decide)
  have h_n4 : ∀ (n0 : ℕ), (if 37 ≤ Q then if Nat.gcd hm 37 == 1 then (if Nat.gcd he 37 == 1 then n0 else n0 + d2NegVal Q 37) else n0 + 2 * d2NegVal Q 37 else n0) = n0 + ∑ p ∈ ([37] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 37 n0 (by decide)
  have h_n2 : ∀ (n0 : ℕ), (if Nat.gcd gH 1147 == 1 then n0 else let n0 := (if 31 ≤ Q then if Nat.gcd hm 31 == 1 then (if Nat.gcd he 31 == 1 then n0 else n0 + d2NegVal Q 31) else n0 + 2 * d2NegVal Q 31 else n0); (if 37 ≤ Q then if Nat.gcd hm 37 == 1 then (if Nat.gcd he 37 == 1 then n0 else n0 + d2NegVal Q 37) else n0 + 2 * d2NegVal Q 37 else n0)) = n0 + ∑ p ∈ ([31, 37] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([31, 37] : List ℕ) = [31] ++ [37] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 1147 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([31] : List ℕ).prod * ([37] : List ℕ).prod) = 1 := by
        rwa [show ([31] : List ℕ).prod * ([37] : List ℕ).prod = 1147 by norm_num]
      have hs1 : ∑ p ∈ ([31] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([37] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n3 n0]; dsimp only; exact (h_n4 _).trans (Nat.add_assoc _ _ _)
  have h_n6 : ∀ (n0 : ℕ), (if 41 ≤ Q then if Nat.gcd hm 41 == 1 then (if Nat.gcd he 41 == 1 then n0 else n0 + d2NegVal Q 41) else n0 + 2 * d2NegVal Q 41 else n0) = n0 + ∑ p ∈ ([41] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 41 n0 (by decide)
  have h_n7 : ∀ (n0 : ℕ), (if 43 ≤ Q then if Nat.gcd hm 43 == 1 then (if Nat.gcd he 43 == 1 then n0 else n0 + d2NegVal Q 43) else n0 + 2 * d2NegVal Q 43 else n0) = n0 + ∑ p ∈ ([43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 43 n0 (by decide)
  have h_n5 : ∀ (n0 : ℕ), (if Nat.gcd gH 1763 == 1 then n0 else let n0 := (if 41 ≤ Q then if Nat.gcd hm 41 == 1 then (if Nat.gcd he 41 == 1 then n0 else n0 + d2NegVal Q 41) else n0 + 2 * d2NegVal Q 41 else n0); (if 43 ≤ Q then if Nat.gcd hm 43 == 1 then (if Nat.gcd he 43 == 1 then n0 else n0 + d2NegVal Q 43) else n0 + 2 * d2NegVal Q 43 else n0)) = n0 + ∑ p ∈ ([41, 43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([41, 43] : List ℕ) = [41] ++ [43] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 1763 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([41] : List ℕ).prod * ([43] : List ℕ).prod) = 1 := by
        rwa [show ([41] : List ℕ).prod * ([43] : List ℕ).prod = 1763 by norm_num]
      have hs1 : ∑ p ∈ ([41] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n6 n0]; dsimp only; exact (h_n7 _).trans (Nat.add_assoc _ _ _)
  have h_n1 : ∀ (n0 : ℕ), (if Nat.gcd gH 2022161 == 1 then n0 else let n0 := (if Nat.gcd gH 1147 == 1 then n0 else let n0 := (if 31 ≤ Q then if Nat.gcd hm 31 == 1 then (if Nat.gcd he 31 == 1 then n0 else n0 + d2NegVal Q 31) else n0 + 2 * d2NegVal Q 31 else n0); (if 37 ≤ Q then if Nat.gcd hm 37 == 1 then (if Nat.gcd he 37 == 1 then n0 else n0 + d2NegVal Q 37) else n0 + 2 * d2NegVal Q 37 else n0)); (if Nat.gcd gH 1763 == 1 then n0 else let n0 := (if 41 ≤ Q then if Nat.gcd hm 41 == 1 then (if Nat.gcd he 41 == 1 then n0 else n0 + d2NegVal Q 41) else n0 + 2 * d2NegVal Q 41 else n0); (if 43 ≤ Q then if Nat.gcd hm 43 == 1 then (if Nat.gcd he 43 == 1 then n0 else n0 + d2NegVal Q 43) else n0 + 2 * d2NegVal Q 43 else n0))) = n0 + ∑ p ∈ ([31, 37, 41, 43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([31, 37, 41, 43] : List ℕ) = [31, 37] ++ [41, 43] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 2022161 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([31, 37] : List ℕ).prod * ([41, 43] : List ℕ).prod) = 1 := by
        rwa [show ([31, 37] : List ℕ).prod * ([41, 43] : List ℕ).prod = 2022161 by norm_num]
      have hs1 : ∑ p ∈ ([31, 37] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([41, 43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n2 n0]; dsimp only; exact (h_n5 _).trans (Nat.add_assoc _ _ _)
  have h_n10 : ∀ (n0 : ℕ), (if 47 ≤ Q then if Nat.gcd hm 47 == 1 then (if Nat.gcd he 47 == 1 then n0 else n0 + d2NegVal Q 47) else n0 + 2 * d2NegVal Q 47 else n0) = n0 + ∑ p ∈ ([47] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 47 n0 (by decide)
  have h_n11 : ∀ (n0 : ℕ), (if 53 ≤ Q then if Nat.gcd hm 53 == 1 then (if Nat.gcd he 53 == 1 then n0 else n0 + d2NegVal Q 53) else n0 + 2 * d2NegVal Q 53 else n0) = n0 + ∑ p ∈ ([53] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 53 n0 (by decide)
  have h_n9 : ∀ (n0 : ℕ), (if Nat.gcd gH 2491 == 1 then n0 else let n0 := (if 47 ≤ Q then if Nat.gcd hm 47 == 1 then (if Nat.gcd he 47 == 1 then n0 else n0 + d2NegVal Q 47) else n0 + 2 * d2NegVal Q 47 else n0); (if 53 ≤ Q then if Nat.gcd hm 53 == 1 then (if Nat.gcd he 53 == 1 then n0 else n0 + d2NegVal Q 53) else n0 + 2 * d2NegVal Q 53 else n0)) = n0 + ∑ p ∈ ([47, 53] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([47, 53] : List ℕ) = [47] ++ [53] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 2491 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([47] : List ℕ).prod * ([53] : List ℕ).prod) = 1 := by
        rwa [show ([47] : List ℕ).prod * ([53] : List ℕ).prod = 2491 by norm_num]
      have hs1 : ∑ p ∈ ([47] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([53] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n10 n0]; dsimp only; exact (h_n11 _).trans (Nat.add_assoc _ _ _)
  have h_n13 : ∀ (n0 : ℕ), (if 59 ≤ Q then if Nat.gcd hm 59 == 1 then (if Nat.gcd he 59 == 1 then n0 else n0 + d2NegVal Q 59) else n0 + 2 * d2NegVal Q 59 else n0) = n0 + ∑ p ∈ ([59] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 59 n0 (by decide)
  have h_n14 : ∀ (n0 : ℕ), (if 61 ≤ Q then if Nat.gcd hm 61 == 1 then (if Nat.gcd he 61 == 1 then n0 else n0 + d2NegVal Q 61) else n0 + 2 * d2NegVal Q 61 else n0) = n0 + ∑ p ∈ ([61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 61 n0 (by decide)
  have h_n12 : ∀ (n0 : ℕ), (if Nat.gcd gH 3599 == 1 then n0 else let n0 := (if 59 ≤ Q then if Nat.gcd hm 59 == 1 then (if Nat.gcd he 59 == 1 then n0 else n0 + d2NegVal Q 59) else n0 + 2 * d2NegVal Q 59 else n0); (if 61 ≤ Q then if Nat.gcd hm 61 == 1 then (if Nat.gcd he 61 == 1 then n0 else n0 + d2NegVal Q 61) else n0 + 2 * d2NegVal Q 61 else n0)) = n0 + ∑ p ∈ ([59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([59, 61] : List ℕ) = [59] ++ [61] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 3599 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([59] : List ℕ).prod * ([61] : List ℕ).prod) = 1 := by
        rwa [show ([59] : List ℕ).prod * ([61] : List ℕ).prod = 3599 by norm_num]
      have hs1 : ∑ p ∈ ([59] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n13 n0]; dsimp only; exact (h_n14 _).trans (Nat.add_assoc _ _ _)
  have h_n8 : ∀ (n0 : ℕ), (if Nat.gcd gH 8965109 == 1 then n0 else let n0 := (if Nat.gcd gH 2491 == 1 then n0 else let n0 := (if 47 ≤ Q then if Nat.gcd hm 47 == 1 then (if Nat.gcd he 47 == 1 then n0 else n0 + d2NegVal Q 47) else n0 + 2 * d2NegVal Q 47 else n0); (if 53 ≤ Q then if Nat.gcd hm 53 == 1 then (if Nat.gcd he 53 == 1 then n0 else n0 + d2NegVal Q 53) else n0 + 2 * d2NegVal Q 53 else n0)); (if Nat.gcd gH 3599 == 1 then n0 else let n0 := (if 59 ≤ Q then if Nat.gcd hm 59 == 1 then (if Nat.gcd he 59 == 1 then n0 else n0 + d2NegVal Q 59) else n0 + 2 * d2NegVal Q 59 else n0); (if 61 ≤ Q then if Nat.gcd hm 61 == 1 then (if Nat.gcd he 61 == 1 then n0 else n0 + d2NegVal Q 61) else n0 + 2 * d2NegVal Q 61 else n0))) = n0 + ∑ p ∈ ([47, 53, 59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([47, 53, 59, 61] : List ℕ) = [47, 53] ++ [59, 61] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 8965109 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([47, 53] : List ℕ).prod * ([59, 61] : List ℕ).prod) = 1 := by
        rwa [show ([47, 53] : List ℕ).prod * ([59, 61] : List ℕ).prod = 8965109 by norm_num]
      have hs1 : ∑ p ∈ ([47, 53] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n9 n0]; dsimp only; exact (h_n12 _).trans (Nat.add_assoc _ _ _)
  have h_n0 : ∀ (n0 : ℕ), (if Nat.gcd gH 18128893780549 == 1 then n0 else let n0 := (if Nat.gcd gH 2022161 == 1 then n0 else let n0 := (if Nat.gcd gH 1147 == 1 then n0 else let n0 := (if 31 ≤ Q then if Nat.gcd hm 31 == 1 then (if Nat.gcd he 31 == 1 then n0 else n0 + d2NegVal Q 31) else n0 + 2 * d2NegVal Q 31 else n0); (if 37 ≤ Q then if Nat.gcd hm 37 == 1 then (if Nat.gcd he 37 == 1 then n0 else n0 + d2NegVal Q 37) else n0 + 2 * d2NegVal Q 37 else n0)); (if Nat.gcd gH 1763 == 1 then n0 else let n0 := (if 41 ≤ Q then if Nat.gcd hm 41 == 1 then (if Nat.gcd he 41 == 1 then n0 else n0 + d2NegVal Q 41) else n0 + 2 * d2NegVal Q 41 else n0); (if 43 ≤ Q then if Nat.gcd hm 43 == 1 then (if Nat.gcd he 43 == 1 then n0 else n0 + d2NegVal Q 43) else n0 + 2 * d2NegVal Q 43 else n0))); (if Nat.gcd gH 8965109 == 1 then n0 else let n0 := (if Nat.gcd gH 2491 == 1 then n0 else let n0 := (if 47 ≤ Q then if Nat.gcd hm 47 == 1 then (if Nat.gcd he 47 == 1 then n0 else n0 + d2NegVal Q 47) else n0 + 2 * d2NegVal Q 47 else n0); (if 53 ≤ Q then if Nat.gcd hm 53 == 1 then (if Nat.gcd he 53 == 1 then n0 else n0 + d2NegVal Q 53) else n0 + 2 * d2NegVal Q 53 else n0)); (if Nat.gcd gH 3599 == 1 then n0 else let n0 := (if 59 ≤ Q then if Nat.gcd hm 59 == 1 then (if Nat.gcd he 59 == 1 then n0 else n0 + d2NegVal Q 59) else n0 + 2 * d2NegVal Q 59 else n0); (if 61 ≤ Q then if Nat.gcd hm 61 == 1 then (if Nat.gcd he 61 == 1 then n0 else n0 + d2NegVal Q 61) else n0 + 2 * d2NegVal Q 61 else n0)))) = n0 + ∑ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ) = [31, 37, 41, 43] ++ [47, 53, 59, 61] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 18128893780549 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([31, 37, 41, 43] : List ℕ).prod * ([47, 53, 59, 61] : List ℕ).prod) = 1 := by
        rwa [show ([31, 37, 41, 43] : List ℕ).prod * ([47, 53, 59, 61] : List ℕ).prod = 18128893780549 by norm_num]
      have hs1 : ∑ p ∈ ([31, 37, 41, 43] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([47, 53, 59, 61] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n1 n0]; dsimp only; exact (h_n8 _).trans (Nat.add_assoc _ _ _)
  rw [addNeg_1]
  exact h_n0 neg
private lemma addNeg_2_eq (Q gH hm he neg : ℕ) (hgh : gH = hm * he) :
    addNeg_2 Q gH hm he neg = neg + ∑ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
  have h_n3 : ∀ (n0 : ℕ), (if 67 ≤ Q then if Nat.gcd hm 67 == 1 then (if Nat.gcd he 67 == 1 then n0 else n0 + d2NegVal Q 67) else n0 + 2 * d2NegVal Q 67 else n0) = n0 + ∑ p ∈ ([67] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 67 n0 (by decide)
  have h_n4 : ∀ (n0 : ℕ), (if 71 ≤ Q then if Nat.gcd hm 71 == 1 then (if Nat.gcd he 71 == 1 then n0 else n0 + d2NegVal Q 71) else n0 + 2 * d2NegVal Q 71 else n0) = n0 + ∑ p ∈ ([71] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 71 n0 (by decide)
  have h_n2 : ∀ (n0 : ℕ), (if Nat.gcd gH 4757 == 1 then n0 else let n0 := (if 67 ≤ Q then if Nat.gcd hm 67 == 1 then (if Nat.gcd he 67 == 1 then n0 else n0 + d2NegVal Q 67) else n0 + 2 * d2NegVal Q 67 else n0); (if 71 ≤ Q then if Nat.gcd hm 71 == 1 then (if Nat.gcd he 71 == 1 then n0 else n0 + d2NegVal Q 71) else n0 + 2 * d2NegVal Q 71 else n0)) = n0 + ∑ p ∈ ([67, 71] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([67, 71] : List ℕ) = [67] ++ [71] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 4757 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([67] : List ℕ).prod * ([71] : List ℕ).prod) = 1 := by
        rwa [show ([67] : List ℕ).prod * ([71] : List ℕ).prod = 4757 by norm_num]
      have hs1 : ∑ p ∈ ([67] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([71] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n3 n0]; dsimp only; exact (h_n4 _).trans (Nat.add_assoc _ _ _)
  have h_n6 : ∀ (n0 : ℕ), (if 73 ≤ Q then if Nat.gcd hm 73 == 1 then (if Nat.gcd he 73 == 1 then n0 else n0 + d2NegVal Q 73) else n0 + 2 * d2NegVal Q 73 else n0) = n0 + ∑ p ∈ ([73] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 73 n0 (by decide)
  have h_n7 : ∀ (n0 : ℕ), (if 79 ≤ Q then if Nat.gcd hm 79 == 1 then (if Nat.gcd he 79 == 1 then n0 else n0 + d2NegVal Q 79) else n0 + 2 * d2NegVal Q 79 else n0) = n0 + ∑ p ∈ ([79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 79 n0 (by decide)
  have h_n5 : ∀ (n0 : ℕ), (if Nat.gcd gH 5767 == 1 then n0 else let n0 := (if 73 ≤ Q then if Nat.gcd hm 73 == 1 then (if Nat.gcd he 73 == 1 then n0 else n0 + d2NegVal Q 73) else n0 + 2 * d2NegVal Q 73 else n0); (if 79 ≤ Q then if Nat.gcd hm 79 == 1 then (if Nat.gcd he 79 == 1 then n0 else n0 + d2NegVal Q 79) else n0 + 2 * d2NegVal Q 79 else n0)) = n0 + ∑ p ∈ ([73, 79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([73, 79] : List ℕ) = [73] ++ [79] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 5767 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([73] : List ℕ).prod * ([79] : List ℕ).prod) = 1 := by
        rwa [show ([73] : List ℕ).prod * ([79] : List ℕ).prod = 5767 by norm_num]
      have hs1 : ∑ p ∈ ([73] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n6 n0]; dsimp only; exact (h_n7 _).trans (Nat.add_assoc _ _ _)
  have h_n1 : ∀ (n0 : ℕ), (if Nat.gcd gH 27433619 == 1 then n0 else let n0 := (if Nat.gcd gH 4757 == 1 then n0 else let n0 := (if 67 ≤ Q then if Nat.gcd hm 67 == 1 then (if Nat.gcd he 67 == 1 then n0 else n0 + d2NegVal Q 67) else n0 + 2 * d2NegVal Q 67 else n0); (if 71 ≤ Q then if Nat.gcd hm 71 == 1 then (if Nat.gcd he 71 == 1 then n0 else n0 + d2NegVal Q 71) else n0 + 2 * d2NegVal Q 71 else n0)); (if Nat.gcd gH 5767 == 1 then n0 else let n0 := (if 73 ≤ Q then if Nat.gcd hm 73 == 1 then (if Nat.gcd he 73 == 1 then n0 else n0 + d2NegVal Q 73) else n0 + 2 * d2NegVal Q 73 else n0); (if 79 ≤ Q then if Nat.gcd hm 79 == 1 then (if Nat.gcd he 79 == 1 then n0 else n0 + d2NegVal Q 79) else n0 + 2 * d2NegVal Q 79 else n0))) = n0 + ∑ p ∈ ([67, 71, 73, 79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([67, 71, 73, 79] : List ℕ) = [67, 71] ++ [73, 79] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 27433619 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([67, 71] : List ℕ).prod * ([73, 79] : List ℕ).prod) = 1 := by
        rwa [show ([67, 71] : List ℕ).prod * ([73, 79] : List ℕ).prod = 27433619 by norm_num]
      have hs1 : ∑ p ∈ ([67, 71] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([73, 79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n2 n0]; dsimp only; exact (h_n5 _).trans (Nat.add_assoc _ _ _)
  have h_n10 : ∀ (n0 : ℕ), (if 83 ≤ Q then if Nat.gcd hm 83 == 1 then (if Nat.gcd he 83 == 1 then n0 else n0 + d2NegVal Q 83) else n0 + 2 * d2NegVal Q 83 else n0) = n0 + ∑ p ∈ ([83] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 83 n0 (by decide)
  have h_n11 : ∀ (n0 : ℕ), (if 89 ≤ Q then if Nat.gcd hm 89 == 1 then (if Nat.gcd he 89 == 1 then n0 else n0 + d2NegVal Q 89) else n0 + 2 * d2NegVal Q 89 else n0) = n0 + ∑ p ∈ ([89] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 89 n0 (by decide)
  have h_n9 : ∀ (n0 : ℕ), (if Nat.gcd gH 7387 == 1 then n0 else let n0 := (if 83 ≤ Q then if Nat.gcd hm 83 == 1 then (if Nat.gcd he 83 == 1 then n0 else n0 + d2NegVal Q 83) else n0 + 2 * d2NegVal Q 83 else n0); (if 89 ≤ Q then if Nat.gcd hm 89 == 1 then (if Nat.gcd he 89 == 1 then n0 else n0 + d2NegVal Q 89) else n0 + 2 * d2NegVal Q 89 else n0)) = n0 + ∑ p ∈ ([83, 89] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([83, 89] : List ℕ) = [83] ++ [89] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 7387 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([83] : List ℕ).prod * ([89] : List ℕ).prod) = 1 := by
        rwa [show ([83] : List ℕ).prod * ([89] : List ℕ).prod = 7387 by norm_num]
      have hs1 : ∑ p ∈ ([83] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([89] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n10 n0]; dsimp only; exact (h_n11 _).trans (Nat.add_assoc _ _ _)
  have h_n13 : ∀ (n0 : ℕ), (if 97 ≤ Q then if Nat.gcd hm 97 == 1 then (if Nat.gcd he 97 == 1 then n0 else n0 + d2NegVal Q 97) else n0 + 2 * d2NegVal Q 97 else n0) = n0 + ∑ p ∈ ([97] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 97 n0 (by decide)
  have h_n14 : ∀ (n0 : ℕ), (if 101 ≤ Q then if Nat.gcd hm 101 == 1 then (if Nat.gcd he 101 == 1 then n0 else n0 + d2NegVal Q 101) else n0 + 2 * d2NegVal Q 101 else n0) = n0 + ∑ p ∈ ([101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 101 n0 (by decide)
  have h_n12 : ∀ (n0 : ℕ), (if Nat.gcd gH 9797 == 1 then n0 else let n0 := (if 97 ≤ Q then if Nat.gcd hm 97 == 1 then (if Nat.gcd he 97 == 1 then n0 else n0 + d2NegVal Q 97) else n0 + 2 * d2NegVal Q 97 else n0); (if 101 ≤ Q then if Nat.gcd hm 101 == 1 then (if Nat.gcd he 101 == 1 then n0 else n0 + d2NegVal Q 101) else n0 + 2 * d2NegVal Q 101 else n0)) = n0 + ∑ p ∈ ([97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([97, 101] : List ℕ) = [97] ++ [101] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 9797 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([97] : List ℕ).prod * ([101] : List ℕ).prod) = 1 := by
        rwa [show ([97] : List ℕ).prod * ([101] : List ℕ).prod = 9797 by norm_num]
      have hs1 : ∑ p ∈ ([97] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n13 n0]; dsimp only; exact (h_n14 _).trans (Nat.add_assoc _ _ _)
  have h_n8 : ∀ (n0 : ℕ), (if Nat.gcd gH 72370439 == 1 then n0 else let n0 := (if Nat.gcd gH 7387 == 1 then n0 else let n0 := (if 83 ≤ Q then if Nat.gcd hm 83 == 1 then (if Nat.gcd he 83 == 1 then n0 else n0 + d2NegVal Q 83) else n0 + 2 * d2NegVal Q 83 else n0); (if 89 ≤ Q then if Nat.gcd hm 89 == 1 then (if Nat.gcd he 89 == 1 then n0 else n0 + d2NegVal Q 89) else n0 + 2 * d2NegVal Q 89 else n0)); (if Nat.gcd gH 9797 == 1 then n0 else let n0 := (if 97 ≤ Q then if Nat.gcd hm 97 == 1 then (if Nat.gcd he 97 == 1 then n0 else n0 + d2NegVal Q 97) else n0 + 2 * d2NegVal Q 97 else n0); (if 101 ≤ Q then if Nat.gcd hm 101 == 1 then (if Nat.gcd he 101 == 1 then n0 else n0 + d2NegVal Q 101) else n0 + 2 * d2NegVal Q 101 else n0))) = n0 + ∑ p ∈ ([83, 89, 97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([83, 89, 97, 101] : List ℕ) = [83, 89] ++ [97, 101] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 72370439 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([83, 89] : List ℕ).prod * ([97, 101] : List ℕ).prod) = 1 := by
        rwa [show ([83, 89] : List ℕ).prod * ([97, 101] : List ℕ).prod = 72370439 by norm_num]
      have hs1 : ∑ p ∈ ([83, 89] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n9 n0]; dsimp only; exact (h_n12 _).trans (Nat.add_assoc _ _ _)
  have h_n0 : ∀ (n0 : ℕ), (if Nat.gcd gH 1985383050388741 == 1 then n0 else let n0 := (if Nat.gcd gH 27433619 == 1 then n0 else let n0 := (if Nat.gcd gH 4757 == 1 then n0 else let n0 := (if 67 ≤ Q then if Nat.gcd hm 67 == 1 then (if Nat.gcd he 67 == 1 then n0 else n0 + d2NegVal Q 67) else n0 + 2 * d2NegVal Q 67 else n0); (if 71 ≤ Q then if Nat.gcd hm 71 == 1 then (if Nat.gcd he 71 == 1 then n0 else n0 + d2NegVal Q 71) else n0 + 2 * d2NegVal Q 71 else n0)); (if Nat.gcd gH 5767 == 1 then n0 else let n0 := (if 73 ≤ Q then if Nat.gcd hm 73 == 1 then (if Nat.gcd he 73 == 1 then n0 else n0 + d2NegVal Q 73) else n0 + 2 * d2NegVal Q 73 else n0); (if 79 ≤ Q then if Nat.gcd hm 79 == 1 then (if Nat.gcd he 79 == 1 then n0 else n0 + d2NegVal Q 79) else n0 + 2 * d2NegVal Q 79 else n0))); (if Nat.gcd gH 72370439 == 1 then n0 else let n0 := (if Nat.gcd gH 7387 == 1 then n0 else let n0 := (if 83 ≤ Q then if Nat.gcd hm 83 == 1 then (if Nat.gcd he 83 == 1 then n0 else n0 + d2NegVal Q 83) else n0 + 2 * d2NegVal Q 83 else n0); (if 89 ≤ Q then if Nat.gcd hm 89 == 1 then (if Nat.gcd he 89 == 1 then n0 else n0 + d2NegVal Q 89) else n0 + 2 * d2NegVal Q 89 else n0)); (if Nat.gcd gH 9797 == 1 then n0 else let n0 := (if 97 ≤ Q then if Nat.gcd hm 97 == 1 then (if Nat.gcd he 97 == 1 then n0 else n0 + d2NegVal Q 97) else n0 + 2 * d2NegVal Q 97 else n0); (if 101 ≤ Q then if Nat.gcd hm 101 == 1 then (if Nat.gcd he 101 == 1 then n0 else n0 + d2NegVal Q 101) else n0 + 2 * d2NegVal Q 101 else n0)))) = n0 + ∑ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ) = [67, 71, 73, 79] ++ [83, 89, 97, 101] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 1985383050388741 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([67, 71, 73, 79] : List ℕ).prod * ([83, 89, 97, 101] : List ℕ).prod) = 1 := by
        rwa [show ([67, 71, 73, 79] : List ℕ).prod * ([83, 89, 97, 101] : List ℕ).prod = 1985383050388741 by norm_num]
      have hs1 : ∑ p ∈ ([67, 71, 73, 79] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([83, 89, 97, 101] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n1 n0]; dsimp only; exact (h_n8 _).trans (Nat.add_assoc _ _ _)
  rw [addNeg_2]
  exact h_n0 neg
private lemma addNeg_3_eq (Q gH hm he neg : ℕ) (hgh : gH = hm * he) :
    addNeg_3 Q gH hm he neg = neg + ∑ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
  have h_n3 : ∀ (n0 : ℕ), (if 103 ≤ Q then if Nat.gcd hm 103 == 1 then (if Nat.gcd he 103 == 1 then n0 else n0 + d2NegVal Q 103) else n0 + 2 * d2NegVal Q 103 else n0) = n0 + ∑ p ∈ ([103] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 103 n0 (by decide)
  have h_n4 : ∀ (n0 : ℕ), (if 107 ≤ Q then if Nat.gcd hm 107 == 1 then (if Nat.gcd he 107 == 1 then n0 else n0 + d2NegVal Q 107) else n0 + 2 * d2NegVal Q 107 else n0) = n0 + ∑ p ∈ ([107] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 107 n0 (by decide)
  have h_n2 : ∀ (n0 : ℕ), (if Nat.gcd gH 11021 == 1 then n0 else let n0 := (if 103 ≤ Q then if Nat.gcd hm 103 == 1 then (if Nat.gcd he 103 == 1 then n0 else n0 + d2NegVal Q 103) else n0 + 2 * d2NegVal Q 103 else n0); (if 107 ≤ Q then if Nat.gcd hm 107 == 1 then (if Nat.gcd he 107 == 1 then n0 else n0 + d2NegVal Q 107) else n0 + 2 * d2NegVal Q 107 else n0)) = n0 + ∑ p ∈ ([103, 107] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([103, 107] : List ℕ) = [103] ++ [107] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 11021 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([103] : List ℕ).prod * ([107] : List ℕ).prod) = 1 := by
        rwa [show ([103] : List ℕ).prod * ([107] : List ℕ).prod = 11021 by norm_num]
      have hs1 : ∑ p ∈ ([103] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([107] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n3 n0]; dsimp only; exact (h_n4 _).trans (Nat.add_assoc _ _ _)
  have h_n6 : ∀ (n0 : ℕ), (if 109 ≤ Q then if Nat.gcd hm 109 == 1 then (if Nat.gcd he 109 == 1 then n0 else n0 + d2NegVal Q 109) else n0 + 2 * d2NegVal Q 109 else n0) = n0 + ∑ p ∈ ([109] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 109 n0 (by decide)
  have h_n7 : ∀ (n0 : ℕ), (if 113 ≤ Q then if Nat.gcd hm 113 == 1 then (if Nat.gcd he 113 == 1 then n0 else n0 + d2NegVal Q 113) else n0 + 2 * d2NegVal Q 113 else n0) = n0 + ∑ p ∈ ([113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 113 n0 (by decide)
  have h_n5 : ∀ (n0 : ℕ), (if Nat.gcd gH 12317 == 1 then n0 else let n0 := (if 109 ≤ Q then if Nat.gcd hm 109 == 1 then (if Nat.gcd he 109 == 1 then n0 else n0 + d2NegVal Q 109) else n0 + 2 * d2NegVal Q 109 else n0); (if 113 ≤ Q then if Nat.gcd hm 113 == 1 then (if Nat.gcd he 113 == 1 then n0 else n0 + d2NegVal Q 113) else n0 + 2 * d2NegVal Q 113 else n0)) = n0 + ∑ p ∈ ([109, 113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([109, 113] : List ℕ) = [109] ++ [113] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 12317 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([109] : List ℕ).prod * ([113] : List ℕ).prod) = 1 := by
        rwa [show ([109] : List ℕ).prod * ([113] : List ℕ).prod = 12317 by norm_num]
      have hs1 : ∑ p ∈ ([109] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n6 n0]; dsimp only; exact (h_n7 _).trans (Nat.add_assoc _ _ _)
  have h_n1 : ∀ (n0 : ℕ), (if Nat.gcd gH 135745657 == 1 then n0 else let n0 := (if Nat.gcd gH 11021 == 1 then n0 else let n0 := (if 103 ≤ Q then if Nat.gcd hm 103 == 1 then (if Nat.gcd he 103 == 1 then n0 else n0 + d2NegVal Q 103) else n0 + 2 * d2NegVal Q 103 else n0); (if 107 ≤ Q then if Nat.gcd hm 107 == 1 then (if Nat.gcd he 107 == 1 then n0 else n0 + d2NegVal Q 107) else n0 + 2 * d2NegVal Q 107 else n0)); (if Nat.gcd gH 12317 == 1 then n0 else let n0 := (if 109 ≤ Q then if Nat.gcd hm 109 == 1 then (if Nat.gcd he 109 == 1 then n0 else n0 + d2NegVal Q 109) else n0 + 2 * d2NegVal Q 109 else n0); (if 113 ≤ Q then if Nat.gcd hm 113 == 1 then (if Nat.gcd he 113 == 1 then n0 else n0 + d2NegVal Q 113) else n0 + 2 * d2NegVal Q 113 else n0))) = n0 + ∑ p ∈ ([103, 107, 109, 113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([103, 107, 109, 113] : List ℕ) = [103, 107] ++ [109, 113] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 135745657 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([103, 107] : List ℕ).prod * ([109, 113] : List ℕ).prod) = 1 := by
        rwa [show ([103, 107] : List ℕ).prod * ([109, 113] : List ℕ).prod = 135745657 by norm_num]
      have hs1 : ∑ p ∈ ([103, 107] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([109, 113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n2 n0]; dsimp only; exact (h_n5 _).trans (Nat.add_assoc _ _ _)
  have h_n10 : ∀ (n0 : ℕ), (if 127 ≤ Q then if Nat.gcd hm 127 == 1 then (if Nat.gcd he 127 == 1 then n0 else n0 + d2NegVal Q 127) else n0 + 2 * d2NegVal Q 127 else n0) = n0 + ∑ p ∈ ([127] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 127 n0 (by decide)
  have h_n11 : ∀ (n0 : ℕ), (if 131 ≤ Q then if Nat.gcd hm 131 == 1 then (if Nat.gcd he 131 == 1 then n0 else n0 + d2NegVal Q 131) else n0 + 2 * d2NegVal Q 131 else n0) = n0 + ∑ p ∈ ([131] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 131 n0 (by decide)
  have h_n9 : ∀ (n0 : ℕ), (if Nat.gcd gH 16637 == 1 then n0 else let n0 := (if 127 ≤ Q then if Nat.gcd hm 127 == 1 then (if Nat.gcd he 127 == 1 then n0 else n0 + d2NegVal Q 127) else n0 + 2 * d2NegVal Q 127 else n0); (if 131 ≤ Q then if Nat.gcd hm 131 == 1 then (if Nat.gcd he 131 == 1 then n0 else n0 + d2NegVal Q 131) else n0 + 2 * d2NegVal Q 131 else n0)) = n0 + ∑ p ∈ ([127, 131] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([127, 131] : List ℕ) = [127] ++ [131] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 16637 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([127] : List ℕ).prod * ([131] : List ℕ).prod) = 1 := by
        rwa [show ([127] : List ℕ).prod * ([131] : List ℕ).prod = 16637 by norm_num]
      have hs1 : ∑ p ∈ ([127] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([131] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n10 n0]; dsimp only; exact (h_n11 _).trans (Nat.add_assoc _ _ _)
  have h_n13 : ∀ (n0 : ℕ), (if 137 ≤ Q then if Nat.gcd hm 137 == 1 then (if Nat.gcd he 137 == 1 then n0 else n0 + d2NegVal Q 137) else n0 + 2 * d2NegVal Q 137 else n0) = n0 + ∑ p ∈ ([137] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 137 n0 (by decide)
  have h_n14 : ∀ (n0 : ℕ), (if 139 ≤ Q then if Nat.gcd hm 139 == 1 then (if Nat.gcd he 139 == 1 then n0 else n0 + d2NegVal Q 139) else n0 + 2 * d2NegVal Q 139 else n0) = n0 + ∑ p ∈ ([139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
    exact negLeaf_eq_add Q hm he 139 n0 (by decide)
  have h_n12 : ∀ (n0 : ℕ), (if Nat.gcd gH 19043 == 1 then n0 else let n0 := (if 137 ≤ Q then if Nat.gcd hm 137 == 1 then (if Nat.gcd he 137 == 1 then n0 else n0 + d2NegVal Q 137) else n0 + 2 * d2NegVal Q 137 else n0); (if 139 ≤ Q then if Nat.gcd hm 139 == 1 then (if Nat.gcd he 139 == 1 then n0 else n0 + d2NegVal Q 139) else n0 + 2 * d2NegVal Q 139 else n0)) = n0 + ∑ p ∈ ([137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([137, 139] : List ℕ) = [137] ++ [139] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 19043 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([137] : List ℕ).prod * ([139] : List ℕ).prod) = 1 := by
        rwa [show ([137] : List ℕ).prod * ([139] : List ℕ).prod = 19043 by norm_num]
      have hs1 : ∑ p ∈ ([137] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n13 n0]; dsimp only; exact (h_n14 _).trans (Nat.add_assoc _ _ _)
  have h_n8 : ∀ (n0 : ℕ), (if Nat.gcd gH 316818391 == 1 then n0 else let n0 := (if Nat.gcd gH 16637 == 1 then n0 else let n0 := (if 127 ≤ Q then if Nat.gcd hm 127 == 1 then (if Nat.gcd he 127 == 1 then n0 else n0 + d2NegVal Q 127) else n0 + 2 * d2NegVal Q 127 else n0); (if 131 ≤ Q then if Nat.gcd hm 131 == 1 then (if Nat.gcd he 131 == 1 then n0 else n0 + d2NegVal Q 131) else n0 + 2 * d2NegVal Q 131 else n0)); (if Nat.gcd gH 19043 == 1 then n0 else let n0 := (if 137 ≤ Q then if Nat.gcd hm 137 == 1 then (if Nat.gcd he 137 == 1 then n0 else n0 + d2NegVal Q 137) else n0 + 2 * d2NegVal Q 137 else n0); (if 139 ≤ Q then if Nat.gcd hm 139 == 1 then (if Nat.gcd he 139 == 1 then n0 else n0 + d2NegVal Q 139) else n0 + 2 * d2NegVal Q 139 else n0))) = n0 + ∑ p ∈ ([127, 131, 137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([127, 131, 137, 139] : List ℕ) = [127, 131] ++ [137, 139] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 316818391 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([127, 131] : List ℕ).prod * ([137, 139] : List ℕ).prod) = 1 := by
        rwa [show ([127, 131] : List ℕ).prod * ([137, 139] : List ℕ).prod = 316818391 by norm_num]
      have hs1 : ∑ p ∈ ([127, 131] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n9 n0]; dsimp only; exact (h_n12 _).trans (Nat.add_assoc _ _ _)
  have h_n0 : ∀ (n0 : ℕ), (if Nat.gcd gH 43006720635977887 == 1 then n0 else let n0 := (if Nat.gcd gH 135745657 == 1 then n0 else let n0 := (if Nat.gcd gH 11021 == 1 then n0 else let n0 := (if 103 ≤ Q then if Nat.gcd hm 103 == 1 then (if Nat.gcd he 103 == 1 then n0 else n0 + d2NegVal Q 103) else n0 + 2 * d2NegVal Q 103 else n0); (if 107 ≤ Q then if Nat.gcd hm 107 == 1 then (if Nat.gcd he 107 == 1 then n0 else n0 + d2NegVal Q 107) else n0 + 2 * d2NegVal Q 107 else n0)); (if Nat.gcd gH 12317 == 1 then n0 else let n0 := (if 109 ≤ Q then if Nat.gcd hm 109 == 1 then (if Nat.gcd he 109 == 1 then n0 else n0 + d2NegVal Q 109) else n0 + 2 * d2NegVal Q 109 else n0); (if 113 ≤ Q then if Nat.gcd hm 113 == 1 then (if Nat.gcd he 113 == 1 then n0 else n0 + d2NegVal Q 113) else n0 + 2 * d2NegVal Q 113 else n0))); (if Nat.gcd gH 316818391 == 1 then n0 else let n0 := (if Nat.gcd gH 16637 == 1 then n0 else let n0 := (if 127 ≤ Q then if Nat.gcd hm 127 == 1 then (if Nat.gcd he 127 == 1 then n0 else n0 + d2NegVal Q 127) else n0 + 2 * d2NegVal Q 127 else n0); (if 131 ≤ Q then if Nat.gcd hm 131 == 1 then (if Nat.gcd he 131 == 1 then n0 else n0 + d2NegVal Q 131) else n0 + 2 * d2NegVal Q 131 else n0)); (if Nat.gcd gH 19043 == 1 then n0 else let n0 := (if 137 ≤ Q then if Nat.gcd hm 137 == 1 then (if Nat.gcd he 137 == 1 then n0 else n0 + d2NegVal Q 137) else n0 + 2 * d2NegVal Q 137 else n0); (if 139 ≤ Q then if Nat.gcd hm 139 == 1 then (if Nat.gcd he 139 == 1 then n0 else n0 + d2NegVal Q 139) else n0 + 2 * d2NegVal Q 139 else n0)))) = n0 + ∑ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p := by
    intro n0
    rw [show ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ) = [103, 107, 109, 113] ++ [127, 131, 137, 139] from rfl, list_sum_union_disj_nat (by decide)]
    by_cases hsk : Nat.gcd gH 43006720635977887 = 1
    · rw [if_pos (by simp [hsk])]; rw [hgh] at hsk
      have hsk' : Nat.gcd (hm * he) (([103, 107, 109, 113] : List ℕ).prod * ([127, 131, 137, 139] : List ℕ).prod) = 1 := by
        rwa [show ([103, 107, 109, 113] : List ℕ).prod * ([127, 131, 137, 139] : List ℕ).prod = 43006720635977887 by norm_num]
      have hs1 : ∑ p ∈ ([103, 107, 109, 113] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_left hsk') _ (fun p _ c d => by simp [c,d])
      have hs2 : ∑ p ∈ ([127, 131, 137, 139] : List ℕ).toFinset, (fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0) p = 0 := sum_skip_of_gcd_H (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (gcd_eq_one_of_gcd_mul_right hsk') _ (fun p _ c d => by simp [c,d])
      rw [hs1, hs2, add_zero, add_zero]
    · rw [if_neg (by simp [hsk]), h_n1 n0]; dsimp only; exact (h_n8 _).trans (Nat.add_assoc _ _ _)
  rw [addNeg_3]
  exact h_n0 neg

private lemma addPos_eq (Q gm ge hm he pos0 : ℕ) :
    addPos Q gm ge hm he pos0 = pos0 + ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q),
      ((if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p +
       (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p) := by
  let f := fun p => if p ≤ Q then (if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p +
    (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p else 0
  have hskip (sub : List ℕ) (hpr : ∀ p ∈ sub, p.Prime) (hg : Nat.gcd (gm * ge * hm * he) sub.prod = 1) :
      ∑ p ∈ sub.toFinset, f p = 0 :=
    sum_skip_of_gcd_all hpr hg f (fun p _ a b c d => by simp [f, a, b, c, d])
  unfold addPos
  have h0 : ∀ a, (if Nat.gcd (gm * ge * hm * he) 1078282205 == 1 then a else addPos_0 Q (gm * ge * hm * he) gm ge hm he a) = a + ∑ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, f p := by
    intro a; by_cases h : Nat.gcd (gm * ge * hm * he) 1078282205 = 1
    · rw [if_pos (by simp [h]), hskip [5, 7, 11, 13, 17, 19, 23, 29] (by decide) h, add_zero]
    · rw [if_neg (by simp [h]), addPos_0_eq Q _ gm ge hm he a rfl]
  have h1 : ∀ a, (if Nat.gcd (gm * ge * hm * he) 18128893780549 == 1 then a else addPos_1 Q (gm * ge * hm * he) gm ge hm he a) = a + ∑ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, f p := by
    intro a; by_cases h : Nat.gcd (gm * ge * hm * he) 18128893780549 = 1
    · rw [if_pos (by simp [h]), hskip [31, 37, 41, 43, 47, 53, 59, 61] (by decide) h, add_zero]
    · rw [if_neg (by simp [h]), addPos_1_eq Q _ gm ge hm he a rfl]
  have h2 : ∀ a, (if Nat.gcd (gm * ge * hm * he) 1985383050388741 == 1 then a else addPos_2 Q (gm * ge * hm * he) gm ge hm he a) = a + ∑ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, f p := by
    intro a; by_cases h : Nat.gcd (gm * ge * hm * he) 1985383050388741 = 1
    · rw [if_pos (by simp [h]), hskip [67, 71, 73, 79, 83, 89, 97, 101] (by decide) h, add_zero]
    · rw [if_neg (by simp [h]), addPos_2_eq Q _ gm ge hm he a rfl]
  have h3 : ∀ a, (if Nat.gcd (gm * ge * hm * he) 43006720635977887 == 1 then a else addPos_3 Q (gm * ge * hm * he) gm ge hm he a) = a + ∑ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, f p := by
    intro a; by_cases h : Nat.gcd (gm * ge * hm * he) 43006720635977887 = 1
    · rw [if_pos (by simp [h]), hskip [103, 107, 109, 113, 127, 131, 137, 139] (by decide) h, add_zero]
    · rw [if_neg (by simp [h]), addPos_3_eq Q _ gm ge hm he a rfl]
  dsimp only
  rw [h0, h1, h2, h3]
  have hs : ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q),
      ((if p ∣ gm then 2 else if p ∣ ge then 1 else 0) * dNVal Q p +
       (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2PosVal Q p) = ∑ p ∈ p148.toFinset, f p := by
    rw [Finset.sum_filter]
  rw [hs, show p148 = [5, 7, 11, 13, 17, 19, 23, 29] ++ [31, 37, 41, 43, 47, 53, 59, 61] ++ [67, 71, 73, 79, 83, 89, 97, 101] ++ [103, 107, 109, 113, 127, 131, 137, 139] by decide]
  repeat rw [list_sum_union_disj_nat (by decide)]
  omega

private lemma addNeg_eq (Q hm he neg0 : ℕ) :
    addNeg Q hm he neg0 = neg0 + ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q),
      ((if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p) := by
  let f := fun p => if p ≤ Q then (if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p else 0
  have hskip (sub : List ℕ) (hpr : ∀ p ∈ sub, p.Prime) (hg : Nat.gcd (hm * he) sub.prod = 1) :
      ∑ p ∈ sub.toFinset, f p = 0 :=
    sum_skip_of_gcd_H hpr hg f (fun p _ c d => by simp [f, c, d])
  unfold addNeg
  have h0 : ∀ a, (if Nat.gcd (hm * he) 1078282205 == 1 then a else addNeg_0 Q (hm * he) hm he a) = a + ∑ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).toFinset, f p := by
    intro a; by_cases h : Nat.gcd (hm * he) 1078282205 = 1
    · rw [if_pos (by simp [h]), hskip [5, 7, 11, 13, 17, 19, 23, 29] (by decide) h, add_zero]
    · rw [if_neg (by simp [h]), addNeg_0_eq Q _ hm he a rfl]
  have h1 : ∀ a, (if Nat.gcd (hm * he) 18128893780549 == 1 then a else addNeg_1 Q (hm * he) hm he a) = a + ∑ p ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).toFinset, f p := by
    intro a; by_cases h : Nat.gcd (hm * he) 18128893780549 = 1
    · rw [if_pos (by simp [h]), hskip [31, 37, 41, 43, 47, 53, 59, 61] (by decide) h, add_zero]
    · rw [if_neg (by simp [h]), addNeg_1_eq Q _ hm he a rfl]
  have h2 : ∀ a, (if Nat.gcd (hm * he) 1985383050388741 == 1 then a else addNeg_2 Q (hm * he) hm he a) = a + ∑ p ∈ ([67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).toFinset, f p := by
    intro a; by_cases h : Nat.gcd (hm * he) 1985383050388741 = 1
    · rw [if_pos (by simp [h]), hskip [67, 71, 73, 79, 83, 89, 97, 101] (by decide) h, add_zero]
    · rw [if_neg (by simp [h]), addNeg_2_eq Q _ hm he a rfl]
  have h3 : ∀ a, (if Nat.gcd (hm * he) 43006720635977887 == 1 then a else addNeg_3 Q (hm * he) hm he a) = a + ∑ p ∈ ([103, 107, 109, 113, 127, 131, 137, 139] : List ℕ).toFinset, f p := by
    intro a; by_cases h : Nat.gcd (hm * he) 43006720635977887 = 1
    · rw [if_pos (by simp [h]), hskip [103, 107, 109, 113, 127, 131, 137, 139] (by decide) h, add_zero]
    · rw [if_neg (by simp [h]), addNeg_3_eq Q _ hm he a rfl]
  dsimp only
  rw [h0, h1, h2, h3]
  have hs : ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q),
      ((if p ∣ hm then 2 else if p ∣ he then 1 else 0) * d2NegVal Q p) = ∑ p ∈ p148.toFinset, f p := by
    rw [Finset.sum_filter]
  rw [hs, show p148 = [5, 7, 11, 13, 17, 19, 23, 29] ++ [31, 37, 41, 43, 47, 53, 59, 61] ++ [67, 71, 73, 79, 83, 89, 97, 101] ++ [103, 107, 109, 113, 127, 131, 137, 139] by decide]
  repeat rw [list_sum_union_disj_nat (by decide)]
  omega


/-! ### Part 6: Algebraic soundness of `chkNQ` and `main` -/

private def mWt (Q : Nat) (w : ℕ → ℝ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ ({1, 2, 3, 6} : Finset ℕ).filter (fun d => d * m ≤ Q), w (d * m) * f d

private lemma aLocal_mul_pf (aLoc : ℕ → ℝ) (a b : ℕ) (hsq : Squarefree (a * b)) :
    (∏ p ∈ (a * b).primeFactors, aLoc p) =
      (∏ p ∈ a.primeFactors, aLoc p) * (∏ p ∈ b.primeFactors, aLoc p) := by
  have hcop : Nat.Coprime a b := (Nat.squarefree_mul_iff.mp hsq).1
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at hsq
  have hb0 : b ≠ 0 := by intro hz; simp [hz] at hsq
  rw [Nat.primeFactors_mul ha0 hb0, Finset.prod_union hcop.disjoint_primeFactors]

private lemma sqf_sum_decomp (Q : ℕ) (hQ : Q ≤ 148) (w : ℕ → ℝ) (f : ℕ → ℝ)
    (hf1 : f 1 = 1) (hfmul : ∀ a b : ℕ, Squarefree (a * b) → f (a * b) = f a * f b) :
    ∑ q ∈ (Icc 2 Q).filter Squarefree, w q * f q =
      (∑ d ∈ ({2, 3, 6} : Finset ℕ).filter (fun d => d ≤ Q), w d * f d) +
      ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q), mWt Q w f m * f m := by
  let Dset : Finset ℕ := {1, 2, 3, 6}
  let Mset : Finset ℕ := {1} ∪ mAll.toFinset.filter (fun m => m ≤ Q)
  let Pset := (Dset ×ˢ Mset).filter (fun dm => 2 ≤ dm.1 * dm.2 ∧ dm.1 * dm.2 ≤ Q)
  have hsq_d : ∀ d ∈ Dset, Squarefree d := by
    intro d hd; simp only [Dset, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact squarefree_one
    · exact sqf_2
    · exact sqf_3
    · exact sqf_6
  have hm_prop : ∀ m ∈ mAll.toFinset.filter (fun m => m ≤ Q), 2 ≤ m ∧ m ≤ Q ∧ Squarefree m ∧ Nat.Coprime m 6 := by
    intro m hm
    obtain ⟨hm1, hle⟩ := Finset.mem_filter.mp hm
    rw [← mAll_eq] at hm1
    obtain ⟨hr, hsq, hcop⟩ := Finset.mem_filter.mp hm1
    exact ⟨(Finset.mem_Icc.mp hr).1, hle, hsq, hcop⟩
  have hdm_sqf : ∀ dm ∈ Pset, Squarefree (dm.1 * dm.2) := by
    intro ⟨d, m⟩ hdm
    have ⟨hprod, _, _⟩ := Finset.mem_filter.mp hdm
    have ⟨hd, hm⟩ := Finset.mem_product.mp hprod
    rcases Finset.mem_union.mp hm with hm1 | hm'
    · rw [Finset.mem_singleton.mp hm1, mul_one]; exact hsq_d d hd
    · obtain ⟨_, _, hsqm, hcopm⟩ := hm_prop m hm'
      have hd6 : d ∣ 6 := by
        simp only [Dset, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> decide
      exact Nat.squarefree_mul_iff.mpr ⟨hcopm.symm.coprime_dvd_left hd6, hsq_d d hd, hsqm⟩
  have hbij : ∑ q ∈ (Icc 2 Q).filter Squarefree, w q * f q =
      ∑ dm ∈ Pset, w (dm.1 * dm.2) * (f dm.1 * f dm.2) := by
    symm
    apply Finset.sum_nbij (fun dm => dm.1 * dm.2)
    · intro dm hdm
      have ⟨_, h2, hle⟩ := Finset.mem_filter.mp hdm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, hle⟩, hdm_sqf dm hdm⟩
    · intro ⟨d1, m1⟩ h1 ⟨d2, m2⟩ h2 heq
      change d1 * m1 = d2 * m2 at heq
      have ⟨hd1, hm1⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
      have ⟨hd2, hm2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
      have hc1 : Nat.Coprime m1 6 := by
        rcases Finset.mem_union.mp hm1 with h | h
        · have hm1_eq : m1 = 1 := Finset.mem_singleton.mp h; simp [hm1_eq]
        · exact (hm_prop m1 h).2.2.2
      have hc2 : Nat.Coprime m2 6 := by
        rcases Finset.mem_union.mp hm2 with h | h
        · have hm2_eq : m2 = 1 := Finset.mem_singleton.mp h; simp [hm2_eq]
        · exact (hm_prop m2 h).2.2.2
      have hd16 : d1 ∣ 6 := by simp only [Dset, Finset.mem_insert, Finset.mem_singleton] at hd1; rcases hd1 with rfl | rfl | rfl | rfl <;> decide
      have hd26 : d2 ∣ 6 := by simp only [Dset, Finset.mem_insert, Finset.mem_singleton] at hd2; rcases hd2 with rfl | rfl | rfl | rfl <;> decide
      have h12 : d1 ∣ d2 := (hc2.symm.coprime_dvd_left hd16).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right d1 m1)
      have h21 : d2 ∣ d1 := (hc1.symm.coprime_dvd_left hd26).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right d2 m2)
      have hdeq : d1 = d2 := Nat.dvd_antisymm h12 h21
      have hd1p : 0 < d1 := by simp only [Dset, Finset.mem_insert, Finset.mem_singleton] at hd1; rcases hd1 with rfl | rfl | rfl | rfl <;> omega
      exact Prod.ext hdeq (Nat.eq_of_mul_eq_mul_left hd1p (hdeq ▸ heq))
    · intro q hq
      obtain ⟨hqr, hsq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq2, hqQ⟩ := Finset.mem_Icc.mp hqr
      let d := q.gcd 6
      let m := q / d
      have hd_dvd : d ∣ 6 := Nat.gcd_dvd_right q 6
      have hd_q : d ∣ q := Nat.gcd_dvd_left q 6
      have hdm : d * m = q := Nat.mul_div_cancel' hd_q
      have hd_mem : d ∈ Dset := by
        have hpos : 0 < d := Nat.gcd_pos_of_pos_right q (by decide)
        have hle : d ≤ 6 := Nat.le_of_dvd (by decide) hd_dvd
        interval_cases d <;> simp_all [Dset]
      have hsq_m : Squarefree m := hsq.squarefree_of_dvd (hdm ▸ dvd_mul_left m d)
      have hcop_m : Nat.Coprime m 6 := by
        rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hpm : p ∣ m := hpg.trans (Nat.gcd_dvd_left m 6)
        have hp6 : p ∣ 6 := hpg.trans (Nat.gcd_dvd_right m 6)
        have hpd : p ∣ d := Nat.dvd_gcd (hpm.trans (hdm ▸ dvd_mul_left m d)) hp6
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (hdm ▸ Nat.mul_dvd_mul hpd hpm)))
      have hm_le : m ≤ Q := (Nat.div_le_self q d).trans hqQ
      have hm_mem : m ∈ Mset := by
        by_cases hm1 : m = 1
        · rw [hm1]; simp [Mset]
        · have hm2 : 2 ≤ m := by
            have := Nat.div_pos (Nat.le_of_dvd (by omega) hd_q) (Nat.gcd_pos_of_pos_right q (by decide))
            omega
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨by rw [← mAll_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm2, hm_le.trans hQ⟩, hsq_m, hcop_m⟩, hm_le⟩)
      exact ⟨(d, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd_mem, hm_mem⟩, by dsimp only; omega, by dsimp only; omega⟩, hdm⟩
    · intro dm hdm
      rw [hfmul dm.1 dm.2 (hdm_sqf dm hdm)]
  rw [hbij]
  have hsum_prod :
      ∑ dm ∈ Pset, w (dm.1 * dm.2) * (f dm.1 * f dm.2) =
      ∑ m ∈ Mset, ∑ d ∈ Dset.filter (fun d => 2 ≤ d * m ∧ d * m ≤ Q), w (d * m) * (f d * f m) := by
    change ∑ dm ∈ (Dset ×ˢ Mset).filter (fun dm => 2 ≤ dm.1 * dm.2 ∧ dm.1 * dm.2 ≤ Q), w (dm.1 * dm.2) * (f dm.1 * f dm.2) = _
    rw [Finset.sum_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.sum_filter]
  rw [hsum_prod]
  have h1_not : (1 : ℕ) ∉ mAll.toFinset.filter (fun m => m ≤ Q) := fun h => by
    have := (hm_prop 1 h).1; omega
  rw [show Mset = insert 1 (mAll.toFinset.filter (fun m => m ≤ Q)) by simp [Mset], Finset.sum_insert h1_not]
  congr 1
  · have hD1 : Dset.filter (fun d => 2 ≤ d * 1 ∧ d * 1 ≤ Q) =
        ({2, 3, 6} : Finset ℕ).filter (fun d => d ≤ Q) := by
      ext d; simp [Dset]; omega
    rw [hD1, hf1]
    apply Finset.sum_congr rfl; intro d _; ring
  · apply Finset.sum_congr rfl
    intro m hm
    have hm2 : 2 ≤ m := (hm_prop m hm).1
    have hDm : Dset.filter (fun d => 2 ≤ d * m ∧ d * m ≤ Q) =
        Dset.filter (fun d => d * m ≤ Q) := by
      ext d; simp only [Dset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨hd, hle⟩ => ⟨hd, by rcases hd with rfl | rfl | rfl | rfl <;> omega, hle⟩⟩
    rw [hDm, mWt, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d _; ring

private lemma mAll_sum_decomp (g : ℕ → ℝ) (Q : ℕ) (hQ : Q ≤ 148) :
    ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q), g m =
      (∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), g p) +
      (∑ p ∈ p5List.toFinset.filter (fun p => 5 * p ≤ Q), g (5 * p)) +
      (∑ p ∈ p7List.toFinset.filter (fun p => 7 * p ≤ Q), g (7 * p)) +
      (if 143 ≤ Q then g 143 else 0) := by
  let s1 := p148.toFinset.filter (fun p => p ≤ Q)
  let s2 := (p5List.toFinset.filter (fun p => 5 * p ≤ Q)).image (fun p => 5 * p)
  let s3 := (p7List.toFinset.filter (fun p => 7 * p ≤ Q)).image (fun p => 7 * p)
  let s4 : Finset ℕ := if 143 ≤ Q then {143} else ∅
  have heq : mAll.toFinset.filter (fun m => m ≤ Q) = s1 ∪ s2 ∪ s3 ∪ s4 := by
    ext m
    simp only [s1, s2, s3, s4, Finset.mem_filter, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨hm, hle⟩
      rcases mAll_classify m hm with hp | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl (Or.inl (Or.inl ⟨hp, hle⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨p, ⟨hp, hle⟩, rfl⟩))
      · exact Or.inl (Or.inr ⟨p, ⟨hp, hle⟩, rfl⟩)
      · exact Or.inr (by simp [hle])
    · intro h
      rcases h with ((⟨hp, hle⟩ | ⟨p, ⟨hp, hle⟩, rfl⟩) | ⟨p, ⟨hp, hle⟩, rfl⟩) | h4
      · exact ⟨(by decide : ∀ q ∈ p148, q ∈ mAll) m hp, hle⟩
      · exact ⟨(by decide : ∀ q ∈ p5List, 5 * q ∈ mAll) p hp, hle⟩
      · exact ⟨(by decide : ∀ q ∈ p7List, 7 * q ∈ mAll) p hp, hle⟩
      · split_ifs at h4 with h143
        · simp only [Finset.mem_singleton] at h4; subst h4; exact ⟨by decide, h143⟩
        · simp at h4
  have hd12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [s1, s2, Finset.mem_filter, Finset.mem_image, List.mem_toFinset] at h1 h2
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := h2
    exact (by decide : ∀ q ∈ p5List, 5 * q ∉ p148) p hp h1.1
  have hd123 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]; intro m h12 h3
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_image, List.mem_toFinset] at h12 h3
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := h3
    rcases h12 with ⟨h1, _⟩ | ⟨r, ⟨hr, _⟩, he⟩
    · exact (by decide : ∀ q ∈ p7List, 7 * q ∉ p148) p hp h1
    · exact (by decide : ∀ q ∈ p7List, ∀ r ∈ p5List, 7 * q ≠ 5 * r) p hp r hr he.symm
  have hd1234 : Disjoint (s1 ∪ s2 ∪ s3) s4 := by
    rw [Finset.disjoint_left]; intro m h123 h4
    simp only [s4] at h4; split_ifs at h4 with h143
    · simp only [Finset.mem_singleton] at h4; subst h4
      simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_image, List.mem_toFinset] at h123
      rcases h123 with (⟨h1, _⟩ | ⟨p, ⟨hp, _⟩, he⟩) | ⟨p, ⟨hp, _⟩, he⟩
      · exact (by decide : 143 ∉ p148) h1
      · exact (by decide : ∀ q ∈ p5List, 5 * q ≠ 143) p hp he
      · exact (by decide : ∀ q ∈ p7List, 7 * q ≠ 143) p hp he
    · simp at h4
  rw [heq, Finset.sum_union hd1234, Finset.sum_union hd123, Finset.sum_union hd12]
  rw [show ∑ m ∈ s2, g m = ∑ p ∈ p5List.toFinset.filter (fun p => 5 * p ≤ Q), g (5 * p) from
        Finset.sum_image (fun a _ b _ h => by omega),
      show ∑ m ∈ s3, g m = ∑ p ∈ p7List.toFinset.filter (fun p => 7 * p ≤ Q), g (7 * p) from
        Finset.sum_image (fun a _ b _ h => by omega),
      show ∑ m ∈ s4, g m = if 143 ≤ Q then g 143 else 0 by simp only [s4]; split_ifs <;> simp]

private lemma ediv_bracket (num den : Int) (hden : 0 < den) :
    ((num / den : Int) : ℝ) ≤ (num : ℝ) / (den : ℝ) ∧
    (num : ℝ) / (den : ℝ) < ((num / den + 1 : Int) : ℝ) := by
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hdm := Int.mul_ediv_add_emod num den
  have hm0 := Int.emod_nonneg num (ne_of_gt hden)
  have hml := Int.emod_lt_of_pos num hden
  constructor
  · rw [le_div_iff₀ hdR]
    have h : den * (num / den) ≤ num := by omega
    have hR : (den : ℝ) * ((num / den : Int) : ℝ) ≤ (num : ℝ) := by exact_mod_cast h
    linarith
  · rw [div_lt_iff₀ hdR]
    have h : num < den * (num / den + 1) := by rw [mul_add, mul_one]; omega
    have hR : (num : ℝ) < (den : ℝ) * ((num / den + 1 : Int) : ℝ) := by exact_mod_cast h
    linarith

private lemma ab_bracket (p : ℕ) (hp : 5 ≤ p) :
    (abLo p : ℝ) ≤ (-4 : ℝ) / ((p : ℝ) - 2) ^ 2 * (S : ℝ) ∧
    (-4 : ℝ) / ((p : ℝ) - 2) ^ 2 * (S : ℝ) ≤ (abHi p : ℝ) := by
  have hbr := ediv_bracket (-4 * (S : Int)) (((p - 2) ^ 2 : ℕ) : Int) (by exact_mod_cast Nat.pow_pos (by omega : 0 < p - 2))
  have hden : ((((p - 2) ^ 2 : ℕ) : ℝ)) = ((p : ℝ) - 2) ^ 2 := by
    push_cast [Nat.cast_sub (show 2 ≤ p by omega)]; ring
  have heq : ((-4 * (S : Int)) / (((p - 2) ^ 2 : ℕ) : Int)) = abLo p := by
    unfold abLo; congr 1; push_cast [Nat.cast_sub (show 2 ≤ p by omega)]; ring
  have hbr' : (abLo p : ℝ) ≤ ((-4 * (S : Int) : Int) : ℝ) / ((p : ℝ) - 2) ^ 2 ∧ ((-4 * (S : Int) : Int) : ℝ) / ((p : ℝ) - 2) ^ 2 < (abLo p + 1 : ℝ) := by
    rw [← heq]; simpa only [Int.cast_natCast, hden, Int.cast_add, Int.cast_one] using hbr
  have hrhs : ((-4 * (S : Int) : Int) : ℝ) / ((p : ℝ) - 2) ^ 2 = (-4 : ℝ) / ((p : ℝ) - 2) ^ 2 * (S : ℝ) := by
    push_cast; ring
  rw [hrhs] at hbr'
  exact ⟨hbr'.1, by simpa [abHi] using hbr'.2.le⟩

private lemma delta_bracket (p : ℕ) (hp : 5 ≤ p) :
    (deltaLo p : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 2) ^ 2 * (S : ℝ) ∧
    (p : ℝ) / ((p : ℝ) - 2) ^ 2 * (S : ℝ) ≤ (deltaHi p : ℝ) := by
  have hdp : (0 : ℝ) < ((p : ℝ) - 2) ^ 2 := by
    have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact sq_pos_of_pos (by linarith)
  have hdenN : 0 < (p - 2) ^ 2 := Nat.pow_pos (by omega)
  have h1 : deltaLo p * (p - 2) ^ 2 ≤ p * S := Nat.div_mul_le_self (p * S) ((p - 2) ^ 2)
  have h2 : p * S ≤ deltaHi p * (p - 2) ^ 2 := by
    have hm := Nat.div_add_mod (p * S + (p - 2) ^ 2 - 1) ((p - 2) ^ 2)
    have hlt := Nat.mod_lt (p * S + (p - 2) ^ 2 - 1) hdenN
    unfold deltaHi; rw [mul_comm ((p - 2) ^ 2)] at hm; omega
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hdp]
    have h : ((deltaLo p * (p - 2) ^ 2 : ℕ) : ℝ) ≤ ((p * S : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub (show 2 ≤ p by omega)] at h; exact h
  · rw [div_mul_eq_mul_div, div_le_iff₀ hdp]
    have h : ((p * S : ℕ) : ℝ) ≤ ((deltaHi p * (p - 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub (show 2 ≤ p by omega)] at h; exact h

private lemma wbNat_eq (Q m : ℕ) (hQ : 106 ≤ Q) (hm : m ≤ Q) :
    (wbNat Q m : ℝ) =
      (987 * (Q : ℝ) - 100 * (m : ℝ)) +
      (if 2 * m ≤ Q then 987 * (Q : ℝ) - 200 * (m : ℝ) else 0) +
      (if 3 * m ≤ Q then 2 * (987 * (Q : ℝ) - 300 * (m : ℝ)) else 0) +
      (if 6 * m ≤ Q then 2 * (987 * (Q : ℝ) - 600 * (m : ℝ)) else 0) := by
  unfold wbNat
  push_cast [Nat.cast_sub (show 100 * m ≤ 987 * Q by omega)]
  split_ifs with h2 h3 h6
  · push_cast [Nat.cast_sub (show 200 * m ≤ 987 * Q by omega), Nat.cast_sub (show 300 * m ≤ 987 * Q by omega), Nat.cast_sub (show 600 * m ≤ 987 * Q by omega)]; ring
  · push_cast [Nat.cast_sub (show 200 * m ≤ 987 * Q by omega), Nat.cast_sub (show 300 * m ≤ 987 * Q by omega)]; ring
  · exfalso; omega
  · push_cast [Nat.cast_sub (show 200 * m ≤ 987 * Q by omega)]; ring
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · ring

private lemma wcInt_eq (Q m : ℕ) :
    (wcInt Q m : ℝ) =
      50 * (m : ℝ) -
      (if 2 * m ≤ Q then 100 * (m : ℝ) else 0) -
      (if 3 * m ≤ Q then 150 * (m : ℝ) else 0) +
      (if 6 * m ≤ Q then 300 * (m : ℝ) else 0) := by
  unfold wcInt; split_ifs <;> push_cast <;> ring

private lemma aNeg1_eq (p : ℕ) (hp5 : 5 ≤ p) :
    (if p = 2 then (-1 : ℝ)
     else if p = 3 then -1
     else if (p : ℤ) ∣ (-1 : ℤ) + 2 then (2 : ℝ) / ((p : ℝ) - 2)
     else if (p : ℤ) ∣ (-1 : ℤ) ∨ (p : ℤ) ∣ (-1 : ℤ) + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
     else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2) = (-4 : ℝ) / ((p : ℝ) - 2) ^ 2 := by
  have h1 : ¬ (p : ℤ) ∣ 1 := fun h => by have := Int.le_of_dvd (by decide) h; omega
  have hm1 : ¬ (p : ℤ) ∣ -1 := fun h => by have := Int.le_of_dvd (by decide) (dvd_neg.mp h); omega
  have h3 : ¬ (p : ℤ) ∣ 3 := fun h => by have := Int.le_of_dvd (by decide) h; omega
  simp [show p ≠ 2 by omega, show p ≠ 3 by omega, show (-1 : ℤ) + 2 = 1 by decide,
    show (-1 : ℤ) + 4 = 3 by decide, h1, hm1, h3]

private lemma cN_bound_sound (Q p : ℕ) (hQlo : 106 ≤ Q) (hQhi : Q ≤ 148) (hp : p ∈ p148) (hple : p ≤ Q) :
    let ab (q : ℕ) : ℝ := (-4 : ℝ) / ((q : ℝ) - 2) ^ 2
    let del (q : ℕ) : ℝ := (q : ℝ) / ((q : ℝ) - 2) ^ 2
    let cN_R : ℝ :=
      (wbNat Q p : ℝ) +
      if p = 5 then (if 35 ≤ Q then (wbNat Q 35 : ℝ) * ab 7 else 0) + (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ab 11 else 0) +
             (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ab 13 else 0) + (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ab 17 else 0) +
             (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ab 19 else 0) + (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ab 23 else 0) +
             (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ab 29 else 0)
      else if p = 7 then (if 35 ≤ Q then (wbNat Q 35 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ab 11 else 0) +
             (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ab 13 else 0) + (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ab 17 else 0) +
             (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ab 19 else 0)
      else if p = 11 then (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ab 7 else 0) +
              (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ab 13 else 0)
      else if p = 13 then (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ab 5 else 0) + (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ab 7 else 0) +
              (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ab 11 else 0)
      else if p = 17 then (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ab 5 else 0) + (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ab 7 else 0)
      else if p = 19 then (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ab 5 else 0) + (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ab 7 else 0)
      else if p = 23 then (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ab 5 else 0)
      else if p = 29 then (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ab 5 else 0)
      else 0
    (dNVal Q p : ℝ) ≤ cN_R * del p * (S : ℝ) := by
  intro ab del cN_R
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Spos
  have hp5 := (primes317_ge5 p (p148_spec p hp).1).1
  have hdel := delta_bracket p hp5
  have hwb_nn (m : ℕ) : (0 : ℝ) ≤ (wbNat Q m : ℝ) := by positivity
  have hterm (m q : ℕ) (hq : 5 ≤ q) :
      (if m ≤ Q then (wbNat Q m : ℝ) * ((abLo q : ℝ) / (S : ℝ)) else 0) ≤
      (if m ≤ Q then (wbNat Q m : ℝ) * ab q else 0) := by
    split_ifs
    · apply mul_le_mul_of_nonneg_left _ (hwb_nn m)
      exact (div_le_iff₀ hSR).mpr (ab_bracket q hq).1
    · rfl
  have hcN_nn : (0 : ℝ) ≤ (cNLo Q p : ℝ) := by positivity
  have hcN_val : (cNLo Q p : ℝ) ≤ cN_R * (S : ℝ) := by
    have hnn := cNLo_nonneg_check ⟨Q - 106, by omega⟩ p hp (by dsimp only; omega)
    simp only [show 106 + (Q - 106) = Q by omega] at hnn
    have ht (m q : ℕ) (hq : 5 ≤ q) :
        ((if m ≤ Q then (wbNat Q m : Int) * abLo q else 0 : Int) : ℝ) ≤
        (if m ≤ Q then (wbNat Q m : ℝ) * ab q else 0) * (S : ℝ) := by
      split_ifs
      · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ab_bracket q hq).1 (hwb_nn m)
      · simp
    unfold cNLo
    have htoNat (v : Int) (hv : 0 ≤ v) : (v.toNat : ℝ) = (v : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hv
    by_cases h5 : p = 5
    · subst h5; rw [htoNat _ hnn]; dsimp only [cN_R]; simp only [show (5:ℕ) ≠ 7 by decide, show (5:ℕ) ≠ 11 by decide, show (5:ℕ) ≠ 13 by decide, show (5:ℕ) ≠ 17 by decide, show (5:ℕ) ≠ 19 by decide, show (5:ℕ) ≠ 23 by decide, show (5:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [ht 35 7 (by decide), ht 55 11 (by decide), ht 65 13 (by decide), ht 85 17 (by decide),
                ht 95 19 (by decide), ht 115 23 (by decide), ht 145 29 (by decide)]
    by_cases h7 : p = 7
    · subst h7; rw [htoNat _ hnn]; dsimp only [cN_R]; simp only [show (7:ℕ) ≠ 5 by decide, show (7:ℕ) ≠ 11 by decide, show (7:ℕ) ≠ 13 by decide, show (7:ℕ) ≠ 17 by decide, show (7:ℕ) ≠ 19 by decide, show (7:ℕ) ≠ 23 by decide, show (7:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [ht 35 5 (by decide), ht 77 11 (by decide), ht 91 13 (by decide), ht 119 17 (by decide), ht 133 19 (by decide)]
    by_cases h11 : p = 11
    · subst h11; rw [htoNat _ hnn]; dsimp only [cN_R]; simp only [show (11:ℕ) ≠ 5 by decide, show (11:ℕ) ≠ 7 by decide, show (11:ℕ) ≠ 13 by decide, show (11:ℕ) ≠ 17 by decide, show (11:ℕ) ≠ 19 by decide, show (11:ℕ) ≠ 23 by decide, show (11:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [ht 55 5 (by decide), ht 77 7 (by decide), ht 143 13 (by decide)]
    by_cases h13 : p = 13
    · subst h13; rw [htoNat _ hnn]; dsimp only [cN_R]; simp only [show (13:ℕ) ≠ 5 by decide, show (13:ℕ) ≠ 7 by decide, show (13:ℕ) ≠ 11 by decide, show (13:ℕ) ≠ 17 by decide, show (13:ℕ) ≠ 19 by decide, show (13:ℕ) ≠ 23 by decide, show (13:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [ht 65 5 (by decide), ht 91 7 (by decide), ht 143 11 (by decide)]
    by_cases h17 : p = 17
    · subst h17; rw [htoNat _ hnn]; dsimp only [cN_R]; simp only [show (17:ℕ) ≠ 5 by decide, show (17:ℕ) ≠ 7 by decide, show (17:ℕ) ≠ 11 by decide, show (17:ℕ) ≠ 13 by decide, show (17:ℕ) ≠ 19 by decide, show (17:ℕ) ≠ 23 by decide, show (17:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [ht 85 5 (by decide), ht 119 7 (by decide)]
    by_cases h19 : p = 19
    · subst h19; rw [htoNat _ hnn]; dsimp only [cN_R]; simp only [show (19:ℕ) ≠ 5 by decide, show (19:ℕ) ≠ 7 by decide, show (19:ℕ) ≠ 11 by decide, show (19:ℕ) ≠ 13 by decide, show (19:ℕ) ≠ 17 by decide, show (19:ℕ) ≠ 23 by decide, show (19:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [ht 95 5 (by decide), ht 133 7 (by decide)]
    by_cases h23 : p = 23
    · subst h23; rw [htoNat _ hnn]; dsimp only [cN_R]; simp only [show (23:ℕ) ≠ 5 by decide, show (23:ℕ) ≠ 7 by decide, show (23:ℕ) ≠ 11 by decide, show (23:ℕ) ≠ 13 by decide, show (23:ℕ) ≠ 17 by decide, show (23:ℕ) ≠ 19 by decide, show (23:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [ht 115 5 (by decide)]
    by_cases h29 : p = 29
    · subst h29; rw [htoNat _ hnn]; dsimp only [cN_R]; simp only [show (29:ℕ) ≠ 5 by decide, show (29:ℕ) ≠ 7 by decide, show (29:ℕ) ≠ 11 by decide, show (29:ℕ) ≠ 13 by decide, show (29:ℕ) ≠ 17 by decide, show (29:ℕ) ≠ 19 by decide, show (29:ℕ) ≠ 23 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [ht 145 5 (by decide)]
    · have hgt : p > 29 := by
        have : ∀ q ∈ p148, q ≠ 5 → q ≠ 7 → q ≠ 11 → q ≠ 13 → q ≠ 17 → q ≠ 19 → q ≠ 23 → q ≠ 29 → q > 29 := by
          intro q hq; simp only [p148, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        exact this p hp h5 h7 h11 h13 h17 h19 h23 h29
      rw [htoNat _ hnn]
      simp only [h5, h7, h11, h13, h17, h19, h23, h29]
      dsimp only [cN_R]; simp only [h5, h7, h11, h13, h17, h19, h23, h29, ↓reduceIte, add_zero, Int.cast_mul, Int.cast_natCast]; linarith
  unfold dNVal
  split_ifs with hgt
  · have hm : cN_R = (wbNat Q p : ℝ) := by
      dsimp only [cN_R]; simp only [show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega, show p ≠ 13 by omega, show p ≠ 17 by omega, show p ≠ 19 by omega, show p ≠ 23 by omega, show p ≠ 29 by omega, ↓reduceIte, add_zero]
    rw [hm, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdel.1 (hwb_nn p) |> (by push_cast; exact ·)
  · have hdiv : ((cNLo Q p * deltaLo p) / S : ℕ) * S ≤ cNLo Q p * deltaLo p :=
      Nat.div_mul_le_self _ S
    have hdivR : (((cNLo Q p * deltaLo p) / S : ℕ) : ℝ) * (S : ℝ) ≤ (cNLo Q p : ℝ) * (deltaLo p : ℝ) := by
      exact_mod_cast hdiv
    have hmul : (cNLo Q p : ℝ) * (deltaLo p : ℝ) ≤ (cN_R * (S : ℝ)) * (del p * (S : ℝ)) :=
      mul_le_mul hcN_val hdel.1 (by positivity) (le_trans hcN_nn hcN_val)
    nlinarith

private lemma d2_bound_sound (Q p : ℕ) (hQlo : 106 ≤ Q) (hQhi : Q ≤ 148) (hp : p ∈ p148) (hple : p ≤ Q) :
    let ab (q : ℕ) : ℝ := (-4 : ℝ) / ((q : ℝ) - 2) ^ 2
    let del (q : ℕ) : ℝ := (q : ℝ) / ((q : ℝ) - 2) ^ 2
    let c2_R : ℝ :=
      (wcInt Q p : ℝ) +
      if p = 5 then (if 35 ≤ Q then (wcInt Q 35 : ℝ) * ab 7 else 0) + (if 55 ≤ Q then (wcInt Q 55 : ℝ) * ab 11 else 0) +
             (if 65 ≤ Q then (wcInt Q 65 : ℝ) * ab 13 else 0) + (if 85 ≤ Q then (wcInt Q 85 : ℝ) * ab 17 else 0) +
             (if 95 ≤ Q then (wcInt Q 95 : ℝ) * ab 19 else 0) + (if 115 ≤ Q then (wcInt Q 115 : ℝ) * ab 23 else 0) +
             (if 145 ≤ Q then (wcInt Q 145 : ℝ) * ab 29 else 0)
      else if p = 7 then (if 35 ≤ Q then (wcInt Q 35 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wcInt Q 77 : ℝ) * ab 11 else 0) +
             (if 91 ≤ Q then (wcInt Q 91 : ℝ) * ab 13 else 0) + (if 119 ≤ Q then (wcInt Q 119 : ℝ) * ab 17 else 0) +
             (if 133 ≤ Q then (wcInt Q 133 : ℝ) * ab 19 else 0)
      else if p = 11 then (if 55 ≤ Q then (wcInt Q 55 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wcInt Q 77 : ℝ) * ab 7 else 0) +
              (if 143 ≤ Q then (wcInt Q 143 : ℝ) * ab 13 else 0)
      else if p = 13 then (if 65 ≤ Q then (wcInt Q 65 : ℝ) * ab 5 else 0) + (if 91 ≤ Q then (wcInt Q 91 : ℝ) * ab 7 else 0) +
              (if 143 ≤ Q then (wcInt Q 143 : ℝ) * ab 11 else 0)
      else if p = 17 then (if 85 ≤ Q then (wcInt Q 85 : ℝ) * ab 5 else 0) + (if 119 ≤ Q then (wcInt Q 119 : ℝ) * ab 7 else 0)
      else if p = 19 then (if 95 ≤ Q then (wcInt Q 95 : ℝ) * ab 5 else 0) + (if 133 ≤ Q then (wcInt Q 133 : ℝ) * ab 7 else 0)
      else if p = 23 then (if 115 ≤ Q then (wcInt Q 115 : ℝ) * ab 5 else 0)
      else if p = 29 then (if 145 ≤ Q then (wcInt Q 145 : ℝ) * ab 5 else 0)
      else 0
    (d2PosVal Q p : ℝ) - (d2NegVal Q p : ℝ) ≤ c2_R * del p * (S : ℝ) := by
  intro ab del c2_R
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Spos
  have hp5 := (primes317_ge5 p (p148_spec p hp).1).1
  have hdel := delta_bracket p hp5
  have hdel_nn : 0 ≤ del p := by dsimp [del]; positivity
  have haddW (m q : ℕ) (hq : 5 ≤ q) :
      ((if m ≤ Q then addW (wcInt Q m) q else 0 : Int) : ℝ) ≤
      (if m ≤ Q then (wcInt Q m : ℝ) * ab q else 0) * (S : ℝ) := by
    split_ifs
    · unfold addW
      split_ifs with hw
      · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ab_bracket q hq).1 (by exact_mod_cast hw)
      · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonpos_left (ab_bracket q hq).2 (by exact_mod_cast (le_of_not_ge hw))
    · simp
  have hc2_le : (c2Lo Q p : ℝ) ≤ c2_R * (S : ℝ) := by
    unfold c2Lo
    by_cases h5 : p = 5
    · subst h5; dsimp only [c2_R]; simp only [show (5:ℕ) ≠ 7 by decide, show (5:ℕ) ≠ 11 by decide, show (5:ℕ) ≠ 13 by decide, show (5:ℕ) ≠ 17 by decide, show (5:ℕ) ≠ 19 by decide, show (5:ℕ) ≠ 23 by decide, show (5:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [haddW 35 7 (by decide), haddW 55 11 (by decide), haddW 65 13 (by decide),
                haddW 85 17 (by decide), haddW 95 19 (by decide), haddW 115 23 (by decide), haddW 145 29 (by decide)]
    by_cases h7 : p = 7
    · subst h7; dsimp only [c2_R]; simp only [show (7:ℕ) ≠ 5 by decide, show (7:ℕ) ≠ 11 by decide, show (7:ℕ) ≠ 13 by decide, show (7:ℕ) ≠ 17 by decide, show (7:ℕ) ≠ 19 by decide, show (7:ℕ) ≠ 23 by decide, show (7:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [haddW 35 5 (by decide), haddW 77 11 (by decide), haddW 91 13 (by decide), haddW 119 17 (by decide), haddW 133 19 (by decide)]
    by_cases h11 : p = 11
    · subst h11; dsimp only [c2_R]; simp only [show (11:ℕ) ≠ 5 by decide, show (11:ℕ) ≠ 7 by decide, show (11:ℕ) ≠ 13 by decide, show (11:ℕ) ≠ 17 by decide, show (11:ℕ) ≠ 19 by decide, show (11:ℕ) ≠ 23 by decide, show (11:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [haddW 55 5 (by decide), haddW 77 7 (by decide), haddW 143 13 (by decide)]
    by_cases h13 : p = 13
    · subst h13; dsimp only [c2_R]; simp only [show (13:ℕ) ≠ 5 by decide, show (13:ℕ) ≠ 7 by decide, show (13:ℕ) ≠ 11 by decide, show (13:ℕ) ≠ 17 by decide, show (13:ℕ) ≠ 19 by decide, show (13:ℕ) ≠ 23 by decide, show (13:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [haddW 65 5 (by decide), haddW 91 7 (by decide), haddW 143 11 (by decide)]
    by_cases h17 : p = 17
    · subst h17; dsimp only [c2_R]; simp only [show (17:ℕ) ≠ 5 by decide, show (17:ℕ) ≠ 7 by decide, show (17:ℕ) ≠ 11 by decide, show (17:ℕ) ≠ 13 by decide, show (17:ℕ) ≠ 19 by decide, show (17:ℕ) ≠ 23 by decide, show (17:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [haddW 85 5 (by decide), haddW 119 7 (by decide)]
    by_cases h19 : p = 19
    · subst h19; dsimp only [c2_R]; simp only [show (19:ℕ) ≠ 5 by decide, show (19:ℕ) ≠ 7 by decide, show (19:ℕ) ≠ 11 by decide, show (19:ℕ) ≠ 13 by decide, show (19:ℕ) ≠ 17 by decide, show (19:ℕ) ≠ 23 by decide, show (19:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [haddW 95 5 (by decide), haddW 133 7 (by decide)]
    by_cases h23 : p = 23
    · subst h23; dsimp only [c2_R]; simp only [show (23:ℕ) ≠ 5 by decide, show (23:ℕ) ≠ 7 by decide, show (23:ℕ) ≠ 11 by decide, show (23:ℕ) ≠ 13 by decide, show (23:ℕ) ≠ 17 by decide, show (23:ℕ) ≠ 19 by decide, show (23:ℕ) ≠ 29 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [haddW 115 5 (by decide)]
    by_cases h29 : p = 29
    · subst h29; dsimp only [c2_R]; simp only [show (29:ℕ) ≠ 5 by decide, show (29:ℕ) ≠ 7 by decide, show (29:ℕ) ≠ 11 by decide, show (29:ℕ) ≠ 13 by decide, show (29:ℕ) ≠ 17 by decide, show (29:ℕ) ≠ 19 by decide, show (29:ℕ) ≠ 23 by decide, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul]
      linarith [haddW 145 5 (by decide)]
    · dsimp only [c2_R]; simp only [h5, h7, h11, h13, h17, h19, h23, h29, ↓reduceIte, add_zero, Int.cast_mul, Int.cast_natCast]; linarith
  unfold d2PosVal d2NegVal
  by_cases hgt : p > 29
  · have hm : c2_R = (wcInt Q p : ℝ) := by
      dsimp only [c2_R]; simp only [show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega, show p ≠ 13 by omega, show p ≠ 17 by omega, show p ≠ 19 by omega, show p ≠ 23 by omega, show p ≠ 29 by omega, ↓reduceIte, add_zero]
    simp only [hgt, ↓reduceIte]
    by_cases hw : 0 ≤ wcInt Q p
    · simp only [hw, ↓reduceIte, Nat.cast_zero, sub_zero]
      have hto : ((wcInt Q p).toNat : ℝ) = (wcInt Q p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw
      rw [hm, mul_assoc, Nat.cast_mul, hto]
      exact mul_le_mul_of_nonneg_left hdel.1 (by exact_mod_cast hw)
    · simp only [hw, ↓reduceIte, Nat.cast_zero, zero_sub]
      have hwn : (wcInt Q p : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hw)
      have hto : ((-wcInt Q p).toNat : ℝ) = -(wcInt Q p : ℝ) := by
        have : ((-wcInt Q p).toNat : Int) = -wcInt Q p := Int.toNat_of_nonneg (by omega)
        have := congrArg (fun z : Int => (z : ℝ)) this; push_cast at this; exact this
      rw [hm, mul_assoc, Nat.cast_mul, hto]
      have := mul_le_mul_of_nonpos_left hdel.2 hwn
      linarith
  · simp only [hgt, ↓reduceIte]
    by_cases hw : 0 ≤ c2Lo Q p
    · simp only [hw, ↓reduceIte, Nat.cast_zero, sub_zero]
      have hto : ((c2Lo Q p).toNat : ℝ) = (c2Lo Q p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw
      have hdivR : (((c2Lo Q p).toNat * deltaLo p / S : ℕ) : ℝ) * (S : ℝ) ≤ (c2Lo Q p : ℝ) * (deltaLo p : ℝ) := by
        rw [← hto]; exact_mod_cast Nat.div_mul_le_self ((c2Lo Q p).toNat * deltaLo p) S
      have hmul : (c2Lo Q p : ℝ) * (deltaLo p : ℝ) ≤ (c2_R * (S : ℝ)) * (del p * (S : ℝ)) :=
        mul_le_mul hc2_le hdel.1 (by positivity) (le_trans (by exact_mod_cast hw) hc2_le)
      nlinarith
    · simp only [hw, ↓reduceIte, Nat.cast_zero, zero_sub]
      have hwn : 0 ≤ -c2Lo Q p := by omega
      have hto : ((-c2Lo Q p).toNat : ℝ) = -(c2Lo Q p : ℝ) := by
        have : ((-c2Lo Q p).toNat : Int) = -c2Lo Q p := Int.toNat_of_nonneg hwn
        have := congrArg (fun z : Int => (z : ℝ)) this; push_cast at this; exact this
      have hnat : (-c2Lo Q p).toNat * deltaHi p ≤ ((-c2Lo Q p).toNat * deltaHi p + S - 1) / S * S := by
        have hS : S = 10000000 := rfl
        have hdm := Nat.div_add_mod ((-c2Lo Q p).toNat * deltaHi p + S - 1) S
        have hlt := Nat.mod_lt ((-c2Lo Q p).toNat * deltaHi p + S - 1) Spos
        rw [hS] at hdm hlt ⊢; omega
      have hdivR : -(c2Lo Q p : ℝ) * (deltaHi p : ℝ) ≤ ((((-c2Lo Q p).toNat * deltaHi p + S - 1) / S : ℕ) : ℝ) * (S : ℝ) := by
        have hR : (((-c2Lo Q p).toNat * deltaHi p : ℕ) : ℝ) ≤ ((((-c2Lo Q p).toNat * deltaHi p + S - 1) / S * S : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hR; rw [hto] at hR; linarith
      have hmul : (c2Lo Q p : ℝ) * (deltaHi p : ℝ) ≤ c2_R * (S : ℝ) * (del p * (S : ℝ)) := by
        have h1 : (c2Lo Q p : ℝ) * (del p * (S : ℝ)) ≤ (c2_R * (S : ℝ)) * (del p * (S : ℝ)) :=
          mul_le_mul_of_nonneg_right hc2_le (by positivity)
        have h2 : (c2Lo Q p : ℝ) * (deltaHi p : ℝ) ≤ (c2Lo Q p : ℝ) * (del p * (S : ℝ)) :=
          mul_le_mul_of_nonpos_left hdel.2 (by exact_mod_cast (le_of_not_ge hw))
        exact h2.trans h1
      nlinarith

private lemma dpNVal_sound (Q a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) :
    (dpNVal Q a b : ℝ) ≤ (if a * b ≤ Q then (wbNat Q (a * b) : ℝ) * ((a : ℝ) / ((a : ℝ) - 2) ^ 2) * ((b : ℝ) / ((b : ℝ) - 2) ^ 2) * (S : ℝ) else 0) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Spos
  unfold dpNVal; split_ifs with hle
  · have hdivR : (((wbNat Q (a * b) * deltaLo a * deltaLo b) / S : ℕ) : ℝ) * (S : ℝ) ≤
        (wbNat Q (a * b) : ℝ) * (deltaLo a : ℝ) * (deltaLo b : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (wbNat Q (a * b) * deltaLo a * deltaLo b) S
    have h1 := delta_bracket a ha
    have h2 := delta_bracket b hb
    have hprod : (deltaLo a : ℝ) * (deltaLo b : ℝ) ≤
        ((a : ℝ) / ((a : ℝ) - 2) ^ 2 * (S : ℝ)) * ((b : ℝ) / ((b : ℝ) - 2) ^ 2 * (S : ℝ)) :=
      mul_le_mul h1.1 h2.1 (by positivity) (by
        have haR : (5 : ℝ) ≤ a := by exact_mod_cast ha
        exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) hSR.le)
    have hmul : (wbNat Q (a * b) : ℝ) * ((deltaLo a : ℝ) * (deltaLo b : ℝ)) ≤
        (wbNat Q (a * b) : ℝ) * (((a : ℝ) / ((a : ℝ) - 2) ^ 2 * (S : ℝ)) * ((b : ℝ) / ((b : ℝ) - 2) ^ 2 * (S : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    nlinarith
  · simp

private lemma dp2_sound (Q a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) :
    (dp2PosVal Q a b : ℝ) - (dp2NegVal Q a b : ℝ) ≤
      (if a * b ≤ Q then (wcInt Q (a * b) : ℝ) * ((a : ℝ) / ((a : ℝ) - 2) ^ 2) * ((b : ℝ) / ((b : ℝ) - 2) ^ 2) * (S : ℝ) else 0) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Spos
  unfold dp2PosVal dp2NegVal
  by_cases hle : a * b ≤ Q
  · simp only [hle, ↓reduceIte]
    by_cases hw : 0 ≤ wcInt Q (a * b)
    · simp only [hw, ↓reduceIte, Nat.cast_zero, sub_zero]
      have hto : ((wcInt Q (a * b)).toNat : ℝ) = (wcInt Q (a * b) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw
      have hdivR : ((((wcInt Q (a * b)).toNat * deltaLo a * deltaLo b) / S : ℕ) : ℝ) * (S : ℝ) ≤
          (wcInt Q (a * b) : ℝ) * (deltaLo a : ℝ) * (deltaLo b : ℝ) := by
        rw [← hto]; exact_mod_cast Nat.div_mul_le_self _ S
      have h1 := delta_bracket a ha; have h2 := delta_bracket b hb
      have hpa : (0 : ℝ) ≤ (a : ℝ) / ((a : ℝ) - 2) ^ 2 * (S : ℝ) := by
        have haR : (5 : ℝ) ≤ a := by exact_mod_cast ha
        exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) hSR.le
      have hprod : (deltaLo a : ℝ) * (deltaLo b : ℝ) ≤
          ((a : ℝ) / ((a : ℝ) - 2) ^ 2 * (S : ℝ)) * ((b : ℝ) / ((b : ℝ) - 2) ^ 2 * (S : ℝ)) :=
        mul_le_mul h1.1 h2.1 (by positivity) hpa
      have hmul := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ (wcInt Q (a * b) : ℝ) by exact_mod_cast hw)
      nlinarith
    · simp only [hw, ↓reduceIte, Nat.cast_zero, zero_sub]
      have hwn : 0 ≤ -wcInt Q (a * b) := by omega
      have hto : ((-wcInt Q (a * b)).toNat : ℝ) = -(wcInt Q (a * b) : ℝ) := by
        have : ((-wcInt Q (a * b)).toNat : Int) = -wcInt Q (a * b) := Int.toNat_of_nonneg hwn
        have := congrArg (fun z : Int => (z : ℝ)) this; push_cast at this; exact this
      have hnat : (-wcInt Q (a * b)).toNat * deltaHi a * deltaHi b ≤
          ((-wcInt Q (a * b)).toNat * deltaHi a * deltaHi b + S - 1) / S * S := by
        have hS : S = 10000000 := rfl
        have hm := Nat.div_add_mod ((-wcInt Q (a * b)).toNat * deltaHi a * deltaHi b + S - 1) S
        have hlt := Nat.mod_lt ((-wcInt Q (a * b)).toNat * deltaHi a * deltaHi b + S - 1) Spos
        rw [hS] at hm hlt ⊢; omega
      have hdivR : -(wcInt Q (a * b) : ℝ) * (deltaHi a : ℝ) * (deltaHi b : ℝ) ≤
          ((((-wcInt Q (a * b)).toNat * deltaHi a * deltaHi b + S - 1) / S : ℕ) : ℝ) * (S : ℝ) := by
        have hR : (((-wcInt Q (a * b)).toNat * deltaHi a * deltaHi b : ℕ) : ℝ) ≤
            ((((-wcInt Q (a * b)).toNat * deltaHi a * deltaHi b + S - 1) / S * S : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; rw [hto] at hR; linarith
      have h1 := delta_bracket a ha; have h2 := delta_bracket b hb
      have hpb : (0 : ℝ) ≤ (b : ℝ) / ((b : ℝ) - 2) ^ 2 * (S : ℝ) := by
        have hbR : (5 : ℝ) ≤ b := by exact_mod_cast hb
        exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) hSR.le
      have hprod : ((a : ℝ) / ((a : ℝ) - 2) ^ 2 * (S : ℝ)) * ((b : ℝ) / ((b : ℝ) - 2) ^ 2 * (S : ℝ)) ≤
          (deltaHi a : ℝ) * (deltaHi b : ℝ) :=
        mul_le_mul h1.2 h2.2 hpb (by positivity)
      have hmul := mul_le_mul_of_nonpos_left hprod (show (wcInt Q (a * b) : ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge hw))
      nlinarith
  · simp [hle]

private lemma cBase_sound (Q : ℕ) (hQlo : 106 ≤ Q) (hQhi : Q ≤ 148) :
    let ab (p : ℕ) : ℝ := (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
    let bm (m : ℕ) : ℝ :=
      if m ∈ p148 then ab m
      else if m % 5 = 0 then ab 5 * ab (m / 5)
      else if m % 7 = 0 then ab 7 * ab (m / 7)
      else ab 11 * ab 13
    (cBaseTable.getD (Q - 106) 0 : ℝ) ≤
      (977 * (987 * (Q : ℝ)) / 1000 +
       ((987 * (Q : ℝ) - 200) * 1 + (987 * (Q : ℝ) - 300) * 2 + (987 * (Q : ℝ) - 600) * 2) +
       (100 * (-1) + 150 * (-1) + 300 * 1) * 2 +
       ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q), ((wbNat Q m : ℝ) + 2 * (wcInt Q m : ℝ)) * bm m) * (S : ℝ) := by
  intro ab bm
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Spos
  have hchk := cBase_table_ok ⟨Q - 106, by omega⟩
  simp only [show 106 + (Q - 106) = Q by omega, cBaseCheck, decide_eq_true_eq] at hchk
  let stepFn (a : Int) (m : ℕ) : Int :=
    if m > Q then a else
    let w : Int := (wbNat Q m : Int) + 2 * wcInt Q m
    if m == 5 || m == 7 || m == 11 || m == 13 || (m > 13 && !(m % 5 == 0 || m % 7 == 0 || m % 11 == 0)) then
      a + w * (if 0 ≤ w then abLo m else abHi m)
    else if m % 5 == 0 then
      a + w * (if 0 ≤ w then (abHi 5 * abHi (m / 5)) / (S : Int) else ((abLo 5 * abLo (m / 5)) + (S : Int) - 1) / (S : Int))
    else if m % 7 == 0 then
      a + w * (if 0 ≤ w then (abHi 7 * abHi (m / 7)) / (S : Int) else ((abLo 7 * abLo (m / 7)) + (S : Int) - 1) / (S : Int))
    else
      a + w * (if 0 ≤ w then (abHi 11 * abHi 13) / (S : Int) else ((abLo 11 * abLo 13) + (S : Int) - 1) / (S : Int))
  let initAcc : Int :=
    (977 * (987 * (Q : Int)) * (S : Int)) / 1000
      + ((987 * Q - 200 : Int) * 1 + (987 * Q - 300 : Int) * 2 + (987 * Q - 600 : Int) * 2) * (S : Int)
      + (100 * (-1) + 150 * (-1) + 300 * 1) * (S : Int) * 2
  have hchkR : (cBaseTable.getD (Q - 106) 0 : ℝ) ≤ ((mAll.foldl stepFn initAcc : Int) : ℝ) := by
    exact_mod_cast hchk
  have hpair_ab (a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) (ha_le : a ≤ 148) (hb_le : b ≤ 148) (w : Int) :
      ((w * (if 0 ≤ w then (abHi a * abHi b) / (S : Int) else ((abLo a * abLo b) + (S : Int) - 1) / (S : Int)) : Int) : ℝ) ≤
      (w : ℝ) * (ab a * ab b) * (S : ℝ) := by
    have hha := ab_bracket a ha; have hhb := ab_bracket b hb
    have ha_neg : ab a * (S : ℝ) < 0 := by
      have : (5 : ℝ) ≤ a := by exact_mod_cast ha
      have : (-4 : ℝ) / ((a : ℝ) - 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith : (0 : ℝ) < (a : ℝ) - 2))
      exact mul_neg_of_neg_of_pos this hSR
    have hb_neg : ab b * (S : ℝ) < 0 := by
      have : (5 : ℝ) ≤ b := by exact_mod_cast hb
      have : (-4 : ℝ) / ((b : ℝ) - 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith : (0 : ℝ) < (b : ℝ) - 2))
      exact mul_neg_of_neg_of_pos this hSR
    have hahi_le : (abHi a : ℝ) ≤ 0 := by
      have : abLo a ≤ -1 := by
        unfold abLo; have hd : (0 : Int) < ((a - 2 : Int) ^ 2) := sq_pos_of_pos (by omega : (0 : Int) < (a : Int) - 2)
        exact Int.ediv_le_of_le_mul hd (by
          have : (5 : Int) ≤ a := by omega
          have : (a : Int) ≤ 148 := by omega
          have : (S : Int) = 10000000 := rfl
          nlinarith)
      have : abHi a ≤ 0 := by unfold abHi; omega
      exact_mod_cast this
    have hbhi_le : (abHi b : ℝ) ≤ 0 := by
      have : abLo b ≤ -1 := by
        unfold abLo; have hd : (0 : Int) < ((b - 2 : Int) ^ 2) := sq_pos_of_pos (by omega : (0 : Int) < (b : Int) - 2)
        exact Int.ediv_le_of_le_mul hd (by
          have : (5 : Int) ≤ b := by omega
          have : (b : Int) ≤ 148 := by omega
          have : (S : Int) = 10000000 := rfl
          nlinarith)
      have : abHi b ≤ 0 := by unfold abHi; omega
      exact_mod_cast this
    split_ifs with hw
    · push_cast
      have hdiv := (ediv_bracket (abHi a * abHi b) (S : Int) (show (0 : Int) < (S : Int) by exact_mod_cast Spos)).1
      have hprod : (abHi a : ℝ) * (abHi b : ℝ) ≤ (ab a * (S : ℝ)) * (ab b * (S : ℝ)) := by nlinarith
      have hle : (((abHi a * abHi b) / (S : Int) : Int) : ℝ) ≤ ab a * ab b * (S : ℝ) := by
        rw [show ((abHi a * abHi b : Int) : ℝ) = (abHi a : ℝ) * (abHi b : ℝ) by push_cast; rfl] at hdiv
        have h2 : ((abHi a : ℝ) * (abHi b : ℝ)) / (S : ℝ) ≤ ab a * ab b * (S : ℝ) :=
          (div_le_iff₀ hSR).mpr (by linarith)
        exact hdiv.trans h2
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (by exact_mod_cast hw)
    · push_cast
      have h1 : abLo a * abLo b ≤ ((abLo a * abLo b + (S : Int) - 1) / (S : Int)) * (S : Int) := by
        have hm := Int.mul_ediv_add_emod (abLo a * abLo b + (S : Int) - 1) (S : Int)
        have hlt := Int.emod_lt_of_pos (abLo a * abLo b + (S : Int) - 1) (show (0 : Int) < (S : Int) by exact_mod_cast Spos)
        linarith
      have h1R : (abLo a : ℝ) * (abLo b : ℝ) ≤ (((abLo a * abLo b + (S : Int) - 1) / (S : Int) : Int) : ℝ) * (S : ℝ) := by
        exact_mod_cast h1
      have hprod : (ab a * (S : ℝ)) * (ab b * (S : ℝ)) ≤ (abLo a : ℝ) * (abLo b : ℝ) := by nlinarith
      have hle : ab a * ab b * (S : ℝ) ≤ (((abLo a * abLo b + (S : Int) - 1) / (S : Int) : Int) : ℝ) := by
        nlinarith
      rw [mul_assoc]; exact mul_le_mul_of_nonpos_left hle (by exact_mod_cast (le_of_not_ge hw))
  have hfold : ∀ (ms : List ℕ) (acc : Int), ms.Nodup → (∀ m ∈ ms, m ∈ mAll) →
      ((ms.foldl stepFn acc : Int) : ℝ) ≤
      (acc : ℝ) + ∑ m ∈ ms.toFinset.filter (fun m => m ≤ Q), ((wbNat Q m : ℝ) + 2 * (wcInt Q m : ℝ)) * bm m * (S : ℝ) := by
    intro ms; induction ms with
    | nil => intro acc _ _; simp
    | cons m rest ih =>
      intro acc hnd hsub
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      have hm_all := hsub m (by simp)
      have hsub' : ∀ x ∈ rest, x ∈ mAll := fun x hx => hsub x (List.mem_cons_of_mem m hx)
      simp only [List.foldl_cons]
      by_cases hgt : m > Q
      · have hsf : stepFn acc m = acc := by simp only [stepFn, hgt, ↓reduceIte]
        rw [hsf]
        have hf : (m :: rest).toFinset.filter (fun x => x ≤ Q) = rest.toFinset.filter (fun x => x ≤ Q) := by
          ext x; simp only [Finset.mem_filter, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
          exact ⟨fun ⟨hx, hle⟩ => ⟨hx.resolve_left (by rintro rfl; omega), hle⟩, fun ⟨hx, hle⟩ => ⟨Or.inr hx, hle⟩⟩
        rw [hf]; exact ih acc hnd' hsub'
      · have hle : m ≤ Q := by omega
        have hf : (m :: rest).toFinset.filter (fun x => x ≤ Q) = insert m (rest.toFinset.filter (fun x => x ≤ Q)) := by
          ext x; simp; constructor
          · rintro ⟨rfl | hx, h⟩; exact Or.inl rfl; exact Or.inr ⟨hx, h⟩
          · rintro (rfl | ⟨hx, h⟩); exact ⟨Or.inl rfl, hle⟩; exact ⟨Or.inr hx, h⟩
        rw [hf, Finset.sum_insert (by simp [hnot])]
        set w : Int := (wbNat Q m : Int) + 2 * wcInt Q m
        let deltaM : Int :=
          if m == 5 || m == 7 || m == 11 || m == 13 || (m > 13 && !(m % 5 == 0 || m % 7 == 0 || m % 11 == 0)) then
            w * (if 0 ≤ w then abLo m else abHi m)
          else if m % 5 == 0 then
            w * (if 0 ≤ w then (abHi 5 * abHi (m / 5)) / (S : Int) else ((abLo 5 * abLo (m / 5)) + (S : Int) - 1) / (S : Int))
          else if m % 7 == 0 then
            w * (if 0 ≤ w then (abHi 7 * abHi (m / 7)) / (S : Int) else ((abLo 7 * abLo (m / 7)) + (S : Int) - 1) / (S : Int))
          else
            w * (if 0 ≤ w then (abHi 11 * abHi 13) / (S : Int) else ((abLo 11 * abLo 13) + (S : Int) - 1) / (S : Int))
        have hsf : stepFn acc m = acc + deltaM := by
          simp only [stepFn, hgt, ↓reduceIte, deltaM, w]
          split_ifs <;> rfl
        have hstep : (deltaM : ℝ) ≤ ((wbNat Q m : ℝ) + 2 * (wcInt Q m : ℝ)) * bm m * (S : ℝ) := by
          have hw_eq : (w : ℝ) = (wbNat Q m : ℝ) + 2 * (wcInt Q m : ℝ) := by push_cast [w]; ring
          dsimp only [deltaM]
          rcases mAll_classify m hm_all with hp | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | rfl
          · have hc : (m == 5 || m == 7 || m == 11 || m == 13 || (m > 13 && !(m % 5 == 0 || m % 7 == 0 || m % 11 == 0))) = true :=
              (by decide : ∀ x ∈ p148, (x == 5 || x == 7 || x == 11 || x == 13 || (x > 13 && !(x % 5 == 0 || x % 7 == 0 || x % 11 == 0))) = true) m hp
            rw [if_pos hc]; simp only [bm, hp, if_true, ← hw_eq, mul_assoc]
            have hp5 := (primes317_ge5 m (p148_spec m hp).1).1
            split_ifs with hw
            · push_cast; exact mul_le_mul_of_nonneg_left (ab_bracket m hp5).1 (by exact_mod_cast hw)
            · push_cast; exact mul_le_mul_of_nonpos_left (ab_bracket m hp5).2 (by exact_mod_cast (le_of_not_ge hw))
          · have hc : (5 * p == 5 || 5 * p == 7 || 5 * p == 11 || 5 * p == 13 || (5 * p > 13 && !(5 * p % 5 == 0 || 5 * p % 7 == 0 || 5 * p % 11 == 0))) = false :=
              (by decide : ∀ q ∈ p5List, (5 * q == 5 || 5 * q == 7 || 5 * q == 11 || 5 * q == 13 || (5 * q > 13 && !(5 * q % 5 == 0 || 5 * q % 7 == 0 || 5 * q % 11 == 0))) = false) p hp
            have hnp : 5 * p ∉ p148 := (by decide : ∀ q ∈ p5List, 5 * q ∉ p148) p hp
            rw [if_neg (by rw [hc]; decide), if_pos (by simp), show 5 * p / 5 = p by omega]
            simp only [bm, hnp, if_false, show 5 * p % 5 = 0 by omega, if_true, show 5 * p / 5 = p by omega, ← hw_eq]
            exact hpair_ab 5 p (by decide) (primes317_ge5 p (p148_spec p (p5List_spec p hp).1).1).1 (by decide) (p148_spec p (p5List_spec p hp).1).2 w
          · have hc : (7 * p == 5 || 7 * p == 7 || 7 * p == 11 || 7 * p == 13 || (7 * p > 13 && !(7 * p % 5 == 0 || 7 * p % 7 == 0 || 7 * p % 11 == 0))) = false :=
              (by decide : ∀ q ∈ p7List, (7 * q == 5 || 7 * q == 7 || 7 * q == 11 || 7 * q == 13 || (7 * q > 13 && !(7 * q % 5 == 0 || 7 * q % 7 == 0 || 7 * q % 11 == 0))) = false) p hp
            have hn5 : (7 * p % 5 == 0) = false := (by decide : ∀ q ∈ p7List, (7 * q % 5 == 0) = false) p hp
            have hnp : 7 * p ∉ p148 := (by decide : ∀ q ∈ p7List, 7 * q ∉ p148) p hp
            rw [if_neg (by rw [hc]; decide), if_neg (by rw [hn5]; decide), if_pos (by simp), show 7 * p / 7 = p by omega]
            simp only [bm, hnp, if_false, show ¬ 7 * p % 5 = 0 by simpa using hn5, show 7 * p % 7 = 0 by omega, if_true, show 7 * p / 7 = p by omega, ← hw_eq]
            exact hpair_ab 7 p (by decide) (primes317_ge5 p (p148_spec p (p7List_spec p hp).1).1).1 (by decide) (p148_spec p (p7List_spec p hp).1).2 w
          · have hc : (143 == 5 || 143 == 7 || 143 == 11 || 143 == 13 || (decide (143 > 13) && !(143 % 5 == 0 || 143 % 7 == 0 || 143 % 11 == 0))) = false := by decide
            simp only [bm, show (143 : ℕ) ∉ p148 by decide, if_false, show ¬ (143 : ℕ) % 5 = 0 by decide,
              show (143 % 5 == 0) = false by decide, hc, Bool.false_eq_true, ↓reduceIte, ← hw_eq]
            exact hpair_ab 11 13 (by decide) (by decide) (by decide) (by decide) w
        rw [hsf]
        have hrec := ih (acc + deltaM) hnd' hsub'
        rw [Int.cast_add] at hrec
        linarith [hrec, hstep]
  have hf := hfold mAll initAcc mAll_nodup (fun _ hx => hx)
  have hdiv := (ediv_bracket (977 * (987 * (Q : Int)) * (S : Int)) 1000 (by decide)).1
  have hrhs_le : (initAcc : ℝ) +
      ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q), ((wbNat Q m : ℝ) + 2 * (wcInt Q m : ℝ)) * bm m * (S : ℝ) ≤
      (977 * (987 * (Q : ℝ)) / 1000 +
       ((987 * (Q : ℝ) - 200) * 1 + (987 * (Q : ℝ) - 300) * 2 + (987 * (Q : ℝ) - 600) * 2) +
       (100 * (-1) + 150 * (-1) + 300 * 1) * 2 +
       ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q), ((wbNat Q m : ℝ) + 2 * (wcInt Q m : ℝ)) * bm m) * (S : ℝ) := by
    dsimp only [initAcc]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at hdiv ⊢
    simp only [add_mul, Finset.sum_mul]
    linarith
  exact le_trans hchkR (le_trans hf hrhs_le)

private lemma cross_expand (a1 b1 a2 b2 : ℝ) :
    (a1 + b1) * (a2 + b2) = a1 * a2 + a2 * b1 + a1 * b2 + b1 * b2 := by ring

private lemma hk_nat_eq (a b p : ℕ) (hp : p.Prime) :
    (if Nat.gcd a p == 1 then (if Nat.gcd b p == 1 then 0 else 1) else 2) =
    (if p ∣ a then 2 else if p ∣ b then 1 else 0) := by
  by_cases ha : p ∣ a
  · have hne : (Nat.gcd a p == 1) = false :=
      beq_eq_false_iff_ne.mpr (mt (gcd_prime_eq_one_iff_not_dvd hp).mp (not_not.mpr ha))
    rw [if_pos ha, hne]; rfl
  · have hea : (Nat.gcd a p == 1) = true :=
      beq_iff_eq.mpr ((gcd_prime_eq_one_iff_not_dvd hp).mpr ha)
    rw [if_neg ha, hea, if_pos rfl]
    by_cases hb : p ∣ b
    · have hne : (Nat.gcd b p == 1) = false :=
        beq_eq_false_iff_ne.mpr (mt (gcd_prime_eq_one_iff_not_dvd hp).mp (not_not.mpr hb))
      rw [if_pos hb, hne]; rfl
    · have heb : (Nat.gcd b p == 1) = true :=
        beq_iff_eq.mpr ((gcd_prime_eq_one_iff_not_dvd hp).mpr hb)
      rw [if_neg hb, heb, if_pos rfl]

private lemma if_both_zero (x y z : ℕ) (h : x = 0 → y = 0 → z = 0) :
    (if x == 0 && y == 0 then 0 else z) = z := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · simp [hx, hy, h hx hy]
    · simp [hx, hy]
  · simp [hx]

private lemma if_one_zero (x z : ℕ) (h : x = 0 → z = 0) :
    (if x == 0 then 0 else z) = z := by
  by_cases hx : x = 0
  · simp [hx, h hx]
  · simp [hx]

private lemma addCrossPos_eq (Q gm ge hm he : ℕ) :
    addCrossPos Q gm ge hm he =
      let k (p : ℕ) := if Nat.gcd gm p == 1 then (if Nat.gcd ge p == 1 then 0 else 1) else 2
      let l (p : ℕ) := if Nat.gcd hm p == 1 then (if Nat.gcd he p == 1 then 0 else 1) else 2
      ((k 5 * k 7 * dpNVal Q 5 7 + l 5 * l 7 * dp2PosVal Q 5 7) +
       (k 5 * k 11 * dpNVal Q 5 11 + l 5 * l 11 * dp2PosVal Q 5 11) +
       (k 5 * k 13 * dpNVal Q 5 13 + l 5 * l 13 * dp2PosVal Q 5 13) +
       (k 5 * k 17 * dpNVal Q 5 17 + l 5 * l 17 * dp2PosVal Q 5 17) +
       (k 5 * k 19 * dpNVal Q 5 19 + l 5 * l 19 * dp2PosVal Q 5 19) +
       (k 5 * k 23 * dpNVal Q 5 23 + l 5 * l 23 * dp2PosVal Q 5 23) +
       (k 5 * k 29 * dpNVal Q 5 29 + l 5 * l 29 * dp2PosVal Q 5 29)) +
      ((k 7 * k 11 * dpNVal Q 7 11 + l 7 * l 11 * dp2PosVal Q 7 11) +
       (k 7 * k 13 * dpNVal Q 7 13 + l 7 * l 13 * dp2PosVal Q 7 13) +
       (k 7 * k 17 * dpNVal Q 7 17 + l 7 * l 17 * dp2PosVal Q 7 17) +
       (k 7 * k 19 * dpNVal Q 7 19 + l 7 * l 19 * dp2PosVal Q 7 19)) +
      (k 11 * k 13 * dpNVal Q 11 13 + l 11 * l 13 * dp2PosVal Q 11 13) := by
  unfold addCrossPos
  dsimp only
  congr 1; congr 1
  · exact if_both_zero _ _ _ (fun h1 h2 => by rw [h1, h2]; simp)
  · exact if_both_zero _ _ _ (fun h1 h2 => by rw [h1, h2]; simp)

private lemma addCrossNeg_eq (Q hm he : ℕ) :
    addCrossNeg Q hm he =
      let l (p : ℕ) := if Nat.gcd hm p == 1 then (if Nat.gcd he p == 1 then 0 else 1) else 2
      (l 5 * l 7 * dp2NegVal Q 5 7 + l 5 * l 11 * dp2NegVal Q 5 11 +
       l 5 * l 13 * dp2NegVal Q 5 13 + l 5 * l 17 * dp2NegVal Q 5 17 +
       l 5 * l 19 * dp2NegVal Q 5 19 + l 5 * l 23 * dp2NegVal Q 5 23 +
       l 5 * l 29 * dp2NegVal Q 5 29) +
      (l 7 * l 11 * dp2NegVal Q 7 11 + l 7 * l 13 * dp2NegVal Q 7 13 +
       l 7 * l 17 * dp2NegVal Q 7 17 + l 7 * l 19 * dp2NegVal Q 7 19) +
      l 11 * l 13 * dp2NegVal Q 11 13 := by
  unfold addCrossNeg
  dsimp only
  congr 1; congr 1
  · exact if_one_zero _ _ (fun h1 => by rw [h1]; simp)
  · exact if_one_zero _ _ (fun h1 => by rw [h1]; simp)

set_option maxHeartbeats 1200000 in
theorem main : OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro N hNlo hNhi hNmod
  dsimp only
  set Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
  set aLocal : ℕ → ℝ := fun p =>
    if p = 2 then 1 else if p = 3 then 2
    else if p ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
    else if p ∣ N ∨ p ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
    else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
  set A : ℕ → ℝ := fun q => if Squarefree q then ∏ p ∈ q.primeFactors, aLocal p else 0
  set S317 : Finset ℕ :=
    ((range 318).filter Nat.Prime) ∪ N.primeFactors ∪ (N + 2).primeFactors ∪ (N + 4).primeFactors
  set F_up : ℝ := ∏ p ∈ S317, (1 + aLocal p)
  set aLocalGen : ℤ → ℕ → ℝ := fun M p =>
    if p = 2 then (if (2 : ℤ) ∣ M then 1 else -1)
    else if p = 3 then (if (3 : ℤ) ∣ M - 1 then 2 else -1)
    else if (p : ℤ) ∣ M + 2 then (2 : ℝ) / ((p : ℝ) - 2)
    else if (p : ℤ) ∣ M ∨ (p : ℤ) ∣ M + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
    else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
  set AGen : ℤ → ℕ → ℝ := fun M q => if Squarefree q then ∏ p ∈ q.primeFactors, aLocalGen M p else 0
  set tailApprox : ℝ :=
    ∑ q ∈ Icc 2 Q,
      ((200 * (q : ℝ)) / (987 * (Q : ℝ))) *
        ((1 / 2 : ℝ) * AGen (N : ℤ) q - (1 / 4 : ℝ) * AGen (-1 : ℤ) q -
          (1 / 4 : ℝ) * AGen (2 * (N : ℤ) + 1) q)
  obtain ⟨hQlo, hQhi, hNloQ, hNhiQ⟩ := Q_bracket N hNlo hNhi
  have hchk := chkNQ_of_range N Q hNlo hNhi hNmod hQlo hQhi hNloQ hNhiQ
  unfold chkNQ at hchk
  simp only [decide_eq_true_eq] at hchk
  set gm := Nat.gcd (N + 2) P317
  set g0 := Nat.gcd N P317
  set g4 := Nat.gcd (N + 4) P317
  set ge := g0 * g4
  set hm := Nat.gcd (2 * N + 3) P148
  set he := Nat.gcd ((2 * N + 1) * (2 * N + 5)) P148
  set lhsC : ℕ := ((51324 * Q + 2961000) + 99) / 100
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Spos
  have hDpos : (0 : ℝ) < 987 * (Q : ℝ) := by exact_mod_cast (show 0 < 987 * Q by omega)
  -- Step 1: Divisibility bridges
  have hmid_iff (p : ℕ) (hp : p ∈ primes317) : p ∣ gm ↔ p ∣ N + 2 := prime_dvd_gcd_P317_iff hp
  have hend_iff (p : ℕ) (hp : p ∈ primes317) : p ∣ ge ↔ p ∣ N ∨ p ∣ N + 4 := by
    have hpP := (primes317_ge5 p hp).2.2
    rw [show ge = g0 * g4 from rfl, hpP.dvd_mul, prime_dvd_gcd_P317_iff hp, prime_dvd_gcd_P317_iff hp]
  have h2mid_iff (p : ℕ) (hp : p ∈ p148) : p ∣ hm ↔ (p : ℤ) ∣ (2 * (N : ℤ) + 1) + 2 := by
    rw [prime_dvd_gcd_P148_iff hp]
    exact ⟨fun h => by exact_mod_cast (show p ∣ 2 * N + 3 by exact h),
           fun h => by have : (p : ℤ) ∣ ((2 * N + 3 : ℕ) : ℤ) := by push_cast; rwa [show (2 : ℤ) * ↑N + 3 = (2 * ↑N + 1) + 2 by ring]
                       exact Int.ofNat_dvd.mp this⟩
  have h2end_iff (p : ℕ) (hp : p ∈ p148) : p ∣ he ↔ (p : ℤ) ∣ (2 * (N : ℤ) + 1) ∨ (p : ℤ) ∣ (2 * (N : ℤ) + 1) + 4 := by
    have hpP := (primes317_ge5 p (p148_spec p hp).1).2.2
    rw [prime_dvd_gcd_P148_iff hp, hpP.dvd_mul]
    constructor
    · rintro (h | h)
      · left; exact_mod_cast h
      · right; exact_mod_cast (show p ∣ 2 * N + 5 by exact h)
    · rintro (h | h)
      · left; exact_mod_cast h
      · right; have : (p : ℤ) ∣ ((2 * N + 5 : ℕ) : ℤ) := by push_cast; rwa [show (2 : ℤ) * ↑N + 5 = (2 * ↑N + 1) + 4 by ring]
        exact Int.ofNat_dvd.mp this
  -- Step 2: Upper bound F_up * S <= f5
  have hF0_bound : 6 * (∏ p ∈ primes317.toFinset, ((p : ℝ) * ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2)) * (S : ℝ) ≤ (f0Hi : ℝ) := by
    have hgo : ∀ (ps : List ℕ) (acc : ℕ) (x : ℝ),
        ps.Nodup → (∀ p ∈ ps, 5 ≤ p) → 0 ≤ x → x * (S : ℝ) ≤ (acc : ℝ) →
        x * (∏ p ∈ ps.toFinset, ((p : ℝ) * ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2)) * (S : ℝ) ≤ (goF0 ps acc : ℝ) := by
      intro ps; induction ps with
      | nil => intro acc x _ _ _ h; simpa [goF0] using h
      | cons p rest ih =>
        intro acc x hnd h5 hx h
        obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hnd
        have hp5 := h5 p (by simp); have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        have hdenN : 0 < (p - 2) ^ 2 := Nat.pow_pos (by omega)
        have hnat : acc * (p * (p - 4)) ≤ ((acc * (p * (p - 4)) + (p - 2) ^ 2 - 1) / (p - 2) ^ 2) * (p - 2) ^ 2 := by
          have hm := Nat.div_add_mod (acc * (p * (p - 4)) + (p - 2) ^ 2 - 1) ((p - 2) ^ 2)
          have hlt := Nat.mod_lt (acc * (p * (p - 4)) + (p - 2) ^ 2 - 1) hdenN
          rw [mul_comm ((p - 2) ^ 2)] at hm; omega
        have hcast : (acc : ℝ) * ((p : ℝ) * ((p : ℝ) - 4)) ≤
            (((acc * (p * (p - 4)) + (p - 2) ^ 2 - 1) / (p - 2) ^ 2 : ℕ) : ℝ) * ((p : ℝ) - 2) ^ 2 := by
          have hR : ((acc * (p * (p - 4)) : ℕ) : ℝ) ≤ (((acc * (p * (p - 4)) + (p - 2) ^ 2 - 1) / (p - 2) ^ 2 * (p - 2) ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast [Nat.cast_sub (show 4 ≤ p by omega), Nat.cast_sub (show 2 ≤ p by omega)] at hR; exact hR
        have hstep : (x * ((p : ℝ) * ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2)) * (S : ℝ) ≤
            (((acc * (p * (p - 4)) + (p - 2) ^ 2 - 1) / (p - 2) ^ 2 : ℕ) : ℝ) := by
          rw [show (x * ((p : ℝ) * ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2)) * (S : ℝ) =
              (x * (S : ℝ) * ((p : ℝ) * ((p : ℝ) - 4))) / ((p : ℝ) - 2) ^ 2 by ring,
            div_le_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 2))]
          exact (mul_le_mul_of_nonneg_right h (mul_nonneg (by linarith) (by linarith))).trans hcast
        have hrec := ih _ _ hnd' (fun q hq => h5 q (by simp [hq]))
          (mul_nonneg hx (div_nonneg (by nlinarith) (by positivity))) hstep
        simp only [List.toFinset_cons] at hrec ⊢
        rw [Finset.prod_insert (by simp [hn])]
        simpa [goF0, mul_assoc] using hrec
    have h := hgo primes317 (6 * S) 6 primes317_nodup (fun p hp => (primes317_ge5 p hp).1) (by norm_num) (by push_cast; rfl)
    rwa [f0_check] at h
  have hmid_nn : 0 ≤ ∏ p ∈ primes317.toFinset, (if p ∣ gm then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1) :=
    Finset.prod_nonneg fun p hp => by
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (primes317_ge5 p (List.mem_toFinset.mp hp)).1
      split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have hend_nn : 0 ≤ ∏ p ∈ primes317.toFinset, (if p ∣ ge then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) :=
    Finset.prod_nonneg fun p hp => by
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (primes317_ge5 p (List.mem_toFinset.mp hp)).1
      split_ifs; exact div_nonneg (by linarith) (by linarith); norm_num
  have hF0_nn : 0 ≤ 6 * ∏ p ∈ primes317.toFinset, ((p : ℝ) * ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2) :=
    mul_nonneg (by norm_num) (Finset.prod_nonneg fun p hp => by
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (primes317_ge5 p (List.mem_toFinset.mp hp)).1
      exact div_nonneg (by nlinarith) (by positivity))
  have hf1_le := mulMid_sound gm f0Hi _ hF0_nn hF0_bound
  have hf2_le := mulEnd_sound ge (mulMid gm f0Hi) _ (mul_nonneg hF0_nn hmid_nn) hf1_le
  have hfm := fm_big_check
  have hf3_le := chkBig_sound N (N + 2) gm _ fmBig1 fmBig2 (by omega) (by omega) rfl true (by simp)
    (by simpa using hfm.1) (by simpa using hfm.2.1) _ (mul_nonneg (mul_nonneg hF0_nn hmid_nn) hend_nn) hf2_le
  have hnn_b (m : ℕ) : 0 ≤ ∏ p ∈ m.primeFactors.filter (fun p => 317 < p), (1 + aLocal p) :=
    Finset.prod_nonneg fun p hp => by
      have hp331 : 331 ≤ p := by
        simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
        by_contra hlt; exact no_prime_318_330 p (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hp.1.1
      have hpR : (331 : ℝ) ≤ p := by exact_mod_cast hp331
      simp only [aLocal, show p ≠ 2 by omega, show p ≠ 3 by omega, if_false]
      have hpm2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      split_ifs
      · exact add_nonneg zero_le_one (div_nonneg (by norm_num) hpm2.le)
      · have : 0 ≤ ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2 := div_nonneg (by linarith) (sq_nonneg _); linarith
      · have h4 : (4 : ℝ) / ((p : ℝ) - 2) ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hpm2)]; nlinarith
        rw [neg_div]; linarith
  have hf4_le := chkBig_sound N N g0 _ feBig1 feBig2 (by omega) (by omega) rfl false (by simp)
    (by simpa using hfm.2.2.1) (by simpa using hfm.2.2.2) _
    (mul_nonneg (mul_nonneg (mul_nonneg hF0_nn hmid_nn) hend_nn) (hnn_b (N + 2))) hf3_le
  have hf5_le := chkBig_sound N (N + 4) g4 _ feBig1 feBig2 (by omega) (by omega) rfl false (by simp)
    (by simpa using hfm.2.2.1) (by simpa using hfm.2.2.2) _
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hF0_nn hmid_nn) hend_nn) (hnn_b (N + 2))) (hnn_b N)) hf4_le
  have hF_eq : F_up =
      6 * (∏ p ∈ primes317.toFinset, ((p : ℝ) * ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2)) *
      (∏ p ∈ primes317.toFinset, (if p ∣ gm then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) *
      (∏ p ∈ primes317.toFinset, (if p ∣ ge then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) *
      (∏ p ∈ (N + 2).primeFactors.filter (fun p => 317 < p), (1 + aLocal p)) *
      (∏ p ∈ N.primeFactors.filter (fun p => 317 < p), (1 + aLocal p)) *
      (∏ p ∈ (N + 4).primeFactors.filter (fun p => 317 < p), (1 + aLocal p)) := by
    let baseS := ({2, 3} : Finset ℕ) ∪ primes317.toFinset
    let b0 := N.primeFactors.filter (fun p => 317 < p)
    let b2 := (N + 2).primeFactors.filter (fun p => 317 < p)
    let b4 := (N + 4).primeFactors.filter (fun p => 317 < p)
    have hbase_eq : S317 = baseS ∪ b0 ∪ b2 ∪ b4 := by
      ext p; simp only [S317, baseS, b0, b2, b4, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
      constructor
      · intro hp; by_cases hle : p ≤ 317
        · left; left; left
          have hpP : p.Prime := by
            rcases hp with ((⟨_, h⟩ | h) | h) | h
            · exact h
            · exact (Nat.mem_primeFactors.mp h).1
            · exact (Nat.mem_primeFactors.mp h).1
            · exact (Nat.mem_primeFactors.mp h).1
          by_cases h2 : p = 2
          · exact Or.inl (Or.inl h2)
          by_cases h3 : p = 3
          · exact Or.inl (Or.inr h3)
          have h4 : p ≠ 4 := fun h => by subst h; norm_num at hpP
          right; rw [← List.mem_toFinset, ← pSet317_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by have := hpP.two_le; omega, hpP⟩⟩
        · have hgt : 317 < p := by omega
          rcases hp with ((⟨h1, _⟩ | h0) | h2) | h4
          · omega
          · exact Or.inl (Or.inl (Or.inr ⟨h0, hgt⟩))
          · exact Or.inl (Or.inr ⟨h2, hgt⟩)
          · exact Or.inr ⟨h4, hgt⟩
      · rintro (((((rfl | rfl) | hp) | h0) | h2) | h4)
        · exact Or.inl (Or.inl (Or.inl ⟨by omega, by decide⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨by omega, by decide⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨by have := (primes317_ge5 p hp).2.1; omega, (primes317_ge5 p hp).2.2⟩))
        · exact Or.inl (Or.inl (Or.inr h0.1))
        · exact Or.inl (Or.inr h2.1)
        · exact Or.inr h4.1
    have hd_23 : Disjoint ({2, 3} : Finset ℕ) primes317.toFinset := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (primes317_ge5 p (List.mem_toFinset.mp h2)).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1; rcases h1 with rfl | rfl <;> omega
    have hd_b0 : Disjoint baseS b0 := by
      rw [Finset.disjoint_left]; intro p h1 h2; have := (Finset.mem_filter.mp h2).2
      simp only [baseS, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at h1
      rcases h1 with (rfl | rfl) | hp <;> [omega; omega; (have := (primes317_ge5 p hp).2.1; omega)]
    have hd_b2 : Disjoint (baseS ∪ b0) b2 := by
      rw [Finset.disjoint_left]; intro p h1 h2; have hgt := (Finset.mem_filter.mp h2).2
      have hd2 := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h2).1).2.1
      simp only [Finset.mem_union, baseS, b0, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, List.mem_toFinset] at h1
      rcases h1 with ((rfl | rfl) | hp) | h0
      · omega
      · omega
      · have := (primes317_ge5 p hp).2.1; omega
      · have hd0 := (Nat.mem_primeFactors.mp h0.1).2.1
        have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right hd0).mp hd2); omega
    have hd_b4 : Disjoint (baseS ∪ b0 ∪ b2) b4 := by
      rw [Finset.disjoint_left]; intro p h1 h2; have hgt := (Finset.mem_filter.mp h2).2
      have hd4 := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h2).1).2.1
      simp only [Finset.mem_union, baseS, b0, b2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, List.mem_toFinset] at h1
      rcases h1 with (((rfl | rfl) | hp) | h0) | h2'
      · omega
      · omega
      · have := (primes317_ge5 p hp).2.1; omega
      · have hd0 := (Nat.mem_primeFactors.mp h0.1).2.1
        have h4 : p ∣ 4 := (Nat.dvd_add_right hd0).mp hd4
        have := Nat.le_of_dvd (by decide : 0 < 4) h4; omega
      · have hd2 := (Nat.mem_primeFactors.mp h2'.1).2.1
        have h2 : p ∣ 2 := (Nat.dvd_add_right hd2).mp (by rwa [show N + 4 = N + 2 + 2 by omega] at hd4)
        have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    have hfac : ∏ p ∈ primes317.toFinset, (1 + aLocal p) =
        (∏ p ∈ primes317.toFinset, ((p : ℝ) * ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2)) *
        (∏ p ∈ primes317.toFinset, (if p ∣ gm then ((p : ℝ) - 2) / ((p : ℝ) - 4) else 1)) *
        (∏ p ∈ primes317.toFinset, (if p ∣ ge then ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro p hp
      have hm := List.mem_toFinset.mp hp
      have hp5 := (primes317_ge5 p hm).1
      have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      have hd2 : (p : ℝ) - 2 ≠ 0 := by linarith
      have hd4 : (p : ℝ) - 4 ≠ 0 := by linarith
      simp only [aLocal, show p ≠ 2 by omega, show p ≠ 3 by omega, if_false, hmid_iff p hm, hend_iff p hm]
      by_cases h1 : p ∣ N + 2
      · have h2 : ¬ (p ∣ N ∨ p ∣ N + 4) := by
          rintro (ha | ha)
          · have h2 : p ∣ 2 := (Nat.dvd_add_right ha).mp h1
            have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
          · have h2 : p ∣ 2 := (Nat.dvd_add_right h1).mp (by rwa [show N + 4 = N + 2 + 2 by omega] at ha)
            have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
        simp only [if_pos h1, if_neg h2]; field_simp [hd2, hd4]; ring
      · simp only [if_neg h1]
        by_cases h2 : p ∣ N ∨ p ∣ N + 4
        · simp only [if_pos h2]; field_simp [hd2, hd4]; ring
        · simp only [if_neg h2]; field_simp [hd2, hd4]; ring
    show ∏ p ∈ S317, (1 + aLocal p) = _
    rw [hbase_eq, Finset.prod_union hd_b4, Finset.prod_union hd_b2, Finset.prod_union hd_b0,
        show baseS = ({2, 3} : Finset ℕ) ∪ primes317.toFinset from rfl, Finset.prod_union hd_23,
        Finset.prod_pair (by decide), show (1 + aLocal 2) * (1 + aLocal 3) = 6 by norm_num [aLocal], hfac]
    ring
  have hF_le_f5 : F_up * (S : ℝ) ≤ (chkBig (N + 4) g4 (chkBig N g0 (chkBig (N + 2) gm (mulEnd ge (mulMid gm f0Hi)) fmBig1 fmBig2) feBig1 feBig2) feBig1 feBig2 : ℝ) := by
    rwa [hF_eq]
  -- Step 3: Lower bound pos - neg <= (987 * Q) * RHS * S
  have hN_eq : ∀ q : ℕ, AGen (N : ℤ) q = A q := fun q => by
    simp only [AGen, A]; split_ifs with hsq
    · apply Finset.prod_congr rfl; intro p _
      simp only [aLocalGen, aLocal]
      by_cases h2 : p = 2; · subst h2; simp [show (2 : ℤ) ∣ (N : ℤ) by omega]
      by_cases h3 : p = 3; · subst h3; simp [show (3 : ℤ) ∣ (N : ℤ) - 1 by omega]
      simp only [h2, h3, if_false]
      have hm : ((p : ℤ) ∣ (N : ℤ) + 2) ↔ p ∣ N + 2 := ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
      have h0 : ((p : ℤ) ∣ (N : ℤ)) ↔ p ∣ N := ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
      have h4 : ((p : ℤ) ∣ (N : ℤ) + 4) ↔ p ∣ N + 4 := ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
      by_cases h1 : p ∣ N + 2; · rw [if_pos (hm.mpr h1), if_pos h1]
      · rw [if_neg (mt hm.mp h1), if_neg h1]
        by_cases h04 : p ∣ N ∨ p ∣ N + 4
        · rw [if_pos (h04.imp h0.mpr h4.mpr), if_pos h04]
        · rw [if_neg (fun h => h04 (h.imp h0.mp h4.mp)), if_neg h04]
    · rfl
  have h2N2 : ¬ (2 : ℤ) ∣ 2 * (N : ℤ) + 1 := by omega
  have h2N3 : ¬ (3 : ℤ) ∣ 2 * (N : ℤ) + 1 - 1 := by omega
  have hRHS_eq :
      (987 * (Q : ℝ)) * ((∑ q ∈ Icc 1 Q, A q) - (tailApprox + 23 / 1000)) =
        977 * (987 * (Q : ℝ)) / 1000 +
        (∑ q ∈ (Icc 2 Q).filter Squarefree, (987 * (Q : ℝ) - 100 * (q : ℝ)) * (∏ p ∈ q.primeFactors, aLocal p)) +
        (∑ q ∈ (Icc 2 Q).filter Squarefree, (50 * (q : ℝ)) * (∏ p ∈ q.primeFactors, aLocalGen (2 * N + 1) p)) +
        (∑ q ∈ (Icc 2 Q).filter Squarefree, (50 * (q : ℝ)) * (∏ p ∈ q.primeFactors, aLocalGen (-1) p)) := by
    have hsplit : ∑ q ∈ Icc 1 Q, A q = 1 + ∑ q ∈ Icc 2 Q, A q := by
      have : Icc 1 Q = insert 1 (Icc 2 Q) := by ext q; simp; omega
      rw [this, Finset.sum_insert (by simp), show A 1 = 1 by simp [A]]
    rw [hsplit]; dsimp only [tailApprox]
    rw [show (∑ q ∈ Icc 2 Q, (200 * (q : ℝ)) / (987 * (Q : ℝ)) *
          ((1 / 2 : ℝ) * AGen (N : ℤ) q - (1 / 4 : ℝ) * AGen (-1 : ℤ) q - (1 / 4 : ℝ) * AGen (2 * (N : ℤ) + 1) q)) =
        ∑ q ∈ Icc 2 Q, ((100 * (q : ℝ)) / (987 * (Q : ℝ)) * A q -
          (50 * (q : ℝ)) / (987 * (Q : ℝ)) * AGen (-1 : ℤ) q -
          (50 * (q : ℝ)) / (987 * (Q : ℝ)) * AGen (2 * (N : ℤ) + 1) q) by
      apply Finset.sum_congr rfl; intro q _; rw [hN_eq q]; ring,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hmul_f (c : ℝ) (f : ℕ → ℝ) :
        (987 * (Q : ℝ)) * ∑ q ∈ Icc 2 Q, (c * (q : ℝ)) / (987 * (Q : ℝ)) * f q = ∑ q ∈ Icc 2 Q, (c * (q : ℝ)) * f q := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
      have hDne : (987 : ℝ) * (Q : ℝ) ≠ 0 := hDpos.ne'
      rw [← mul_assoc, mul_div_cancel₀ _ hDne]
    have h1 := hmul_f 100 A
    have h2 := hmul_f 50 (AGen (-1))
    have h3 := hmul_f 50 (AGen (2 * N + 1))
    have hsub : (987 * (Q : ℝ)) * ∑ q ∈ Icc 2 Q, A q - ∑ q ∈ Icc 2 Q, (100 * (q : ℝ)) * A q =
        ∑ q ∈ (Icc 2 Q).filter Squarefree, (987 * (Q : ℝ) - 100 * (q : ℝ)) * (∏ p ∈ q.primeFactors, aLocal p) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro q _; by_cases hs : Squarefree q <;> simp [A, hs]; ring
    have hfA (M : ℤ) : ∑ q ∈ Icc 2 Q, (50 * (q : ℝ)) * AGen M q =
        ∑ q ∈ (Icc 2 Q).filter Squarefree, (50 * (q : ℝ)) * (∏ p ∈ q.primeFactors, aLocalGen M p) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro q _; by_cases hs : Squarefree q <;> simp [AGen, hs]
    rw [← hfA (-1), ← hfA (2 * N + 1)]; linarith
  -- Decompose all 3 sums using sqf_sum_decomp + mAll_sum_decomp!
  have hdN := sqf_sum_decomp Q hQhi (fun q => 987 * (Q : ℝ) - 100 * (q : ℝ))
    (fun q => ∏ p ∈ q.primeFactors, aLocal p) (by simp) (aLocal_mul_pf aLocal)
  have hd2 := sqf_sum_decomp Q hQhi (fun q => 50 * (q : ℝ))
    (fun q => ∏ p ∈ q.primeFactors, aLocalGen (2 * N + 1) p) (by simp) (aLocal_mul_pf _)
  have hdm1 := sqf_sum_decomp Q hQhi (fun q => 50 * (q : ℝ))
    (fun q => ∏ p ∈ q.primeFactors, aLocalGen (-1) p) (by simp) (aLocal_mul_pf _)
  have hAN_d (d : ℕ) (hd : d ∈ ({1, 2, 3, 6} : Finset ℕ)) :
      (∏ p ∈ d.primeFactors, aLocal p) = (if d = 1 then 1 else if d = 2 then 1 else if d = 3 then 2 else 2) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp
    · rw [Nat.prime_two.primeFactors, Finset.prod_singleton]; norm_num [aLocal]
    · rw [Nat.prime_three.primeFactors, Finset.prod_singleton]; norm_num [aLocal]
    · rw [show (6 : ℕ).primeFactors = {2, 3} by rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl, Finset.prod_pair (by decide)]; norm_num [aLocal]
  have hA2_d (d : ℕ) (hd : d ∈ ({1, 2, 3, 6} : Finset ℕ)) :
      (∏ p ∈ d.primeFactors, aLocalGen (2 * N + 1) p) = (if d = 1 then 1 else if d = 2 then -1 else if d = 3 then -1 else 1) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp
    · rw [Nat.prime_two.primeFactors, Finset.prod_singleton]; simp [aLocalGen, h2N2]
    · rw [Nat.prime_three.primeFactors, Finset.prod_singleton]
      simp only [aLocalGen, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, h2N3]; norm_num
    · rw [show (6 : ℕ).primeFactors = {2, 3} by rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl, Finset.prod_pair (by decide)]
      simp only [aLocalGen, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, h2N2, h2N3]; norm_num
  have hAm1_d (d : ℕ) (hd : d ∈ ({1, 2, 3, 6} : Finset ℕ)) :
      (∏ p ∈ d.primeFactors, aLocalGen (-1) p) = (if d = 1 then 1 else if d = 2 then -1 else if d = 3 then -1 else 1) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp
    · rw [Nat.prime_two.primeFactors, Finset.prod_singleton]; norm_num [aLocalGen]
    · rw [Nat.prime_three.primeFactors, Finset.prod_singleton]; norm_num [aLocalGen]
    · rw [show (6 : ℕ).primeFactors = {2, 3} by rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl, Finset.prod_pair (by decide)]; norm_num [aLocalGen]
  have hWb_eq (m : ℕ) (hm : m ≤ Q) :
      mWt Q (fun q => 987 * (Q : ℝ) - 100 * (q : ℝ)) (fun q => ∏ p ∈ q.primeFactors, aLocal p) m = (wbNat Q m : ℝ) := by
    unfold mWt; rw [wbNat_eq Q m hQlo hm, Finset.sum_filter, show ({1, 2, 3, 6} : Finset ℕ) = insert 1 (insert 2 (insert 3 {6})) from rfl]
    rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)), Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton]
    dsimp only; rw [if_pos (by omega : 1 * m ≤ Q), hAN_d 1 (by simp), hAN_d 2 (by simp), hAN_d 3 (by simp), hAN_d 6 (by simp)]
    norm_num; split_ifs <;> push_cast <;> ring
  have hWc_eq (M : ℤ) (hM : ∀ d ∈ ({1, 2, 3, 6} : Finset ℕ), (∏ p ∈ d.primeFactors, aLocalGen M p) = (if d = 1 then 1 else if d = 2 then -1 else if d = 3 then -1 else 1)) (m : ℕ) (hm : m ≤ Q) :
      mWt Q (fun q => 50 * (q : ℝ)) (fun q => ∏ p ∈ q.primeFactors, aLocalGen M p) m = (wcInt Q m : ℝ) := by
    unfold mWt; rw [wcInt_eq Q m, Finset.sum_filter, show ({1, 2, 3, 6} : Finset ℕ) = insert 1 (insert 2 (insert 3 {6})) from rfl]
    rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)), Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton]
    dsimp only; rw [if_pos (by omega : 1 * m ≤ Q), hM 1 (by simp), hM 2 (by simp), hM 3 (by simp), hM 6 (by simp)]
    norm_num; split_ifs <;> push_cast <;> ring
  -- Express aLocal p = ab p + kN p * del p and aLocalGen (2*N+1) p = ab p + k2 p * del p
  let ab (p : ℕ) : ℝ := (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
  let del (p : ℕ) : ℝ := (p : ℝ) / ((p : ℝ) - 2) ^ 2
  let kN (p : ℕ) : ℕ := if p ∣ gm then 2 else if p ∣ ge then 1 else 0
  let k2 (p : ℕ) : ℕ := if p ∣ hm then 2 else if p ∣ he then 1 else 0
  have haN_exp (p : ℕ) (hp : p ∈ p148) : aLocal p = ab p + (kN p : ℝ) * del p := by
    have hp_all := (p148_spec p hp).1
    have hp5 := (primes317_ge5 p hp_all).1
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    have hd2 : (p : ℝ) - 2 ≠ 0 := by linarith
    simp only [aLocal, show p ≠ 2 by omega, show p ≠ 3 by omega, if_false, ab, del, kN, hmid_iff p hp_all, hend_iff p hp_all]
    by_cases h1 : p ∣ N + 2
    · simp only [if_pos h1, Nat.cast_ofNat]; field_simp [hd2]; ring
    · simp only [if_neg h1]
      by_cases h2 : p ∣ N ∨ p ∣ N + 4
      · simp only [if_pos h2, Nat.cast_one]; field_simp [hd2]; ring
      · simp only [if_neg h2, Nat.cast_zero]; ring
  have ha2_exp (p : ℕ) (hp : p ∈ p148) : aLocalGen (2 * N + 1) p = ab p + (k2 p : ℝ) * del p := by
    have hp5 := (primes317_ge5 p (p148_spec p hp).1).1
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    have hd2 : (p : ℝ) - 2 ≠ 0 := by linarith
    simp only [aLocalGen, show p ≠ 2 by omega, show p ≠ 3 by omega, if_false, ab, del, k2, h2mid_iff p hp, h2end_iff p hp]
    by_cases h1 : (p : ℤ) ∣ (2 * (N : ℤ) + 1) + 2
    · simp only [if_pos h1, Nat.cast_ofNat]; field_simp [hd2]; ring
    · simp only [if_neg h1]
      by_cases h2 : (p : ℤ) ∣ 2 * (N : ℤ) + 1 ∨ (p : ℤ) ∣ (2 * (N : ℤ) + 1) + 4
      · simp only [if_pos h2, Nat.cast_one]; field_simp [hd2]; ring
      · simp only [if_neg h2, Nat.cast_zero]; ring
  have hnp_mul : ∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → a * b ∉ p148 := fun a b ha hb hm => by
    have hp := (primes317_ge5 (a * b) (p148_spec (a * b) hm).1).2.2
    rcases hp.eq_one_or_self_of_dvd a ⟨b, rfl⟩ with h | h <;> nlinarith
  have hp5_gt : ∀ p ∈ p5List, 5 < p := by
    have h := (by decide : p5List.all (fun q => decide (5 < q)) = true)
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  have hp7_gt : ∀ p ∈ p7List, 7 < p := by
    have h := (by decide : p7List.all (fun q => decide (7 < q)) = true)
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  have hAm1_pf (m : ℕ) (hm : m ∈ mAll) :
      (∏ p ∈ m.primeFactors, aLocalGen (-1) p) =
        if m ∈ p148 then ab m
        else if m % 5 = 0 then ab 5 * ab (m / 5)
        else if m % 7 = 0 then ab 7 * ab (m / 7)
        else ab 11 * ab 13 := by
    rcases mAll_classify m hm with hp | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | rfl
    · have hpP := (primes317_ge5 m (p148_spec m hp).1).2.2
      have hp5 := (primes317_ge5 m (p148_spec m hp).1).1
      rw [if_pos hp, hpP.primeFactors, Finset.prod_singleton]; exact aNeg1_eq m hp5
    · have hpP := (primes317_ge5 p (p148_spec p (p5List_spec p hp).1).1).2.2
      have hp5 := (primes317_ge5 p (p148_spec p (p5List_spec p hp).1).1).1
      have hnp : 5 * p ∉ p148 := hnp_mul 5 p (by omega) (by omega)
      have hne : 5 ≠ p := by have := hp5_gt p hp; omega
      simp only [hnp, if_false, show 5 * p % 5 = 0 by omega, if_true, show 5 * p / 5 = p by omega]
      rw [Nat.primeFactors_mul (by omega) hpP.ne_zero, (by norm_num : Nat.Prime 5).primeFactors, hpP.primeFactors,
          Finset.prod_union (by simp [hne]), Finset.prod_singleton, Finset.prod_singleton]
      rw [show aLocalGen (-1) 5 = ab 5 by dsimp only [aLocalGen, ab]; exact aNeg1_eq 5 (by omega), show aLocalGen (-1) p = ab p by dsimp only [aLocalGen, ab]; exact aNeg1_eq p hp5]
    · have hpP := (primes317_ge5 p (p148_spec p (p7List_spec p hp).1).1).2.2
      have hp5 := (primes317_ge5 p (p148_spec p (p7List_spec p hp).1).1).1
      have hnp : 7 * p ∉ p148 := hnp_mul 7 p (by omega) (by omega)
      have hn5 : ¬ 7 * p % 5 = 0 := by
        intro h5
        have hgt := hp7_gt p hp
        have hd5 : 5 ∣ p := by omega
        have hp_eq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hpP).mp hd5
        omega
      have hne : 7 ≠ p := by have := hp7_gt p hp; omega
      simp only [hnp, if_false, hn5, show 7 * p % 7 = 0 by omega, if_true, show 7 * p / 7 = p by omega]
      rw [Nat.primeFactors_mul (by omega) hpP.ne_zero, (by norm_num : Nat.Prime 7).primeFactors, hpP.primeFactors,
          Finset.prod_union (by simp [hne]), Finset.prod_singleton, Finset.prod_singleton]
      rw [show aLocalGen (-1) 7 = ab 7 by dsimp only [aLocalGen, ab]; exact aNeg1_eq 7 (by omega), show aLocalGen (-1) p = ab p by dsimp only [aLocalGen, ab]; exact aNeg1_eq p hp5]
    · have hnp : 143 ∉ p148 := hnp_mul 11 13 (by omega) (by omega)
      simp only [hnp, if_false, show ¬ (143 : ℕ) % 5 = 0 by omega]
      rw [show (143 : ℕ).primeFactors = {11, 13} by
            rw [show (143 : ℕ) = 11 * 13 from rfl, Nat.primeFactors_mul (by omega) (by omega),
              (by norm_num : Nat.Prime 11).primeFactors, (by norm_num : Nat.Prime 13).primeFactors]; rfl,
          Finset.prod_pair (by omega)]
      rw [show aLocalGen (-1) 11 = ab 11 by dsimp only [aLocalGen, ab]; exact aNeg1_eq 11 (by omega), show aLocalGen (-1) 13 = ab 13 by dsimp only [aLocalGen, ab]; exact aNeg1_eq 13 (by omega)]
  -- Bound (pos - neg) <= (987 * Q) * RHS * S using our verified lemmas!
  have hcB := cBase_sound Q hQlo hQhi
  have hpos_eq := addPos_eq Q gm ge hm he (cBaseTable.getD (Q - 106) 0)
  have hneg_eq := addNeg_eq Q hm he 0
  have hlin_bound :
      (∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q),
        ((kN p : ℝ) * (dNVal Q p : ℝ) + (k2 p : ℝ) * ((d2PosVal Q p : ℝ) - (d2NegVal Q p : ℝ)))) ≤
      (∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q),
        ((kN p : ℝ) * del p *
          ((wbNat Q p : ℝ) +
            (            if p = 5 then (if 35 ≤ Q then (wbNat Q 35 : ℝ) * ab 7 else 0) + (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ab 11 else 0) +
                   (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ab 13 else 0) + (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ab 17 else 0) +
                   (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ab 19 else 0) + (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ab 23 else 0) +
                   (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ab 29 else 0)
            else if p = 7 then (if 35 ≤ Q then (wbNat Q 35 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ab 11 else 0) +
                   (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ab 13 else 0) + (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ab 17 else 0) +
                   (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ab 19 else 0)
            else if p = 11 then (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ab 13 else 0)
            else if p = 13 then (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ab 5 else 0) + (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ab 11 else 0)
            else if p = 17 then (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ab 5 else 0) + (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ab 7 else 0)
            else if p = 19 then (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ab 5 else 0) + (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ab 7 else 0)
            else if p = 23 then (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ab 5 else 0)
            else if p = 29 then (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ab 5 else 0)
            else 0)) +
         (k2 p : ℝ) * del p *
          ((wcInt Q p : ℝ) +
            (            if p = 5 then (if 35 ≤ Q then (wcInt Q 35 : ℝ) * ab 7 else 0) + (if 55 ≤ Q then (wcInt Q 55 : ℝ) * ab 11 else 0) +
                   (if 65 ≤ Q then (wcInt Q 65 : ℝ) * ab 13 else 0) + (if 85 ≤ Q then (wcInt Q 85 : ℝ) * ab 17 else 0) +
                   (if 95 ≤ Q then (wcInt Q 95 : ℝ) * ab 19 else 0) + (if 115 ≤ Q then (wcInt Q 115 : ℝ) * ab 23 else 0) +
                   (if 145 ≤ Q then (wcInt Q 145 : ℝ) * ab 29 else 0)
            else if p = 7 then (if 35 ≤ Q then (wcInt Q 35 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wcInt Q 77 : ℝ) * ab 11 else 0) +
                   (if 91 ≤ Q then (wcInt Q 91 : ℝ) * ab 13 else 0) + (if 119 ≤ Q then (wcInt Q 119 : ℝ) * ab 17 else 0) +
                   (if 133 ≤ Q then (wcInt Q 133 : ℝ) * ab 19 else 0)
            else if p = 11 then (if 55 ≤ Q then (wcInt Q 55 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wcInt Q 77 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wcInt Q 143 : ℝ) * ab 13 else 0)
            else if p = 13 then (if 65 ≤ Q then (wcInt Q 65 : ℝ) * ab 5 else 0) + (if 91 ≤ Q then (wcInt Q 91 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wcInt Q 143 : ℝ) * ab 11 else 0)
            else if p = 17 then (if 85 ≤ Q then (wcInt Q 85 : ℝ) * ab 5 else 0) + (if 119 ≤ Q then (wcInt Q 119 : ℝ) * ab 7 else 0)
            else if p = 19 then (if 95 ≤ Q then (wcInt Q 95 : ℝ) * ab 5 else 0) + (if 133 ≤ Q then (wcInt Q 133 : ℝ) * ab 7 else 0)
            else if p = 23 then (if 115 ≤ Q then (wcInt Q 115 : ℝ) * ab 5 else 0)
            else if p = 29 then (if 145 ≤ Q then (wcInt Q 145 : ℝ) * ab 5 else 0)
            else 0)))) * (S : ℝ) := by
    rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro p hp
    obtain ⟨hpm, hple⟩ := Finset.mem_filter.mp hp
    have h1 := mul_le_mul_of_nonneg_left (cN_bound_sound Q p hQlo hQhi (List.mem_toFinset.mp hpm) hple) (Nat.cast_nonneg (kN p))
    have h2 := mul_le_mul_of_nonneg_left (d2_bound_sound Q p hQlo hQhi (List.mem_toFinset.mp hpm) hple) (Nat.cast_nonneg (k2 p))
    exact (add_le_add h1 h2).trans_eq (by dsimp only [del, ab]; ring)
  have hcr_pair (a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) (hap : a.Prime) (hbp : b.Prime) :
      (((if Nat.gcd gm a == 1 then (if Nat.gcd ge a == 1 then 0 else 1) else 2) *
        (if Nat.gcd gm b == 1 then (if Nat.gcd ge b == 1 then 0 else 1) else 2) * dpNVal Q a b +
        (if Nat.gcd hm a == 1 then (if Nat.gcd he a == 1 then 0 else 1) else 2) *
        (if Nat.gcd hm b == 1 then (if Nat.gcd he b == 1 then 0 else 1) else 2) * dp2PosVal Q a b : ℕ) : ℝ) -
      (((if Nat.gcd hm a == 1 then (if Nat.gcd he a == 1 then 0 else 1) else 2) *
        (if Nat.gcd hm b == 1 then (if Nat.gcd he b == 1 then 0 else 1) else 2) * dp2NegVal Q a b : ℕ) : ℝ) ≤
      (if a * b ≤ Q then
        ((wbNat Q (a * b) : ℝ) * ((kN a : ℝ) * del a * ((kN b : ℝ) * del b)) +
         (wcInt Q (a * b) : ℝ) * ((k2 a : ℝ) * del a * ((k2 b : ℝ) * del b))) * (S : ℝ)
       else 0) := by
    rw [hk_nat_eq gm ge a hap, hk_nat_eq gm ge b hbp, hk_nat_eq hm he a hap, hk_nat_eq hm he b hbp]
    change (((kN a * kN b * dpNVal Q a b + k2 a * k2 b * dp2PosVal Q a b : ℕ) : ℝ) -
            ((k2 a * k2 b * dp2NegVal Q a b : ℕ) : ℝ)) ≤ _
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (dpNVal_sound Q a b ha hb) (mul_nonneg (Nat.cast_nonneg (kN a)) (Nat.cast_nonneg (kN b)))
    have h2 := mul_le_mul_of_nonneg_left (dp2_sound Q a b ha hb) (mul_nonneg (Nat.cast_nonneg (k2 a)) (Nat.cast_nonneg (k2 b)))
    by_cases hle : a * b ≤ Q
    · rw [if_pos hle] at h1 h2 ⊢
      have h1' : (kN a : ℝ) * (kN b : ℝ) * (dpNVal Q a b : ℝ) ≤
          (wbNat Q (a * b) : ℝ) * ((kN a : ℝ) * del a * ((kN b : ℝ) * del b)) * (S : ℝ) :=
        h1.trans_eq (by dsimp only [del]; ring)
      have h2' : (k2 a : ℝ) * (k2 b : ℝ) * ((dp2PosVal Q a b : ℝ) - (dp2NegVal Q a b : ℝ)) ≤
          (wcInt Q (a * b) : ℝ) * ((k2 a : ℝ) * del a * ((k2 b : ℝ) * del b)) * (S : ℝ) :=
        h2.trans_eq (by dsimp only [del]; ring)
      linarith only [h1', h2']
    · rw [if_neg hle] at h1 h2 ⊢
      rw [mul_zero] at h1 h2
      linarith only [h1, h2]
  have hcross_le :
      (addCrossPos Q gm ge hm he : ℝ) - (addCrossNeg Q hm he : ℝ) ≤
      ((if 35 ≤ Q then (wbNat Q 35 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 7 : ℝ) * del 7)) + (wcInt Q 35 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 7 : ℝ) * del 7)) else 0) +
       (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 11 : ℝ) * del 11)) + (wcInt Q 55 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 11 : ℝ) * del 11)) else 0) +
       (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 13 : ℝ) * del 13)) + (wcInt Q 65 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 13 : ℝ) * del 13)) else 0) +
       (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 17 : ℝ) * del 17)) + (wcInt Q 85 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 17 : ℝ) * del 17)) else 0) +
       (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 19 : ℝ) * del 19)) + (wcInt Q 95 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 19 : ℝ) * del 19)) else 0) +
       (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 23 : ℝ) * del 23)) + (wcInt Q 115 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 23 : ℝ) * del 23)) else 0) +
       (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 29 : ℝ) * del 29)) + (wcInt Q 145 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 29 : ℝ) * del 29)) else 0) +
       (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ((kN 7 : ℝ) * del 7 * ((kN 11 : ℝ) * del 11)) + (wcInt Q 77 : ℝ) * ((k2 7 : ℝ) * del 7 * ((k2 11 : ℝ) * del 11)) else 0) +
       (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ((kN 7 : ℝ) * del 7 * ((kN 13 : ℝ) * del 13)) + (wcInt Q 91 : ℝ) * ((k2 7 : ℝ) * del 7 * ((k2 13 : ℝ) * del 13)) else 0) +
       (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ((kN 7 : ℝ) * del 7 * ((kN 17 : ℝ) * del 17)) + (wcInt Q 119 : ℝ) * ((k2 7 : ℝ) * del 7 * ((k2 17 : ℝ) * del 17)) else 0) +
       (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ((kN 7 : ℝ) * del 7 * ((kN 19 : ℝ) * del 19)) + (wcInt Q 133 : ℝ) * ((k2 7 : ℝ) * del 7 * ((k2 19 : ℝ) * del 19)) else 0) +
       (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ((kN 11 : ℝ) * del 11 * ((kN 13 : ℝ) * del 13)) + (wcInt Q 143 : ℝ) * ((k2 11 : ℝ) * del 11 * ((k2 13 : ℝ) * del 13)) else 0)) * (S : ℝ) := by
    have c57 := hcr_pair 5 7 (by decide) (by decide) (by decide) (by decide)
    have c511 := hcr_pair 5 11 (by decide) (by decide) (by decide) (by decide)
    have c513 := hcr_pair 5 13 (by decide) (by decide) (by decide) (by decide)
    have c517 := hcr_pair 5 17 (by decide) (by decide) (by decide) (by decide)
    have c519 := hcr_pair 5 19 (by decide) (by decide) (by decide) (by decide)
    have c523 := hcr_pair 5 23 (by decide) (by decide) (by decide) (by decide)
    have c529 := hcr_pair 5 29 (by decide) (by decide) (by decide) (by decide)
    have c711 := hcr_pair 7 11 (by decide) (by decide) (by decide) (by decide)
    have c713 := hcr_pair 7 13 (by decide) (by decide) (by decide) (by decide)
    have c717 := hcr_pair 7 17 (by decide) (by decide) (by decide) (by decide)
    have c719 := hcr_pair 7 19 (by decide) (by decide) (by decide) (by decide)
    have c1113 := hcr_pair 11 13 (by decide) (by decide) (by decide) (by decide)
    rw [addCrossPos_eq, addCrossNeg_eq]
    dsimp only
    have hiz (P : Prop) [Decidable P] (x : ℝ) :
        (if P then x * (S : ℝ) else 0) = (if P then x else 0) * (S : ℝ) := by
      split_ifs <;> ring
    simp only [hiz] at c57 c511 c513 c517 c519 c523 c529 c711 c713 c717 c719 c1113
    push_cast at c57 c511 c513 c517 c519 c523 c529 c711 c713 c717 c719 c1113 ⊢
    conv_rhs => simp only [add_mul]
    linarith only [c57, c511, c513, c517, c519, c523, c529, c711, c713, c717, c719, c1113]
  -- Match the exact expanded RHS sum!
  have hRHS_expand :
      ((977 * (987 * (Q : ℝ)) / 1000 +
        ((987 * (Q : ℝ) - 200) * 1 + (987 * (Q : ℝ) - 300) * 2 + (987 * (Q : ℝ) - 600) * 2) +
        (100 * (-1) + 150 * (-1) + 300 * 1) * 2 +
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q), ((wbNat Q m : ℝ) + 2 * (wcInt Q m : ℝ)) *
          (if m ∈ p148 then ab m else if m % 5 = 0 then ab 5 * ab (m / 5) else if m % 7 = 0 then ab 7 * ab (m / 7) else ab 11 * ab 13)) +
       (∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q),
        ((kN p : ℝ) * del p *
          ((wbNat Q p : ℝ) +
            (            if p = 5 then (if 35 ≤ Q then (wbNat Q 35 : ℝ) * ab 7 else 0) + (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ab 11 else 0) +
                   (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ab 13 else 0) + (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ab 17 else 0) +
                   (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ab 19 else 0) + (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ab 23 else 0) +
                   (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ab 29 else 0)
            else if p = 7 then (if 35 ≤ Q then (wbNat Q 35 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ab 11 else 0) +
                   (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ab 13 else 0) + (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ab 17 else 0) +
                   (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ab 19 else 0)
            else if p = 11 then (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ab 13 else 0)
            else if p = 13 then (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ab 5 else 0) + (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ab 11 else 0)
            else if p = 17 then (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ab 5 else 0) + (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ab 7 else 0)
            else if p = 19 then (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ab 5 else 0) + (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ab 7 else 0)
            else if p = 23 then (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ab 5 else 0)
            else if p = 29 then (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ab 5 else 0)
            else 0)) +
         (k2 p : ℝ) * del p *
          ((wcInt Q p : ℝ) +
            (            if p = 5 then (if 35 ≤ Q then (wcInt Q 35 : ℝ) * ab 7 else 0) + (if 55 ≤ Q then (wcInt Q 55 : ℝ) * ab 11 else 0) +
                   (if 65 ≤ Q then (wcInt Q 65 : ℝ) * ab 13 else 0) + (if 85 ≤ Q then (wcInt Q 85 : ℝ) * ab 17 else 0) +
                   (if 95 ≤ Q then (wcInt Q 95 : ℝ) * ab 19 else 0) + (if 115 ≤ Q then (wcInt Q 115 : ℝ) * ab 23 else 0) +
                   (if 145 ≤ Q then (wcInt Q 145 : ℝ) * ab 29 else 0)
            else if p = 7 then (if 35 ≤ Q then (wcInt Q 35 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wcInt Q 77 : ℝ) * ab 11 else 0) +
                   (if 91 ≤ Q then (wcInt Q 91 : ℝ) * ab 13 else 0) + (if 119 ≤ Q then (wcInt Q 119 : ℝ) * ab 17 else 0) +
                   (if 133 ≤ Q then (wcInt Q 133 : ℝ) * ab 19 else 0)
            else if p = 11 then (if 55 ≤ Q then (wcInt Q 55 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wcInt Q 77 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wcInt Q 143 : ℝ) * ab 13 else 0)
            else if p = 13 then (if 65 ≤ Q then (wcInt Q 65 : ℝ) * ab 5 else 0) + (if 91 ≤ Q then (wcInt Q 91 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wcInt Q 143 : ℝ) * ab 11 else 0)
            else if p = 17 then (if 85 ≤ Q then (wcInt Q 85 : ℝ) * ab 5 else 0) + (if 119 ≤ Q then (wcInt Q 119 : ℝ) * ab 7 else 0)
            else if p = 19 then (if 95 ≤ Q then (wcInt Q 95 : ℝ) * ab 5 else 0) + (if 133 ≤ Q then (wcInt Q 133 : ℝ) * ab 7 else 0)
            else if p = 23 then (if 115 ≤ Q then (wcInt Q 115 : ℝ) * ab 5 else 0)
            else if p = 29 then (if 145 ≤ Q then (wcInt Q 145 : ℝ) * ab 5 else 0)
            else 0)))) +
       ((if 35 ≤ Q then (wbNat Q 35 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 7 : ℝ) * del 7)) + (wcInt Q 35 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 7 : ℝ) * del 7)) else 0) +
        (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 11 : ℝ) * del 11)) + (wcInt Q 55 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 11 : ℝ) * del 11)) else 0) +
        (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 13 : ℝ) * del 13)) + (wcInt Q 65 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 13 : ℝ) * del 13)) else 0) +
        (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 17 : ℝ) * del 17)) + (wcInt Q 85 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 17 : ℝ) * del 17)) else 0) +
        (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 19 : ℝ) * del 19)) + (wcInt Q 95 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 19 : ℝ) * del 19)) else 0) +
        (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 23 : ℝ) * del 23)) + (wcInt Q 115 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 23 : ℝ) * del 23)) else 0) +
        (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN 29 : ℝ) * del 29)) + (wcInt Q 145 : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 29 : ℝ) * del 29)) else 0) +
        (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ((kN 7 : ℝ) * del 7 * ((kN 11 : ℝ) * del 11)) + (wcInt Q 77 : ℝ) * ((k2 7 : ℝ) * del 7 * ((k2 11 : ℝ) * del 11)) else 0) +
        (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ((kN 7 : ℝ) * del 7 * ((kN 13 : ℝ) * del 13)) + (wcInt Q 91 : ℝ) * ((k2 7 : ℝ) * del 7 * ((k2 13 : ℝ) * del 13)) else 0) +
        (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ((kN 7 : ℝ) * del 7 * ((kN 17 : ℝ) * del 17)) + (wcInt Q 119 : ℝ) * ((k2 7 : ℝ) * del 7 * ((k2 17 : ℝ) * del 17)) else 0) +
        (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ((kN 7 : ℝ) * del 7 * ((kN 19 : ℝ) * del 19)) + (wcInt Q 133 : ℝ) * ((k2 7 : ℝ) * del 7 * ((k2 19 : ℝ) * del 19)) else 0) +
        (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ((kN 11 : ℝ) * del 11 * ((kN 13 : ℝ) * del 13)) + (wcInt Q 143 : ℝ) * ((k2 11 : ℝ) * del 11 * ((k2 13 : ℝ) * del 13)) else 0))) =
      (987 * (Q : ℝ)) * ((∑ q ∈ Icc 1 Q, A q) - (tailApprox + 23 / 1000)) := by
    rw [hRHS_eq, hdN, hd2, hdm1]
    have hD236 : ({2, 3, 6} : Finset ℕ).filter (fun d => d ≤ Q) = {2, 3, 6} := by
      ext d; simp; rintro (rfl | rfl | rfl) <;> omega
    rw [hD236, show ({2, 3, 6} : Finset ℕ) = insert 2 (insert 3 {6}) from rfl]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)), Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)),
      Finset.sum_singleton, hAN_d 2 (by simp), hAN_d 3 (by simp), hAN_d 6 (by simp),
      hA2_d 2 (by simp), hA2_d 3 (by simp), hA2_d 6 (by simp),
      hAm1_d 2 (by simp), hAm1_d 3 (by simp), hAm1_d 6 (by simp)]
    have hM_eq :
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q),
          (mWt Q (fun q => 987 * (Q : ℝ) - 100 * (q : ℝ)) (fun q => ∏ p ∈ q.primeFactors, aLocal p) m * (∏ p ∈ m.primeFactors, aLocal p) +
           mWt Q (fun q => 50 * (q : ℝ)) (fun q => ∏ p ∈ q.primeFactors, aLocalGen (2 * N + 1) p) m * (∏ p ∈ m.primeFactors, aLocalGen (2 * N + 1) p) +
           mWt Q (fun q => 50 * (q : ℝ)) (fun q => ∏ p ∈ q.primeFactors, aLocalGen (-1) p) m * (∏ p ∈ m.primeFactors, aLocalGen (-1) p)) =
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q),
          ((wbNat Q m : ℝ) * (∏ p ∈ m.primeFactors, aLocal p) +
           (wcInt Q m : ℝ) * (∏ p ∈ m.primeFactors, aLocalGen (2 * N + 1) p) +
           (wcInt Q m : ℝ) * (∏ p ∈ m.primeFactors, aLocalGen (-1) p)) := by
      apply Finset.sum_congr rfl; intro m hm
      have hle := (Finset.mem_filter.mp hm).2
      rw [hWb_eq m hle, hWc_eq (2 * N + 1) hA2_d m hle, hWc_eq (-1) hAm1_d m hle]
    have hsum_all_eq :
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q),
          ((wbNat Q m : ℝ) * (∏ p ∈ m.primeFactors, aLocal p) +
           (wcInt Q m : ℝ) * (∏ p ∈ m.primeFactors, aLocalGen (2 * N + 1) p) +
           (wcInt Q m : ℝ) * (∏ p ∈ m.primeFactors, aLocalGen (-1) p)) -
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q),
          ((wbNat Q m : ℝ) + 2 * (wcInt Q m : ℝ)) * (∏ p ∈ m.primeFactors, aLocalGen (-1) p) =
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q),
          ((wbNat Q m : ℝ) * ((∏ p ∈ m.primeFactors, aLocal p) - (∏ p ∈ m.primeFactors, aLocalGen (-1) p)) +
           (wcInt Q m : ℝ) * ((∏ p ∈ m.primeFactors, aLocalGen (2 * N + 1) p) - (∏ p ∈ m.primeFactors, aLocalGen (-1) p))) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro m _; ring
    have hbm_rw :
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q), ((wbNat Q m : ℝ) + 2 * (wcInt Q m : ℝ)) *
          (if m ∈ p148 then ab m else if m % 5 = 0 then ab 5 * ab (m / 5) else if m % 7 = 0 then ab 7 * ab (m / 7) else ab 11 * ab 13) =
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q), ((wbNat Q m : ℝ) + 2 * (wcInt Q m : ℝ)) * (∏ p ∈ m.primeFactors, aLocalGen (-1) p) := by
      apply Finset.sum_congr rfl; intro m hm
      rw [hAm1_pf m (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)]
    have hdiff_decomp := mAll_sum_decomp (fun m =>
      (wbNat Q m : ℝ) * ((∏ p ∈ m.primeFactors, aLocal p) - (∏ p ∈ m.primeFactors, aLocalGen (-1) p)) +
      (wcInt Q m : ℝ) * ((∏ p ∈ m.primeFactors, aLocalGen (2 * N + 1) p) - (∏ p ∈ m.primeFactors, aLocalGen (-1) p))) Q hQhi
    -- Separate linear parts of `m = 5*p`, `m = 7*p`, `m = 143` directly into the `match p` terms!
    have hlin_p (p : ℕ) (hp : p ∈ p148) :
        (wbNat Q p : ℝ) * ((∏ q ∈ p.primeFactors, aLocal q) - (∏ q ∈ p.primeFactors, aLocalGen (-1) q)) +
        (wcInt Q p : ℝ) * ((∏ q ∈ p.primeFactors, aLocalGen (2 * N + 1) q) - (∏ q ∈ p.primeFactors, aLocalGen (-1) q)) =
        (wbNat Q p : ℝ) * ((kN p : ℝ) * del p) + (wcInt Q p : ℝ) * ((k2 p : ℝ) * del p) := by
      have hpP := (primes317_ge5 p (p148_spec p hp).1).2.2
      have hp5 := (primes317_ge5 p (p148_spec p hp).1).1
      rw [hpP.primeFactors, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
          haN_exp p hp, ha2_exp p hp, show aLocalGen (-1) p = ab p by dsimp only [aLocalGen, ab]; exact aNeg1_eq p hp5]; ring
    have hpair_eq (a b : ℕ) (ha : a ∈ p148) (hb : b ∈ p148) (hne : a ≠ b) :
        (wbNat Q (a * b) : ℝ) * ((∏ q ∈ (a * b).primeFactors, aLocal q) - (∏ q ∈ (a * b).primeFactors, aLocalGen (-1) q)) +
        (wcInt Q (a * b) : ℝ) * ((∏ q ∈ (a * b).primeFactors, aLocalGen (2 * N + 1) q) - (∏ q ∈ (a * b).primeFactors, aLocalGen (-1) q)) =
        ((wbNat Q (a * b) : ℝ) * ab b) * ((kN a : ℝ) * del a) +
        ((wbNat Q (a * b) : ℝ) * ab a) * ((kN b : ℝ) * del b) +
        (wbNat Q (a * b) : ℝ) * ((kN a : ℝ) * del a * ((kN b : ℝ) * del b)) +
        ((wcInt Q (a * b) : ℝ) * ab b) * ((k2 a : ℝ) * del a) +
        ((wcInt Q (a * b) : ℝ) * ab a) * ((k2 b : ℝ) * del b) +
        (wcInt Q (a * b) : ℝ) * ((k2 a : ℝ) * del a * ((k2 b : ℝ) * del b)) := by
      have haP := (primes317_ge5 a (p148_spec a ha).1).2.2
      have hbP := (primes317_ge5 b (p148_spec b hb).1).2.2
      have ha5 := (primes317_ge5 a (p148_spec a ha).1).1
      have hb5 := (primes317_ge5 b (p148_spec b hb).1).1
      rw [Nat.primeFactors_mul haP.ne_zero hbP.ne_zero, haP.primeFactors, hbP.primeFactors,
          Finset.prod_union (by simp [hne]), Finset.prod_union (by simp [hne]), Finset.prod_union (by simp [hne]),
          Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
          Finset.prod_singleton, Finset.prod_singleton,
          haN_exp a ha, haN_exp b hb, ha2_exp a ha, ha2_exp b hb,
          show aLocalGen (-1) a = ab a by dsimp only [aLocalGen, ab]; exact aNeg1_eq a ha5,
          show aLocalGen (-1) b = ab b by dsimp only [aLocalGen, ab]; exact aNeg1_eq b hb5]
      ring
    have hin_p148 (q : ℕ) (hq : q ∈ ({5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ)) : q ∈ p148.toFinset.filter (fun p => p ≤ Q) := by
      simp only [Finset.mem_filter, List.mem_toFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by omega⟩
    have hpull_lin :
        ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q),
          ((kN p : ℝ) * del p *
            ((            if p = 5 then (if 35 ≤ Q then (wbNat Q 35 : ℝ) * ab 7 else 0) + (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ab 11 else 0) +
                   (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ab 13 else 0) + (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ab 17 else 0) +
                   (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ab 19 else 0) + (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ab 23 else 0) +
                   (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ab 29 else 0)
            else if p = 7 then (if 35 ≤ Q then (wbNat Q 35 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ab 11 else 0) +
                   (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ab 13 else 0) + (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ab 17 else 0) +
                   (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ab 19 else 0)
            else if p = 11 then (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ab 13 else 0)
            else if p = 13 then (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ab 5 else 0) + (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ab 11 else 0)
            else if p = 17 then (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ab 5 else 0) + (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ab 7 else 0)
            else if p = 19 then (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ab 5 else 0) + (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ab 7 else 0)
            else if p = 23 then (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ab 5 else 0)
            else if p = 29 then (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ab 5 else 0)
            else 0)) +
           (k2 p : ℝ) * del p *
            ((            if p = 5 then (if 35 ≤ Q then (wcInt Q 35 : ℝ) * ab 7 else 0) + (if 55 ≤ Q then (wcInt Q 55 : ℝ) * ab 11 else 0) +
                   (if 65 ≤ Q then (wcInt Q 65 : ℝ) * ab 13 else 0) + (if 85 ≤ Q then (wcInt Q 85 : ℝ) * ab 17 else 0) +
                   (if 95 ≤ Q then (wcInt Q 95 : ℝ) * ab 19 else 0) + (if 115 ≤ Q then (wcInt Q 115 : ℝ) * ab 23 else 0) +
                   (if 145 ≤ Q then (wcInt Q 145 : ℝ) * ab 29 else 0)
            else if p = 7 then (if 35 ≤ Q then (wcInt Q 35 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wcInt Q 77 : ℝ) * ab 11 else 0) +
                   (if 91 ≤ Q then (wcInt Q 91 : ℝ) * ab 13 else 0) + (if 119 ≤ Q then (wcInt Q 119 : ℝ) * ab 17 else 0) +
                   (if 133 ≤ Q then (wcInt Q 133 : ℝ) * ab 19 else 0)
            else if p = 11 then (if 55 ≤ Q then (wcInt Q 55 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wcInt Q 77 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wcInt Q 143 : ℝ) * ab 13 else 0)
            else if p = 13 then (if 65 ≤ Q then (wcInt Q 65 : ℝ) * ab 5 else 0) + (if 91 ≤ Q then (wcInt Q 91 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wcInt Q 143 : ℝ) * ab 11 else 0)
            else if p = 17 then (if 85 ≤ Q then (wcInt Q 85 : ℝ) * ab 5 else 0) + (if 119 ≤ Q then (wcInt Q 119 : ℝ) * ab 7 else 0)
            else if p = 19 then (if 95 ≤ Q then (wcInt Q 95 : ℝ) * ab 5 else 0) + (if 133 ≤ Q then (wcInt Q 133 : ℝ) * ab 7 else 0)
            else if p = 23 then (if 115 ≤ Q then (wcInt Q 115 : ℝ) * ab 5 else 0)
            else if p = 29 then (if 145 ≤ Q then (wcInt Q 145 : ℝ) * ab 5 else 0)
            else 0))) =
        ∑ p ∈ ({5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ),
          ((kN p : ℝ) * del p * (            if p = 5 then (if 35 ≤ Q then (wbNat Q 35 : ℝ) * ab 7 else 0) + (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ab 11 else 0) +
                   (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ab 13 else 0) + (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ab 17 else 0) +
                   (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ab 19 else 0) + (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ab 23 else 0) +
                   (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ab 29 else 0)
            else if p = 7 then (if 35 ≤ Q then (wbNat Q 35 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ab 11 else 0) +
                   (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ab 13 else 0) + (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ab 17 else 0) +
                   (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ab 19 else 0)
            else if p = 11 then (if 55 ≤ Q then (wbNat Q 55 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wbNat Q 77 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ab 13 else 0)
            else if p = 13 then (if 65 ≤ Q then (wbNat Q 65 : ℝ) * ab 5 else 0) + (if 91 ≤ Q then (wbNat Q 91 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ab 11 else 0)
            else if p = 17 then (if 85 ≤ Q then (wbNat Q 85 : ℝ) * ab 5 else 0) + (if 119 ≤ Q then (wbNat Q 119 : ℝ) * ab 7 else 0)
            else if p = 19 then (if 95 ≤ Q then (wbNat Q 95 : ℝ) * ab 5 else 0) + (if 133 ≤ Q then (wbNat Q 133 : ℝ) * ab 7 else 0)
            else if p = 23 then (if 115 ≤ Q then (wbNat Q 115 : ℝ) * ab 5 else 0)
            else if p = 29 then (if 145 ≤ Q then (wbNat Q 145 : ℝ) * ab 5 else 0)
            else 0) + (k2 p : ℝ) * del p * (            if p = 5 then (if 35 ≤ Q then (wcInt Q 35 : ℝ) * ab 7 else 0) + (if 55 ≤ Q then (wcInt Q 55 : ℝ) * ab 11 else 0) +
                   (if 65 ≤ Q then (wcInt Q 65 : ℝ) * ab 13 else 0) + (if 85 ≤ Q then (wcInt Q 85 : ℝ) * ab 17 else 0) +
                   (if 95 ≤ Q then (wcInt Q 95 : ℝ) * ab 19 else 0) + (if 115 ≤ Q then (wcInt Q 115 : ℝ) * ab 23 else 0) +
                   (if 145 ≤ Q then (wcInt Q 145 : ℝ) * ab 29 else 0)
            else if p = 7 then (if 35 ≤ Q then (wcInt Q 35 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wcInt Q 77 : ℝ) * ab 11 else 0) +
                   (if 91 ≤ Q then (wcInt Q 91 : ℝ) * ab 13 else 0) + (if 119 ≤ Q then (wcInt Q 119 : ℝ) * ab 17 else 0) +
                   (if 133 ≤ Q then (wcInt Q 133 : ℝ) * ab 19 else 0)
            else if p = 11 then (if 55 ≤ Q then (wcInt Q 55 : ℝ) * ab 5 else 0) + (if 77 ≤ Q then (wcInt Q 77 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wcInt Q 143 : ℝ) * ab 13 else 0)
            else if p = 13 then (if 65 ≤ Q then (wcInt Q 65 : ℝ) * ab 5 else 0) + (if 91 ≤ Q then (wcInt Q 91 : ℝ) * ab 7 else 0) +
                    (if 143 ≤ Q then (wcInt Q 143 : ℝ) * ab 11 else 0)
            else if p = 17 then (if 85 ≤ Q then (wcInt Q 85 : ℝ) * ab 5 else 0) + (if 119 ≤ Q then (wcInt Q 119 : ℝ) * ab 7 else 0)
            else if p = 19 then (if 95 ≤ Q then (wcInt Q 95 : ℝ) * ab 5 else 0) + (if 133 ≤ Q then (wcInt Q 133 : ℝ) * ab 7 else 0)
            else if p = 23 then (if 115 ≤ Q then (wcInt Q 115 : ℝ) * ab 5 else 0)
            else if p = 29 then (if 145 ≤ Q then (wcInt Q 145 : ℝ) * ab 5 else 0)
            else 0)) := by
      symm; apply Finset.sum_subset (fun q hq => hin_p148 q hq)
      intro p hp hnot
      have hgt : p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 13 ∧ p ≠ 17 ∧ p ≠ 19 ∧ p ≠ 23 ∧ p ≠ 29 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; exact hnot
      simp only [hgt.1, hgt.2.1, hgt.2.2.1, hgt.2.2.2.1, hgt.2.2.2.2.1, hgt.2.2.2.2.2.1, hgt.2.2.2.2.2.2.1, hgt.2.2.2.2.2.2.2, ↓reduceIte, add_zero, mul_zero]
    have hs_p5 : ∑ p ∈ p5List.toFinset.filter (fun p => 5 * p ≤ Q),
        ((wbNat Q (5 * p) : ℝ) * ((∏ q ∈ (5 * p).primeFactors, aLocal q) - (∏ q ∈ (5 * p).primeFactors, aLocalGen (-1) q)) +
         (wcInt Q (5 * p) : ℝ) * ((∏ q ∈ (5 * p).primeFactors, aLocalGen (2 * N + 1) q) - (∏ q ∈ (5 * p).primeFactors, aLocalGen (-1) q))) =
      ∑ p ∈ ({7, 11, 13, 17, 19, 23, 29} : Finset ℕ),
        (if 5 * p ≤ Q then
          ((wbNat Q (5 * p) : ℝ) * ab p) * ((kN 5 : ℝ) * del 5) + ((wbNat Q (5 * p) : ℝ) * ab 5) * ((kN p : ℝ) * del p) +
          (wbNat Q (5 * p) : ℝ) * ((kN 5 : ℝ) * del 5 * ((kN p : ℝ) * del p)) +
          ((wcInt Q (5 * p) : ℝ) * ab p) * ((k2 5 : ℝ) * del 5) + ((wcInt Q (5 * p) : ℝ) * ab 5) * ((k2 p : ℝ) * del p) +
          (wcInt Q (5 * p) : ℝ) * ((k2 5 : ℝ) * del 5 * ((k2 p : ℝ) * del p)) else 0) := by
      rw [show p5List.toFinset = {7, 11, 13, 17, 19, 23, 29} by ext x; simp [p5List], Finset.sum_filter]
      apply Finset.sum_congr rfl; intro p hp
      split_ifs
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hpair_eq 5 _ (by decide) (by decide) (by decide)
      · rfl
    have hs_p7 : ∑ p ∈ p7List.toFinset.filter (fun p => 7 * p ≤ Q),
        ((wbNat Q (7 * p) : ℝ) * ((∏ q ∈ (7 * p).primeFactors, aLocal q) - (∏ q ∈ (7 * p).primeFactors, aLocalGen (-1) q)) +
         (wcInt Q (7 * p) : ℝ) * ((∏ q ∈ (7 * p).primeFactors, aLocalGen (2 * N + 1) q) - (∏ q ∈ (7 * p).primeFactors, aLocalGen (-1) q))) =
      ∑ p ∈ ({11, 13, 17, 19} : Finset ℕ),
        (if 7 * p ≤ Q then
          ((wbNat Q (7 * p) : ℝ) * ab p) * ((kN 7 : ℝ) * del 7) + ((wbNat Q (7 * p) : ℝ) * ab 7) * ((kN p : ℝ) * del p) +
          (wbNat Q (7 * p) : ℝ) * ((kN 7 : ℝ) * del 7 * ((kN p : ℝ) * del p)) +
          ((wcInt Q (7 * p) : ℝ) * ab p) * ((k2 7 : ℝ) * del 7) + ((wcInt Q (7 * p) : ℝ) * ab 7) * ((k2 p : ℝ) * del p) +
          (wcInt Q (7 * p) : ℝ) * ((k2 7 : ℝ) * del 7 * ((k2 p : ℝ) * del p)) else 0) := by
      rw [show p7List.toFinset = {11, 13, 17, 19} by ext x; simp [p7List], Finset.sum_filter]
      apply Finset.sum_congr rfl; intro p hp
      split_ifs
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact hpair_eq 7 _ (by decide) (by decide) (by decide)
      · rfl
    have h143 := hpair_eq 11 13 (by decide) (by decide) (by decide)
    rw [show (11 : ℕ) * 13 = 143 by decide] at h143
    have hlin_sum : ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q),
        ((wbNat Q p : ℝ) * ((∏ q ∈ p.primeFactors, aLocal q) - (∏ q ∈ p.primeFactors, aLocalGen (-1) q)) +
         (wcInt Q p : ℝ) * ((∏ q ∈ p.primeFactors, aLocalGen (2 * N + 1) q) - (∏ q ∈ p.primeFactors, aLocalGen (-1) q))) =
      ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), ((kN p : ℝ) * del p * (wbNat Q p : ℝ) + (k2 p : ℝ) * del p * (wcInt Q p : ℝ)) := by
      apply Finset.sum_congr rfl; intro p hp
      rw [hlin_p p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)]; ring
    -- Expand finite sums over {5,7,11,13,17,19,23,29}, {7..29}, {11..19} and close by linarith!
    simp only [mul_add, Finset.sum_add_distrib] at hpull_lin ⊢
    have hsum8 (f : ℕ → ℝ) :
        ∑ p ∈ ({5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), f p =
        f 5 + f 7 + f 11 + f 13 + f 17 + f 19 + f 23 + f 29 := by
      rw [show ({5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) = insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 {29})))))) from rfl]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    rw [hsum8, hsum8] at hpull_lin
    have hswap_ab (x y w : ℝ) (q : ℕ) : (x * y) * (w * ab q) = (w * ab q) * (x * y) := mul_comm _ _
    simp only [Nat.reduceEqDiff, ↓reduceIte, mul_add, mul_ite, mul_zero, hswap_ab] at hpull_lin
    rw [show ({7, 11, 13, 17, 19, 23, 29} : Finset ℕ) = insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 {29}))))) from rfl] at hs_p5
    rw [Finset.sum_insert (by simp : (7 : ℕ) ∉ ({11, 13, 17, 19, 23, 29} : Finset ℕ)),
      Finset.sum_insert (by simp : (11 : ℕ) ∉ ({13, 17, 19, 23, 29} : Finset ℕ)),
      Finset.sum_insert (by simp : (13 : ℕ) ∉ ({17, 19, 23, 29} : Finset ℕ)),
      Finset.sum_insert (by simp : (17 : ℕ) ∉ ({19, 23, 29} : Finset ℕ)),
      Finset.sum_insert (by simp : (19 : ℕ) ∉ ({23, 29} : Finset ℕ)),
      Finset.sum_insert (by simp : (23 : ℕ) ∉ ({29} : Finset ℕ)), Finset.sum_singleton] at hs_p5
    rw [show ({11, 13, 17, 19} : Finset ℕ) = insert 11 (insert 13 (insert 17 {19})) from rfl] at hs_p7
    rw [Finset.sum_insert (by simp : (11 : ℕ) ∉ ({13, 17, 19} : Finset ℕ)),
      Finset.sum_insert (by simp : (13 : ℕ) ∉ ({17, 19} : Finset ℕ)),
      Finset.sum_insert (by simp : (17 : ℕ) ∉ ({19} : Finset ℕ)), Finset.sum_singleton] at hs_p7
    rw [hbm_rw]
    have hcombine_m :
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q),
          mWt Q (fun q => 987 * (Q : ℝ) - 100 * (q : ℝ)) (fun q => ∏ p ∈ q.primeFactors, aLocal p) m * (∏ p ∈ m.primeFactors, aLocal p) +
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q),
          mWt Q (fun q => 50 * (q : ℝ)) (fun q => ∏ p ∈ q.primeFactors, aLocalGen (2 * N + 1) p) m * (∏ p ∈ m.primeFactors, aLocalGen (2 * N + 1) p) +
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q),
          mWt Q (fun q => 50 * (q : ℝ)) (fun q => ∏ p ∈ q.primeFactors, aLocalGen (-1) p) m * (∏ p ∈ m.primeFactors, aLocalGen (-1) p) =
        ∑ m ∈ mAll.toFinset.filter (fun m => m ≤ Q),
          ((wbNat Q m : ℝ) * (∏ p ∈ m.primeFactors, aLocal p) +
           (wcInt Q m : ℝ) * (∏ p ∈ m.primeFactors, aLocalGen (2 * N + 1) p) +
           (wcInt Q m : ℝ) * (∏ p ∈ m.primeFactors, aLocalGen (-1) p)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact hM_eq
    have hD_add := show
      ((987 * (Q : ℝ) - 100 * 2) * 1 + (987 * (Q : ℝ) - 100 * 3) * 2 + (987 * (Q : ℝ) - 100 * 6) * 2) +
      (50 * 2 * (-1) + 50 * 3 * (-1) + 50 * 6 * 1) +
      (50 * 2 * (-1) + 50 * 3 * (-1) + 50 * 6 * 1) =
      ((987 * (Q : ℝ) - 200) * 1 + (987 * (Q : ℝ) - 300) * 2 + (987 * (Q : ℝ) - 600) * 2) +
      (100 * (-1) + 150 * (-1) + 300 * 1) * 2 by ring
    have hmid_eq :
        ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), (wbNat Q p : ℝ) * ((kN p : ℝ) * del p) +
        ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), (wcInt Q p : ℝ) * ((k2 p : ℝ) * del p) =
        ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), ((kN p : ℝ) * del p * (wbNat Q p : ℝ) + (k2 p : ℝ) * del p * (wcInt Q p : ℝ)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _; ring
    have h143_if : (if 143 ≤ Q then (wbNat Q 143 : ℝ) * ((∏ q ∈ (143 : ℕ).primeFactors, aLocal q) - (∏ q ∈ (143 : ℕ).primeFactors, aLocalGen (-1) q)) +
        (wcInt Q 143 : ℝ) * ((∏ q ∈ (143 : ℕ).primeFactors, aLocalGen (2 * N + 1) q) - (∏ q ∈ (143 : ℕ).primeFactors, aLocalGen (-1) q)) else 0) =
      (if 143 ≤ Q then ((wbNat Q 143 : ℝ) * ab 13) * ((kN 11 : ℝ) * del 11) + ((wbNat Q 143 : ℝ) * ab 11) * ((kN 13 : ℝ) * del 13) +
        (wbNat Q 143 : ℝ) * ((kN 11 : ℝ) * del 11 * ((kN 13 : ℝ) * del 13)) +
        ((wcInt Q 143 : ℝ) * ab 13) * ((k2 11 : ℝ) * del 11) + ((wcInt Q 143 : ℝ) * ab 11) * ((k2 13 : ℝ) * del 13) +
        (wcInt Q 143 : ℝ) * ((k2 11 : ℝ) * del 11 * ((k2 13 : ℝ) * del 13)) else 0) := by
      split_ifs; exact h143; rfl
    rw [h143_if] at hdiff_decomp
    rw [hs_p5, hs_p7, hlin_sum] at hdiff_decomp
    have hre_if (P : Prop) [Decidable P] (u1 u2 u3 u4 u5 u6 : ℝ) :
        (if P then u1 + u2 + u3 + u4 + u5 + u6 else 0) =
        (if P then u1 else 0) + (if P then u2 else 0) + (if P then u3 else 0) +
        (if P then u4 else 0) + (if P then u5 else 0) + (if P then u6 else 0) := by
      split_ifs <;> ring
    have hre_if2 (P : Prop) [Decidable P] (u1 u2 : ℝ) :
        (if P then u1 + u2 else 0) = (if P then u1 else 0) + (if P then u2 else 0) := by
      split_ifs <;> ring
    simp only [show (5 : ℕ) * 7 = 35 by decide, show (5 : ℕ) * 11 = 55 by decide, show (5 : ℕ) * 13 = 65 by decide,
      show (5 : ℕ) * 17 = 85 by decide, show (5 : ℕ) * 19 = 95 by decide, show (5 : ℕ) * 23 = 115 by decide,
      show (5 : ℕ) * 29 = 145 by decide, show (7 : ℕ) * 11 = 77 by decide, show (7 : ℕ) * 13 = 91 by decide,
      show (7 : ℕ) * 17 = 119 by decide, show (7 : ℕ) * 19 = 133 by decide, hre_if, Finset.sum_add_distrib] at hdiff_decomp
    conv_rhs at hsum_all_eq => rw [Finset.sum_add_distrib]
    simp only [hre_if2, Nat.cast_ofNat, ↓reduceIte, Nat.reduceEqDiff, mul_add, mul_ite, mul_zero, hswap_ab]
    have h1' :
        ∑ m ∈ mAll.toFinset with m ≤ Q,
          mWt Q (fun q => 987 * ↑Q - 100 * ↑q) (fun q => ∏ p ∈ q.primeFactors, aLocal p) m * ∏ p ∈ m.primeFactors, aLocal p +
        ∑ m ∈ mAll.toFinset with m ≤ Q,
          mWt Q (fun q => 50 * ↑q) (fun q => ∏ p ∈ q.primeFactors, aLocalGen (2 * ↑N + 1) p) m * ∏ p ∈ m.primeFactors, aLocalGen (2 * ↑N + 1) p +
        ∑ m ∈ mAll.toFinset with m ≤ Q,
          mWt Q (fun q => 50 * ↑q) (fun q => ∏ p ∈ q.primeFactors, aLocalGen (-1) p) m * ∏ p ∈ m.primeFactors, aLocalGen (-1) p =
        ∑ m ∈ mAll.toFinset with m ≤ Q, (↑(wbNat Q m) + 2 * ↑(wcInt Q m)) * ∏ p ∈ m.primeFactors, aLocalGen (-1) p +
        (∑ x ∈ mAll.toFinset with x ≤ Q, ↑(wbNat Q x) * (∏ p ∈ x.primeFactors, aLocal p - ∏ p ∈ x.primeFactors, aLocalGen (-1) p) +
         ∑ x ∈ mAll.toFinset with x ≤ Q, ↑(wcInt Q x) * (∏ p ∈ x.primeFactors, aLocalGen (2 * ↑N + 1) p - ∏ p ∈ x.primeFactors, aLocalGen (-1) p)) := by
      rw [hcombine_m]; linarith only [hsum_all_eq]
    have hrhs_re (c0 c1 m1 c2 m2 c3 m3 : ℝ) :
        c0 + (c1 + m1) + (c2 + m2) + (c3 + m3) = (c0 + c1 + c2 + c3) + (m1 + m2 + m3) := by ring
    have hD_rhs :
        977 * (987 * (Q : ℝ)) / 1000 +
        ((987 * (Q : ℝ) - 100 * 2) * 1 + ((987 * (Q : ℝ) - 100 * 3) * 2 + (987 * (Q : ℝ) - 100 * 6) * 2)) +
        (50 * 2 * -1 + (50 * 3 * -1 + 50 * 6 * 1)) +
        (50 * 2 * -1 + (50 * 3 * -1 + 50 * 6 * 1)) =
        977 * (987 * (Q : ℝ)) / 1000 +
        ((987 * (Q : ℝ) - 200) * 1 + (987 * (Q : ℝ) - 300) * 2 + (987 * (Q : ℝ) - 600) * 2) +
        (100 * -1 + 150 * -1 + 300 * 1) * 2 := by ring
    have hlhs_re (a b c d e f : ℝ) :
        a + ((b + c) + (d + e)) + f = a + (b + d + ((c + e) + f)) := by ring
    conv_rhs => rw [hrhs_re, h1', hD_rhs, hdiff_decomp]
    conv_lhs => rw [hlhs_re, hpull_lin]
    abel
  -- Step 4: Final combination!
  have hchkR : (lhsC : ℝ) * (chkBig (N + 4) g4 (chkBig N g0 (chkBig (N + 2) gm (mulEnd ge (mulMid gm f0Hi)) fmBig1 fmBig2) feBig1 feBig2) feBig1 feBig2 : ℝ) +
      ((addNeg Q hm he 0 : ℝ) + (addCrossNeg Q hm he : ℝ)) ≤
      (addPos Q gm ge hm he (cBaseTable.getD (Q - 106) 0) : ℝ) + (addCrossPos Q gm ge hm he : ℝ) := by
    exact_mod_cast hchk
  have hlhsC_ge : ((52 / 100 : ℝ) + (30 : ℝ) / (Q : ℝ)) * (987 * (Q : ℝ)) ≤ (lhsC : ℝ) := by
    have hnat : 51324 * Q + 2961000 ≤ lhsC * 100 := by
      have hm := Nat.div_add_mod ((51324 * Q + 2961000) + 99) 100
      have hlt := Nat.mod_lt ((51324 * Q + 2961000) + 99) (by decide : 0 < 100)
      dsimp only [lhsC] at hm ⊢; omega
    have hR : (51324 * (Q : ℝ) + 2961000) ≤ (lhsC : ℝ) * 100 := by exact_mod_cast hnat
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    have hl : ((52 / 100 : ℝ) + (30 : ℝ) / (Q : ℝ)) * (987 * (Q : ℝ)) = (51324 * (Q : ℝ) + 2961000) / 100 := by
      field_simp [hQpos.ne']; ring
    linarith
  have hF_nn : 0 ≤ F_up := by rw [hF_eq]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hF0_nn hmid_nn) hend_nn) (hnn_b (N + 2))) (hnn_b N)) (hnn_b (N + 4))
  have hpos_sub_neg :
      (addPos Q gm ge hm he (cBaseTable.getD (Q - 106) 0) : ℝ) + (addCrossPos Q gm ge hm he : ℝ) -
      ((addNeg Q hm he 0 : ℝ) + (addCrossNeg Q hm he : ℝ)) ≤
      (987 * (Q : ℝ)) * ((∑ q ∈ Icc 1 Q, A q) - (tailApprox + 23 / 1000)) * (S : ℝ) := by
    rw [hpos_eq, hneg_eq]
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_zero]
    have hdiff : (∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), ((kN p : ℝ) * (dNVal Q p : ℝ) + (k2 p : ℝ) * (d2PosVal Q p : ℝ))) -
        (∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), (k2 p : ℝ) * (d2NegVal Q p : ℝ)) =
      ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), ((kN p : ℝ) * (dNVal Q p : ℝ) + (k2 p : ℝ) * ((d2PosVal Q p : ℝ) - (d2NegVal Q p : ℝ))) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro p _; ring
    have hRHS_S := congrArg (fun x => x * (S : ℝ)) hRHS_expand
    rw [add_mul, add_mul] at hRHS_S
    have hadd : (cBaseTable.getD (Q - 106) 0 : ℝ) +
        (∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), ((kN p : ℝ) * (dNVal Q p : ℝ) + (k2 p : ℝ) * ((d2PosVal Q p : ℝ) - (d2NegVal Q p : ℝ)))) +
        ((addCrossPos Q gm ge hm he : ℝ) - (addCrossNeg Q hm he : ℝ)) ≤
        (987 * (Q : ℝ)) * ((∑ q ∈ Icc 1 Q, A q) - (tailApprox + 23 / 1000)) * (S : ℝ) := by
      calc _ ≤ _ := add_le_add (add_le_add hcB hlin_bound) hcross_le
           _ = _ := hRHS_S
    rw [← hdiff] at hadd
    have hlhs_eq :
        (cBaseTable.getD (Q - 106) 0 : ℝ) +
          ∑ x ∈ p148.toFinset.filter (fun p => p ≤ Q),
            (((if x ∣ gm then 2 else if x ∣ ge then 1 else 0 : ℕ) : ℝ) * (dNVal Q x : ℝ) +
             ((if x ∣ hm then 2 else if x ∣ he then 1 else 0 : ℕ) : ℝ) * (d2PosVal Q x : ℝ)) +
          (addCrossPos Q gm ge hm he : ℝ) -
        ((0 : ℝ) +
          ∑ x ∈ p148.toFinset.filter (fun p => p ≤ Q),
            ((if x ∣ hm then 2 else if x ∣ he then 1 else 0 : ℕ) : ℝ) * (d2NegVal Q x : ℝ) +
          (addCrossNeg Q hm he : ℝ)) =
        (cBaseTable.getD (Q - 106) 0 : ℝ) +
          (∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), ((kN p : ℝ) * (dNVal Q p : ℝ) + (k2 p : ℝ) * (d2PosVal Q p : ℝ)) -
           ∑ p ∈ p148.toFinset.filter (fun p => p ≤ Q), (k2 p : ℝ) * (d2NegVal Q p : ℝ)) +
          ((addCrossPos Q gm ge hm he : ℝ) - (addCrossNeg Q hm he : ℝ)) := by
      dsimp only [kN, k2]; ring
    linarith only [hadd, hlhs_eq]
  have hscaled : ((52 / 100 : ℝ) + (30 : ℝ) / (Q : ℝ)) * F_up * ((987 * (Q : ℝ)) * (S : ℝ)) ≤
      ((∑ q ∈ Icc 1 Q, A q) - (tailApprox + 23 / 1000)) * ((987 * (Q : ℝ)) * (S : ℝ)) := by
    calc ((52 / 100 : ℝ) + (30 : ℝ) / (Q : ℝ)) * F_up * ((987 * (Q : ℝ)) * (S : ℝ))
        = (((52 / 100 : ℝ) + (30 : ℝ) / (Q : ℝ)) * (987 * (Q : ℝ))) * (F_up * (S : ℝ)) := by ring
      _ ≤ (lhsC : ℝ) * (F_up * (S : ℝ)) := mul_le_mul_of_nonneg_right hlhsC_ge (mul_nonneg hF_nn hSR.le)
      _ ≤ (lhsC : ℝ) * (chkBig (N + 4) g4 (chkBig N g0 (chkBig (N + 2) gm (mulEnd ge (mulMid gm f0Hi)) fmBig1 fmBig2) feBig1 feBig2) feBig1 feBig2 : ℝ) :=
          mul_le_mul_of_nonneg_left hF_le_f5 (Nat.cast_nonneg lhsC)
      _ ≤ (addPos Q gm ge hm he (cBaseTable.getD (Q - 106) 0) : ℝ) + (addCrossPos Q gm ge hm he : ℝ) -
          ((addNeg Q hm he 0 : ℝ) + (addCrossNeg Q hm he : ℝ)) := by linarith
      _ ≤ (987 * (Q : ℝ)) * ((∑ q ∈ Icc 1 Q, A q) - (tailApprox + 23 / 1000)) * (S : ℝ) := hpos_sub_neg
      _ = ((∑ q ∈ Icc 1 Q, A q) - (tailApprox + 23 / 1000)) * ((987 * (Q : ℝ)) * (S : ℝ)) := by ring
  exact le_of_mul_le_mul_right hscaled (mul_pos hDpos hSR)

end OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 :=
  OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3.main
