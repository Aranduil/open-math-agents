import OMAReductions.R_oeis_a344142_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a344142_R1_H1_R1_H2_R1_H1

open Polynomial

/-! ### Part 1: Fast pure-kernel GF(2)[X] Rabin irreducibility checker -/

def mkMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => ((2 ^ b - 1) <<< (2 * b * k)) ||| mkMask k b

def M512 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def M256 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def M128 : ℕ := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
def M64 : ℕ := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
def M32 : ℕ := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
def M16 : ℕ := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
def M8 : ℕ := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
def M4 : ℕ := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def M2 : ℕ := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
def M1 : ℕ := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

lemma M512_eq : M512 = mkMask 2 512 := by decide +kernel
lemma M256_eq : M256 = mkMask 4 256 := by decide +kernel
lemma M128_eq : M128 = mkMask 8 128 := by decide +kernel
lemma M64_eq : M64 = mkMask 16 64 := by decide +kernel
lemma M32_eq : M32 = mkMask 32 32 := by decide +kernel
lemma M16_eq : M16 = mkMask 64 16 := by decide +kernel
lemma M8_eq : M8 = mkMask 128 8 := by decide +kernel
lemma M4_eq : M4 = mkMask 256 4 := by decide +kernel
lemma M2_eq : M2 = mkMask 512 2 := by decide +kernel
lemma M1_eq : M1 = mkMask 1024 1 := by decide +kernel

def mortonStep (b mask f : ℕ) : ℕ :=
  (f ||| (f <<< b)) &&& mask

def mortonSq (f : ℕ) : ℕ :=
  let f := mortonStep 512 M512 f
  let f := mortonStep 256 M256 f
  let f := mortonStep 128 M128 f
  let f := mortonStep 64  M64  f
  let f := mortonStep 32  M32  f
  let f := mortonStep 16  M16  f
  let f := mortonStep 8   M8   f
  let f := mortonStep 4   M4   f
  let f := mortonStep 2   M2   f
  mortonStep 1 M1 f

def sparseStep (n a b c f : ℕ) : ℕ :=
  let mask := (1 <<< n) - 1
  let lo := f &&& mask
  let hi := f >>> n
  lo ^^^ hi ^^^ (hi <<< c) ^^^ (hi <<< b) ^^^ (hi <<< a)

def sqModPenta (n a b c f : ℕ) : ℕ :=
  let s := mortonSq f
  let r1 := sparseStep n a b c s
  sparseStep n a b c r1

def iterSq (n a b c : ℕ) : ℕ → ℕ → ℕ
  | 0, f => f
  | k + 1, f => iterSq n a b c k (sqModPenta n a b c f)

def mkMask16 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => ((2 ^ b - 1) <<< (16 * b * k)) ||| mkMask16 k b

def S128 : ℕ := 0xffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff
def S64 : ℕ := 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff
def S32 : ℕ := 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
def S16 : ℕ := 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
def S8 : ℕ := 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
def S4 : ℕ := 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
def S2 : ℕ := 0x300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
def S1 : ℕ := 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
def LSB16 : ℕ := 0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001

lemma S128_eq : S128 = mkMask16 2 128 := by decide +kernel
lemma S64_eq : S64 = mkMask16 4 64 := by decide +kernel
lemma S32_eq : S32 = mkMask16 8 32 := by decide +kernel
lemma S16_eq : S16 = mkMask16 16 16 := by decide +kernel
lemma S8_eq : S8 = mkMask16 32 8 := by decide +kernel
lemma S4_eq : S4 = mkMask16 64 4 := by decide +kernel
lemma S2_eq : S2 = mkMask16 128 2 := by decide +kernel
lemma S1_eq : S1 = mkMask16 256 1 := by decide +kernel
lemma LSB16_eq :
    LSB16 = S1 ||| (S1 <<< 4096) ||| (S1 <<< 8192) ||| (S1 <<< 12288) ||| (S1 <<< 16384) := by
  decide +kernel

def spread16Step (b mask f : ℕ) : ℕ :=
  (f ||| (f <<< (15 * b))) &&& mask

def pack16_256 (f : ℕ) : ℕ :=
  let f := spread16Step 128 S128 f
  let f := spread16Step 64  S64  f
  let f := spread16Step 32  S32  f
  let f := spread16Step 16  S16  f
  let f := spread16Step 8   S8   f
  let f := spread16Step 4   S4   f
  let f := spread16Step 2   S2   f
  spread16Step 1 S1 f

def pack16 (f : ℕ) : ℕ :=
  let m := (1 <<< 256) - 1
  let c0 := f &&& m
  let c1 := (f >>> 256) &&& m
  let c2 := (f >>> 512) &&& m
  pack16_256 c0 ||| (pack16_256 c1 <<< 4096) ||| (pack16_256 c2 <<< 8192)

def pentaPack16 (n a b c : ℕ) : ℕ :=
  (1 <<< (16 * n)) ||| (1 <<< (16 * a)) ||| (1 <<< (16 * b)) ||| (1 <<< (16 * c)) ||| 1

def stripPrime : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | fuel + 1, n, q =>
    if q ≤ 1 then n else if n % q == 0 then stripPrime fuel (n / q) q else n

def stripAll (n : ℕ) : List ℕ → ℕ
  | [] => n
  | q :: qs => stripAll (stripPrime 10 n q) qs

def isPrimeCheckAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, q, d =>
    if d * d > q then true
    else if q % d == 0 then false
    else isPrimeCheckAux fuel q (d + 1)

def isPrimeCheck (q : ℕ) : Bool :=
  if q < 2 then false else isPrimeCheckAux q q 2

def rabinLoop (n a b c p16 : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | step, cur, [] =>
    if step ≤ n then iterSq n a b c (n - step) cur == 2 else false
  | step, cur, (q, u, v) :: qs =>
    let t := n / q
    if step ≤ t then
      let cur' := iterSq n a b c (t - step) cur
      let w := cur' ^^^ 2
      if u < (1 <<< n) && v < (1 <<< n) &&
          (((pack16 u * pack16 w + pack16 v * p16) &&& LSB16) == 1) then
        rabinLoop n a b c p16 t cur' qs
      else false
    else false

def rabinCheck (n a b c : ℕ) (ps : List (ℕ × ℕ × ℕ)) : Bool :=
  let p16 := pentaPack16 n a b c
  (0 < c) && (c < b) && (b < a) && (2 * a ≤ n) && (n ≤ 616) &&
  (ps.all fun x => isPrimeCheck x.1 && (n % x.1 == 0)) &&
  (stripAll n (ps.map Prod.fst) == 1) &&
  rabinLoop n a b c p16 0 2 ps

/-! ### Part 2: Bit-mask to `(ZMod 2)[X]` bridge -/

noncomputable def toPoly (f : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (Nat.log2 f + 1), if f.testBit i then X ^ i else 0

lemma testBit_false_of_gt_log2 {f k : ℕ} (hk : Nat.log2 f < k) : f.testBit k = false := by
  by_cases hf : f = 0
  · subst hf; simp
  · exact Nat.testBit_lt_two_pow ((Nat.log2_lt hf).mp hk)

lemma toPoly_coeff (f k : ℕ) : (toPoly f).coeff k = if f.testBit k then 1 else 0 := by
  unfold toPoly
  rw [finsetSum_coeff]
  by_cases hk : k < Nat.log2 f + 1
  · rw [Finset.sum_eq_single k]
    · split_ifs <;> simp
    · intro i _ hik
      split_ifs <;> simp [coeff_X_pow, hik.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · have hf : f.testBit k = false := testBit_false_of_gt_log2 (by omega)
    rw [hf, if_neg Bool.false_ne_true]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i ≠ k := by
      have := Finset.mem_range.mp hi
      omega
    split_ifs <;> simp [coeff_X_pow, hik.symm]

lemma toPoly_zero : toPoly 0 = 0 := by
  ext k; simp [toPoly_coeff]

lemma toPoly_one : toPoly 1 = 1 := by
  ext k
  cases k with
  | zero => simp [toPoly_coeff]
  | succ k =>
    have h : (1 : ℕ).testBit (k + 1) = false :=
      Nat.testBit_lt_two_pow (by
        have : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    simp [toPoly_coeff, coeff_one, h]

lemma toPoly_two : toPoly 2 = X := by
  ext k
  rcases k with _ | _ | k
  · simp [toPoly_coeff]
  · simp [toPoly_coeff, show (2 : ℕ).testBit 1 = true by decide]
  · have h : (2 : ℕ).testBit (k + 2) = false :=
      Nat.testBit_lt_two_pow (by
        have : 4 ≤ 2 ^ (k + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    simp [toPoly_coeff, coeff_X, h]

lemma toPoly_xor (f g : ℕ) : toPoly (f ^^^ g) = toPoly f + toPoly g := by
  ext k
  rw [coeff_add, toPoly_coeff, toPoly_coeff, toPoly_coeff, Nat.testBit_xor]
  cases f.testBit k <;> cases g.testBit k <;> decide

lemma toPoly_shiftLeft (f k : ℕ) : toPoly (f <<< k) = toPoly f * X ^ k := by
  ext i
  rw [toPoly_coeff, coeff_mul_X_pow', toPoly_coeff, Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · simp [h]
  · simp [h]

lemma toPoly_split (n f : ℕ) :
    toPoly f = toPoly (f &&& ((1 <<< n) - 1)) + toPoly (f >>> n) * X ^ n := by
  ext k
  rw [coeff_add, coeff_mul_X_pow', toPoly_coeff, toPoly_coeff, toPoly_coeff]
  have hmask : (1 <<< n) - 1 = 2 ^ n - 1 := by simp [Nat.shiftLeft_eq]
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < n
  · have hge : ¬ n ≤ k := by omega
    simp [hk, hge]
  · have hge : n ≤ k := by omega
    have hadd : n + (k - n) = k := by omega
    simp [hk, hge, hadd]

/-! ### Part 3: Morton bit-spreading soundness -/

lemma mkMask_testBit (m b : ℕ) (hb : 0 < b) :
    ∀ k, (mkMask m b).testBit k = (decide (k < 2 * b * m) && decide (k % (2 * b) < b)) := by
  induction m with
  | zero =>
    intro k; simp [mkMask]
  | succ m ih =>
    intro k
    simp only [mkMask, Nat.testBit_lor, Nat.testBit_shiftLeft, ih]
    have hstep : 2 * b * (m + 1) = 2 * b * m + 2 * b := by ring
    by_cases h1 : 2 * b * m ≤ k
    · by_cases h2 : k < 2 * b * (m + 1)
      · have hlt : ¬ k < 2 * b * m := by omega
        have hsub : k - 2 * b * m = k % (2 * b) := by
          have heq : k = (2 * b) * m + (k - 2 * b * m) := by omega
          conv_rhs => rw [heq, Nat.mul_add_mod]
          exact (Nat.mod_eq_of_lt (by omega)).symm
        simp only [h1, h2, hlt, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.or_false, hsub, Nat.testBit_two_pow_sub_one]
      · have hlt : ¬ k < 2 * b * m := by omega
        have hge : ¬ k - 2 * b * m < b := by omega
        simp only [h1, h2, hlt, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.or_false, Nat.testBit_two_pow_sub_one, hge]
    · have h2 : k < 2 * b * (m + 1) := by omega
      have hlt : k < 2 * b * m := by omega
      simp [h1, h2, hlt]

lemma mortonStep_spec {b m f x : ℕ} (hb : 0 < b) (hf : ∀ k ≥ b * m, f.testBit k = false)
    (hx : ∀ k, x.testBit k =
      if k % (4 * b) < 2 * b then f.testBit (2 * b * (k / (4 * b)) + k % (4 * b)) else false) :
    ∀ k, (mortonStep b (mkMask m b) x).testBit k =
      if k % (2 * b) < b then f.testBit (b * (k / (2 * b)) + k % (2 * b)) else false := by
  intro k
  unfold mortonStep
  rw [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftLeft, mkMask_testBit m b hb]
  by_cases hmod : k % (2 * b) < b
  · rw [if_pos hmod]
    by_cases hlim : k < 2 * b * m
    · simp only [hlim, hmod, decide_true, Bool.and_true]
      -- Split on whether k % (4*b) < 2*b or >= 2*b
      have h4 := Nat.mod_lt k (show 0 < 4 * b by omega)
      have hrel : k % (2 * b) = (k % (4 * b)) % (2 * b) := by
        rw [Nat.mod_mod_of_dvd]
        exact ⟨2, by ring⟩
      by_cases hhalf : k % (4 * b) < 2 * b
      · have hk4 : k % (4 * b) < b := by
          rw [Nat.mod_eq_of_lt hhalf] at hrel; omega
        have hx1 : x.testBit k = f.testBit (b * (k / (2 * b)) + k % (2 * b)) := by
          rw [hx, if_pos hhalf]
          congr 1
          have heq : k = (2 * b) * (2 * (k / (4 * b))) + k % (4 * b) := by
            calc k = 4 * b * (k / (4 * b)) + k % (4 * b) := (Nat.div_add_mod k (4 * b)).symm
              _ = (2 * b) * (2 * (k / (4 * b))) + k % (4 * b) := by ring
          have hq : k / (2 * b) = 2 * (k / (4 * b)) := by
            conv_lhs => rw [heq]
            rw [Nat.mul_add_div (show 0 < 2 * b by omega),
              Nat.div_eq_of_lt (show k % (4 * b) < 2 * b by omega), add_zero]
          rw [hq, hrel, Nat.mod_eq_of_lt hhalf]
          ring
        have hx2 : (decide (b ≤ k) && x.testBit (k - b)) = false := by
          by_cases hbk : b ≤ k
          · simp only [hbk, decide_true, Bool.true_and, hx]
            have hkb : ¬ (k - b) % (4 * b) < 2 * b := by
              have hq1 : 1 ≤ k / (4 * b) := by
                by_contra h0
                have hq0 : k / (4 * b) = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)
                have hd := Nat.div_add_mod k (4 * b)
                rw [hq0, mul_zero, zero_add] at hd
                omega
              have hd := Nat.div_add_mod k (4 * b)
              have hmod' : (k - b) % (4 * b) = 3 * b + k % (4 * b) := by
                have heq : k - b = 4 * b * (k / (4 * b) - 1) + (3 * b + k % (4 * b)) := by
                  have hmul : 4 * b * (k / (4 * b)) = 4 * b * (k / (4 * b) - 1) + 4 * b := by
                    have : k / (4 * b) = (k / (4 * b) - 1) + 1 := by omega
                    conv_lhs => rw [this]
                    ring
                  omega
                rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              omega
            simp [hkb]
          · simp [hbk]
        rw [hx1, hx2, Bool.or_false]
      · have hge2b : 2 * b ≤ k % (4 * b) := by omega
        have hmod2b : k % (2 * b) = k % (4 * b) - 2 * b := by
          rw [hrel]
          have heq : k % (4 * b) = (2 * b) * 1 + (k % (4 * b) - 2 * b) := by
            rw [mul_one]; omega
          conv_lhs => rw [heq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hk4 : k % (4 * b) < 3 * b := by omega
        have hbk : b ≤ k := by
          have := Nat.div_add_mod k (4 * b); omega
        have hx1 : x.testBit k = false := by rw [hx, if_neg hhalf]
        have hkb_mod : (k - b) % (4 * b) = k % (4 * b) - b := by
          have hd := Nat.div_add_mod k (4 * b)
          have heq : k - b = 4 * b * (k / (4 * b)) + (k % (4 * b) - b) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hkb_div : (k - b) / (4 * b) = k / (4 * b) := by
          have hd := Nat.div_add_mod k (4 * b)
          have heq : k - b = (4 * b) * (k / (4 * b)) + (k % (4 * b) - b) := by omega
          conv_lhs => rw [heq]
          rw [Nat.mul_add_div (show 0 < 4 * b by omega),
            Nat.div_eq_of_lt (show k % (4 * b) - b < 4 * b by omega), add_zero]
        have hx2 : x.testBit (k - b) = f.testBit (b * (k / (2 * b)) + k % (2 * b)) := by
          rw [hx, if_pos (by omega), hkb_mod, hkb_div]
          congr 1
          have heq : k = (2 * b) * (2 * (k / (4 * b)) + 1) + (k % (4 * b) - 2 * b) := by
            have hd := Nat.div_add_mod k (4 * b)
            have hr : (2 * b) * (2 * (k / (4 * b)) + 1) = 4 * b * (k / (4 * b)) + 2 * b := by ring
            omega
          have hq : k / (2 * b) = 2 * (k / (4 * b)) + 1 := by
            conv_lhs => rw [heq]
            rw [Nat.mul_add_div (show 0 < 2 * b by omega),
              Nat.div_eq_of_lt (show k % (4 * b) - 2 * b < 2 * b by omega), add_zero]
          rw [hq, hmod2b]
          have hr : b * (2 * (k / (4 * b)) + 1) = 2 * b * (k / (4 * b)) + b := by ring
          omega
        simp [hx1, hbk, hx2]
    · simp only [hlim, decide_false, Bool.false_and, Bool.and_false]
      symm
      apply hf
      have hm_le : m ≤ k / (2 * b) :=
        (Nat.le_div_iff_mul_le (show 0 < 2 * b by omega)).mpr (by rw [mul_comm]; omega)
      exact le_trans (Nat.mul_le_mul_left b hm_le) (Nat.le_add_right _ _)
  · simp [hmod]

lemma mortonSq_testBit {f : ℕ} (hf : ∀ k ≥ 1024, f.testBit k = false) :
    ∀ k, (mortonSq f).testBit k = if k % 2 = 0 then f.testBit (k / 2) else false := by
  have h0 : ∀ k, f.testBit k =
      if k % (4 * 512) < 2 * 512 then f.testBit (2 * 512 * (k / (4 * 512)) + k % (4 * 512)) else false := by
    intro k
    by_cases hk : k < 1024
    · have h1 : k % 2048 = k := Nat.mod_eq_of_lt (by omega)
      have h2 : k / 2048 = 0 := Nat.div_eq_of_lt (by omega)
      simp [h1, h2, hk]
    · have hfl : f.testBit k = false := hf k (by omega)
      rw [hfl]
      split_ifs with hlt
      · symm
        apply hf
        have hd := Nat.div_add_mod k 2048
        have hq : 1 ≤ k / 2048 := by omega
        omega
      · rfl
  have h05 := mortonStep_spec (b := 512) (m := 2) (by norm_num) hf h0
  have h1 := mortonStep_spec (b := 256) (m := 4) (by norm_num) hf h05
  have h2 := mortonStep_spec (b := 128) (m := 8) (by norm_num) hf h1
  have h3 := mortonStep_spec (b := 64)  (m := 16) (by norm_num) hf h2
  have h4 := mortonStep_spec (b := 32)  (m := 32) (by norm_num) hf h3
  have h5 := mortonStep_spec (b := 16)  (m := 64) (by norm_num) hf h4
  have h6 := mortonStep_spec (b := 8)   (m := 128) (by norm_num) hf h5
  have h7 := mortonStep_spec (b := 4)   (m := 256) (by norm_num) hf h6
  have h8 := mortonStep_spec (b := 2)   (m := 512) (by norm_num) hf h7
  have h9 := mortonStep_spec (b := 1)   (m := 1024) (by norm_num) hf h8
  intro k
  have hk := h9 k
  rw [← M512_eq, ← M256_eq, ← M128_eq, ← M64_eq, ← M32_eq, ← M16_eq, ← M8_eq, ← M4_eq, ← M2_eq, ← M1_eq] at hk
  change (mortonSq f).testBit k = _ at hk
  rw [hk]
  by_cases he : k % 2 = 0
  · simp [he]
  · have : ¬ k % 2 < 1 := by omega
    simp [he, this]

lemma toPoly_mortonSq {f : ℕ} (hf : ∀ k ≥ 1024, f.testBit k = false) :
    toPoly (mortonSq f) = (toPoly f) ^ 2 := by
  have hsq : (toPoly f) ^ 2 =
      ∑ i ∈ Finset.range (Nat.log2 f + 1), if f.testBit i then (X : (ZMod 2)[X]) ^ (2 * i) else 0 := by
    unfold toPoly
    have hsum2 : ∀ (s : Finset ℕ) (g : ℕ → (ZMod 2)[X]),
        (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, (g i) ^ 2 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
    rw [hsum2]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · rw [← pow_mul, mul_comm]
    · simp
  ext k
  rw [toPoly_coeff, mortonSq_testBit hf, hsq, finsetSum_coeff]
  by_cases he : k % 2 = 0
  · rw [if_pos he]
    by_cases hlt : k / 2 < Nat.log2 f + 1
    · rw [Finset.sum_eq_single (k / 2)]
      · have hk2 : 2 * (k / 2) = k := by omega
        rw [hk2]
        split_ifs <;> simp
      · intro i _ hik
        have hne : k ≠ 2 * i := by omega
        split_ifs <;> simp [coeff_X_pow, hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · have hfb : f.testBit (k / 2) = false := testBit_false_of_gt_log2 (by omega)
      rw [hfb, if_neg Bool.false_ne_true]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hne : k ≠ 2 * i := by have := Finset.mem_range.mp hi; omega
      split_ifs <;> simp [coeff_X_pow, hne]
  · rw [if_neg he, if_neg Bool.false_ne_true]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : k ≠ 2 * i := by omega
    split_ifs <;> simp [coeff_X_pow, hne]

/-! ### Part 4: Sparse reduction & GCD soundness -/

def pentaNat (n a b c : ℕ) : ℕ :=
  (1 <<< n) ||| (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| 1

lemma testBit_one_shiftLeft (m k : ℕ) : (1 <<< m).testBit k = decide (k = m) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hm : k = m
  · subst hm; simp
  · by_cases hle : m ≤ k
    · have hpos : 1 ≤ k - m := by omega
      have htb : (1 : ℕ).testBit (k - m) = false := by
        apply Nat.testBit_lt_two_pow
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - m) := Nat.pow_le_pow_right (by norm_num) hpos
      simp [hm, hle, htb]
    · simp [hm, hle]

lemma toPoly_penta {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    toPoly (pentaNat n a b c) = X ^ n + X ^ a + X ^ b + X ^ c + 1 := by
  have hxor : pentaNat n a b c =
      ((((1 <<< n) ^^^ (1 <<< a)) ^^^ (1 <<< b)) ^^^ (1 <<< c)) ^^^ 1 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [pentaNat, Nat.testBit_lor, Nat.testBit_xor, testBit_one_shiftLeft]
    have hbit0 : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa using testBit_one_shiftLeft 0 k
    rw [hbit0]
    cases hn' : decide (k = n) <;> cases ha' : decide (k = a) <;>
      cases hb' : decide (k = b) <;> cases hc' : decide (k = c) <;>
      cases h0' : decide (k = 0) <;>
      simp_all <;> omega
  rw [hxor, toPoly_xor, toPoly_xor, toPoly_xor, toPoly_xor,
    toPoly_shiftLeft, toPoly_shiftLeft, toPoly_shiftLeft, toPoly_shiftLeft,
    toPoly_one, one_mul, one_mul, one_mul, one_mul]

lemma penta_natDegree {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    (toPoly (pentaNat n a b c)).natDegree = n := by
  rw [toPoly_penta hc hcb hba han]
  have hle : (X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]).natDegree < n := by
    have h1 : (X ^ a : (ZMod 2)[X]).natDegree ≤ a := natDegree_X_pow_le a
    have h2 : (X ^ b : (ZMod 2)[X]).natDegree ≤ b := natDegree_X_pow_le b
    have h3 : (X ^ c : (ZMod 2)[X]).natDegree ≤ c := natDegree_X_pow_le c
    have h4 : (1 : (ZMod 2)[X]).natDegree = 0 := natDegree_one
    have := natDegree_add_le (X ^ a + X ^ b + X ^ c : (ZMod 2)[X]) 1
    have := natDegree_add_le (X ^ a + X ^ b : (ZMod 2)[X]) (X ^ c)
    have := natDegree_add_le (X ^ a : (ZMod 2)[X]) (X ^ b)
    omega
  rw [show (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) =
      X ^ n + (X ^ a + X ^ b + X ^ c + 1) by ring]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hle), natDegree_X_pow]

lemma penta_support_card {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    (toPoly (pentaNat n a b c)).support.card = 5 := by
  have hsup : (toPoly (pentaNat n a b c)).support = {n, a, b, c, 0} := by
    ext k
    rw [mem_support_iff, toPoly_coeff]
    simp only [pentaNat, Nat.testBit_lor, testBit_one_shiftLeft,
      Finset.mem_insert, Finset.mem_singleton]
    have hbit0 : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa using testBit_one_shiftLeft 0 k
    rw [hbit0]
    simp only [or_assoc, Bool.or_eq_true, decide_eq_true_eq]
    split_ifs with h <;> simp [h]
  rw [hsup]
  simp [Finset.card_insert_of_notMem, show n ≠ a by omega, show n ≠ b by omega,
    show n ≠ c by omega, show n ≠ 0 by omega, show a ≠ b by omega, show a ≠ c by omega,
    show a ≠ 0 by omega, show b ≠ c by omega, show b ≠ 0 by omega, show c ≠ 0 by omega]

lemma dvd_sparseStep_sub {n a b c f : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    toPoly (pentaNat n a b c) ∣ toPoly (sparseStep n a b c f) - toPoly f := by
  unfold sparseStep
  rw [toPoly_xor, toPoly_xor, toPoly_xor, toPoly_xor,
    toPoly_shiftLeft, toPoly_shiftLeft, toPoly_shiftLeft]
  rw [toPoly_split n f]
  rw [toPoly_penta hc hcb hba han]
  refine ⟨toPoly (f >>> n), ?_⟩
  have h2 : ∀ u : (ZMod 2)[X], u + u = 0 := fun u => by
    have : (2 : (ZMod 2)[X]) = 0 := by
      rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
        show (2 : ZMod 2) = 0 by decide, map_zero]
    calc u + u = 2 * u := by ring
      _ = 0 := by rw [this, zero_mul]
  have hsub : ∀ u v : (ZMod 2)[X], u - v = u + v := fun u v => by
    rw [sub_eq_add_neg]
    congr 1
    exact (eq_neg_of_add_eq_zero_left (h2 v)).symm
  rw [hsub]
  have hcancel : toPoly (f &&& ((1 <<< n) - 1)) + toPoly (f &&& ((1 <<< n) - 1)) = 0 := h2 _
  calc (toPoly (f &&& ((1 <<< n) - 1)) + toPoly (f >>> n) +
        toPoly (f >>> n) * X ^ c + toPoly (f >>> n) * X ^ b + toPoly (f >>> n) * X ^ a) +
        (toPoly (f &&& ((1 <<< n) - 1)) + toPoly (f >>> n) * X ^ n)
      = (toPoly (f &&& ((1 <<< n) - 1)) + toPoly (f &&& ((1 <<< n) - 1))) +
        (X ^ n + X ^ a + X ^ b + X ^ c + 1) * toPoly (f >>> n) := by ring
    _ = (X ^ n + X ^ a + X ^ b + X ^ c + 1) * toPoly (f >>> n) := by rw [hcancel, zero_add]

lemma lt_two_pow_of_xor {x y m : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m) : x ^^^ y < 2 ^ m :=
  Nat.xor_lt_two_pow hx hy

lemma sparseStep_lt {n a b c d x : ℕ} (hcb : c < b) (hba : b < a)
    (hx : x < 2 ^ (n + d)) :
    sparseStep n a b c x < 2 ^ (max n (d + a)) := by
  unfold sparseStep
  set M := max n (d + a)
  have hlo : x &&& ((1 <<< n) - 1) < 2 ^ M := by
    rw [show (1 <<< n) - 1 = 2 ^ n - 1 by simp [Nat.shiftLeft_eq], Nat.and_two_pow_sub_one_eq_mod]
    exact lt_of_lt_of_le (Nat.mod_lt x (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hhi : x >>> n < 2 ^ d := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]
    exact hx
  have hsh : ∀ k ≤ a, (x >>> n) <<< k < 2 ^ M := by
    intro k hk
    rw [Nat.shiftLeft_eq]
    calc (x >>> n) * 2 ^ k < 2 ^ d * 2 ^ k := Nat.mul_lt_mul_of_pos_right hhi (by positivity)
      _ = 2 ^ (d + k) := (pow_add 2 d k).symm
      _ ≤ 2 ^ (d + a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have hhiM : x >>> n < 2 ^ M := by simpa using hsh 0 (Nat.zero_le a)
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow hlo hhiM) (hsh c (by omega))) (hsh b (by omega))) (hsh a le_rfl)

lemma sqModPenta_lt {n a b c f : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (h2a : 2 * a ≤ n)
    (hn : n ≤ 616) (hf : f < 2 ^ n) :
    sqModPenta n a b c f < 2 ^ n := by
  have hf512 : ∀ k ≥ 1024, f.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hf (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)))
  have hn1 : 1 ≤ n := by omega
  have hs : mortonSq f < 2 ^ (n + (n - 1)) := by
    have hmod : mortonSq f % 2 ^ (n + (n - 1)) = mortonSq f := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < n + (n - 1)
      · simp [hk]
      · simp only [hk, decide_false, Bool.false_and]
        rw [mortonSq_testBit hf512]
        split_ifs with he
        · symm
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hf (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)))
        · rfl
    rw [← hmod]
    exact Nat.mod_lt _ (by positivity)
  unfold sqModPenta
  have hr1 : sparseStep n a b c (mortonSq f) < 2 ^ (n + (a - 1)) := by
    have h := sparseStep_lt hcb hba hs
    have hmax : max n (n - 1 + a) = n + (a - 1) := by omega
    rwa [hmax] at h
  have hr2 := sparseStep_lt hcb hba hr1
  have hmax2 : max n (a - 1 + a) = n := by omega
  rwa [hmax2] at hr2

lemma dvd_sqModPenta_sub {n a b c f : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (h2a : 2 * a ≤ n) (hn : n ≤ 616) (hf : f < 2 ^ n) :
    toPoly (pentaNat n a b c) ∣ toPoly (sqModPenta n a b c f) - (toPoly f) ^ 2 := by
  have han : a < n := by omega
  have hf512 : ∀ k ≥ 1024, f.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hf (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)))
  unfold sqModPenta
  have h1 := dvd_sparseStep_sub (f := mortonSq f) hc hcb hba han
  have h2 := dvd_sparseStep_sub (f := sparseStep n a b c (mortonSq f)) hc hcb hba han
  have hsum := dvd_add h2 h1
  rw [sub_add_sub_cancel, toPoly_mortonSq hf512] at hsum
  exact hsum

lemma iterSq_spec {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (h2a : 2 * a ≤ n) (hn : n ≤ 616) :
    ∀ k f, f < 2 ^ n →
      iterSq n a b c k f < 2 ^ n ∧
      toPoly (pentaNat n a b c) ∣ toPoly (iterSq n a b c k f) - (toPoly f) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro f hf
    exact ⟨hf, by simp [iterSq]⟩
  | succ k ih =>
    intro f hf
    have hf1 : sqModPenta n a b c f < 2 ^ n := sqModPenta_lt hc hcb hba h2a hn hf
    obtain ⟨hlt, hdvd1⟩ := ih (sqModPenta n a b c f) hf1
    refine ⟨hlt, ?_⟩
    have hdvd0 := dvd_sqModPenta_sub hc hcb hba h2a hn hf
    have hpow_dvd : toPoly (pentaNat n a b c) ∣
        (toPoly (sqModPenta n a b c f)) ^ (2 ^ k) - ((toPoly f) ^ 2) ^ (2 ^ k) := by
      -- In char 2, (A - B)^(2^k) = A^(2^k) - B^(2^k)!
      have hchar : (toPoly (sqModPenta n a b c f) - (toPoly f) ^ 2) ^ (2 ^ k) =
          (toPoly (sqModPenta n a b c f)) ^ (2 ^ k) - ((toPoly f) ^ 2) ^ (2 ^ k) := by
        rw [sub_pow_char_pow]
      rw [← hchar]
      exact dvd_pow hdvd0 (by positivity)
    have hsum := dvd_add hdvd1 hpow_dvd
    rw [sub_add_sub_cancel, ← pow_mul, ← pow_succ'] at hsum
    exact hsum

/-! ### Part 4b: Kronecker-16 packing & Bezout certificate soundness -/

lemma mkMask16_testBit (m b : ℕ) (hb : 0 < b) :
    ∀ k, (mkMask16 m b).testBit k = (decide (k < 16 * b * m) && decide (k % (16 * b) < b)) := by
  induction m with
  | zero =>
    intro k; simp [mkMask16]
  | succ m ih =>
    intro k
    simp only [mkMask16, Nat.testBit_lor, Nat.testBit_shiftLeft, ih]
    have hstep : 16 * b * (m + 1) = 16 * b * m + 16 * b := by ring
    by_cases h1 : 16 * b * m ≤ k
    · by_cases h2 : k < 16 * b * (m + 1)
      · have hlt : ¬ k < 16 * b * m := by omega
        have hsub : k - 16 * b * m = k % (16 * b) := by
          have heq : k = (16 * b) * m + (k - 16 * b * m) := by omega
          conv_rhs => rw [heq, Nat.mul_add_mod]
          exact (Nat.mod_eq_of_lt (by omega)).symm
        simp only [h1, h2, hlt, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.or_false, hsub, Nat.testBit_two_pow_sub_one]
      · have hlt : ¬ k < 16 * b * m := by omega
        have hge : ¬ k - 16 * b * m < b := by omega
        simp only [h1, h2, hlt, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.or_false, Nat.testBit_two_pow_sub_one, hge]
    · have h2 : k < 16 * b * (m + 1) := by omega
      have hlt : k < 16 * b * m := by omega
      simp [h1, h2, hlt]

lemma spread16Step_spec {b m f x : ℕ} (hb : 0 < b) (hf : ∀ k ≥ b * m, f.testBit k = false)
    (hx : ∀ k, x.testBit k =
      if k % (32 * b) < 2 * b then f.testBit (2 * b * (k / (32 * b)) + k % (32 * b)) else false) :
    ∀ k, (spread16Step b (mkMask16 m b) x).testBit k =
      if k % (16 * b) < b then f.testBit (b * (k / (16 * b)) + k % (16 * b)) else false := by
  intro k
  unfold spread16Step
  rw [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftLeft, mkMask16_testBit m b hb]
  by_cases hmod : k % (16 * b) < b
  · rw [if_pos hmod]
    by_cases hlim : k < 16 * b * m
    · simp only [hlim, hmod, decide_true, Bool.and_true]
      have h32 := Nat.mod_lt k (show 0 < 32 * b by omega)
      have hrel : k % (16 * b) = (k % (32 * b)) % (16 * b) := by
        rw [Nat.mod_mod_of_dvd]
        exact ⟨2, by ring⟩
      by_cases hhalf : k % (32 * b) < 16 * b
      · have hk32 : k % (32 * b) < b := by
          rw [Nat.mod_eq_of_lt hhalf] at hrel; omega
        have hx1 : x.testBit k = f.testBit (b * (k / (16 * b)) + k % (16 * b)) := by
          rw [hx, if_pos (by omega)]
          congr 1
          have heq : k = (16 * b) * (2 * (k / (32 * b))) + k % (32 * b) := by
            calc k = 32 * b * (k / (32 * b)) + k % (32 * b) := (Nat.div_add_mod k (32 * b)).symm
              _ = (16 * b) * (2 * (k / (32 * b))) + k % (32 * b) := by ring
          have hq : k / (16 * b) = 2 * (k / (32 * b)) := by
            conv_lhs => rw [heq]
            rw [Nat.mul_add_div (show 0 < 16 * b by omega),
              Nat.div_eq_of_lt (show k % (32 * b) < 16 * b by omega), add_zero]
          rw [hq, hrel, Nat.mod_eq_of_lt hhalf]
          ring
        have hx2 : (decide (15 * b ≤ k) && x.testBit (k - 15 * b)) = false := by
          by_cases hbk : 15 * b ≤ k
          · simp only [hbk, decide_true, Bool.true_and, hx]
            have hkb : ¬ (k - 15 * b) % (32 * b) < 2 * b := by
              have hq1 : 1 ≤ k / (32 * b) := by
                by_contra h0
                have hq0 : k / (32 * b) = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)
                have hd := Nat.div_add_mod k (32 * b)
                rw [hq0, mul_zero, zero_add] at hd
                omega
              have hd := Nat.div_add_mod k (32 * b)
              have hmod' : (k - 15 * b) % (32 * b) = 17 * b + k % (32 * b) := by
                have heq : k - 15 * b = 32 * b * (k / (32 * b) - 1) + (17 * b + k % (32 * b)) := by
                  have hmul : 32 * b * (k / (32 * b)) = 32 * b * (k / (32 * b) - 1) + 32 * b := by
                    have : k / (32 * b) = (k / (32 * b) - 1) + 1 := by omega
                    conv_lhs => rw [this]
                    ring
                  omega
                rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              omega
            simp [hkb]
          · simp [hbk]
        rw [hx1, hx2, Bool.or_false]
      · have hge16 : 16 * b ≤ k % (32 * b) := by omega
        have hmod16 : k % (16 * b) = k % (32 * b) - 16 * b := by
          rw [hrel]
          have heq : k % (32 * b) = (16 * b) * 1 + (k % (32 * b) - 16 * b) := by
            rw [mul_one]; omega
          conv_lhs => rw [heq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hk32 : k % (32 * b) < 17 * b := by omega
        have hbk : 15 * b ≤ k := by
          have := Nat.div_add_mod k (32 * b); omega
        have hx1 : x.testBit k = false := by rw [hx, if_neg (by omega)]
        have hkb_mod : (k - 15 * b) % (32 * b) = k % (32 * b) - 15 * b := by
          have hd := Nat.div_add_mod k (32 * b)
          have heq : k - 15 * b = 32 * b * (k / (32 * b)) + (k % (32 * b) - 15 * b) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hkb_div : (k - 15 * b) / (32 * b) = k / (32 * b) := by
          have hd := Nat.div_add_mod k (32 * b)
          have heq : k - 15 * b = (32 * b) * (k / (32 * b)) + (k % (32 * b) - 15 * b) := by omega
          conv_lhs => rw [heq]
          rw [Nat.mul_add_div (show 0 < 32 * b by omega),
            Nat.div_eq_of_lt (show k % (32 * b) - 15 * b < 32 * b by omega), add_zero]
        have hx2 : x.testBit (k - 15 * b) = f.testBit (b * (k / (16 * b)) + k % (16 * b)) := by
          rw [hx, if_pos (by omega), hkb_mod, hkb_div]
          congr 1
          have heq : k = (16 * b) * (2 * (k / (32 * b)) + 1) + (k % (32 * b) - 16 * b) := by
            have hd := Nat.div_add_mod k (32 * b)
            have hr : (16 * b) * (2 * (k / (32 * b)) + 1) = 32 * b * (k / (32 * b)) + 16 * b := by ring
            omega
          have hq : k / (16 * b) = 2 * (k / (32 * b)) + 1 := by
            conv_lhs => rw [heq]
            rw [Nat.mul_add_div (show 0 < 16 * b by omega),
              Nat.div_eq_of_lt (show k % (32 * b) - 16 * b < 16 * b by omega), add_zero]
          rw [hq, hmod16]
          have hr : b * (2 * (k / (32 * b)) + 1) = 2 * b * (k / (32 * b)) + b := by ring
          omega
        simp [hx1, hbk, hx2]
    · simp only [hlim, decide_false, Bool.false_and, Bool.and_false]
      symm
      apply hf
      have hm_le : m ≤ k / (16 * b) :=
        (Nat.le_div_iff_mul_le (show 0 < 16 * b by omega)).mpr (by rw [mul_comm]; omega)
      exact le_trans (Nat.mul_le_mul_left b hm_le) (Nat.le_add_right _ _)
  · simp [hmod]

lemma pack16_256_testBit {f : ℕ} (hf : ∀ k ≥ 256, f.testBit k = false) :
    ∀ k, (pack16_256 f).testBit k = if k % 16 = 0 then f.testBit (k / 16) else false := by
  have h0 : ∀ k, f.testBit k =
      if k % (32 * 128) < 2 * 128 then f.testBit (2 * 128 * (k / (32 * 128)) + k % (32 * 128)) else false := by
    intro k
    by_cases hk : k < 256
    · have h1 : k % 4096 = k := Nat.mod_eq_of_lt (by omega)
      have h2 : k / 4096 = 0 := Nat.div_eq_of_lt (by omega)
      simp [h1, h2, hk]
    · have hfl : f.testBit k = false := hf k (by omega)
      rw [hfl]
      split_ifs with hlt
      · symm
        apply hf
        have hd := Nat.div_add_mod k 4096
        have hq : 1 ≤ k / 4096 := by omega
        omega
      · rfl
  have h1 := spread16Step_spec (b := 128) (m := 2) (by norm_num) hf h0
  have h2 := spread16Step_spec (b := 64)  (m := 4) (by norm_num) hf h1
  have h3 := spread16Step_spec (b := 32)  (m := 8) (by norm_num) hf h2
  have h4 := spread16Step_spec (b := 16)  (m := 16) (by norm_num) hf h3
  have h5 := spread16Step_spec (b := 8)   (m := 32) (by norm_num) hf h4
  have h6 := spread16Step_spec (b := 4)   (m := 64) (by norm_num) hf h5
  have h7 := spread16Step_spec (b := 2)   (m := 128) (by norm_num) hf h6
  have h8 := spread16Step_spec (b := 1)   (m := 256) (by norm_num) hf h7
  intro k
  have hk := h8 k
  rw [← S128_eq, ← S64_eq, ← S32_eq, ← S16_eq, ← S8_eq, ← S4_eq, ← S2_eq, ← S1_eq] at hk
  change (pack16_256 f).testBit k = _ at hk
  rw [hk]
  by_cases he : k % 16 = 0
  · simp [he]
  · have : ¬ k % 16 < 1 := by omega
    simp [he, this]

lemma pack16_testBit {f : ℕ} (hf : ∀ j ≥ 768, f.testBit j = false) :
    ∀ k, (pack16 f).testBit k = if k % 16 = 0 then f.testBit (k / 16) else false := by
  intro k
  unfold pack16
  dsimp only
  have hmask : (1 <<< 256) - 1 = 2 ^ 256 - 1 := by simp [Nat.shiftLeft_eq]
  have hchunk : ∀ x : ℕ, ∀ j ≥ 256, (x &&& ((1 <<< 256) - 1)).testBit j = false := by
    intro x j hj
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
    simp [show ¬ j < 256 by omega]
  have hc0 := pack16_256_testBit (hchunk f)
  have hc1 := pack16_256_testBit (hchunk (f >>> 256))
  have hc2 := pack16_256_testBit (hchunk (f >>> 512))
  rw [Nat.testBit_lor, Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    hc0, hc1, hc2]
  simp only [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  clear hmask hchunk hc0 hc1 hc2
  by_cases hmod : k % 16 = 0
  · rw [if_pos hmod]
    have hmod1 : 4096 ≤ k → (k - 4096) % 16 = 0 := fun _ => by omega
    have hmod2 : 8192 ≤ k → (k - 8192) % 16 = 0 := fun _ => by omega
    by_cases hk1 : k < 4096
    · have hlt : k / 16 < 256 := by omega
      have hge1 : ¬ 4096 ≤ k := by omega
      have hge2 : ¬ 8192 ≤ k := by omega
      simp [hmod, hlt, hge1, hge2]
    · by_cases hk2 : k < 8192
      · have hge1 : 4096 ≤ k := by omega
        have hge2 : ¬ 8192 ≤ k := by omega
        have hlt0 : ¬ k / 16 < 256 := by omega
        have hlt1 : (k - 4096) / 16 < 256 := by omega
        have hidx : 256 + (k - 4096) / 16 = k / 16 := by omega
        simp [hmod, hlt0, hge1, hge2, hmod1 hge1, hlt1, hidx]
      · by_cases hk3 : k < 12288
        · have hge1 : 4096 ≤ k := by omega
          have hge2 : 8192 ≤ k := by omega
          have hlt0 : ¬ k / 16 < 256 := by omega
          have hlt1 : ¬ (k - 4096) / 16 < 256 := by omega
          have hlt2 : (k - 8192) / 16 < 256 := by omega
          have hidx : 512 + (k - 8192) / 16 = k / 16 := by omega
          simp [hmod, hlt0, hge1, hge2, hmod1 hge1, hmod2 hge2, hlt1, hlt2, hidx]
        · have hge1 : 4096 ≤ k := by omega
          have hge2 : 8192 ≤ k := by omega
          have hlt0 : ¬ k / 16 < 256 := by omega
          have hlt1 : ¬ (k - 4096) / 16 < 256 := by omega
          have hlt2 : ¬ (k - 8192) / 16 < 256 := by clear hlt0 hlt1; omega
          have hfb : f.testBit (k / 16) = false := hf (k / 16) (by clear hlt0 hlt1 hlt2; omega)
          simp [hmod, hlt0, hge1, hge2, hmod1 hge1, hmod2 hge2, hlt1, hlt2, hfb]
  · rw [if_neg hmod]
    have h1 : 4096 ≤ k → (k - 4096) % 16 ≠ 0 := fun _ => by omega
    have h2 : 8192 ≤ k → (k - 8192) % 16 ≠ 0 := fun _ => by omega
    by_cases hk1 : 4096 ≤ k
    · by_cases hk2 : 8192 ≤ k
      · simp [hmod, hk1, hk2, h1 hk1, h2 hk2]
      · simp [hmod, hk1, hk2, h1 hk1]
    · have hk2 : ¬ 8192 ≤ k := by omega
      simp [hmod, hk1, hk2]

lemma LSB16_testBit (k : ℕ) :
    LSB16.testBit k = (decide (k < 16 * 1280) && decide (k % 16 = 0)) := by
  rw [LSB16_eq]
  simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, S1_eq, mkMask16_testBit 256 1 (by norm_num)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

lemma testBit_add_mul_two_pow {S x M : ℕ} (hS : S < 2 ^ M) (k : ℕ) :
    (S + x * 2 ^ M).testBit k = if k < M then S.testBit k else x.testBit (k - M) := by
  have hbit : ∀ n i, n.testBit i = decide (n / 2 ^ i % 2 = 1) := by
    intro n i
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [hbit, hbit, hbit]
  by_cases hk : k < M
  · rw [if_pos hk]
    have hpow : 2 ^ M = 2 ^ (M - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (S + x * 2 ^ M) / 2 ^ k = S / 2 ^ k + x * 2 ^ (M - k) := by
      rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    have heven : 2 ∣ x * 2 ^ (M - k) := by
      have h1 : 1 ≤ M - k := by omega
      have h2 : 2 ^ (M - k) = 2 * 2 ^ (M - k - 1) := by
        conv_lhs => rw [show M - k = (M - k - 1) + 1 by omega, pow_succ']
      rw [h2]
      exact ⟨x * 2 ^ (M - k - 1), by ring⟩
    rw [hdiv]
    rcases heven with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left]
  · rw [if_neg hk]
    have hpow : 2 ^ k = 2 ^ M * 2 ^ (k - M) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv1 : (S + x * 2 ^ M) / 2 ^ M = x := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hS, zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

lemma sum_mul_pow16_lt (N : ℕ) (c : ℕ → ℕ) (hc : ∀ i < N, c i < 2 ^ 16) :
    ∑ i ∈ Finset.range N, c i * (2 ^ 16) ^ i < 2 ^ (16 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range N, c i * (2 ^ 16) ^ i < 2 ^ (16 * N) :=
      ih (fun i hi => hc i (by omega))
    have h2 : c N < 2 ^ 16 := hc N (by omega)
    have hpow : (2 ^ 16) ^ N = 2 ^ (16 * N) := by rw [← pow_mul]
    have hpow2 : 2 ^ (16 * (N + 1)) = 2 ^ 16 * 2 ^ (16 * N) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow, hpow2]
    have hle : c N + 1 ≤ 2 ^ 16 := h2
    calc (∑ i ∈ Finset.range N, c i * (2 ^ 16) ^ i) + c N * 2 ^ (16 * N)
        < 2 ^ (16 * N) + c N * 2 ^ (16 * N) := by omega
      _ = (c N + 1) * 2 ^ (16 * N) := by ring
      _ ≤ 2 ^ 16 * 2 ^ (16 * N) := Nat.mul_le_mul_right _ hle

lemma testBit_sum_mul_pow16 (N : ℕ) (c : ℕ → ℕ) (hc : ∀ i < N, c i < 2 ^ 16) (k : ℕ) :
    (∑ i ∈ Finset.range N, c i * (2 ^ 16) ^ i).testBit k =
    if k / 16 < N then (c (k / 16)).testBit (k % 16) else false := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hlt : ∑ i ∈ Finset.range N, c i * (2 ^ 16) ^ i < 2 ^ (16 * N) :=
      sum_mul_pow16_lt N c (fun i hi => hc i (by omega))
    have hpow : (2 ^ 16) ^ N = 2 ^ (16 * N) := by rw [← pow_mul]
    rw [hpow, testBit_add_mul_two_pow hlt]
    by_cases hk : k < 16 * N
    · rw [if_pos hk, ih (fun i hi => hc i (by omega))]
      have h1 : k / 16 < N := by omega
      have h2 : k / 16 < N + 1 := by omega
      simp [h1, h2]
    · rw [if_neg hk]
      by_cases hk2 : k < 16 * (N + 1)
      · have hq : k / 16 = N := by omega
        have hr : k - 16 * N = k % 16 := by omega
        have hlt2 : k / 16 < N + 1 := by omega
        rw [if_pos hlt2, hq, hr]
      · have hge : ¬ k / 16 < N + 1 := by omega
        rw [if_neg hge]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hc N (by omega))
          (Nat.pow_le_pow_right (by norm_num) (by omega)))

noncomputable def toPolyNat (f : ℕ) : ℕ[X] :=
  ∑ i ∈ Finset.range (Nat.log2 f + 1), if f.testBit i then X ^ i else 0

lemma toPolyNat_coeff (f k : ℕ) : (toPolyNat f).coeff k = if f.testBit k then 1 else 0 := by
  unfold toPolyNat
  rw [finsetSum_coeff]
  by_cases hk : k < Nat.log2 f + 1
  · rw [Finset.sum_eq_single k]
    · split_ifs <;> simp
    · intro i _ hik
      split_ifs <;> simp [coeff_X_pow, hik.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · have hf : f.testBit k = false := testBit_false_of_gt_log2 (by omega)
    rw [hf, if_neg Bool.false_ne_true]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
    split_ifs <;> simp [coeff_X_pow, hik.symm]

lemma toPolyNat_coeff_le_one (f k : ℕ) : (toPolyNat f).coeff k ≤ 1 := by
  rw [toPolyNat_coeff]; split_ifs <;> decide

lemma toPolyNat_natDegree_le {f m : ℕ} (hf : f < 2 ^ m) : (toPolyNat f).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [toPolyNat_coeff]
  have hfb : f.testBit k = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hf (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)))
  simp [hfb]

lemma toPolyNat_map (f : ℕ) : (toPolyNat f).map (Nat.castRingHom (ZMod 2)) = toPoly f := by
  ext k
  rw [Polynomial.coeff_map, toPolyNat_coeff, toPoly_coeff]
  split_ifs <;> simp

lemma toPolyNat_eval_pack16 {f : ℕ} (hf : ∀ j ≥ 768, f.testBit j = false) :
    (toPolyNat f).eval (2 ^ 16) = pack16 f := by
  have hdeg : (toPolyNat f).natDegree < 769 := by
    have hle : (toPolyNat f).natDegree ≤ 768 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [toPolyNat_coeff, hf k (by omega)]
      rfl
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_sum_mul_pow16 769 _ (fun i _ => lt_of_le_of_lt (toPolyNat_coeff_le_one f i) (by norm_num))]
  rw [pack16_testBit hf]
  by_cases hlt : k / 16 < 769
  · rw [if_pos hlt, toPolyNat_coeff]
    by_cases hmod : k % 16 = 0
    · rw [if_pos hmod, hmod]
      cases f.testBit (k / 16) <;> decide
    · rw [if_neg hmod]
      split_ifs
      · have : (1 : ℕ).testBit (k % 16) = decide (k % 16 = 0) := by
          simpa using testBit_one_shiftLeft 0 (k % 16)
        simp [this, hmod]
      · simp
  · rw [if_neg hlt]
    split_ifs
    · symm
      exact hf (k / 16) (by omega)
    · rfl

lemma pentaNat_lt {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    pentaNat n a b c < 2 ^ (n + 1) := by
  have hmod : pentaNat n a b c % 2 ^ (n + 1) = pentaNat n a b c := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < n + 1
    · simp [hk]
    · simp only [hk, decide_false, Bool.false_and, pentaNat, Nat.testBit_lor, testBit_one_shiftLeft]
      have h0 : (1 : ℕ).testBit k = decide (k = 0) := by simpa using testBit_one_shiftLeft 0 k
      rw [h0]
      simp [show k ≠ n by omega, show k ≠ a by omega, show k ≠ b by omega,
        show k ≠ c by omega, show k ≠ 0 by omega]
  rw [← hmod]
  exact Nat.mod_lt _ (by positivity)

lemma pentaPack16_testBit {n a b c : ℕ} (k : ℕ) :
    (pentaPack16 n a b c).testBit k =
    if k % 16 = 0 then (pentaNat n a b c).testBit (k / 16) else false := by
  simp only [pentaPack16, pentaNat, Nat.testBit_lor, testBit_one_shiftLeft]
  have h0 : ∀ j, (1 : ℕ).testBit j = decide (j = 0) := fun j => by
    simpa using testBit_one_shiftLeft 0 j
  rw [h0 k, h0 (k / 16)]
  by_cases hmod : k % 16 = 0
  · rw [if_pos hmod]
    have hiff : ∀ m, (k = 16 * m) ↔ (k / 16 = m) := fun m => by omega
    simp [hiff, show (k = 0) ↔ (k / 16 = 0) by omega]
  · rw [if_neg hmod]
    simp [show k ≠ 16 * n by omega, show k ≠ 16 * a by omega, show k ≠ 16 * b by omega,
      show k ≠ 16 * c by omega, show k ≠ 0 by omega]

lemma toPolyNat_eval_penta {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    (toPolyNat (pentaNat n a b c)).eval (2 ^ 16) = pentaPack16 n a b c := by
  have hlt := pentaNat_lt hc hcb hba han
  have hdeg : (toPolyNat (pentaNat n a b c)).natDegree < n + 2 :=
    lt_of_le_of_lt (toPolyNat_natDegree_le hlt) (by omega)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_sum_mul_pow16 (n + 2) _ (fun i _ => lt_of_le_of_lt (toPolyNat_coeff_le_one _ i) (by norm_num))]
  rw [pentaPack16_testBit]
  by_cases hlt' : k / 16 < n + 2
  · rw [if_pos hlt', toPolyNat_coeff]
    by_cases hmod : k % 16 = 0
    · rw [if_pos hmod, hmod]
      cases (pentaNat n a b c).testBit (k / 16) <;> decide
    · rw [if_neg hmod]
      split_ifs
      · have : (1 : ℕ).testBit (k % 16) = decide (k % 16 = 0) := by
          simpa using testBit_one_shiftLeft 0 (k % 16)
        simp [this, hmod]
      · simp
  · rw [if_neg hlt']
    split_ifs
    · symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · rfl

lemma mul_coeff_le_of_coeff_le_one {P Q : ℕ[X]} (hP : ∀ k, P.coeff k ≤ 1) (hQ : ∀ k, Q.coeff k ≤ 1)
    (k : ℕ) : (P * Q).coeff k ≤ k + 1 := by
  rw [Polynomial.coeff_mul]
  calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, P.coeff x.1 * Q.coeff x.2
      ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal k, 1 := by
        apply Finset.sum_le_sum
        intro x _
        calc P.coeff x.1 * Q.coeff x.2 ≤ 1 * 1 := Nat.mul_le_mul (hP x.1) (hQ x.2)
          _ = 1 := one_mul 1
    _ = k + 1 := by simp [Finset.Nat.card_antidiagonal]

lemma nat_cast_zmod2_eq_testBit0 (m : ℕ) :
    (m : ZMod 2) = if m.testBit 0 then 1 else 0 := by
  rw [Nat.testBit_zero]
  have hdiv : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hcast : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [hdiv]
    push_cast
    rw [h2, zero_mul, zero_add]
  rw [hcast]
  have hlt : m % 2 < 2 := Nat.mod_lt m (by norm_num)
  interval_cases h : m % 2 <;> simp

lemma bezout_of_kronecker16 {n a b c u v w : ℕ}
    (hc : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) (hn : n ≤ 616)
    (hu : u < 2 ^ n) (hv : v < 2 ^ n) (hw : w < 2 ^ n)
    (hchk : (pack16 u * pack16 w + pack16 v * pentaPack16 n a b c) &&& LSB16 = 1) :
    toPoly u * toPoly w + toPoly v * toPoly (pentaNat n a b c) = 1 := by
  have hhi : ∀ x < 2 ^ n, ∀ j ≥ 768, x.testBit j = false := fun x hx j hj =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)))
  set Q : ℕ[X] := toPolyNat u * toPolyNat w + toPolyNat v * toPolyNat (pentaNat n a b c)
  have heval : Q.eval (2 ^ 16) = pack16 u * pack16 w + pack16 v * pentaPack16 n a b c := by
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul]
    rw [toPolyNat_eval_pack16 (hhi u hu),
      toPolyNat_eval_pack16 (hhi w hw),
      toPolyNat_eval_pack16 (hhi v hv),
      toPolyNat_eval_penta hc hcb hba han]
  have hmap : Q.map (Nat.castRingHom (ZMod 2)) =
      toPoly u * toPoly w + toPoly v * toPoly (pentaNat n a b c) := by
    simp only [Q, Polynomial.map_add, Polynomial.map_mul, toPolyNat_map]
  have hdegQ : Q.natDegree < 1280 := by
    have hdu : (toPolyNat u).natDegree ≤ n := toPolyNat_natDegree_le hu
    have hdw : (toPolyNat w).natDegree ≤ n := toPolyNat_natDegree_le hw
    have hdv : (toPolyNat v).natDegree ≤ n := toPolyNat_natDegree_le hv
    have hdp : (toPolyNat (pentaNat n a b c)).natDegree ≤ n + 1 :=
      toPolyNat_natDegree_le (pentaNat_lt hc hcb hba han)
    have h1 : (toPolyNat u * toPolyNat w).natDegree ≤ 2 * n :=
      le_trans Polynomial.natDegree_mul_le (by omega)
    have h2 : (toPolyNat v * toPolyNat (pentaNat n a b c)).natDegree ≤ 2 * n + 1 :=
      le_trans Polynomial.natDegree_mul_le (by omega)
    have h3 : Q.natDegree ≤ max (toPolyNat u * toPolyNat w).natDegree
        (toPolyNat v * toPolyNat (pentaNat n a b c)).natDegree := Polynomial.natDegree_add_le _ _
    omega
  have hcoeffQ : ∀ k < 1280, Q.coeff k < 2 ^ 16 := by
    intro k hk
    have h1 := mul_coeff_le_of_coeff_le_one (toPolyNat_coeff_le_one u) (toPolyNat_coeff_le_one w) k
    have h2 := mul_coeff_le_of_coeff_le_one (toPolyNat_coeff_le_one v)
      (toPolyNat_coeff_le_one (pentaNat n a b c)) k
    simp only [Q, Polynomial.coeff_add]
    omega
  rw [← hmap]
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_one]
  change (Q.coeff k : ZMod 2) = if k = 0 then 1 else 0
  by_cases hk : k < 1280
  · have hbit := congrArg (fun x => x.testBit (16 * k)) hchk
    rw [Nat.testBit_land, LSB16_testBit, ← heval, Polynomial.eval_eq_sum_range' hdegQ,
      testBit_sum_mul_pow16 1280 _ hcoeffQ] at hbit
    have hmul_div : 16 * k / 16 = k := by omega
    have hmul_mod : 16 * k % 16 = 0 := by omega
    have h1bit : (1 : ℕ).testBit (16 * k) = decide (k = 0) := by
      have : (1 : ℕ).testBit (16 * k) = decide (16 * k = 0) := by
        simpa using testBit_one_shiftLeft 0 (16 * k)
      rw [this]
      by_cases h0 : k = 0 <;> simp [h0]
    have hlt16 : 16 * k < 16 * 1280 := by omega
    simp only [hmul_div, hmul_mod, if_pos hk, hlt16, decide_true, Bool.and_true, h1bit] at hbit
    rw [nat_cast_zmod2_eq_testBit0, hbit]
    by_cases h0 : k = 0 <;> simp [h0]
  · have hq0 : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hq0, Nat.cast_zero, if_neg (by omega)]

/-! ### Part 5: `stripAll` and `isPrimeCheck` soundness -/

lemma prime_of_isPrimeCheckAux {q : ℕ} (hq2 : 2 ≤ q) :
    ∀ fuel d, 2 ≤ d → q ≤ fuel + d →
      (∀ m, 2 ≤ m → m < d → ¬ m ∣ q) →
      isPrimeCheckAux fuel q d = true → q.Prime
  | 0, d, hd2, hle, hno, _ => by
    rw [Nat.prime_def_lt]
    refine ⟨hq2, fun m hm hm_dvd => ?_⟩
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
    by_contra hm1
    exact hno m (by omega) (by omega) hm_dvd
  | fuel + 1, d, hd2, hle, hno, hchk => by
    unfold isPrimeCheckAux at hchk
    split_ifs at hchk with hgt hdvd
    · rw [Nat.prime_def_lt']
      refine ⟨hq2, fun m hm2 hmq hm_dvd => ?_⟩
      by_cases hmd : m < d
      · exact hno m hm2 hmd hm_dvd
      · have hqdiv : q / m ∣ q := Nat.div_dvd_of_dvd hm_dvd
        have hlt : q / m < d := by
          have : m * (q / m) = q := Nat.mul_div_cancel' hm_dvd
          nlinarith
        have hge2 : 2 ≤ q / m := by
          have : m * (q / m) = q := Nat.mul_div_cancel' hm_dvd
          nlinarith
        exact hno (q / m) hge2 hlt hqdiv
    · apply prime_of_isPrimeCheckAux hq2 fuel (d + 1) (by omega) (by omega) _ hchk
      intro m hm2 hlt hm_dvd
      by_cases hmd : m < d
      · exact hno m hm2 hmd hm_dvd
      · have rfl_m : m = d := by omega
        subst rfl_m
        exact hdvd (by simpa [Nat.dvd_iff_mod_eq_zero] using hm_dvd)

lemma prime_of_isPrimeCheck {q : ℕ} (h : isPrimeCheck q = true) : q.Prime := by
  unfold isPrimeCheck at h
  split_ifs at h with hlt
  exact prime_of_isPrimeCheckAux (by omega) q 2 le_rfl (by omega) (fun _ h1 h2 => by omega) h

lemma stripPrime_dvd_of_prime {r : ℕ} (hr : r.Prime) :
    ∀ fuel n q, r ∣ n → q.Prime → r ≠ q → r ∣ stripPrime fuel n q
  | 0, _, _, hrn, _, _ => hrn
  | fuel + 1, n, q, hrn, hq, hrq => by
    unfold stripPrime
    split_ifs with h1 hmod
    · exact hrn
    · apply stripPrime_dvd_of_prime hr fuel (n / q) q _ hq hrq
      have hqd : q ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqd
      rw [← hmul] at hrn
      rcases hr.dvd_mul.mp hrn with h | h
      · exact absurd ((hq.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one) hrq
      · exact h
    · exact hrn

lemma mem_of_stripAll_eq_one {r : ℕ} (hr : r.Prime) :
    ∀ ps n, (∀ q ∈ ps, q.Prime) → r ∣ n → stripAll n ps = 1 → r ∈ ps
  | [], n, _, hrn, h1 => by
    simp [stripAll] at h1
    subst h1
    exact absurd (Nat.dvd_one.mp hrn) hr.ne_one
  | q :: qs, n, hps, hrn, h1 => by
    by_cases hrq : r = q
    · exact List.mem_cons.mpr (Or.inl hrq)
    · apply List.mem_cons_of_mem
      have hq : q.Prime := hps q (List.mem_cons_self ..)
      have hr' : r ∣ stripPrime 10 n q := stripPrime_dvd_of_prime hr 10 n q hrn hq hrq
      exact mem_of_stripAll_eq_one hr qs (stripPrime 10 n q)
        (fun x hx => hps x (List.mem_cons_of_mem q hx)) hr' h1

/-! ### Part 6: Rabin's irreducibility theorem over `ZMod 2` -/

lemma dvd_of_two_pow_sub_one_dvd {d n : ℕ} (hd : 0 < d)
    (hdvd : 2 ^ d - 1 ∣ 2 ^ n - 1) : d ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  set r := n % d
  set q := n / d
  have hnq : n = d * q + r := (Nat.div_add_mod n d).symm
  have hrlt : r < d := Nat.mod_lt n hd
  -- Show 2^d - 1 ∣ 2^r - 1
  have hmod1 : 2 ^ (d * q) ≡ 1 [MOD 2 ^ d - 1] := by
    rw [pow_mul]
    have h1 : 2 ^ d ≡ 1 [MOD 2 ^ d - 1] := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [Nat.ModEq]
      conv_lhs => arg 1; rw [show 2 ^ d = (2 ^ d - 1) + 1 by omega]
      rw [Nat.add_mod_left]
    simpa using h1.pow q
  have hmod2 : 2 ^ n ≡ 2 ^ r [MOD 2 ^ d - 1] := by
    rw [hnq, pow_add]
    simpa using hmod1.mul_right (2 ^ r)
  have hmod3 : 2 ^ n ≡ 1 [MOD 2 ^ d - 1] := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    exact (Nat.modEq_iff_dvd' h1).mpr hdvd |>.symm
  have hmodr : 2 ^ r ≡ 1 [MOD 2 ^ d - 1] := hmod2.symm.trans hmod3
  have hdvd_r : 2 ^ d - 1 ∣ 2 ^ r - 1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hmodr.symm
  have hlt_pow : 2 ^ r < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) hrlt
  have h1r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hzero : 2 ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r (by omega)
  by_contra hrne
  have : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma rabin_irreducible {P : (ZMod 2)[X]} {n : ℕ} (hn : 1 ≤ n) (hdeg : P.natDegree = n)
    (hpow : P ∣ X ^ (2 ^ n) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ n →
      ∀ g : (ZMod 2)[X], g ∣ P → g ∣ X ^ (2 ^ (n / q)) - X → IsUnit g) :
    Irreducible P := by
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hPnu : ¬ IsUnit P := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  by_contra hnot
  -- Extract a proper irreducible factor g ∣ P with 1 ≤ g.natDegree < n
  have hred : ∃ a b : (ZMod 2)[X], P = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    rw [irreducible_iff] at hnot
    push Not at hnot
    obtain ⟨a, b, hab, hna, hnb⟩ := hnot hPnu
    exact ⟨a, b, hab, hna, hnb⟩
  obtain ⟨a, b, rfl, hna, hnb⟩ := hred
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hPne
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hPne
  have hda : 1 ≤ a.natDegree := by
    by_contra h0
    have ha_deg0 : a.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg0] at ha0 hna
    have hc0 : a.coeff 0 ≠ 0 := by simpa using ha0
    exact hna (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hdb : 1 ≤ b.natDegree := by
    by_contra h0
    have hb_deg0 : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg0] at hb0 hnb
    have hc0 : b.coeff 0 ≠ 0 := by simpa using hb0
    exact hnb (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  obtain ⟨g, hg_irred, hg_dvd_a⟩ := WfDvdMonoid.exists_irreducible_factor hna ha0
  have hg_dvd_P : g ∣ a * b := dvd_mul_of_dvd_left hg_dvd_a b
  have hg0 : g ≠ 0 := hg_irred.ne_zero
  set d := g.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hg0 hg_irred
    have hc0 : g.coeff 0 ≠ 0 := by simpa using hg0
    exact hg_irred.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hd_lt : d < n := by
    have hle : g.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_a ha0
    have hadd : (a * b).natDegree = a.natDegree + b.natDegree := natDegree_mul ha0 hb0
    omega
  -- Work in the finite field K = AdjoinRoot g of cardinality 2^d
  have : Fact (Irreducible g) := ⟨hg_irred⟩
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  have hfinrank : Module.finrank (ZMod 2) K = d := by
    simpa [K, d] using (AdjoinRoot.powerBasis hg0).finrank
  have : Module.Finite (ZMod 2) K :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hg0).basis
  let : Fintype K := Module.fintypeOfFintype (AdjoinRoot.powerBasis hg0).basis
  have hcard : Fintype.card K = 2 ^ d := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [hfinrank, ZMod.card] at h1
    exact h1
  -- α^(2^n) = α because g ∣ a * b ∣ X^(2^n) - X
  have hα_pow : α ^ (2 ^ n) = α := by
    have hdvd_g : g ∣ X ^ (2 ^ n) - X := dvd_trans hg_dvd_P hpow
    have hev : Polynomial.aeval α (X ^ (2 ^ n) - X : (ZMod 2)[X]) = 0 := by
      rcases hdvd_g with ⟨w, hw⟩
      rw [hw, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [sub_eq_zero] using hev
  -- Every element of K satisfies x^(2^n) = x
  have hall_pow : ∀ x : K, x ^ (2 ^ n) = x := by
    have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
    intro x
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq]
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_pow_char_pow, hp, hq]
    | monomial k r =>
      rw [aeval_monomial, mul_pow, ← pow_mul, mul_comm k (2 ^ n), pow_mul, hα_pow]
      congr 1
      have hr2 : r ^ 2 = r := by revert r; decide
      have hr : r ^ (2 ^ n) = r := by
        clear * - hr2
        induction n with
        | zero => simp
        | succ m ihm => rw [pow_succ, pow_mul, ihm, hr2]
      rw [← map_pow, hr]
  -- By cyclicity of Kˣ, 2^d - 1 ∣ 2^n - 1, hence d ∣ n
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf ζ = 2 ^ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hζ_pow : ζ ^ (2 ^ n - 1) = 1 := by
    ext
    have h1 : (ζ : K) ^ (2 ^ n) = (ζ : K) := hall_pow (ζ : K)
    have h2 : (ζ : K) ^ (2 ^ n - 1) * (ζ : K) = 1 * (ζ : K) := by
      rw [← pow_succ, show 2 ^ n - 1 + 1 = 2 ^ n by have := @Nat.one_le_two_pow n; omega, h1, one_mul]
    exact mul_right_cancel₀ ζ.ne_zero (by simpa using h2)
  have hdvd_pow : 2 ^ d - 1 ∣ 2 ^ n - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hζ_pow
  have hd_dvd_n : d ∣ n := dvd_of_two_pow_sub_one_dvd (by omega) hdvd_pow
  -- Pick a prime factor q of n / d; then q ∣ n and d ∣ n / q
  have hnd_gt1 : 1 < n / d := by
    have : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
    nlinarith
  set q := (n / d).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_nd : q ∣ n / d := Nat.minFac_dvd (n / d)
  have hq_dvd_n : q ∣ n := dvd_trans hq_dvd_nd (Nat.div_dvd_of_dvd hd_dvd_n)
  have hd_dvd_nq : d ∣ n / q := by
    have h1 : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
    obtain ⟨m, hm⟩ := hq_dvd_nd
    refine ⟨m, ?_⟩
    have h2 : q * (n / q) = n := Nat.mul_div_cancel' hq_dvd_n
    have h3 : q * (d * m) = q * (n / q) := by
      calc q * (d * m) = d * (q * m) := by ring
        _ = d * (n / d) := by rw [← hm]
        _ = n := h1
        _ = q * (n / q) := h2.symm
    exact (Nat.eq_of_mul_eq_mul_left hq_prime.pos h3).symm
  -- In K of size 2^d, α^(2^d) = α, hence α^(2^(n/q)) = α
  have hα_d : α ^ (2 ^ d) = α := by
    rw [← hcard]
    exact FiniteField.pow_card α
  have hα_nq : α ^ (2 ^ (n / q)) = α := by
    obtain ⟨m, hm⟩ := hd_dvd_nq
    rw [hm]
    have hiter : ∀ t : ℕ, α ^ (2 ^ (d * t)) = α := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Nat.mul_succ, pow_add, pow_mul, iht, hα_d]
    exact hiter m
  have hg_dvd_nq : g ∣ X ^ (2 ^ (n / q)) - X := by
    have hev : Polynomial.aeval α (X ^ (2 ^ (n / q)) - X : (ZMod 2)[X]) = 0 := by
      simpa [sub_eq_zero] using hα_nq
    rw [AdjoinRoot.aeval_eq] at hev
    exact AdjoinRoot.mk_eq_zero.mp hev
  exact hg_irred.not_isUnit (hcop q hq_prime hq_dvd_n g hg_dvd_P hg_dvd_nq)

/-! ### Part 7: Soundness of `rabinCheck` -/

lemma rabinLoop_sound {n a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (h2a : 2 * a ≤ n) (hn : n ≤ 616) :
    ∀ ps step cur,
      cur < 2 ^ n →
      toPoly (pentaNat n a b c) ∣ toPoly cur - X ^ (2 ^ step) →
      rabinLoop n a b c (pentaPack16 n a b c) step cur ps = true →
      toPoly (pentaNat n a b c) ∣ X ^ (2 ^ n) - X ∧
      ∀ x ∈ ps, ∀ g : (ZMod 2)[X],
        g ∣ toPoly (pentaNat n a b c) → g ∣ X ^ (2 ^ (n / x.1)) - X → IsUnit g := by
  intro ps
  induction ps with
  | nil =>
    intro step cur hcur hdvd hloop
    unfold rabinLoop at hloop
    split_ifs at hloop with hle
    · have hfin : iterSq n a b c (n - step) cur = 2 := by simpa using hloop
      obtain ⟨_, hstep_dvd⟩ := iterSq_spec hc hcb hba h2a hn (n - step) cur hcur
      rw [hfin, toPoly_two] at hstep_dvd
      have hpow_dvd : toPoly (pentaNat n a b c) ∣
          (toPoly cur) ^ (2 ^ (n - step)) - (X ^ (2 ^ step)) ^ (2 ^ (n - step)) := by
        have hch : (toPoly cur - X ^ (2 ^ step)) ^ (2 ^ (n - step)) =
            (toPoly cur) ^ (2 ^ (n - step)) - (X ^ (2 ^ step)) ^ (2 ^ (n - step)) := by
          rw [sub_pow_char_pow]
        rw [← hch]
        exact dvd_pow hdvd (by positivity)
      have hcomb := dvd_add hstep_dvd hpow_dvd
      rw [sub_add_sub_cancel, ← pow_mul, ← pow_add, show step + (n - step) = n by omega] at hcomb
      refine ⟨?_, fun q hq => by simp at hq⟩
      simpa [neg_sub] using dvd_neg.mpr hcomb
  | cons x qs ih =>
    rcases x with ⟨q, u, v⟩
    intro step cur hcur hdvd hloop
    unfold rabinLoop at hloop
    dsimp only at hloop
    split_ifs at hloop with hle hbez
    set t := n / q
    set cur' := iterSq n a b c (t - step) cur
    obtain ⟨hcur', hstep_dvd⟩ := iterSq_spec hc hcb hba h2a hn (t - step) cur hcur
    have hpow_dvd : toPoly (pentaNat n a b c) ∣
        (toPoly cur) ^ (2 ^ (t - step)) - (X ^ (2 ^ step)) ^ (2 ^ (t - step)) := by
      have hch : (toPoly cur - X ^ (2 ^ step)) ^ (2 ^ (t - step)) =
          (toPoly cur) ^ (2 ^ (t - step)) - (X ^ (2 ^ step)) ^ (2 ^ (t - step)) := by
        rw [sub_pow_char_pow]
      rw [← hch]
      exact dvd_pow hdvd (by positivity)
    have hcur'_dvd : toPoly (pentaNat n a b c) ∣ toPoly cur' - X ^ (2 ^ t) := by
      have hcomb := dvd_add hstep_dvd hpow_dvd
      rw [sub_add_sub_cancel, ← pow_mul, ← pow_add, show step + (t - step) = t by omega] at hcomb
      exact hcomb
    obtain ⟨hfin, hrest⟩ := ih t cur' hcur' hcur'_dvd hloop
    refine ⟨hfin, fun x' hx' g hgP hgnq => ?_⟩
    rcases List.mem_cons.mp hx' with rfl | hmem
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbez
      obtain ⟨⟨hu_lt, hv_lt⟩, hkron⟩ := hbez
      have hu : u < 2 ^ n := by simpa [Nat.shiftLeft_eq] using hu_lt
      have hv : v < 2 ^ n := by simpa [Nat.shiftLeft_eq] using hv_lt
      have h2_lt : (2 : ℕ) < 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hw : cur' ^^^ 2 < 2 ^ n := Nat.xor_lt_two_pow hcur' h2_lt
      have hbez_poly := bezout_of_kronecker16 hc hcb hba (by omega) hn hu hv hw hkron
      have hg_cur' : g ∣ toPoly (cur' ^^^ 2) := by
        rw [toPoly_xor, toPoly_two]
        have h1 : g ∣ toPoly cur' - X ^ (2 ^ t) := dvd_trans hgP hcur'_dvd
        have h2 : g ∣ toPoly cur' - X := by
          have := dvd_add h1 hgnq
          rwa [sub_add_sub_cancel] at this
        have hsub_add : toPoly cur' + X = toPoly cur' - X := by
          have h2x : (X : (ZMod 2)[X]) + X = 0 := by
            have : (2 : (ZMod 2)[X]) = 0 := by
              rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
                show (2 : ZMod 2) = 0 by decide, map_zero]
            calc X + X = 2 * X := by ring
              _ = 0 := by rw [this, zero_mul]
          rw [sub_eq_add_neg]
          congr 1
          exact eq_neg_of_add_eq_zero_left h2x
        rw [hsub_add]
        exact h2
      have hg1 : g ∣ 1 := by
        rw [← hbez_poly]
        exact dvd_add (dvd_mul_of_dvd_right hg_cur' _) (dvd_mul_of_dvd_right hgP _)
      exact isUnit_of_dvd_one hg1
    · exact hrest x' hmem g hgP hgnq

theorem exists_of_rabinCheck {n a b c : ℕ} {ps : List (ℕ × ℕ × ℕ)} (h : rabinCheck n a b c ps = true) :
    ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p := by
  unfold rabinCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hcb⟩, hba⟩, h2a⟩, hn⟩, hps⟩, hstrip⟩, hloop⟩ := h
  have han : a < n := by omega
  have hcur0 : (2 : ℕ) < 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hdvd0 : toPoly (pentaNat n a b c) ∣ toPoly 2 - X ^ (2 ^ 0) := by
    simp [toPoly_two]
  obtain ⟨hpow, hcop_list⟩ := rabinLoop_sound hc hcb hba h2a hn ps 0 2 hcur0 hdvd0 hloop
  refine ⟨toPoly (pentaNat n a b c), penta_natDegree hc hcb hba han,
    penta_support_card hc hcb hba han, ?_⟩
  apply rabin_irreducible (by omega) (penta_natDegree hc hcb hba han) hpow
  intro q hq hqn g hgP hgnq
  have hmem_map : q ∈ ps.map Prod.fst := mem_of_stripAll_eq_one hq (ps.map Prod.fst) n
    (fun r hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact prime_of_isPrimeCheck (hps x hx).1) hqn hstrip
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem_map
  exact hcop_list x hx g hgP hgnq

/-! ### Part 8: Verified pentanomial table for even `n ∈ [310, 616]` -/

def checkEntry (e : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  rabinCheck e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2

def c0 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (310, 8, 5, 1, [(31, 0x3c754b0098ea3e15ec8a0af0f166e2f333d61cf333b8433d4d452b49e125df8dce8e8dbd21a85f, 0x3b515509f73c9dac6352bd72bad6f5), (5, 0x3cedf329fcc15bc237a818613247045c891eecf73fbd0f49299a8dec18eaf544ead8c75c7043df, 0x1b8ce4999cf39ffc0da9786d47a18fc08a1f8e1597d38108e1560a8f68c11d507ef6dcf52d05c9), (2, 0x235b65a22e56dd606419da263a4a03f4054a9312de1d230754cbdd2219dbcb22f1ea42b342fd6c, 0x655e41ef4436ab259983cb76db334b0533c508b5ed6d699164cd3192be81f310c25573cb0c3db)]),
  (312, 9, 7, 4, [(13, 0xa41ada0dd8d5c9ddd0fb446af52ad723657253180c26ff3ad2bf346a035d4094010aa493d1af45, 0x15985f65b4adbebfc524c07f44a73c76f05bf49945354b831c8ce19c8c3d9ea421dd99f42097d9), (3, 0x3de2c34bedbf1daa9c77e634bb4e6d9d8f12fa793d6e09f2365b36771874ddd63e8e33fbdfb7b6, 0x18f14a92b052cb53a6250e5f64254b4d651ba06c71bb3eecdba11b47fe30906614cb5a52cda5c5), (2, 0x9d537bc9b4887ccc0fd9b0fe4edd60f16675ab2168fa5975f0c60402839de81407f9f633835084, 0x651b9ed196df8ccfcc97d94eae656b103619ea1671ae509018808ae138022e6dab43f5a6809e65)]),
  (314, 13, 12, 7, [(157, 0x29249249249249249249249249249249249249249249249249249249249249249249249249257ad, 0xb), (2, 0x302dd4f15f3134d3a8cc277fa074baef4a435466adb1613e70dd3ce563d8ed7b637425914aeec75, 0x1e4223fae7dbb8ca91dbc1e772cf53ffa2d08b3c05195adf9af6bcff85be73280326eadc7684023)]),
  (316, 9, 5, 4, [(79, 0xbb827704ee09dc13b827704ee09dc13b827704ee09dc13b827704ee09dc13b827704ee09dc13ae9, 0xbb83), (2, 0x3ef80ee4b9082b41dc2a2f2cb77128203858499592eb1c90d9ec562be5d612df1ed6533fb3f4523, 0x121e5bb6500056d1755f6f79d54845cf34d422c9dde5661be86ffbdf20638be9b9585f2a3ea8d8)]),
  (318, 8, 6, 5, [(53, 0x1e23a264e6ad2bf77c4744c9cd5a57eef88e89939ab4afddf11d132735695fbbe23a264e6ad2bf1e, 0x788e89939ab4afdd), (3, 0x252dc09dc732937a385128d1e59d7d605fc31829afebbd46443cdb6e1ffdf7f6f4b8f81c9989ddd4, 0x1f9b5c0b6f25a44990d4fb62c9cc02ef912867b83f73cc7122fbc9fd3a874bfb1fd2d979e22b4d49), (2, 0x357d17993a65672824ccfc2e7c4f6e910678602141dafece1a4c2ff5967eb67960196f1f97c22132, 0x179081df190fccced59772a8161322bdb2ac2a31e0cd1a1119e71821ced072c188822a6cceb9ae39)]),
  (320, 4, 3, 1, [(5, 0xc97c1e31a02ff9383d9fa978309b646fa32efefb966b78151f9a72f70fb36de98f0570c41d43be33, 0x759dbd16a7c0358929187d76379b8c5ba1908ab54822f1cfac2c9bc21e518e2a2971474530169e0d), (2, 0x72a0c72622778f0affb85ac069d6476c0141112698d41002967fb9a4a064716d388351ee7a5451, 0x2ae63f3f16d6578243703fd151847424be5548a44b1a5536299dd8f0511649eb9aeafebdaba1)]),
  (322, 13, 9, 5, [(23, 0x3232934bee2278e8a3f4c70f37b707b4b3c20f2ebc38ad09fa8be5a28c1de2bc8b7d9f58c076fa1, 0xcbf20546f89f0c690c36078d322596595d8df50c56eb6de8765ea8599cbbe12431c09ca7b5d23), (7, 0x18661ef072ea2c0ac324f0ebeee35710aa19df6c727cd0ff3c72f7604ea231524048226878f80b009, 0xf3ab93542eed8a48fea11c231fc68e29bab80661ca32fec1b7d8fb419aadf35f438907728dc5f5c2), (2, 0x368e39292b110a82b0edc299f3e306ffa266c93d3be2858a4b934071a12d4e02e633f14219280d95, 0x11808b1a747296c98b308dadfee1771fdd8c6e5a0e39a1d87d08b04ecdc60308919a47325f28482e)])
]
theorem check_c0 : c0.all checkEntry = true := by decide +kernel

def c1 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (324, 4, 2, 1, [(3, 0x6a4ba577b3d8f3bd028e1563338b7ba348f47d6baefdca4a3c00e6aa460a1124e8a747a53c35d94ae, 0xb6a50fd02727a204a45d49921042ecc7a96eadedc408d62346b4d7d7839c94ed455043635214af1d), (2, 0x1ee83e63aaa8a6186d7de9fe286cd2560d7fef77911a51f80f8f5a3be31114377a50131d80a1bd169, 0x3651a77639a524422aa1a5b380438054a6e915317d3ec871aad5eaedf8ad982a713ff440100f566f)]),
  (326, 10, 3, 1, [(163, 0x2924924924924924924924924924924924924924924924924924924924924924924924924924924bb2, 0xb), (2, 0x2e49f0371794cb941b831f2a1ace4285b4409fe801852d14178784d25897608a76ddbf22957ff32d76, 0x12a8d2aa9cf9a723be12cfc30b08ffdbdd0c3a9a43b0159a3e87dd982f1ddc0ae28449c2bd6d1dc15f)]),
  (328, 8, 3, 1, [(41, 0xe01fa4a2d66e0e6c2b9fbcb513d3e606ff5ff0cab23c868e61d277aedc3d9398c03f4945acdc1cd8b1, 0xe01fa4a2d66e0e6c2b9fbcb513d3e606ff5ff0cab23c868e61d277aedc3d9399), (2, 0x76a38c27f191c92b5912e8dc0eaabd542bb2b7136022e97aaa37671b69d18b429daf7a66b12a368fe, 0x2f9f0c96db334939d8acffa8a4d71d68e762b77f2316f39862fafea90c33cf18b88632e3e4389ffb1)]),
  (330, 8, 7, 2, [(11, 0xb6059d492374129f03573788f1d1d9c891917f14a54836cc8fe75eff67395fc7d1273b47f75651a7f1, 0x595ff264fea7e7c99302fb16482f8cb6a1f832ff1728e6db9ca63629211135b430f749b80cbe863e9d), (5, 0x2ee7d5b0f264f0f61635c79e66838e6ff557275811188590a756a5536cf462fd0f385477f131932de86, 0xe4018357197e08b95649b8a83ae17258d57e122b6856e1e948cd1875ca329e4826b745a5f0e576e623), (3, 0xbd88eb5053cfe00ec0ecde2005b3ba99e6faec8ad86f556734c2704987bf6c250e22107618a543f51d, 0x264abcd37a561f6079b4fef10088744ae1c7736f25b6e3425c0c939cf244d240e48214c6b29a140154), (2, 0x1047b30a1790d88a44ad1ddf3035b691864c2c180cccd7b202455661af22b2b2daea403151036587fc3, 0xaedc6e6b6423f2bb833da64eebdc4bf7824578f0daebfc77a619398dbdbe8b1238e295af3fb2e5950e)]),
  (332, 6, 2, 1, [(83, 0xdd9abb35766aecd5d9abb35766aecd5d9abb35766aecd5d9abb35766aecd5d9abb35766aecd5d9abb00, 0xdd9b), (2, 0x2b0ab015d5317edbc91eb4c3c0da8dade1ff0b1a8c310402e4be59f701553c560cf089fc035e267f1d, 0x6e70144dbc14f04121e18beb46e091f77992047b672fff747062bcba63c60f9fb3f97753c3ba9fba)]),
  (334, 5, 2, 1, [(167, 0x4924924924924924924924924924924924924924924924924924924924924924924924924924924924b, 0x1), (2, 0x3af6e3720a3d75624dd345aa1579a2b217f2e918d30966d9b7d73205a4c2792408b31844933b5c995b1b, 0x97246f19c666a9461b4e6145c9af7a46f9d456b3a31fbe6a2e5ed2e33313f4aa8848fe8479d86898d5a)]),
  (336, 7, 4, 1, [(7, 0xfb34b7d449fc5ffddac65b88344b05540d2fdc3b45d51f2be1293a456f41f1602f4e6f1f0dcb38ff34d, 0x413c9ef53208e7c53d3503200cc763a1bbe618795fad6a79a24e632e5c62092572d68ec981727d4cc79), (3, 0xd79e2c7e894c5b6ba094469b28fd0eb25a5e16b526361f07cef929f9de52e6df098d88c114333be50947, 0x36f91d553813ef42984c98442106c6a32d98f8acb6ae5da78a253db5e883067523bd2482f8f9fd00894e), (2, 0x49155882c7e279d7e7990e138580531e1c29560714027e760174217b781412abae491999c73d192e1fef, 0x2f600b053315507dd7a689d77ee99b7db73bc3579af1221dbc198610d018edb1be302860a0fef3b17890)])
]
theorem check_c1 : c1.all checkEntry = true := by decide +kernel

def c2 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (338, 4, 3, 1, [(13, 0xe110dcd366cc0cb0374558deae55fa6f75bd7261de3c3be731c1a683380217c600418ee5a721c257596f, 0x3d60ac6a7b82497e96841a6953f1afdd292eb7fabec07769c00f6ac24a5f87084e06b8e3907d42563936), (2, 0x2fbab81c3d478a57cd6ecf451060f2ec86a9edb0a266705baaaa8e95c4c288913a3bbc18c79f83acf33f5, 0xfc4bbd8cdafbd086273598269f5e7e73885e2887e78d75ab3704cbb6908c226ec02589c576bc9ea5eb0)]),
  (340, 11, 4, 3, [(17, 0xf023e7d3caecb49c10e10c42d008a7f8e5526c1992eb3c877e0f4de11d9f6d817b60e1bdd67ed9865b83e, 0x76c5562525a2b5efb2799a9c249085d21c6e51b17c0137a39964468be2344a816ea8973f600ca28ba5bfb), (5, 0x6662a7c22c3655a25d12f065ab03e133a58380d08f0888dc0396b35290ebf0d460842135a98e3a7122965, 0x396e635fc81627157bccab904f1b672e4aaf2ec168f38398fc24382efaa5748ef93635d93e9b3fcc945a1), (2, 0x3072a75122947f2775ae3cf36cee52545839b9d4e7edf27fffd9dac5b1857bf1cde60fa9f16dca9dea5c7, 0x1e7401b0b92714fd8d12491130a542c613b6ff2965eee854adc5e49873884f0c84ffa662f5da5145990b1)]),
  (342, 11, 2, 1, [(19, 0x24e2e31aaf57dc3882b461930b6a0f6214dbdd210155c093216a5ebc6e0d4fe961bafd1ebc30331948b76e, 0xb2e40f9a8040312365d035c1a33b581cf27e44733c2eb7f4800a32cee212685fc7ce929d75dcab2e5cab5), (3, 0x10f6763c8d66fe6cc87519231c6a3626f5c1cbc0eebdc249056bb9704a641e06f8c30fd042d99872d7d5fa, 0x3141de3a170104082d8ab294c836571ef75bf0c754fc33ef70eb861f8be3613604db1cb2b2e2b5ae0a0db), (2, 0x2c7f7a5513d4dd44c24637c0510a9c859f944c4b7afd6203eb8bf65cea3e36a319a85cc6400e0393d2b704, 0x9d19eeed75d5e95b704c9fb70b2e4ea1e735a7c163c5712bed64f2a01c764f674da085b69e3831865539b)]),
  (344, 7, 2, 1, [(43, 0xb93b3c3eb0ad53ba159180d91fd5f0a2f5b396501a77405ae8c10b08e8e5debe7276787d615aa7742b235e, 0xb93b3c3eb0ad53ba159180d91fd5f0a2f5b396501a77405ae8c10b08e8e5debf), (2, 0xbaf4594540d365aa44ac63a176dbebada15d0e362f80a46a438b532f0de56af63c598d28a6fa5059916981, 0x5c36da59639609a398506801a8126a2c0f03004d0a1a864c906dc45339117d61f3baf7128f8741d496ff29)]),
  (346, 11, 7, 2, [(173, 0x492492492492492492492492492492492492492492492492492492492492492492492492492492492492d2, 0x1), (2, 0x18aef7f15665567500c618d9e72e42f672ef1ccf8187896bb6c0335783e44bbc29e79a3f0fb947788c168e8, 0xdfc1a5372cf6889bc7bb1557de8b772b8694bb359d7b9884a85c75498814a8d543de4dd92c6888e91c1c9d)]),
  (348, 8, 7, 4, [(29, 0xc8d79e8b903ac44ed7f6e21dbfe75cb4aa9fd0c248d5fc25f6acfe1f7fc2de49669aeab6243c92f72864ee9, 0x1a0b383d66c287226ec6e2603cadf4b30692fb7043416c6466ff608427467903abcdae5086a0856803cb85e), (3, 0xfc88bc9f8bfa107570c8e75a3a15e8bd0bf5c0e76bc0c8d41db37314e2958d3ace9f11787b8b3799d5c1e5f, 0x46f44cbe42afb528b7eb4c7dc205dc8adf27f34976c6c57d6cd691d24998c410efe5b058126d8ad12bc2b71), (2, 0x9824208b13fd79da49df25a32315d534f6b0ffd81f257441153e9f31726db826199e3549988f405bb86759d, 0x59e65569c0c6ccff9b8355f55916f9cf55e6452100c21710091b11569eb810a14b915d7b33c9a750ff1799d)]),
  (350, 6, 5, 2, [(7, 0x102de06baf00fcb55e9937a579a5fc321a08c68576958894a2c04111a9c1e072a0315aea79184f4d6b8c5ef1, 0x54adc338251f605591d702eab6a9596820940c5a90f16163ca9edb5488f3502d6ff8efb9ff6f6d93181b926), (5, 0x3d64087be838c3d4244ed73e7d4d3ea76522373f89e4fc2d94c2792525f6a5187c8f863a9b9409509c204daf, 0xcefd00aeb3c12740e4bfb6017f81dc2e34a80a18c63506344fcba22fdf3dca0c3dffe293900e9d556d05515), (2, 0x1781906c9ba374804bd796d152d71eca65caa8bb7c13f87b621102f9dcbea0df09b7f646f72866b71cc2b8c, 0x3aeac2f576fa1ef85ebb8c0896269726686e9f22647ef6d517e8a3ff6b9e0c05ed02c95da937ca31ff8195)])
]
theorem check_c2 : c2.all checkEntry = true := by decide +kernel

def c3 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (352, 13, 11, 6, [(11, 0xb0753f44fcdf90acafd5dd81a008cdda19d22f82a65403382f88ded2fe383ad44641925f11f1307e372faffc, 0x293f72bd935d6cb781b8798f201acc1cc8256cb23d979420c7cfcd64f8aaae4ae23efbe8e551369e0d86ce55), (2, 0x697e6cfac752eda41a2a528e5f35187e5751043d1ed9f9f7de5b8a2089d783cc58f068505625618bbf94e97c, 0x1d64bbf252bab5fd1cd8142779cebe6c1ea3039e6658196c0ba84395ccad8b89484b8e1fab093b247dbfe0c5)]),
  (354, 12, 4, 3, [(59, 0x3748fad0e4ec5b1e2e91f5a1c9d8b63c5d23eb4393b16c78ba47d6872762d8f1748fad0e4ec5b1e2e91f5ac10, 0xdd23eb4393b16c79), (3, 0xd96b472cc383a9474fcc931c51d845e4cb9949ebd240714e7a443161ccc702d512f5926894a3f35229e0746c, 0x6b0695f4820e2f9307fd83c025421680928a753aad2e237e5855d13c0f5f2fd57022431d238339e6732008e1), (2, 0x14b89f17c8e166b3dae131d68efd9811615639cff37c827d240ec91512176ffe04fb0b8e370bd593b8a7c797c, 0xacc9a2b5be23951e1dc6325a4ba022eab32bf28c292e338fbe824359443484e39109319c21957a3069891a49)]),
  (356, 10, 9, 7, [(89, 0xff84ff09fe13fc27f84ff09fe13fc27f84ff09fe13fc27f84ff09fe13fc27f84ff09fe13fc27f84ff09fe1182, 0xff85), (2, 0xaaaedb118adf82c9f00d2ea9ca71409617aa1a61092a5d2a71e83f1d39931edad77f7fd70c20bf308ab9be4e8, 0x577ba0cff0c6c99c637e43be9306b57265e8e2634e8fde513b0bdbb3b901a5ac0ce8059d71b0fff2f3e09eec1)]),
  (358, 14, 8, 7, [(179, 0x492492492492492492492492492492492492492492492492492492492492492492492492492492492492496c0, 0x1), (2, 0xb53722bb4d5e8c0065492ac6603c7ac03166943f1d17936175de49ba4d966b8f314de6d216a86c5e1a6663d57, 0x390307575a622792b62e0ebd25f449e689883664669b412b784d8950c7f92a0cb651364160de1824eda022fd8)]),
  (360, 5, 3, 2, [(5, 0x813992a1b2328d832832d3c91cda29a64b087df478e5e0989de73d680bf393e644b2fc3117939ad3d4eb166d7f, 0x2d5feca23efa3a5b448d5437214ea08b0c3ee9e324db1e91a97970e3207bcc540548fc2394a079ec7e83bdfd0), (3, 0x60c541c9f04ec83abb7585cd6f8ea86fc8eef9e2d6841423a623c2a57eb181b1ca1b9341e164a44ee979186795, 0xfd78bb858040f44a94932c94a999b633afce897f685038dd9c4598ec299b8cef462f8d87f69345a95415cbd8d), (2, 0xc12d510b099a2f09882d37d0d3ad454f0def07cd6f65bad5aa741778f4132f4d89afe41c648825b394ccf05eb0, 0x3fe226038988db82e783adf295d7f09e34f58c8a2dbb90f79f8ef30e584ffde731a48b852e940b5b9d6e31a0fd)]),
  (362, 13, 3, 1, [(181, 0x2924924924924924924924924924924924924924924924924924924924924924924924924924924924924925db2, 0xb), (2, 0x3777df1654ff6435117196161efc82a5a652bea4bcf9b255f0d32f1f49b0ab073aed2dc1adbd23bfe93cfbe90b5, 0xa73bd4c51e2d94dc366165a7abf3cd5e2560d017af2c223407b8851601c5399ff063f1c3be633ee01e109abec5)]),
  (364, 9, 6, 3, [(13, 0x906ab697712584eed110a929a0237af31f28b64239a22e551f30a44aeeb11ca9e59ce66463932a26eb093ef74a0, 0x108a3684e5ad8a8779ff39190754eccc7c33c29b452cfbc88df077bf857b75f9574ca94d365a4ed1e7d5782b509), (7, 0x762996a1f065910b492e76c609c6e06ac25888443a7c5763206fa60a5e34644086e64d1b6f9bb0e43d900e0b26, 0x3293afac18b767deb57412208818283f22f81cf74b8f0ff087b93d29c916417102e8cd2c6e9aa0c4cbc2e1e657), (2, 0x74db4731224c7239f9c9e6a7ebc77dae13c570a7e2e8c915e8dc08baa93245ff56eaa696df67b09caa72e88c432, 0x1c7016f17b7beb9a6440bad0cce537e8bc3b87f5867d1effe0162159a9d67cc805693291ab68a3ec18bf4b69ea3)])
]
theorem check_c3 : c3.all checkEntry = true := by decide +kernel

def c4 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (366, 8, 6, 5, [(61, 0x1c40e82022728091f881d04044e50123f103a08089ca0247e20741011394048fc40e82022728091f881d04044e33, 0x7103a08089ca0247), (3, 0x296eca3bb75a012068bd7168042898f356c33fdae2c030970748333836bdbbc7498f162175a65668b18a8f9b72c, 0xf516e13e864f963b87cde5dc35e8c9da3633ca12436d182c2bc2ebc2041b622428f3ed43038bad673f3af0deb1), (2, 0xd4bf28c8e193ab9ac22308dd71b6394075f43fc3602f5f90e05406b521cf8d885a8cd628fc426585e5630a8988b, 0x45589ca53a976fe20a6e16041973fd1e09487c3aee2df32022dfd7d51b5a0336320b56ac548fb24847619dda6ad)]),
  (368, 7, 3, 2, [(23, 0xee7054f4f6949401c1145260a6f558b391113847c53874372b52ea98458fd18010d5ce94a1ac044dfea7619e3910, 0x354ebe49a30cbcc923bc5459584c07a7169980751c4167b44998ac311f8f0336ee2fb8f9d8456b1e1085c8a4aabd), (2, 0xfbc8beaa9dcd27ef2dad3015959ebbb2adabce99260d882b22cf5e467229599ece0b02771849f37e3e4f193f1fd5, 0x52a35f38beaf6c2e71e0cee5bcaa6b327e9f2eef4318c9d9ae20a7b00e05b95a9d4bb38d3bd14a67ba8ac12f0373)]),
  (370, 5, 3, 2, [(37, 0x3db861efb98ef8243e57536c3b8202e78606ff6fdd19c9f7c82207d16027f29c141993cf21b8c216cfbadff663d90, 0x3e9a686e871e4ff8e444eec393daca42d99f0adb444b743d1672a732c7fd1b83020d6ad81d), (5, 0x3bb942f1b8afa761757b55144876b11426f0727e8d5d7878a0235ae2459e605a5d60c8bfb6860e945529768b170a2, 0x18e81242226c735be0163d9d5defab512106ecee39c9c68f99488fd2e8a03f5e083bb2922377a64b0bd620b281c81), (2, 0x243757fc936060d2e6acbe9964cb238b5e45817d4ce3161daadc015b5ae1c4e86d0908a4d0eab1099dd9ef8d08c31, 0x1e82968ae863e3a7286b84f89cb4e2fba97e44297ffd641d31a2d1e249c4acb340d855e0712ca0efa306f6a0f6415)]),
  (372, 8, 7, 2, [(31, 0x2944a1f853aa7f4651b6f5ad9948e13d18ef845b21caacb3a9645278093c2c9a1710d831b8064f1b3f385d370bf4e, 0x3201d6cf04900a4db572219), (3, 0x2ba1b09f4e46aa2141ad53820b5a8ad9a492fd0439a8b4da3b31db27cd530e85d06e1120ed548226b2e5497a9d1bc, 0x1d1bd13c0e63c4e87bbb1466e2ac38b234cafa2be0f48af5fe8af4c64c898ca225ca3bc3ec782d82b5c7a6cfa52c5), (2, 0xbc07c4033964cb06d120f5354dd62f98864803777013e02cdcbe87e1f69f4d28d6a8f60ac7ad92e382af4a52d5e9f, 0x6a5821c02798daa5356a1b96fb7102ab5c1e7229e3141c28dd39a92defa6a80590a2287c332ec88828e6cf42e687b)]),
  (374, 8, 6, 5, [(17, 0x1115e4fd0c7b9f9952fb9a63cd8dee28071a731e2df2d015f1393a29edc97af9952a3073912a402115e8768bc5781d, 0x77bc817d9d2d9309d7d1892fc30654aa107516285cb3281268c1d4a0bdd2f248c01589da6b30d17a4ed0e14b1739b), (11, 0x3e789abc0f82ed6157ca76e5af8625bb69fad5aa3ec616fecf9c71330f41d0049d91481c09d3aa0181516b8b51d124, 0xb185db1839450ed377a22774fc1f3c575d277cbfefc3809afa1413be49adeb2cfec2ced7476a1cc3432b1f0b68ccd), (2, 0x2d7f12fce2452b185625fa51f9ce1ee93f58e131092f3f651512e1e643527c4f8693c8d3b6de6a2c0264bd74d34ecf, 0x72fc953386b84b0960b90cade032d7ce9f39dbac1960c51205acb6abade777aa2a65bf7496b20ec7e0725db484fa4)]),
  (376, 8, 7, 5, [(47, 0x68496c4c1878b5a72276ef3c0f6daa865f47eda9c0baf81099d55a9cd39f9ea9d092d89830f16b4e44edde781edb04, 0x68496c4c1878b5a72276ef3c0f6daa865f47eda9c0baf81099d55a9cd39f9ea9), (2, 0xcaf5ac3337a4c5e2a69b5fc696fcd37914f95867ade3632aa059287e328381d6219453df0d41608cb4f18d55a37a87, 0x53836c31793e43613bfa33c491b72531c8eeef32d7e54f80b9b3f8037583cd42ed86469d9b8922395007792bb2a894)]),
  (378, 9, 6, 4, [(7, 0x36e785085ce3e9a50766a757984ec39be155b866755fdba06d2926ca44bf99905ac1287c6a4cde4686a75e075c48fa2, 0x95d864005e945a6623a8c120f8c98466f2e1892fc7720a5ca6db5ec39b6aec6ab6b99db3d14efc8062cc9606ad6de9), (3, 0x3f3ceed4cb7cea5ef74038d56b11dcbc200825dd11a2d1bbbab1e29aeda32922134d92544761a2314b5afa4f3af7f2c, 0x139d94734ca53375b720fed7f54c56151cc426c66adb1b911f0838742b1255f5a14f282b48d58ab342e52b9d3981d1d), (2, 0x1794036af1e9a737169bae33b06750eb0b70c68f5bf0d4243a966a1bcedb948bf8540128d7e91a759f8d7d8dbb2d638, 0x4d439f6a12ea9695d72aa67970bc4e357f68a3527a959eaf5568ad690e85a11fcae9dd67ff80f6f61dbfcf74ca4ad9)])
]
theorem check_c4 : c4.all checkEntry = true := by decide +kernel

def c5 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (380, 11, 9, 2, [(19, 0xa2bc84d49f09f347dd6a67104833ea29e37bc53f14e46fcee3e74678744d4ec0cc4d027677bd80b7d5d2d2146d75326, 0x1828a948e0e0146db65b69ed28fce327486fa4a4ce9d9f613fbf9bebbed1047befa820e6872be07e426b47501c2e8c9), (5, 0x31b93c80377e6fb306a3fb9e4c306e4b5760e5f41b2c721a57c27435cfa17793ff2b11c1a8ab98333cb61baaac72609, 0x11ae1ae4117fde13298f27dc48263c48bad4298c6fe9013a2a1edce8c14e4b2e95537700fdecb8d764dd655ab37e882), (2, 0xb6fc7b7ae5bf6b295bac4384142f2adf9ce569abd9c10e8cc7dc5e64873b818a0f33c9e79dbbcdb4368fe0c4e0ebe8c, 0xfdf512dd7e55affaa3292ab486eb31260ced18286d2be5fc37f01d8a5e6c734418e04b999c2921bcc5fb96d7165ed1)]),
  (382, 9, 5, 1, [(191, 0x2924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924925ce, 0xb), (2, 0x393f7998503353d7acc83315365c0d0675c7caef0f7e4b768726eb4587857c468774da96190221c896ace4ad76d0cc25, 0x1597dce984e40ad7e4b850f5103a3b7ca4ce870bf5e6705fb44892cff2eb10a109acc23f3d32f3b4a0556b503d539823)]),
  (384, 12, 3, 2, [(3, 0x6e9d779d0bfd7d280b009dc09f6ad2ab073ea05b4b6b7416cd79e8ec73e976cfa35e54ede7c1d7cadddb4f149cc4fec9, 0x369ea0f841a9fd5ceb5a98cac8841604587b39a6138ec42381485b1a7489f9a515f819386b70ad078ddff31479ed9127), (2, 0x8639adcf81c9a724cd09027dadb826e507b892656f5c67731477299aee8afef8980e0668250cd1fb6fdf56a357126bb5, 0x26866028e7e4bea5e0cf666c89c03d9025352504d389de7fea9e03e3ae38baba1f066486a83e0b99095aba6760c457a0)]),
  (386, 10, 6, 5, [(193, 0x3249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249146, 0xd), (2, 0xd0c3a47015963be102304ee17e293f1ebe6a77b216f2330b85422e14ce6629dc55627452b1d402888066f05bd99297db, 0x49d2e97c2d89cbaf9d9e4bb7a6a31dfed15a4662b37c373e60874f83bf9319026f5bd3905a5886b3119f30f658e2e4)]),
  (388, 7, 4, 3, [(97, 0x83c207840f081e103c207840f081e103c207840f081e103c207840f081e103c207840f081e103c207840f081e103c2035, 0x83c3), (2, 0xd989f5e65cd255ad04143c3760a28bf03974b782882d933ee8baa32ba47b47a2900dcc5ff00b3ba59691ffac4a8f76db3, 0x7d827c8f585d62ff32d8a53afb719be657bfba554aac791fdf4e3d03416f16e6bb3f4c05f107c653de95ff0c54ff8833a)]),
  (390, 12, 4, 1, [(13, 0x16f2038c5915a9c5ae6ddbf5717f5e117f8d8576bbcd3cc7de43f93eb9a98866f5cb7763e155d892cf7bf4fdb335938f16, 0x3f1ac062f4110248447f3ccc9709f8d578083641ed9b114f542b8a6ffea3c5b6cb70ffc3d6e7ea9635c19bc30424146f7), (5, 0x7f128913371c493eee00221cd0ddb2ef55e35886f71982a6e7a93add1fd3908b51990ae4d89f440740f060f5c8f6b9a57, 0x15be7b8606b38d9c894e470285da64bcea76a9539f45dd868e9c06b92d9a7882c35cf7565f4ff0042887b9173ef354037), (3, 0x2629445efe10fefac888197dc6c8f0ff246a54170f35d6078a99f434caba9d6bb40bc54aff9014d26636c497ea0ebf393, 0x3d23cdc1d6f046a735e7fa482ba3fe72691915d2aab296637a755f79fde44dacb08bfa018feb24d92bf6c8977ce312bb), (2, 0x14e770db89d68d27b409ef900766244b7f5f1cb6c534a6fb24a931352e83a40689a8dd69c00ec4c7818bf09f7787dc57e9, 0x10b9380801de8d6f837e8e88283903215ad1e87bbb73080afd3557a878fafc77eb7b3e6d6309e4ae0ff37c0b9b98bb893)]),
  (392, 13, 10, 6, [(7, 0xa74b3f025845a70f57bae71ca293b397211c756e8f078fe768dedd2d9bf52a8da4439575a25ed3aa3685fb3f3149329869, 0x618129d185c3750bb9e6e67c8eefad53f87f40c21f5864bbebcaf0b5ce73694d8e8efefc0e59cacc0c697a2ebb5323af35), (2, 0x50008efe305b641f5b896e448ced9bb37dd76975af7bf7fc20c19416057056f5d7707646230e48270bbe3093419617d739, 0x1c0290234d7ac771419456d430f1cf5313174aa4e2280be50ed1a308f77676d53cb0d0465d98cf43b1f51056c70a42a0a6)])
]
theorem check_c5 : c5.all checkEntry = true := by decide +kernel

def c6 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (394, 8, 7, 2, [(197, 0x49249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249252, 0x1), (2, 0x1c58c75a90f777836c9b71f177cabc268197abd94ffdc8fc2949a3557a64728c1058190928af47b2cb7cac919583a81401b, 0x76c56b7459793a8b861b5428ca00623403d78e4e126618750cd364c9dee1189454536ca113cff6742495fed3e79c6e5213)]),
  (396, 7, 6, 4, [(11, 0x25daba80c376ba1f7762e5a8afd6ef3ef52b280c662b322c8765e38ec0613e8e73cebae488b776d9eeecee1d5f15c2af0f5, 0x12e763041a7264da14b7ed55c6581818cad81931fc031b004db3d7a9b583da1793a85495f1cd6d9472a59524492365b18e), (3, 0x52aba7ab0374bb2aa85493dad7ad2bed02d3e258f7c3c4068077cb09bb01865e98896dd4dc3496bc5692938b8d5bd2b5e72, 0x31475d10cf109970494fb2732086733a06eb99aa129acb088f9974c96a907cd2abbdbdaa635fb44a67070deb8752a142297), (2, 0xc400398c4d4e0fc4cbe5a4076b4f84265e28365427c72efcef58ff0f440dd05824cae4c198be7b20c24f3cc292b6bac736c, 0x6d572e069263e099211ff19c60ddf9df59d1b5895c5d5e495b82ddcc9c2b253a2598bc96615972338878871109a65ed41d5)]),
  (398, 7, 6, 2, [(199, 0x324924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924921c, 0xd), (2, 0x29517c2c0c473f27c9ad137a56261964007b7f2d22acd188993a4dd88d4b4f8b90ef23973e0313fa0d9d7dd44bb30f283bb0, 0x3d31e215fc2e964b626625e083050c966020dff5ed0221aa8c0b3b107b556ce825833c8688364a62940cde7de4811574cc5)]),
  (400, 5, 3, 2, [(5, 0xfead5d56dde1c7497465bce3934b5659a2224a76ba19a7f4b043053783b89fe798e6ef0f64a45c8dc5baecb9d6aba3eb9b11, 0x4cf313fa1b0ebec79dec94d706039d576047af7aacba5edd8f6b042d47bacc89591f0bf6b7a2f33651128a9beb09872cc2d2), (2, 0xbebc383f9161736c26356b70532eabedde01312bf799514af575e1ee85092cfa474f303c373b4c7765ff3e374a3614cf2535, 0x2680219f9616b8be897db5bb9536230e8660342da08973ceff39f425fd4cd5df2b45614a0e852b2e46fb5d651d20e03047e7)]),
  (402, 9, 4, 3, [(67, 0x3a83d6410c8240a43507ac82190481486a0f590432090290d41eb20864120521a83d6410c8240a43507ac82190481486a0e84, 0xea0f590432090291), (3, 0x1d2c37c98ecf3539df017bde6eaeb2feea3d92adb14f8c368c634e118a17cc2325e992d26f324f9f15396ca2d9ebfeaa9fc7f, 0xf45c42837aa666baf6278d21d756d603b8c7228b6e8f3adbd4346d2f2c2dbdb3afde028207c3d14fc39fb599f160f3837cfb), (2, 0x28f58f35ed282adf0ef76ced240b1a8b88cf23321a441860c2ede423507b8073fbe49912016a21f228f40831720cae1fc674a, 0x1f5319937ecdb0f7d30d8214c1d029d221c5eb03e4078ec33f6644a051f2db4913e734c12902f878fd74a2521fc43cff6601d)]),
  (404, 7, 4, 3, [(101, 0x54a3a947528ea51d4a3a947528ea51d4a3a947528ea51d4a3a947528ea51d4a3a947528ea51d4a3a947528ea51d4a3a947505, 0x54a3), (2, 0x9133dbba9969ae15b02ac5e9040ad5a4fc57029b301409e8e0a5b71506f8c40229d4c905f119a0983850c3c0c0ce620626207, 0x70b57599a8cda62b652b3c8813095f0e6c667995e7f95189b4a4f136ad59ed42adc1ecd8fe8965f2275c5da4efaba724ce78f)]),
  (406, 8, 3, 2, [(29, 0x31682c073e9026bd217c6979f88d3780b1032ea1d106d3bcf99fe9f548eb912a14de0e4cbe5f16e4ce4b22c0604161988b8f07, 0xc5a0b01cfa409af485f1a5e727946e1efb29f57f52291e36b96d884aacd64264c6de07deea207171ffc79275b90c97aec83b), (7, 0x3bd096adc1f50463e460adf705c9e699ef3aa47cd6a0ec80be361cd3e3a58be44ca679412a0973b9a54e272244ebc0ff73f51c, 0xdb469e37cb56058d956801b8df04d2c0154fb081f049258f308d700535956d5a2ccc629d527b2898e80eddfcb34b5d7baae9), (2, 0x1507aec4ecbf077ca037f70f546f81fc3a9fd156368f392ace0f0236b44b76b7b07072d88be87d98bc4ae66ac4ad2b1f7e38c3, 0xf92fa3331cec297e3de4f2a9aba4933cad0d506d9f44ffec51e171ac0c0a20c0fa9450c0fedd7da8b209b27b94bb988743364)])
]
theorem check_c6 : c6.all checkEntry = true := by decide +kernel

def c7 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (408, 5, 3, 2, [(17, 0xa98812a34ab182f9b0e51087b2ff6bc298c1867e34d72e6e33a9e00d7e84dbe304c52ea3fe3e855e0d43f17468da24fd9bd971, 0x5ea68e0ab8f40ad12e1017cce50e417f5239af25e11af078e6bc45dc41d2cb59702c75ddf5c93d26f6f220cc0879116995e658), (3, 0x2aa6050ce3867da6538a7e5c7e830a12c18fbca81490777130fff6d6fb2602b42fe8b5872f16a08ceb80bffe6b676aa4ff6883, 0x13b2799a38ebeb35ea42e279cd616efac474a15db149b0e11bf29d8d999115658e94d23b8fb79ca6862806adfca264ddc21405), (2, 0x2bb5d7581fb8d07e1c98beddf63c51ad9bb5247416837107e0b222197bc73458fbfc5ea91bc4cfbc2806be33ad93a4e4753fd0, 0x1f243513c92435448d8f33be24b96117190246bcb4e075cfc005c9e43df30b3295b12143ea20ff73ecf92f9e595eeab6776b4d)]),
  (410, 10, 4, 3, [(41, 0x3138c4bb03677c83fd90949dfa02e59dcc51b7c47446468bf80d3bb824a8d312f69b65b580f47da29f7c68fb7276361432fe1bb, 0xc4ec431f59c3dd7ec1a2103fa38dc860b68e7d7331b252cbbbd7937f), (5, 0x326d6b726f1cb08d988574717ff7e15e0dbbac9013f31c5d16cc5dab4f7a87364b80b7c241439121c626a061b121400b7452f7e, 0x347e51be0215d5d920064a16d6343012ca7c7ab1573f1bf5560663127886b55a0203aa1ec45326d4224716228cc547abc45849), (2, 0x1422cf7cc6c07bba8908e064c75c31df514f76e7a46a8e2f8c2a9929358decba77df046b41c0ffb0e96e87b209799f728f0b65b, 0xf0078713f040cacbd96f424b8505a7f6bf690f4bc6f443cfce9bbafd220a38ccf40bcf1c47a4bc8ba3bec08d7d05e56e9b0a0d)]),
  (412, 7, 5, 2, [(103, 0x59f1b3e367c6cf8d9f1b3e367c6cf8d9f1b3e367c6cf8d9f1b3e367c6cf8d9f1b3e367c6cf8d9f1b3e367c6cf8d9f1b3e367c4a, 0x59f1), (2, 0xfa8540ea099b8f4ad27db0cee2d4b1642efcc24474f1377f0d316e3b478fc751b1a5ae9cc2542c66dc0a939a62908e3858d4e52, 0x2e285bd6f4ce9a4c0a1d3b2ad1a645504f098d4ca18104bd11db6927230e69c2d382da985b8fddd77f7e12fe250affb9ed065a7)]),
  (414, 16, 7, 2, [(23, 0x7309d8d2b4cb751ed229278e0c0b6c51bcc55078804590cbb112dc35a70c8f789caf58b6680df4a58e39e408805abc0bf6e12d, 0x360ebabcd6c7840f1a9c4aaddaa710732465ca3472d08877a0cb7dd84e449a369803642dd1796c9d9fd86f60aa60635ac3c2ae), (3, 0x113a8e444f8677e3e43d06cb419198ed7f636f03ca74b8a409e2fb5960555cbd776cd73467ef12ee3503398a68f08a2a52ccd2f1, 0x58bf8c39a0af629e1eb1bb5aa092479948f9d3ee8283db5c67c4413f98e7b8b8e9887d6fd8ea9de24e3a168f38178f1dc4ec4bd), (2, 0xe5307e1facbd8947d5ec01e6977b4a0968c95490c2fffaa5614dd516cb9fe17283df42809f9255a17b5ee0656ad9c1cae9c55ff, 0x12d1313b5354a5a2a12015c832cd519c31d06f2fab9623667e0b627e393c4305203eaf3fdf68406e74b0a6159abaa17185fc853)]),
  (416, 9, 5, 2, [(13, 0x9068632bf1563a6588aa26d6350166084993a3d85f1fb90d98c57b917178b85d8b27092c81db4764abcdc67f25a3e188360b70a5, 0x57fb4d3e58cb4477cbaa142460928ed6db17e3dba6962cae90775eab37bf8a71cd29c4599db659835b7b95df4c8a68f86f3237d7), (2, 0x223990276935201381fce050848e61b1729df6571439dae9a68e18b16c9859c95237ea8c426bef940c08f5ea624077f7c038cc96, 0x6a2cb704431682e266dc89d8436e94f557b2b8ddfedeab27524ac57ebc4714ab0260e8306a9388aa2e19f93d71ef1baca6465bd)]),
  (418, 15, 3, 1, [(19, 0x707c9f3c0dbe9482daacc61434f77f695d3bf0cc313053eac91f8cac28f89d5f3502fd29b8f4e3e51cf599a361a5d1f7ea128c4a, 0x4e29e272c5a0857646c21e61e3b4f19d60f040a48841a565e3fa4aed5b76008f72c106b4ad7b3ba52442f46070c8754f3f39b81), (11, 0x1d31654c60834f918336f88daa11c82647c0d02d7d5b7191fb1c25a9f827f8fd256305e1dc934c84b1c4e1a9c0cdf36a0bf5073fa, 0xb6de9fa404885a6d757a150488da2ef013f535a4e7bc643133880f2f88f690eca0bafa5ddea04c7e5e5f3051b7b1740f22732d4f), (2, 0x6b13c1b843671c8a1739dccc363260f139461bab40ba891c6767973c577dc6b15249760f8215576f3685ba9acbf91bc588f17bad, 0x1f0650970759f521f3775c6541e96d53ee0921e99d2ff0b7adb8ff329168109a80f63de49fea8dcfc8dfc22901b9c89a9b856246)]),
  (420, 13, 10, 8, [(7, 0x6ac23a32cfb29eceb87bbf57f327573ef6368b27cdbce34e7cf22123db70eeb63db85b2c0297b5addf72f23985eaa9a54d0047e15, 0x1b39674a6075592ef449dca7e605e771cdcda7fcbf04a5d499c60a77102367e06390a737b155e024d79366ca2747ff894390cad2b), (5, 0x9d30331e114f111adf1f43436d8ff92bf5e48c3f6a7afb11a54f29f762ad5001314be4646e53a9c4fa4a318b38378040ee596ce38, 0x2d738d3ffed463394732e6e62fa723c689c31106b6adf7467a81c3a3e51f6875ef17bfe94eafd84bc7b8eacea4d9ff1fca4627899), (3, 0xce2cbc1b04861393093fc8cdca6090adb50fbab71d5152164263a5da2b67eb38e8c9f19b2afc0158f2f4e4547d967c1afb9d86494, 0x233c906830d373898217d6a5e57792a638cda7903c5681500c2cb6a5a00f5e9c42737539b9560ece3a1793a64e0c40c6cd83d938d), (2, 0x51303b28cf91537853d11fe3127b07f65aee6fa5b699e06392ebd77488d0c1efb01e5e6f8b577efd038b8945b84145db6956ff8ad, 0x16b92b0a10eea435d617d386481279bd5eec91fde704f071d4af41c45ec637916e68a44c0380e67bb57d8004c78da5eb1e2f5e382)])
]
theorem check_c7 : c7.all checkEntry = true := by decide +kernel

def c8 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (422, 10, 6, 1, [(211, 0x2924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924b9e, 0xb), (2, 0x162f76a56d7b7d4cf7c0ec5ec3c60713b86a8da6d432386edf44de75d8fe5f2e73bd2a81859ed2a4fa7f3c88b9cf2dad1d93c83041, 0x308cbfd7881d56b5f51357bec2e17964f872bcf3983dda66d6d53672141021e6a61758646a456fbc26bcf90f8a132365855a2f2a1)]),
  (424, 9, 7, 2, [(53, 0x6f40748f8197fdb1b4152a8b5b49b228537f62b90779497f3931e6d862a240e9de80e91f032ffb63682a5516b6936450a6fec572e6, 0x6f40748f8197fdb1b4152a8b5b49b228537f62b90779497f3931e6d862a240e9), (2, 0x894ba367d7d9720da919a8cdd221a40d6f107502ceb300a187c1e2c1d3f9ec2dd28efafd616ff961fe15d2f89c2697c073865d65b0, 0x344a8cd44384a3a6986da2121a7de66ba2174c568b81b1eaa97e05280c4e7f970003b373c1504ce11c9581f7dc9d5835167d5a0555)]),
  (426, 11, 7, 4, [(71, 0x21e6e3b069f9bbe483cdc760d3f377c9079b8ec1a7e6ef920f371d834fcddf241e6e3b069f9bbe483cdc760d3f377c9079b8ec1a391, 0x879b8ec1a7e6ef93), (3, 0xc52ad79e9818894dbef894a1e0e3ab8009f02bd5afc5ce19580dcb95b6aefd2ab88787186a80ed59fde74961ed45a2301db383b30d, 0x1ccdf311337e1ecf23cbc1c3f446a82c1498f11af1ac00be3be4e0e46244d7737bc19ad223a8ce2ba99bf1878f11f7397070e9117e), (2, 0xc62658eed1e6b4855f50ba3ab031433b9373e67689b38527ba2f627daba96be5abdd2a212918b781b1faa49508303f3b531bbf2266, 0x7be78a435df3038ec5ca4eb2ee69551b5f984ea2cc35a3634beb46d74074756366a31d21b855528382e92799f407cacbf3219d999f)]),
  (428, 10, 9, 7, [(107, 0xcc829905320a6414c829905320a6414c829905320a6414c829905320a6414c829905320a6414c829905320a6414c829905320a64381, 0xcc83), (2, 0x9805ba1be142ffc195e201d87d2196ac90112f923c6f32645e6114df7faf4545c8b60cb49acaf676b02fcdcbd7512e81fbb54fd664d, 0x147514c039baa067c195a404e2b5ebf973b287807083fbfb3e8267f0d45e611cac10aee4d885ce3be259892b1604a8b24e5b58fc02e)]),
  (430, 14, 6, 1, [(43, 0x347120634db5a1a4d477244a1a9a8287e0d5a5beb99739a1edfe5f5d64440582f82d882834a7b9261b188b828f06a4ce4ef18f3c208b, 0xd1c45070da33cbdb0f860d1591af38e9b56b33b4906ad1cd), (5, 0x21801d80e6f4100185aa897d3a807b7d018043128ca710235aea7a442288b6c32b5762a25502b4455a6088fa07261f424282e1f03631, 0x4a6da3669d23432e0f54576c61b4923664c096605e38e89e89ade062df38f4765e92b9d75081f38165afefca2a91faff86dba0b9900), (2, 0x120a33c2aef28265f82d93a44506cb0d1b3f4850baf045c08470b711fc1e51caf724b4851ec9f8fcc02f480218b37318f3d0277cfa25, 0x2a71b0e6a9829285072ddd16c22e0ca1ee9994edf2de6e4310e3804941bcc2dd53d09dcac5327f8bd8761831b1543849ea39965943d)]),
  (432, 13, 4, 3, [(3, 0xd5046fabfb23058eb1e426087164b167fa6e172120def0f4d6fd3b3d99ac173cf6ff4ed47e500025a9e0fbfe1eecfcc06532cea28c3e, 0x5ad034c8d48029abb0ce70295f2d9411570e147a8018d9025a5e3e9434b259bd1d5872a5e562ebb42eeba008de83b8c5611ffb89e2bf), (2, 0x7b6e64a9afe17c4c2842f03c5c7035f192bb359f3f8a54282ff3de6f3650c5f5d2ba434ee30c1738cad6fc345fa1f2815ff6e8e19703, 0x3995454847e21efb246ed1d433f9366cb242a49a21a1388bc9944aed7acf878a8e92e7f87d339c85ca8f41810561597b0eceef3c0984)]),
  (434, 12, 11, 5, [(31, 0x2d21ce3157ab8be6e04d917deda0d6fc2509282207ae97063dbe0bcbbf2e0050dc5b450bd3b22bebc3116e78c3d195bb8aa42171966ea, 0x385723205413aa9939b75a1177e5b8778b0aec9ca993c012ebd7ea81305cbf690975b5b6b65970dc069df2b212ff55b75), (7, 0x1255e480e4eda758dcdd5a023e9fb08c3743e1958a7718e011923f636fdc7ca1efbf5419719aa7807b9bd4ed3858b26abbf0cde894081, 0x545aa54b1128a6c85d7d0f815d39ad71c9c01155e4311ae3dd31c6fe4979e1ae2c0aface9bac99af06144d85960771e875998ab54a55), (2, 0x15b2bca0e00b2a67aa6d0520d0e84e038531b6079c8a5357d2ff4c506947280d24e96880624a3bd82088222a378911bf07a34ccb14a4a, 0x90f0930e5af9a9b4b43c11acd2ec45e04315160da29000311510ec026f7fbc775abb758774974916e7e909c7f752055c59130acfd05d)])
]
theorem check_c8 : c8.all checkEntry = true := by decide +kernel

def c9 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (436, 6, 5, 4, [(109, 0xe0dcc1b9837306e60dcc1b9837306e60dcc1b9837306e60dcc1b9837306e60dcc1b9837306e60dcc1b9837306e60dcc1b9837306e60f6, 0xe0dd), (2, 0xe0c3f6e17bc6ea059bd491c09d5dad0e717f96966412ba08b266a773c098cc6fbd15549d021bff84681f77ba1f15e1a3f2408f580f410, 0x5b71a0d3be9f23df0a327526a5e4dcbfaac2a942f542233042166ec4a74941394878952f8e220c71820bf251f628837f5f3a1fd617111)]),
  (438, 13, 7, 6, [(73, 0x13c1e9bb3ee492afe783d3767dc9255fcf07a6ecfb924abf9e0f4dd9f724957f3c1e9bb3ee492afe783d3767dc9255fcf07a6ecfb92d7f, 0x4f07a6ecfb924abf), (3, 0x2a616df6416f9c3d6e71361ff6bdf3db2e4e87df711f022766bacc36d10602cfb39a66ffe39363074fa5b12864498ee85a42805daa534f, 0x65d2cc290d9d477edc9ae944ebcfc4506463de869451d41571fc0e278a9a774da25696e695cd495c09ce87f8ddc0fb3d408afdc497e05), (2, 0x1d266f1fcc486493df93a494fdbf3c3e97f8db11ca539e4d49152a87e073d026a55a8794015b4723745347d939775d2c8ea7feac0eeab, 0xbf9d3e35ca3e47457446fedc87bdcfc0903bf7b025617d44b26bb557a0e27617d6a10be75cc21f70f877f1a4589052829c1570124221)]),
  (440, 4, 3, 1, [(11, 0x9316041e5270e18bc3e12757e249fa1b98bb20f46fe9983f82df77c110d38202ef1246bba27098fff987d833bb74304a38313d0ee87309, 0x5750b22a119fa42f3dfb0f169f322313ccc21bf523373751f55db39c87b8f0a43da61b24db9c02d18ec4e7d6975a2e7a7990c7be0bd407), (5, 0x242d01dca9d46b9c477813515408361110f878f7f149ad46a2df8098c1d498c647c8a9a0ac7971d39b0bd8692a67cef0ac5a8755f57cdc, 0x1d2d0dfb13d89cca8da0800601f0e05bd295aad7a41c36abbe4827521b48cb26e4e1ed1c76d24a4b2b451cfc807ceb97fe94229fbc2e6b), (2, 0x61399f9f13c6ed7ddf322d6faaba3e821ca96fde0a245875b7af71a448971b84d9b2bfc7ea5153faae173a1eae339fe571f869d70b503, 0x3bfcea1a5df9e6524a103cf5ac7de312a62139bc59f2cf289773e9347e527a2ef5c86fe2d628e41a40a31ce0247dd63c8fa4f944eb44)]),
  (442, 7, 5, 2, [(17, 0x3c848fd92a00168b81ec7f0e2199100c9be866a38fc99e44cc07dc5b083462f3175b9152fc9d204dc9f9572aa637a6f94a189d546c294b5, 0x9e913c777c4c66f4f727c9fa20ad08e0250df79af4b9423791fa7b75d9bd113382c91e5a51e50153ae7e770a9e79fb0a412284b85d2e3d), (13, 0x337c8536a87895584dee345905fc2d8dd1ee4d1ac772a506bf3547c5dc6bfe92e70ca088928f6a20ffdcd4a274fcb809657fccca9ee78bf, 0x11d48f11869fbb03352ea6bc86ff03e529a242c967f7aa4207c5baf23fa442944adf4c78c65d4e95f2c942eb462e73916104c9364e6847e), (2, 0x11074569ecc44fa93f0815bac3097c589d63c6cc0dd92895a988e72a0fdbea53733fccdcbfe7d5ea0ff2954ea05b3ae927c838baf16fe6e, 0x397a644866ab9c83ec4ea5a266c315af8a7cf7c069b0c36c308d86c26f6dcf11dd2e7811124116ea1e3cb25f1cf5015b2b6d5f661b6e4b)]),
  (444, 12, 7, 1, [(37, 0x1f158530ea007b025ff38abc604a2e1977152426ef8cfaa848139e152752ed76cb97ec38d225d829796aa86cd1c79cbadccf3ceb4c9a96, 0x1fef3af1985c77e86cfa54275d4adbf0e5b056cc6fa837ec79b), (3, 0xafc5421c2b206004cc6c1560b30687d78317578c0ca86bc0111f0abc69eda71602cbf957e0bdfe22fed703f26bf7e4cfce746568b8ae323, 0x779de625ea07d499a7215249c54f80f43a95b6a5a833a951891def9658056f39b62674d8af84c02b0d841752b74dd0cd25c0264baf33f44), (2, 0xaea4a53bb80d75401151f3d856f6f320fd7aac205c04eb9802f00b5428fa503f26325fdd625ddb353a5af6dd455d7da3b0691e036ce5e78, 0x3bccc46c6196f1391cc7011c63017a6fddcf9a57ff192acce1db7dae36aef954f3fff26a0861e1b7616baa753a27cbb2d75b4912892a257)]),
  (446, 11, 6, 2, [(223, 0x2924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924c2b, 0xb), (2, 0x7d563fb11911f1f6c8cd25f0478b5a5cad20401d0950e334a283d2ecf9c51039968bc76b0eaaf2ae22161f85b0553e79f3f051aa077eb45, 0x1059ca16708b8a9b6f5ab28a6bbb58e636180d10438ad56b9285d2889a50c099ef5ae194d1bf6951f6aa6f95e66decc7d1b68e2fcbcdcee)]),
  (448, 11, 6, 4, [(7, 0x963a1bec33cfd4d3b69b033187a4cd8e8cbfa5035e4064c7b73b5f8706634bec929de4a18f1bc8f1273f312ec85b2427d61295fad4ea28a2, 0x324ee35e0ebcbbb274c8d827867e6973fb08cffa623618153e64fa87fe7e490ef96223831664a79351c106717840838d951099a787b47ecd), (2, 0x4643f1f7d22c9f75b4035dbb6498decb3390299b08a678b316531be3d45c0c74a4c4fdb9ebb2c670c13286b15c11bc533a7d174f18676d93, 0x3ad568cf1c8a5506887efb11ec79b6c7a684c5a5b80b31c277acfc5ab5022caa423fa5dbe3258d30bb606bdb944222dacb97346031281168)])
]
theorem check_c9 : c9.all checkEntry = true := by decide +kernel

def c10 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (450, 14, 7, 2, [(5, 0x3593bdd3f12ba1797b765f2718af025dc3c1770e2aeeba229ae9f2b412d581c524e0f84e584aa60744399cf7a8f5804d653d91c0e70e0a0cf, 0x14e400af73e14b7687f1488b162df776ec89c914e68cd3f23388a8fbad66b3cd2b17fe1502e3430543d16c5b0c215ec0feb2e3619ed4ea9bd), (3, 0x9ad140bc81ba8c4c2a4ab6aabbab94aa2488936cd7f3062c69c44a5f8c296c8da1f03c34e73efa86d4229263e7c103c0946a70034c685d95, 0x3555c02baf094592903a75cee4912e1b04919d80b41c8760cd5f23c080807a326b7855c3135ba0936cdeea0073e65427b158b8db997e94f0), (2, 0xc4c984afa391c46fc9de7dc07c6e50c4a9a94622db81c4876158f97bfc3020fd54fc9ebf739c8c7d3eb9f4a8a406e3f197601abc319dac7a, 0x670bd0d748203609dd91ee75b913a4c3abd29511fe256ea4290179b4a7f0206edc5fe2159d98960200d2a3b38efcee5fd7bfc48391eb19b1)]),
  (452, 6, 5, 4, [(113, 0x9928325064a0c941928325064a0c941928325064a0c941928325064a0c941928325064a0c941928325064a0c941928325064a0c941928326c, 0x9929), (2, 0x315e328afb27ebbe2f684a81dd00a3eb1ece30c96f4647da158720fe1db426d3e91102675af16652be95f2f984ff44bab5416770d4a1dafea, 0x1d84ed25502f59ade6b64aafb9169ed0733c9c3c8463551aa49bcc7b31a6ac52aa1b70ec4dfa50422e917e850c3b16511f6da148e3d244cbd)]),
  (454, 8, 6, 1, [(227, 0x29249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249241e, 0xb), (2, 0x1620cd6ce80d8a134e5fe2484d5b96527c328741f5aa02833c0f6cf71ed8a9b5b1a3558e06d6bdf269c7015882c8452e2a04358c6d948c8140, 0x3cfbeab2ec86af7c760a2b9411d7fd793d5798b0d3c44eb86b99a2c9f63445c44124ebafe961f6168980616dd5c92e234344c6c745264feff)]),
  (456, 18, 9, 6, [(19, 0x4920904800820804104004824904900000920124820820000020024924904900904820820004920920120900100820124820904120100824, 0x48048000000048208208040040200040048208041041200001249001048001048240048041248208009201009209200248208248240041), (3, 0x920924904124804024904120824000124924824004120120924800020024124104904920904000824824120024120904124900820820104904, 0x200248249208048009249200048040248208008048201240248040040048209248248200209041049008201048200209208240041040249001), (2, 0x820904120800024020924024000000120124920920820024020900900900820804100104100904020900900104800004800804104004124124, 0x248041048048249209041249040201041241241041249208040048041001248240201001200041240001041049240209201201049241041041)]),
  (458, 13, 10, 5, [(229, 0x492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492690, 0x1), (2, 0x120408cdd71657ed1f1d2841a981e3094a5dede28e0a03a4560828c4f653ecad37c9d0803f00bd982b4e43f96a387728add069acbe559e0e0d, 0x17b1af7c8d60c03bed571025c93949e810e448326e4d82b0ad8c482642e61393f512e7eff33c6345df0657903cc1d74d83e886b3850498ec4)]),
  (460, 9, 5, 1, [(23, 0x7b8615738c63843adb1bc4dcbf8334edc73e53632d881b98d8b21010198ed3e6f9909f728bc4c4e5721a1003f556f29ecb4db14dd235dd572a8, 0x3f4cdefa604514b9114ab058010aabc2d7579b96717ed8e4e031ccd8f893c9f1cb91a95a2cb4bc32e4ef8ed42ca74668f08a16157b6bdd6aff), (5, 0xc4fdb4bb7626f6b92d544521de2d311c0ea3258be79dc4820ce96be210ae0d7a9915ff55b8454a0313e9eac39c0ee6c647798f40c88e8e73126, 0x4fb6adcb77f235f8e881b4f6e23bf7e63ebc90259c82b93b446b48d28a4bf757e17b550b6a6e1cdd18b7fc8e87575404f6c21277f745f957733), (2, 0xcb7b3ed5c41fa56a4aa124172c75e6643a6080ae8845718f9a0d379c02bc7007b31b689732c35030fd83003ed2af9250ba37fd982cfaaefdbd1, 0x59d27267dfb050cb34f23ba885d1ff25b8f54193695e6ed0f962d9fcfa9f3d36d2419b1ff3ecc835027da7039db00a159b46294366c39fb97b9)]),
  (462, 9, 6, 5, [(11, 0x198096636b6fa879d24f5470166fb1bd51e73d61c48579f9e1d5610e46c949192bb81eaa8fef08accd22cab7b2974d65842692f6f924d7687c8a, 0x96604ca7237b67022ec646ee47867e0fd2e10801686acfc26748b309721510a28e1d088b4325154586e48af90f58a60bc0752695c21c96e5ee9), (7, 0x27a6456d5e233257109a751872e7ad30712c813049c32e86e28f8f8dfc15d614c817560096386fd5effc6af744c837c8f8cd3b50a732b05c8654, 0x15af168ab1f6b34058c92e161e8adcd20a289ae00943f6c0715e573efa92207e5f5f322f47e115c53548d41c541676595f6911b7247c3ac8d575), (3, 0x1dada175dd3f26aa793804a5bc75a91c4804ab0f2106fc920a65f55f0ac6ff65dd86c7c7cc50a906773891e759d8c0e92ff096e4bc761a49b2a8, 0x6b3d8f9611cae1526b54e77ffc00d17587c667bf7f9825ddf2d84ef84fe96e5d6d7302f09fa2a81f24f51acef6c6de001ef202a5f1eca130ba9), (2, 0x32351bed272fe52b5c1638f613839c560c3ccbf8963f88d9253ecab169def6f531dfb87bb0372c9efe90abf21308a5416333ad5ef20562a6fa6d, 0x6b6213d4391594ee7982683cd01de8bdc7544c9527e470f4f5f50c9eba08606b18d439ea723dba515d30e78f0968d82acb5907a0a7730b0e1c8)])
]
theorem check_c10 : c10.all checkEntry = true := by decide +kernel

def c11 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (464, 19, 18, 13, [(29, 0xaad94f98b9f9efed9705803653de4716bdc1a008904c923fb011fd7819ae79202bbcf0419606e0ab4eab11c6111a36c1cc521f8c02cee7abf90, 0x2ab651ed172cbd05ce5d77412ad17ad93f984f70483c989d7fe851895244499c383115e930c9ec038ab81bd7bcb636ccef773769608b994221), (2, 0xcb0c750050cafd8a4b5a714e5b23f84825a45344465cae4d135136536279d1defee08de257f480237580fd9f772dd71f37019194ad74c72e78c4, 0x2661d7de389ce8e267e58482a0ce71974396d0a43fedaf7e1c9b127d8be1ff6f0d0392249f38c4313363c648285fed686befc961d71eb1efad05)]),
  (466, 14, 11, 6, [(233, 0x324924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924927d16, 0xd), (2, 0x1cb410967fe445e73f2749bdf5d49220c42ee91ad76fe4564f050af1e6cfe343115adf1da9995e9e28ed5cdbb9a3fb1260a7f8ad5f3d7caf21466, 0xe5d0cdb7ae2847fdb98615c59a57c2d5d6add794f862fd4b861bd229abeb787f6506a7a39f986772c7341c6e245dbd9d75a053c3bf7ad3d7deef)]),
  (468, 14, 5, 4, [(13, 0x207f4af2c308da6109873832c3e0a5db17bfc58416aab9bab47c8c22c02b12dfd478d54bf41d54b4551bb956b5e994dadf2d84e016321c0096c9a, 0x1680ad3d18ac8928eee824f7b184d53ff6572a6625c18f598f43a8c4700b299fd1cb25382d7709568624c4bc417f028edf0b165d7f2ee7e134ae1), (3, 0xa251eddcbd7e9281792441902021496870fdbe5656af1ca6eb60c781e13a9514ea09ba17dc0353e8581c3b9d89a40788043f1a698f572c7900944, 0x4c961fa5093cefb36787a1e3a191902aae72c6506a9330c0bb592fb4420313b1b1d0ba2ed7e01e3ca354f611150a4991f3ac094b1c938eb43dafd), (2, 0x2043a817a6804e30778055ea7f31ec40239d75263453113d712e3701ac57d9a3c0c44448e4848d2686e96993934a3658700285c5f38bb6a7a3b5c, 0x2765560c4ac5c300eb0070903f7f75dd182c18970f17dd1f9fb31f0eab338379717a2eaac27732b92bc62cc79336123309290e1a52e7d765415)]),
  (470, 9, 6, 3, [(47, 0x4aa90234835357e1967d828a739e97427c1db2a9ed338a493158ce59a36137807b63ba586316b508109a6d8a69b9fbcc31ef1b4f0e9d8f2f7f8dc, 0x4b871e06329b0f5fbbc576c71), (5, 0x5eb02eb60c9512a0335c12796a24b798762c7bf6374b213fa71768ef4e1ce5cef457269a6141d16c170bef03687631c2869ccb05fc166721f6745, 0x1d79e5b75aa0f78875b2899a165cf4e871c238000a098a11d233d984defe90fdb5c45fc9a968994dfb88b9c4468df07e2bb2c8e5fc54e31e61b2a), (2, 0xd45d9a34e21ba8c9e29fe064630ce78437662eb66a1f1188e210c92684e41d9ee4e3b19d4c033f1bfe6996c2a7c31f2a2c4fa7175a2a4140e9ea, 0x64ce31e1db5341c84c2147c8e2de04fa7c943d272cbd864fa5766a8a47368958ad6071e3b55c4081d051e06e7fe3d1bcd359179ec67677be8991)]),
  (472, 11, 3, 2, [(59, 0x55d6b783499000ebd88e7c45efd02e7bb738b4108de773b8496cb18cc2e7ec51abad6f06932001d7b11cf88bdfa05cf76e7168211bcee77092dbce, 0x55d6b783499000ebd88e7c45efd02e7bb738b4108de773b8496cb18cc2e7ec51), (2, 0xc2855fa8fd7bcdb4b7a4d7f741bb5be033073e1ef14d666a111773b51f7c5f742cd622e99d0c3193a88f99155b2318a41f8c968ec272e522a3227b, 0x588abbb6e3c80e1fecaf5544fbfe65e3cacfb81516044669a66d70135805f22dcc8b323f2e75009b6f6cdb395524dce88e98bc0281a8119d378f89)]),
  (474, 12, 7, 6, [(79, 0x2f84780a25936ee45f08f0144b26ddc8be11e028964dbb917c23c0512c9b7722f84780a25936ee45f08f0144b26ddc8be11e028964dbb917c23cbc, 0xbe11e028964dbb9), (3, 0x2ff6a8505bddf41a0bdf1976b18c4d887792b80ca2e25958b5c9f3cb2feca06584ad42a3f807804dbfc63e3a93134cc67b1ba78d91b4cedbe50fa60, 0x1759296a2a3d2448c67b33ad7d41b3db7771b89d65a87d3bb6e6e9921b8515f9d8b3f8eb77dbea0c5fcb1a63fa10ff73b0a0ac24c2cfb5a84783461), (2, 0x24822998f7dba7eb2dc3023458292683c6c2bb4078db4e44803eca15ce586ce49b743c0a2e28873e3b065a1ec12af05d4a50be562387a0e51dfb25, 0x5a3166613bd04b20db3503753b13510f576cd686a6b59eb76689cc4a80933ea8ea3793b892cdf68d797ac2c817694bee2539900a82b5106ebb6aa)]),
  (476, 9, 6, 3, [(17, 0xeb4222392c0081b6741083f7dadccf5f89dad85a8ae84ec1b651c2f3a4de24b832232cec805a77ef52c7c26a783566a637181387c20a74f26b52b4e, 0x64075cc08145e219d8ea63175aacc8b55fd77511f9a9faee09441cafe6d4a7e481eb02f5ec59bedb5a44b54889ee81b0c48f9a4e0a586f5b39b351), (7, 0xeba9afea9510b7f5146e64c50744e997c1868b11fc4611ff0b11496d15beb2920c05b81694c05c2a91ab7b7b00994592bab9ab04f42e8af713f7862, 0x6918d007aa9b3324dd1140adc9b4f1937e6e0be1bbec5c93731b7cf164f6e68e3ca572f40d6c5ad2e0e19e603bb1fdb1b403604cb916959d62772b3), (2, 0xa8abc4b608b0ec6f9d8de01afd766833ded4cd0f944ce81cc82d5e254d9acb63eb949f66f3a9e9c6b59d6c849cd7dab6e8788a07f1974eac9f8b7d3, 0x511569a0e13b9047f6223d026d80f8a3b460f188207257ce159fa8544a10ca380826af32d0ab6f57f9e88492f6e0a143b0888616285871541c15154)])
]
theorem check_c11 : c11.all checkEntry = true := by decide +kernel

def c12 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (478, 6, 4, 1, [(239, 0x32492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492491b, 0xd), (2, 0x1082f3a9f832ef200801d99ecc94d57d1fb5b6ea8933e869c93c44d27f846923f92076f7901edc3a0f825cffef73607cf364eb2a5760b2ffc40a7377, 0xc1690b5b04a3fc1cefa642308f52fdfa2caf8fd53566a885e4a2463c8bf6976f36139611e98b3737201e5696d994f492f463899049b85f0b578a2c)]),
  (480, 15, 9, 6, [(5, 0x120104824020820824800804800024000904020000020920820104000924820104924904120024124124824820124004900920020004104900020804, 0x9249041201241209001009240248041049008008248200001040009241048049040009249240041208049009209208049000008241040009200049), (3, 0x904120120900924004024800824000904804020900004124804000024824120900124024904804020800104120000920904020020824020124000004, 0x248200200201209009009000009041209048040241008248009040049049201241248009208009001000208200040200208000041048041209009001), (2, 0x820020120124100004920900100824900020904800124800800800024124020104824904920100120824024904120124020924900024924920924104, 0x49049049240001009040008248009201248241009240248009209000201049241040001049000249000208201049241008241208241240249201201)]),
  (482, 9, 6, 5, [(241, 0x4924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924b0, 0x1), (2, 0x3453fbb780c60b669de01e355f0f5af1262a46c4d6d17bb132d78789570a4ebaebf7bd1a50b2685e2cd5e78adcd2223129dd6ca1c7dd232820e5a4f34, 0x5a41d15cc1dc4679aceb79d3596cc821df3856a0c6ff2aec307bc11615f01d3e407de137271ebcaf1ca737a255afb64bdf6f17ee4237be608288fbd9)]),
  (484, 11, 9, 1, [(11, 0xc88f0d9daf653c120afe3ee236204057834bfbf8b4f5ec3d48a2152bd7057a140b2b6fc521ac3ff5b7dc4ffd0a2df206b94c399ccbbc151ad313e8f96, 0x738a2b12435478c7dd406bf2d542bf75d9a6708602eb3ed591e202310f08ac17e530c6484cb0a25ab94aa0cc2ea7702e4b6972af16c1e32ce8482aacb), (2, 0x90d730901f128e4819a0fbea40479cd0afbff3d8a84b8b42117d34cfc48865d5256ff728ed0503edcdd1047e60459617df93497c5d7ca6f23614108f9, 0x56022f0c9a981b84c6247ae1d8133d6cf9921caf8f08643af3baa7491a23706adc9bf3b1f529d2208949fd013568db153b7c6add3c3d7c058cfbc6ebf)]),
  (486, 14, 8, 5, [(3, 0x19da8ca2c2ad502cc45f4f2625e1af74acd4d65beef1a4c8d7ee544ea6f787a38b54bbfba6a58c6a276836e04fd053a55c37644a0fe33bbd1507bf0db3, 0x4e1fed244c2a0e482d4bb30cb03ce75edbdc1a03cf649f382038065918d2b56da65e076f2f251a07185c17234fbba999b7a973d40a28b330d9188f426), (2, 0x14283008895f1b9637a66573be99e24cd207d126af2974317ae8144a9100ed7285da832dcc10451c40de28ea3d5ca8c121bd7e770dc841c8855160e0e, 0x9c8615fc00ab01ec266a6a42603b21c94c8afff989bb5b9fd98f3648ed0881a67b13ba59e18e70b23c61f5111f1c8d780b9b39d2a4e3741d559c1131)]),
  (488, 4, 3, 1, [(61, 0xdddd76219779c96be972299f9b83c2e7b66d7e9a594296206d6b801060aaada4bbbaec432ef392d7d2e4533f370785cf6cdafd34b2852c40dad70020cb, 0xdddd76219779c96be972299f9b83c2e7b66d7e9a594296206d6b801060aaada5), (2, 0x571882be91759e8c10834e0cd84377a1fc531cec365cb02ed11be7b2ea5f244de2b1a81f34fc3cbc5352f3b0cb626ca17acd708b0b7d20a29c066138b0, 0x2dadd05931e85a6972c07d4c020f170c257bcaaa7444946101e01dc72233683f2ee11da87c1287dfc8e1385a90e466010706e85bd849341d94fa74417)]),
  (490, 9, 7, 5, [(7, 0x232137e6e3f1175a7ab978ed41f51e62dc93980f29e0879eda18619d1a56c7a12fcbdf0908fcc9e0203138af965ab4614051feb95f966c9a711ff7540bf, 0x775c9ccea2f64d0cabf4f4b859a7e28ea81ce6b901bd4991035172ced2e68b20a95e0fbf18bca9e9e3e557ef553ff3d9a5fe22bf48b6ccb5f0ed52b6e9), (5, 0x2309dc5db3ed0981c882d3f9f3357bfb2763122bfad8dbb1f3ac1cf4a97c3c583094767cd2bf9104fd8ada917d09344e0f27b22968da757be41efb3010, 0x462100aee04d3e6e0225b728ef2b542476128abed6f2cb63bc7b21c4f4ca0996ea39561d0ce0af79b617c5faa2150504e1d01af6e7089c6718b716021), (2, 0x66d19e28d7328a675e1a0365b4318167d37311e5c2d2cc150b5ab36301879f63d0c99f38e47adc66488024641ce09e9b9497d2dadd558481e33246e42b, 0x2069749f3647fc9dab5f35b0e3b2bf71f2f31c06902570c3aa0b8aecf25046efc7b62b9ac445f1f8160c18712d1da2b198afa496db098f649d74f69745)])
]
theorem check_c12 : c12.all checkEntry = true := by decide +kernel

def c13 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (492, 6, 4, 1, [(41, 0x6b6eee2724047c6441098cdf6b106e84ebd6dc06add743e384cb288254ab5340015e7cb5764aff48eb82009a0f343d18204a12d566e9a5e7c4d44924f3a, 0x6b6e8549ca485de0f46eedaeffea4d11d6e64cae9bbed33e1d83), (3, 0xa9ae254d73766402c5d3c51b2574712b68b2985089a329c1544d2c550f5a67fc2e6d7d7d595794a957684680ccb0383d7c1785b43f9f34296d355578fe0, 0xb8ad6ed0ce4f4da675edf04ca3ab4873471410aa5f1d64066f78bf3ac3e922a53f34adeabce0666467ef6d35d68b0e29aee9312dc6d4d859c76f4d3f0f), (2, 0xde4e1dcf8ebcf13a194bea24022d93330b52e3275f1378810da90cf1bd59fe88a8ed9a5c2f991c630de8ae456e6ba239279e92c6ea5a7573b9184bf00a, 0x1124319020ea3c8a9c806cdfbdb9c1d9411eaceed0d2e672a2dcad89a869aec389759c8b0e6f944e04c4b73793acf7b3418108c60dda06ef72ba3e2bef)]),
  (494, 13, 5, 1, [(19, 0x3e48e1f70a1f2fc294c3039f3efd123339454448785dc646802849b98d0cf12287362c5ad6c3f0002de146a9c3b28e2ab04a37772be53999c9b0044c72a4, 0x1a53d16a6554e71ef27abf0d4942b4eaaaa9e081acfee16a502d54c4f9378ade1f8f8074754acb91f94e7aca74d0969b32dce48672ed73002a6a0854dadf), (13, 0x2cfbb78b2073a76e11ac9b3e118bedcd99fa1fbb7db3479ff7709f675daeff88f9eea9e09463414bace9bdb15a73ff69958345f4944074f6065af6b1ad31, 0x3a58ecbaf4df278df9bd2d3ca1331855f7905fd4339adc18a42e6262b34fd14462eadd9f8e59b8e248cb276ab2c2c41562915db6471f2217eebe3c66f48), (2, 0xc89396066d0e25c2578bba9b5135bff5a10e840123a9d81f1aeb99e31c59f90c1f88c6fd4cf8c9c66b9dfaa3021cd6265058fceaa6473740f5bbf52e0b7, 0x6da41d249a6ef568fae753f60d6648bdf47b775c565753096a56852d8764e57100ec8cccb879374df744b5bdfca08c73d6618f2eb5482fd0d18398ae79d)]),
  (496, 16, 5, 2, [(31, 0x20f99dd82d88db7f4a728d031ed90894c4f97ea0e1c4041ca0d303c6955ed0866e0cf416690c4f8df239d47ab3f775ae382864b34e0210ee7cb0e66aacb3, 0x20f99dd82d8ad4c64e94107b2c832a7d70f97ec8d353ba996fa0f52a6eaf326f93386615e6523bcd2eeb69f709abd6ab), (2, 0x912a182e5c7c83cfdbb470c2b1a4d4c3bbde4e467a434a0b2fc967e60fcc013c1559581a8a227d1af9319d55c4b999bc9f9d22f6f7533aa9fc502d1e6510, 0x3fda2b730c73fbc23e7622b9607ea85011457ad67263b4f26fb70da2027561739280a98c6b67516a5be15571579b4580a2eae22a2ecb136354418cc482c5)]),
  (498, 10, 9, 6, [(83, 0x11e80ddb77a8176de3d01bb6ef502edbc7a0376ddea05db78f406edbbd40bb6f1e80ddb77a8176de3d01bb6ef502edbc7a0376ddea05db78f406edbbd413b, 0x47a0376ddea05db7), (3, 0x1bc3ce43c18131dc0f6f8be10b9d088965d3a26454eeda34f73aebe3bcc5e35986ab79a951c761f4f777aa693e4cd0e03401596afdcc3f1bd6321a08646ad, 0x25e6af4940308fc3be454ee2d8ca82940e852e75fc4ddf18cf18cf323561d83af618c0836b714f78117a4d3ea8637814f4506b082d88fd47ed6dd1337786), (2, 0x2695b1c0329e65f2747187a4b6c255953b3cf18254b31e61f65c63e46cb6a82f8018aed137c2295545d780336d8fbc3ffbe10f0b32a76c214aa0ec078b538, 0x14e3ab390381aed57b94b2d230f9df5650ec0b74484e171bb529633392b10ad597c54ec200e8f1efd6b74d7f3cb57be8c2b73935c4839475540aea2f334f9)]),
  (500, 10, 6, 1, [(5, 0x5f4993e2b5ecc655ef07a2ede744bd580f7ce72188cfcb906c448b0c6a7a7c293d2105308f414fb01fdd3e61ec4fdcfbc7ffb4cc8b0739ca85be3954d01af, 0xbfe4da5ddd61eed60ce4e8de07b4e7cf510c2af4bf874ad770b62385b4b8ea0114a44636cd3d41d98787ae8f22d27c8c862cc54b1f4e40b1f6f77c8271c3), (2, 0x1f6c94717e334e490469caec82fe8980ec6a816a8dfd48e6dc0a80370312e0008e2faacc68f86993ebf0aaea6fb97fa4d9579c6bdf9fd473dc00ab62cf5f9, 0x357f0392a500fe2f84cc1b6fc4e597e250154e6c97b6aa470125123d4bd430a749c8088cb021ac2618a1f61e95b76394d3e3ef9ef8b3f5fed2588a58eb1a)]),
  (502, 8, 5, 4, [(251, 0x49249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249258, 0x1), (2, 0x15188a3519e1f83f53126d130b4f488651fe6c145e09f22d0b295709ab16094c390850338291f6c1f047126dedb19585b690c752eb5dc07834afdb5505db00, 0x7f3848a708f538ec440a6928f72c57f07ed8c146e9b05c60ac4ba613bd4ac8303d61c863a06e99ec66de00bd39c1e8e80b3ad4d9d39e417016d3d2b7c8c31)]),
  (504, 15, 14, 6, [(7, 0x94ad611ee0ce234fe27044a86fad82fa1461bf0657e3872d2f6fb62a5cd1ca9807de886f6d9807628a42c319e7ddfc490247c7389d6237d626c0cded6be15f, 0x57f717524cd2ad8f3d329cb4e6edfcbabf6ecbabe3d88635e5c68ef28274e922f267fdd522642915ed25d9e1b9552288a00f464a976bcd0bd64dff4b9560e5), (3, 0xa52b25805a45217c53b6393e05f247be656ee3e1820dcdf5c9f55e12482addf60947a84cd0371ffd230b7816d7aa710c749d9168d59ae3f99c7432ee35e442, 0x5582916f7a4a159c29c854c2fc742ad9d45b6fd555f2c01d2d2b785de6c8a2571dda46e55e4060b382101d24931a336619d457aa532c1e9b858da0624aa9f3), (2, 0x4bf4351ca4361bd03af14a2b2c767f81f26a907e0a14bee647214da5c7b1c2a1c2298b4b396dd06e161c13b41d26222fae34a856188317e56f5f746ab98b7f, 0x1712e00dc6acf32eae289434e61c0fcb711c1862faa510bbc4fabfca77cccc3cfe96a0aef1aeb1a380c51bcce08e5632be3517d55330a7c8641713bd25a30)])
]
theorem check_c13 : c13.all checkEntry = true := by decide +kernel

def c14 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (506, 13, 10, 5, [(23, 0x23b6c06ddb8695e31a3de47a1f735123f0387ca34bd91f8f1d5d4d878ea96c7b9fe6c8c2ae0f81ccfbe67387e3130baf413d18f9544dfd820888db191e22b32, 0x826b9545421126ee679b6201861c6a78aa595f51a114028b03b19cf423162af3318ca8110a7fbe8e9c6a3ec282d43fcb5c86eb32359cd9d9cd3482488f1701), (11, 0xbe445e05cc2dcbe1570d646669d50c7eee218f3bc1ddbd2ce987226c16bddf2b7a8ce9c78d4a9c7a2bd62939b45ba5c20c1f30f1fd09063181eb4cc88ef8c1, 0x48e320f36243f1d3bcd27dd387af3489988197b1a27fd98147521a1fd692bf27ee8c341c5db4ce4f4d266f273df704fc45f3b5497f4c70063f54d9db404370), (2, 0x3ea3f08f7cd5a5ffee4b93714d49718bb71fe8117940696a866f31cc96f9bf60468b62239c52f928e622a7f9d670034074d2b2c9da25eba77cb102448c58bb6, 0xd794721ed13321f6c28da8d45ef9cf6ddf8b4b9efd3e5c10e87caec9300b9f77ec262382f7c32e28875dbce2a94144f87e8ff3c71c01fb0733757cea40fb03)]),
  (508, 8, 6, 5, [(127, 0x297152e2a5c54b8a97152e2a5c54b8a97152e2a5c54b8a97152e2a5c54b8a97152e2a5c54b8a97152e2a5c54b8a97152e2a5c54b8a97152e2a5c54b8a971508, 0x2971), (2, 0x71d21e0aee1787edafd7f1df2807e11eb31d359c7a5dd285a0834adbc93d18f401042bcf446669bd2ebf16a9227fd8426a28971c0e73b75a885f711fd37dd2b, 0x311b5b8cc57490dc738b78eff9bb576360344d22a71e1585fa9b98892bb3d2fa47df0367a47f2019cac418dbc50689fe7117b746bdd4c1afa312119033d20eb)]),
  (510, 6, 4, 1, [(17, 0x3a69fc1548add466605ea902f99a854c9ad2f267ca4ab23226c356a4566bb6e993a96c600ba4be44ac18c28385e0e11d470454652bb14975a6b79fcfdad35d8, 0xe740a66313cf695b244adb4c3018ff8ec08fae52c017096627bf38f737461bbe6b9621bac63845e4824cf395e6195938e2003cea24629d18fc6a9a2c5dc09f), (5, 0x309f4ab89e5aa6c2dbeb977695e1089f67b3d7c2a86ad41437b3a7a23507277dd81b6b8f4f28525be7161a551c9e8d39520a8481fc1aa0319ddc1f6aba2bbbe7, 0xc83247a0ba59bc4da7f9df881575abba80a197b48afcdc11113d8c644aa74024994c5dc77299749ddaccdb9f96207416374ccf84c49846c5b6fa8caa1ac6583), (3, 0x7213c98e28e021af979efedf95518ac728285f6a01e5779ea984843f57f2397b26ea297829ef6810cfe2c1a9f56442a19fc758aeaccd2459a46b989093b12ad, 0x4f1b7cfa72b6cb2b8d2287bef26bc2636d8bebf900dc89bf6ae82d777827f095b0dc6985279020a8c9688a82dc4beb25ee07b6eb464f832494b208d8aaf68f), (2, 0x117d44e588275a9fd6b852ff255fb6d9d197cc8e9ceeb86fa10b441d6974b5b9e4eeabaca481113cf3328f2b610fbf3bcc21a801657cbcfb2c6423920b6d1efe, 0x19f33d8abf2747120e3c50e1b9c772ba6b6247f5a61f3943047569d4d71689806086958c96c82b684757a36b6352301c4843b9b6e7cf614eb5c64b8c1021d7d)]),
  (512, 8, 5, 2, [(2, 0x70fbf290093285fc122e5501d69b7d83d91c4f53091d5ab33a78268b23f04af0e7b1c509b2b3f77feec8a68b47d291a41162fd74f84b1af22d174edac6c6ce9b, 0x1b815f0730a580862eceb82fc6538040ef24bc06f8c954cbd8f3ff35082a8ef5bae60e12d853ea29e095c928dc3ff01115f24466315e6b9e50446ef634b4fa8d)]),
  (514, 7, 5, 3, [(257, 0x2924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924d1, 0xb), (2, 0x26821a969102e4e1c2e41dac3633e6afb6a5541ac549b4610a722f8cc0f0b1a5b0e3721ccb8fea2cdf15b76d439430927e880ca6b44972d0e79e764c8b1d52702, 0x1b8b3771afda0418cba660545898cf8e057c910b50f5f8607723baff2602d6dac74ea936d4886aade590dd7ee0e239d563c9c316edd31eb8f0c1587c8f6e6adf1)]),
  (516, 7, 5, 2, [(43, 0x5a278f31cdd2319c83bd59466d46c046b6f23b32df320e01aaf9a97d698b6b5bf94db8bdf35e9ef9d38fc3457b8e876950df498210c6a2fe72e2cab537f041258, 0x29fe4d971b30cd1150520d2488a382efb36feb0378e4fe4d5b222612cbfb811146fe8d399ae4061a0901e08f1d411892145efe739083bb489150f0599a9693bb5), (3, 0xa03f18cbfc245abfe39184c8f836d7cd848022abb9f46519d149901f78638d33e1efc3f007b7c043570dd32217081e361889a50b906fe01bfd90b253f163bd83a, 0x2e3960f2d25e48017bafd8dfe35ddc85ffb450291e2878706a9f5fa4f591ea6dafa8aa77e0bf69e7ac2dfffb9ea511b6e81b3c05f0582fd50667d03be0bd2f609), (2, 0xfd3a2c7eeb20b96ecb76874d0b9bbef9a0d32ae194db11f8e11a6b6390ed2d8eee8660a9fc9149c6c8593fc466fa2470cb68601b37ac85849cc74e553d8e986d, 0x35c8bb9550a4f14fd2162a96aea49f95053ea31393a2ca72f391fa81c4d95f0dbdaf4203cbf60e57573c9233f3ba1d6711f282e03d19de0177e480798e4c427)]),
  (518, 11, 3, 2, [(37, 0x32681febaab24fd477c187e3cb62fb58be5c0fe41d584d3d3e12ccde99d2d29880f6b57751a81bac02404478b2eefaedec291e59d528afd44b784de31d1c995529, 0xd53e24952a22663a659698f4da3e93d11f8ecdadc0ab23c25d3890d6aaa34e07ffe7bceae8e9619609b6dcd4920a8eb471586d76ae135cc5031c7c7e2c3f9fb5a), (7, 0x343c85f2feb7e69a2c2b42abcd7c1133f7137b5fb764ae9d2e21d6c3937d678d1a8cdcbc299c576f4896fb87be0f78df1ed336953b897461fada92fa691943cd2c, 0x4887bfb093d0b7ea154eeb19fdb00a429f8e72c57457542bf2ffdda00c6820c99e8ef33499cde327d984a83ba96b9ba8316e309bbbb3ef69a01172879cfea9f05), (2, 0x3abe5426cc444e36112fb025df2b75730d8667e72317e501e7012635d4bfde39e0f895e098a5fd1a21cc9ca34e7730c1ba5fd77280156b560ddce3706eccc8c387, 0x3e6f914d4846e4de1f612d03e353fcef73b3c841dca2c2e02456821ec68ec2c9305a5ae7cdb414c4fff2874ffaf5cee0e2e946ff14b6add3eefae9b64d12634f9)])
]
theorem check_c14 : c14.all checkEntry = true := by decide +kernel

def c15 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (520, 15, 11, 2, [(13, 0xa121829e3e1c0229e3992a070d85ed8bab4143370bd6db444cae413f50bb051b5a95e297d492e713240e09410d9aa7407a70f09a0d975e86aeaa86bce536657789, 0xac39bcfcfdf28b05a45b718a8ef31a778bd66dbc0481e86ae5a8f06436e0f427e5a917331ac3266492227754ec7390cf91f914370e7ef0f6715f484e72bd0e8f9), (5, 0xd9fd5b67c8825700192fce433d85a4c2cda0695c4067b0736a5d561e5d7a42ded6fc4f41d119f576ef8ac1d040a86857b097e1934b63a87cccc5e6364a4e17ef89, 0x78d0c3e14f93116ce2d4779d73c06983077b7a2d5a76a5ded54754d5716a69f1231691e97a8448cded70ba2961765cc02bb8b8279a1f62c78783fd77de41b7e786), (2, 0xe23f9f82a5ff0fe23c4088f282b86846fe25843ce9da19b6fd0f9ea052e8622b8243fb2d0971675fee2761887d0a1e30b9067d0bf83a97617ed0bd3f137ba2da6a, 0x80ef11fb247a0a7ada37f40e33cdd0bfd1896eaa184f0d436eee72ed23f14a1c83329fb5f2bd1f9a075f97458b5a5e22bca56ffccab2c90fd860cc2e45eb95a9f)]),
  (522, 15, 13, 4, [(29, 0x2f5ce42d09113f1eb2fc3657a325fafa5603443d837468fa0995305c8884881e405664d342b865a47be2dd1b6f69e9fc4e5aad99308a812081d2ee68027ecc80614, 0xe87f869022b8787f37aaddb8ff30587db7943c968e192334adcac42d35cbce040b0a679f479cb14fe442fde282747f1368aa557e74d26f691b047bb4d485bf5c59), (3, 0x1ba74d0dc23ec0a54b863198c74f41800cc2c66430c431ebe18ff84d52cbfb656c0bbdb4b24a2a811d4d8b56297a6b5d958bbb909a539052f9899ed8560df661f02, 0xe858ada953899b8a6d63aebc0d07c7cd225fc1b78b3ba53186c44a38d42e7d1cf68c03cec1cab46d97ff59a053eb06f2eeb42d8cf75acb82fe4e21d8506a29580b), (2, 0x2f9c5c1a8a95a40802d97dcf23505d75c1374dd5fc5ec7a34741c115fb23b54d3cbaf71ccfadaa5263027c52766e33ac9be5d819a35fd29f134579452104a3622bb, 0x102bb6e2e5afeb302dcabfe63b2d7241552f5bbd5b4d3bf06d145b76a6ca38cfa5ca622c15c819064ed6abf53a5c813a780e8fafaf3b61c026bf2d6b0d92ba1f520)]),
  (524, 9, 5, 1, [(131, 0x7699ed33da67b4cf699ed33da67b4cf699ed33da67b4cf699ed33da67b4cf699ed33da67b4cf699ed33da67b4cf699ed33da67b4cf699ed33da67b4cf699ed33d45, 0x7699), (2, 0x707d671325ca8c8a9767521b09e5c2358b9b60097bf2bbc6aa6d295f76a343f40a785a4da99209585b57ea5c6b77ccc2dc384cf24c9805c2d326c4a5b74a2fcf718, 0x3cc753a9aa2c2f1378bee2b57cd90089e9721af631d950efa3d208209c0cc593b879bbaaf5b8e08b90c9eb38dbcf0ecae61deaf773964f53c1b464ada3392451a1f)]),
  (526, 9, 5, 1, [(263, 0x2924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924925ce, 0xb), (2, 0xd0b907a43b2e38c033695101a24ed11a2f6665855fce412c70e9c2bf0277eef98241b6dce069e6d37b02f872ed80c7ad003567d60549d0a51c9b9b4574d3125b3a1, 0x67eb10458c607e50a840fa5b7789f81a0a1b9c3bf738276d75b6978324ee164b732db9a99e9d38a04405e47fc174958cc78c81bb54d239d9326bdf20dd84900e1b8)]),
  (528, 11, 6, 2, [(11, 0x7b00a6549f8c4f7f4f03d75813834f781e750269fac182bf26b12d23881cc6039a0e2fe02c2e361f8614590bae215b81c71b717f6bc3b8ef161d5bc575da353b09c6, 0x39966a61802829ca9628209ef5d7c1b6104d77533b3f1fbc545092e450aad06e8d508c9e621c92e070ea5036627a68881a7963fbc44ba01534f4fbc5e1025a37038f), (3, 0xba03507c38dba0ed9e51183695cf86cdc66d5e8c1f633c0959457b0f8694ae16be0fab9da017c920a591c9e6e75a55039d14161c13bf3e0806a79de94219e11b41a8, 0x4e06c32bc6fb4fb258c62cf603b84a76863c8fc0a46f127f5731e8e7ccd4b52a50ce6a2309954547a965970820b287939c301497fba86e3e0cf318aa2ad5c1f60fd5), (2, 0xa4874138e80258d3052d75f288f26ad47b701719a22eaf6f48e99cd3b6bf2fdb9efcbd90660e7598f7909442bfa2b5a55306bfa922e30172bff47bb3604ad53b96f8, 0x1f95ef7c45e3879864ba724065aff9d84291880c0d6d77f5da5c6b7c43714098e71ac9ec0e8ce51baff4bd1ce2694bf8be69c30cd00733ad207be7487c12087f2ab5)]),
  (530, 10, 7, 3, [(53, 0x1cdb7fe6125ce139dd75b87a434d08174a9bf3b6e15f259d5931243ca8fdec77b95f0451f354aacd9500a16717580247a72d9845e47025b9155432df5308d30a24b59, 0x7dfa40eb96dd4f936c5ae5af84cb811e223c736ef438a2b2bfccbae92e66556af3a03449ea910fac3fbfd0858961902d35beec6f093f7530ae4527b6c06c6b), (5, 0x2550bbd9159137b9e5848589c0c723a5bffdf1d56ae988d672cfa43b1080b5c8814e8dacf727da9d16d26d8a7a43821edca230744709c077312afd229d8793eb41f8a, 0xd3a470788e3be628b4d13fc7f10e74925d1869f44bccb32a934294cb08bd7958f2dbe5ed4eb9c1f91e022cf64be04992157d122c89eedb3aae75a44f6e006a7537c3), (2, 0x8d82da4e58d4fc2f6bad4f8122cd19c10a26e51726b1110de5b6ce032ae8ce8b839e502b4af5b5fa561c5863475f42d4e536194a201ee8c8efa5c964c97f88e241fc, 0x12b8f442b17c001080ff6567fbed2e43714ab4106e3d9dcaa7d5d62d7cc9dac168310b0bd4ab7d556e0d1bc137e21415e757d8c63f56682940cea9dd2c575131b989)]),
  (532, 10, 4, 3, [(19, 0x294a98894e658f3703608b7d2c1cdabf10f286e5a58dc77c83b2a6594c58f87ae946ab178026fa2bbaf4bf1b06587e708b41ca1e260f6dafaabec198ddeb2c5d3f8d7, 0x2445fcf9e37b5b135a2e24b0686a67f27cf419ec250279c5effcebcbe57bcb2f35af308fcea7f13458250c00f363e63edc078d79f2aced8ce8145937f093efd6b8), (7, 0xef08a3788985cabc3950345b1df1854afa6f0f69766ee2132bab7ba4ddc51ad94a9dfdcb7e884f19905956437d9451b70cb6c47e7e0975a75eb7dee1c8a4cb28b7945, 0x207f885dc5ce67474ad6d8ec68c9bf1c00e4079f4b38d775e9bbab0618d8570680036435c88256e915283ccdc4896ccfdbb9ead350a687c9784067d61e2200d98c65), (2, 0xc3d1b1217e99735a8d1d3baea845c875634fb912625e7a582d62c74ee8bd6cc1c69603a0120ec883ebadcf6ac60b598def87af73900971a24c5e688d7478224d3be4e, 0x54e528d46f4b2583487f3ce1494374450a4ce1649bfcf6d5ae5fc9682f32657d7d82163999ddedf5d74778461064a46d4c17def9ac7fed897cc7a9df6d165c5cad5f3)])
]
theorem check_c15 : c15.all checkEntry = true := by decide +kernel

def c16 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (534, 7, 5, 1, [(89, 0x355c289569d48699aab8512ad3a90d335570a255a7521a66aae144ab4ea434cd55c289569d48699aab8512ad3a90d335570a255a7521a66aae144ab4ea434cd55c28e4, 0xd570a255a7521a67), (3, 0x14239b65899484ab43fa6c120e35691bc297b6d8c098776011086749622cc15b12ddc1cc6e823383c6b128268fee8d4956148b56d56df4bd681abaa0c380b921e0a33d, 0x1976dff7253cf62c7b257b3118609cbd05e81608c6c46f382b13df7ee0196c0be9a8b5ff17f3141148e5d8c0be41e7de5876aca103487fac8b7a9df2bbcd43096c6c8), (2, 0x29818a3382b7f809daf6cda3261c1b71f75589d8494274effc5d1588a88b4cf8575f5562e12a9921b454f22ab685dc7735069943ef40b93f9a7b2ffb98e7cf48e31d45, 0x8b4656d612d33b7046a4872f17cc314e69d56ef9f390b8c81d1a5b0fb04d7aace39ffd9ae505e7b1084f0e1dec0ae326cd2962d5a84cb3bd5e2be5e93f11926f0904)]),
  (536, 7, 5, 3, [(67, 0xff0a45d8cc8f185fa63fa153f98a13f06442937bd3768da75561f778aac7ff71fe148bb1991e30bf4c7f42a7f31427e0c88526f7a6ed1b4eaac3eef1558ffee3fc297, 0xff0a45d8cc8f185fa63fa153f98a13f06442937bd3768da75561f778aac7ff7), (2, 0xa89ee97a5e959af730e77386a0e5e54ba1cc491686e90afdb13de086be5e304a9dac474da45f6be8cd1d7188c5db53473edb41663bc124953fa021e4ca060ce328fcc6, 0x273568a6a25da13465be2eecf323d8ed3094d763feac7f33cb158d6ade5179092a9a07164ff54785b43122c473428db57ff9fa15a4f194d0723004bedfe93c3ebf5cf)]),
  (538, 5, 2, 1, [(269, 0x4924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924b, 0x1), (2, 0x3230d53c09c73d7024d3f5d908ef18644efac1b64f084f367fe7d0447cbb4f1adfb43268456e7213f2079794235dddaf601fb200d9c393a15a2a776398fe85b7fccd214, 0x11dba77544959346cdd7cf64863cf1d46ef7d462a63eb93e437837d04556722d927235ec40c3e83e035955e4d2a3e40bfdeabc2eebaeb0a0ae11659888ca69921377093)]),
  (540, 11, 6, 3, [(5, 0xe21688b6861564e03e6a25dbc8b4bad1125376a563c141ba12c28b477a3bc3df4dcd5d9e5309b4b0ff3f55da4f24b5fa44912f8d96b0ff92ef1000689e3c21889f589a2, 0x304121f2c72f2930030b8073f182c2ec4200d390b3d2296d2d0c2b551577f7f96c5d1dfc1420eb870b6b155b86e38de9d066516b76dc80d0c1f2cf766eade2c5d73b253), (3, 0x67359064035d1461a5797175353eea4e4996ee7c1e2e03ba97ddc745487c9cdff63c05d5e922dbbd16b95b17c6b3814a67230c8703f3c12a8c17449362ccab8abcc919f, 0x2d23861c4287ad2470099e7dec2191ec3074d9d073b591be9ad10262b90df5585970404a8de32530d39d33cec443d3b023e7627bf189cb33619a714ecc36b63faa2a971), (2, 0xe96ad321ce99e4fa4e2a3c8b2adfa58db7d4c7afa53c7d2fae825150e38b34fb31ddfb32f5728d8a76124a3b764cfa9f541a24e9ffd19962bfdfd3e3feeaa336c68dc3a, 0x7c2b7b002fdc1d42783fda2f38436bf219d74fa73d74cd17e1fcceca91c4f8647089fcd2d02f192b06dd9e570084af5643be2499eab8ac26559921bf9f59c9b00ac228b)]),
  (542, 8, 6, 1, [(271, 0x32492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492b3, 0xd), (2, 0x12a32f12b2556fb8c8fd26e6f3310fc3f10d41bc978f1986cfd1192664e2998d1170aabd99206f83f438d963834a1708c5c532edec23c1f931b0ca48fd6cb1a920498845, 0x239bdb31f5855a16adbe1c0a86ae3c962a2f1059ef341911afb842e698bbab2f586c099ffffe87f225db547034cdc0e57e457d70a7126ce550e7aa31d2b12d2728022ce)]),
  (544, 8, 3, 1, [(17, 0x76715a20a9fdf69e7b99676692dc4252352906d6a79121b34528baf9085f333c02166557b35aef669c2e1bdc1222794134359593f685d9869f57fdd375867d6a4394ee5b, 0xc2ec33083fec22f41435e2242ad31d9701e912c3fadcd1d6531f8ec88f01ef0b3d4b29832588add79006af97a9c138ff7a3482c485b0f92ba040050f1b543c045d1765), (2, 0xad34f98c29c3229070df1ef93633622b173810dd0093976bdb9bcdc5c0a60c03b6cd1659a6a1ee4940a9a24103a338333062bf06b55cc3fb08203cecf3bedd0f30e467e7, 0x40ae0ed41171e97edff9ecf083d420b62560983ad4ca6dc0a3fc18e6284a0090c3e5223fe5364a3f93198a4a20e9ab62906bb2e551d7f0b6bfeb8ab23ac257b4b809a2b1)]),
  (546, 8, 2, 1, [(13, 0xf6fd5f51327b8865bb4119fa8d569057416c5719136a30d66120c30b0f281716b9b9309b876d5abd0609b8eeb3aa329d4508966d867d0450771d4b3f829587e4d11489a5, 0x2681a3e355c340809eb21290a0804b808e1e4087b0a7b4df627f4304f20f7a111cec1142b073d447540f5623dd2c9106592162e012dd0bc2a508a3eb83d7d3b4db7476c3), (7, 0x37082344a9410af19a55bb2dbdf6ddfa89e33ff2280a3ffde2da31fe41f8ed26a7e0c9531eb9bc475b957b7769245c2896a001153a3402f890c770c2768c8f2aaa167311c, 0x7c5178597e8c45384b71362c1bdb4a66d38cb17ea96e137c40e0f6d8f19dd8acc781e7ed0aaf15d08b4b63d8f56e644fabcc84a0e25fe84df9af19a32faf943f2875fc87), (3, 0x261cec00f1cecb0bd4127bedf60ecb34066a6689c606608c9813c44eaa9cb5e99b54b6b33d541522f6dc2d950ee0e98e699b70cff8a8dc24fd64f78de74b22a6948b4c127, 0xb1beeee5749a080369e77e361fc0426a7ea4eb39139df24746e7b06ce2f92bdbda0fed728ff41110e3a154db1990edb41fadef9f72a81dea3322cdaefa34c0ac0d5e9ba1), (2, 0x10e989af54e46f54dd2d8c9285f1e2f69ae9041e98ec1257c7a2337977971bb2489a5db9f31958fdce86fa2af79c0dc0bf036c706d70288d2219b425880d7b6cc3cf109fc, 0xebade577df9f0b5cc4f3ca832364f6ff3497950e6c02948795c55c5ce3f4c605795025de73439e69d063200de62f76320d36a253f66b004e2e786895dd7f5a90775bb0b)])
]
theorem check_c16 : c16.all checkEntry = true := by decide +kernel

def c17 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (548, 10, 5, 3, [(137, 0x14a129425284a5094a129425284a5094a129425284a5094a129425284a5094a129425284a5094a129425284a5094a129425284a5094a129425284a5094a129425284a50c4, 0x14a1), (2, 0xfff72aa951fea1daaa39f30377f04d54b4f3f77ec11cc6f83d046ad19dd6276ef149247398acdf6b6a4a2c134f01515d59ef5dfb3ad18b843eb56af2e6d7e8528f9f272da, 0xcab0259ccc862caa876c60972cfa7fd0a6f75012248931eea7ccf8f28577e7d7d5aee71ce07a1e796c8f0a9dd776ce7aea1331633f402f366ea2d81f5cee0062bfd1ca3b)]),
  (550, 14, 5, 1, [(11, 0x3d2903ee51dca8e0f2cfa6761e4cbbaf1c2a222be2505b3c10b77bf46cb68bbc5c74f5b8e49e8f3e63e19193549b852c68141afdc0740bb230f3e25b6d1f49acf5553458ec, 0x1fad6e42fe5518290cef3fb9dd84a397dbc4c9e8980997292cdab47dca1085e574eac5df1b5d827b4c3d71bb8c107b01619f3801b0ffd5f9881007ad4c3fbb61681e89ae63), (5, 0x2921fc509fd104bac5d40c9475feeada8c1f160f2328531a43d68225f308af1ac22943481afc3097587c36fe950f439c17f82961930863a9708187db8f7fb7c5951f75e2aa, 0x1a72c300800f59799ee903e52e678058fb984ca11bf12c0adb8a32b3419b6c7cacb98cec496ee8fed56c179016a2ca9264df67d45e5a2aaaeaa015e3349cb62e725235214b), (2, 0x2ba4fb88fa7308d0ac328124b8b948cffd44abf138d888e9add6ec2c9d57f514fe132fd5b0d9d528f93aaa75be929c0145f205f74e1b48d37f7d4e5c600e968894667f270c, 0x1bcc232be414900656afd8ff498593498d45a13b037a64c0d0c5283c72a4572cdf9ffbdd9e6e91e584bea93e6fce31ac8e3aa318d72d09d37427f7e2dc284df2c77ed4bcef)]),
  (552, 19, 16, 9, [(23, 0x9d29c7d099c8a363fc6d61a88b2a2eda50c14b619145e3712638df90c2f6732a6cddc825a834f121e1ffe52c04b2204a00e103ebe12e0d9dc06663226f2d6d401fe56bd25b, 0x30d7064d3a4b1a7c8a3db7c7d9f787d18247a0f0d35007e2eda4e7f4301bbb46826b352127266d7f34101d61f2cb4551433517a420ee1a971ba7f76747c700e3990467703c), (3, 0x85ed7e56042df34bd52bb1badc8138e0c9b761176541b01031234c2776c62bdb8304ad8cfcb33643ff779c549082d5e4112386b2953c6650f4113d27e259b561713b2b6d, 0x128753ca52d46ce7e3e53bddc4e9b18b91de6f9af5d3efb91fa1d6ef9c73b7d1cdc65828cb9bea7d7a163e27222fab7f89eac69ab9e9cfe5694810d9e4f6f879d15bf092), (2, 0xdbfc38b800c642d6738601fa01f25fb3cf9fe83443e572b976640153a3b0dc0c21feba25f964190307d8123164c7bd5bb0cd4f4f46f7e35a75bcdd33d6819800f47f63290d, 0x2311652d2b5a4a8be255f1f00d7fe0be81e511c92c44cb38a68bb82090d1f913894ce8e80487edbda4cc9ae269c1fc1f4ba3fa8d799d276354d507d3cdc87f9d412068fd28)]),
  (554, 10, 8, 7, [(277, 0x4924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924c0, 0x1), (2, 0x1b40f4639293b906deb048f7a9929fff66cef00f213646451d6df93a92995ad0e27f413b07d15769b8651d7c31ed10f6140eff1cf14ca9f5a489631855861cddfae8410bb49, 0x16e79c62230f9d96d6cc38fefda28871e907adb362fa318301af7d02282ac05699f122f1ed5d17f222d50a6bfd611451a37134fd6150bbb0e60534ada085bac9a0bc08c442)]),
  (556, 6, 3, 1, [(139, 0x9048209041208241048209041208241048209041208241048209041208241048209041208241048209041208241048209041208241048209041208241048209041208241069, 0x9049), (2, 0x3e434dd154ccc5d936aa53fc7be698fa606d61bfd479bfc7db3f0232e32a5fab255abacb3f8215ac09c4ac6b175c59f20db066c585808021a8e785ba7349932724d09fc04c, 0x1096f8bee713546be60be82ab7157f19a8b87e9263bcee22e2ef1869624fa11c9e5bb35519dc54e28bfbeae74729504f2654977627de1fa4f242a1a3ff8820a3cdfecd577)]),
  (558, 14, 9, 5, [(31, 0xb83dbeda38784a1d8eec3355d7f7e47bbad0a525faec438efb244053ba6e9832d10a1d4015a05aed232067e337ee79ae42e5909d917539fb1146ac20a38d12263f814c3db7b, 0x45a14a4d91a2f7711aaa7b4ba6c75c9221dd0f3fbb34854712e8d5d03c98520f0eddd12332d1efade6718d6c2d23b01f9dba32ab043d5c2445f749873441c4dfb0da19dd97), (3, 0x30c36c0fa611ede441641136914a33060b3fa7604346015dbe1b6cda91048116792c061b8b12e4994b598e084948b268dd507e73ae9c622e86e54f9595dd3c98b68964b349d8, 0x1cefe5216485c473309d28bc8cb8315b646a67640ec0086a22673358aa59c3eb1552a2cb39903a537d86400f3ede1017873182b29c298b43290815793cfcc1841db0e4678bf9), (2, 0x2751c5c1cebd1edfd367d732e280d4667e5b2c909f180fd945d124ac766629694b22456362078c11343bb9d37a14ff8a3e78afc5eac107ca19342f9701793b3e594f13aa2ef, 0xc7c99aeaf25e6b8bbf6fbb7509a908e2fefba9fa8ce34552c1720ad45000cd2991369d2b47b243b384b8e437e73b2f4bc37633656baeecf4e13be1169d8f924345c7fff229)]),
  (560, 11, 9, 6, [(7, 0xccaacba420cce6d8c17a1301eac3805443f25d095b3d8045b345a53c1efcbfdf335104f0f4a71cd57b0d1013e94bfaa719d70062706b4909b974bba6d1342779e187044fe0ef, 0x263076df4267992be9889efa3ed1c70246ddeb115d72d6e777130f8cddf20c40fa417a98f7e60921fefa8d05c7a15f0f25405031c3cf924a73922cbbe1978d42c341a84aea93), (5, 0x9eb13518db325b2eec3d8a24dce4ac86e77594fa3e39554b074ecd439e9eabc4c9dff31e685bef787a5a6c33cba53eab94c8dbf0b4cb2249197a4f6d960f49397f9521bbed97, 0x3165ab3b2156c7068a157180e905a87d85ed08529f9a2b828d220981c6ea9e6895b9ebdd93139b3079ebbb6a9f9759b466eb59180f38734ecd24edfcd45119749c845f02d96), (2, 0xca03433187b944f8c553d1c6ae13bdcce39d59f917ededc161abf30f16ce06deee8ce1bf3e160151e68e78561ebdbb829b17dc7052b72814eb1b993e46cfc3827deb0732edfc, 0x1b33d67d5864d5c783c0a7e8ab82623695c539a4d18b734dbcee1b88c6875637a06e07f1f275f89e4297207fbe6ff6687c9dbdad5ec2b0ae0a8dd03ba197a18de6373574b921)])
]
theorem check_c17 : c17.all checkEntry = true := by decide +kernel

def c18 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (562, 11, 4, 2, [(281, 0x492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492da, 0x1), (2, 0x1bf4d5842382a1c8ad98aa83272bbc57d4a815ceff446a630e464a0b2b312c5d27f79210441e2226374373869fb3b59cfe202834853a6e63fbd462354396e94b475e11796a39e, 0x3a9d4cd331ec52bc303abf9ebaa79dd457ebcfba754446a967cacb69490e3bc0e1b03f6b55e94ef298c24c37261980b40dfac0dfd49ed28c58e11355f5b1f0dc82f9d8822e9)]),
  (564, 6, 3, 1, [(47, 0x2ad0a282547e8794cb033d86e45d2198b5209611d2a7e2f3639a0c46a3867510f42a4c67ec8078828c3bffadc894eb860d517698ffd94aa941da7a1fb7a129b1dbec258e334b1, 0xbb14e276a915b3e63b1d350e5113086708f42bec7036359), (3, 0x1bd6ec361a1dd31331b788a0225c811f85ec2204eb60a1a761f231c150262853f39d873f93009d3778f714a14ccf1f9c38c35b12f9e97090f4c9235120d1a36a83854cd849d05, 0xe077ad67db8569211b5334d987bfce1c8d2826ea2d506d785533e6ce5d9e28e5f330c775ef9318da3a03b19c3f66d2d139541cfbdf1592ed18186f7a51d848521e2e601788ce), (2, 0xac863df8ef0dc161872be45ce03c7d53cc37ce2f162747dad5268d62e9669b3d716a7ea39e45eeb01f1d3251c750f21e5ea11f4fa73bde2f1a1aed58357edd84cbcdcaa982d88, 0x425b6246e4cf61b0d252b952adec220833df522389cefc50834ba4f012668a0733f706b86c42ba9ccbe8b99e4a192438021a0edc867b6b8b4a25bebeaee68ed2cb64352bfc13f)]),
  (566, 6, 5, 2, [(283, 0x292492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492491b, 0xb), (2, 0x357fa835a06e96c0decd186afcd17e30b46070c3692abf13b7432d0b689b69a9cec08ba18cb5907b80be85934da243bc8958582651058931b965cf18014efcf5a6c41198b14bcf, 0x127e8f0e15c2b60b91fde33d81d99dd34e47fa9981ed788ef06f735509351ab932e3b08b2f7c436995649d33674345fb01fea256aeb58150703d735dbdcc72d596fe9ff88c105d)]),
  (568, 15, 7, 6, [(71, 0x1f0dcce79f140c2f3ad2517581a34573f51d81269a56bebf0b85b99efe72cebd3e1b99cf3e28185e75a4a2eb03468ae7ea3b024d34ad7d7e170b733dfce59d7a7c37339e7c5fbe, 0x1f0dcce79f140c2f3ad2517581a34573f51d81269a56bebf0b85b99efe72cebd), (2, 0xdf43799bf101edf9189b46c8ea754a8810c2d5c37934ddfc50357accc56c29b76b340764190f4bcc3b7e7470b4474d597acbde87eea4d08c14e5ae4bbd19eb0cb811b369cb3fe5, 0x4e907d7fd216ee217825503d3a62101468cf40ad61773c09d337a55095c91178615da1298d9e7f9b13b283ecfb9cbb6b7a5f1d8f5b1b04a7f8c599eba7377a94ebca943d2eedde)]),
  (570, 16, 7, 3, [(19, 0x3dff955cacbd2712ccbe42d79f5241b202a36039d795de8ab71dfbfd73fefae70f25a228d56bcb5817722f94d610be3b9e020204574f64f314fc998b1c4d945a1e5f73c625bc162, 0x1bf2b1eb52c0fdc9a7e5ffc673fa2d595e2a5fba6b7086f7a28ba33012133d3b914030234cce55bda0a832b929e115de58947ff774150ef30ccb4e64b2c5fbdb681dfe1786a74f9), (5, 0x3577d7d54da341834b2eded40514088e2121f01038c1eb533ca63f8a65dc333c9979a9a207d5a520b7628582e2151ac2c3e9e7ae0ad008e89d5210720fb888c18ce88ffeeb999dd, 0x1d17d3c484ad31e0bf81b41c8a11a43d43c69af1e927be85704eb0a9c965e1dc2577be053171571535e1df87629ad6bae8260f6246b3003abd2ca83209a25d7d630e918a93e6764), (3, 0x12b99de6aab609e11d1b26e6e36770739c933529ed4b20c6a0832797197e5853973651201bdbf6ac24badcf5f414cba90c9ce4d64ea9c8ab0305692f7ca651746861ffd740468fb, 0x4e0cb65148221ba2872a1176ac28caba0452138d2fc77d414a67856fa163d5a112f336ba2b1929aabb05adb4114bb6a6925ef12fcd34d1ba0d8e3978059c55ac66a03f3049ddf1), (2, 0x2d84ae547c6f6129cc4f7659d1ac9e76ae9666bd5e6ae343682c82f855ecb795b2879d92dc46e8ed96ccaf199e2f4fd229fc6f9a8829c8a6f4b9d813cbe481413c22a96611a98e6, 0xcd4081748e3c4ccd810a00c0999e02fed29937f15cd105ca6005a0c61d9869f18a35c90e81c9a5139cea8199c8417e98ba57bf13dad73171beae8e51fe7e3db4c5a3809cdfeb4b)]),
  (572, 12, 8, 1, [(13, 0x97197966e7be31e99a97cfeb17af9b575e592e2ba820916f46e8169a78249655b0ac1c512c7b906a16a9106e52a5b3741886ed97b5541d680da2c5c3346adc8432f91cbf42ef67a, 0x2a8614a954c96ef24cfa969d79fa73000406735f09ceeacc260c7be584bbe3c85ee8d6602045ec6e4c7ec7178e29a37b9882739a3e870b36f591e56a75a4109d0dcbddfb80cf2bd), (11, 0xa4c22699263224b98f1b5ecf86db8f8aa30196d963281b82e003edc169def79ba6c9559034520d3c12736e2e2da273ac623fee61f6dd884bdc2817d304118110f2433006e4061cd, 0x9463bbb9099fe5bd787667696df23ba7d148a0cb5b95cf38ed287edcc1545eac398f207a1e937e53f1f473b9b68d22b2c618c8508a9f90b679668699e7da28262ce465e7defc85), (2, 0xdcd8e8b53d7510807dacdb2390578ee9f96fdcd1bf9deb4909926fc84d398ce99d74423689cb86960522606c676a2439b4cd93d7fdece30e4aa6a3c0fc0e48e4dde5009b6b229c, 0x1768f5f71b9e407235d9644fb10698365a003b2abe838f1042ea15859e1c310cdbb85f31332700165c441ece016070818b8d37821b08da2c7e13913cff37ffd87914a23d2880b7)]),
  (574, 14, 9, 2, [(41, 0x98c81d7432b9a6a98fd2d982a9c21e235c864b608ea0fbfce0bf9a863745d8876aadd67a29473406b294b5e20be04d9b56834d1def6b916037a5fc067cb38ed6ac094cd16641fae, 0x2475746eb7ed4ea5ff400d3fdef47b6c51b68930c5abf80b11c71a6217d2cdc315026c1011d9356534d7244a42d3b83a3d43c1ef27ee668a279225c103221abfd044a11b1484501), (7, 0x6a0cd342d7ea041a1a46b0cba50c3d55988d39db7e70b0cfb022ef9b4b6d57f8ac916166b6af32a520c4ba2accd6480a0a3aa2fd56ef11a4f7c0f4d33fc909630a178544860cf91, 0x777c4ab1ab9efabc493e07681e417342da0dfb59a068605e365710488130d47f74b7666d4f351fd1ad2825e496c592587634273e7a1ee32958d6c078276c1b13ea58b70c321a48), (2, 0x301665e9d8402ea1bb7e4b406d7c5a0dcfc7b68326b1c05a91ef805d498111b1c70fb8496ae4e966c6aa357b213f96f2ce75fbc431e202f46355a1ca439e57675f42cfbf92542ecf, 0xe404fff4b1e010a9ce42ee7ee7aa017bd2da255df193d4699a7e777566bc89fd87ba10f8b1532eab3f39900a4099730ceb02845a8dea1c7eee36a29fe1a410aaeb6c3f19d98bc26)])
]
theorem check_c18 : c18.all checkEntry = true := by decide +kernel

def c19 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (576, 13, 4, 3, [(3, 0x8e5894f76aac73495405bbc222c6619e8f2ee0422f5585d7088016e68b2bbf111ff4472147bdba3ef9306f612db956d2e885c5f066b17b0a26a8ae9ef92046004a57c17dd0dbb30, 0x759e5671e5de7a1786a513bcd194418cba7d3aedbf6525ef354022b31b8e4412f21041d31fe9772531cc07ecf7a91bc390aff4b487262d297a9852eca529d92871545af573d9c09), (2, 0x8500da21704eb2454ad7bed093faabd8101481bbdc3afdd2cb418f510c3f7a07b8ec7200cb483124bb95f8da4c566f44f4fa601b5f0f6d53e1ab6a56aed84c43322fad0de885907f, 0x34de5ee2e8ad8b13def1a2f6bb178f227bd855cb4f2c0405afb953a2ddd762fb370f597faffcff819b28165c54f7369fd6f8d0d40238f36f1adf481c62c30412db7435bef8cd186c)]),
  (578, 23, 22, 16, [(17, 0x2901577f9f6200a0fee35bbd865f904d173e6d45be99a2a2497ef6a9f77a91626096814d61273a23aaf539ac3eeeb991f10fec1bd45561af20d18fd32af6890e4f4907a9068306f4a, 0x19d13ae11c74d881067c3058966819d1c26911a82a278ff3aa6be906593fefe90daa6e7e19fff87980ce48a822544578a3df88ea8ffcc090175706bc0b493baa5a2767b6b20fb0d1f), (2, 0x42fe85907de27ec2f1a3a324d6dd8e2c4c3d1acc7058eb0cf682c622347548afa1fe7e29700a04769d965f4c5ed7cc5f814ef8d46ac0596a9616e8da08ec738261586607e5d2f4dd, 0x3f3785a95e5eec7b862fa5ebe3ee1c148e680939869df765f393cea415e92dab92b66eda2f52330203a7242c79e1dff140796e3056d5714e38253fa1852bee99f1605ff065099c69)]),
  (580, 6, 4, 1, [(29, 0x3162bc13a01633e9362a8503f542e406b50864ccd3e819519b8b7c32fb4eb4d557f0388a6d89d909a85784ac0f29269b37e823e4fcc9cf10be304d1034c9f8c1f80da04308cb14838, 0xb46c20bf4c68bee09f19ab2d3cd7fc668c5a8f05e2c5d6ad6511c910cdfcd2739297ff9f1c0d300bb0aac1dd8207de141b1a2a9586d55fb11f09034218c3b52e3585e8596e78f20f), (5, 0xa8fb4dec0b18b59ad66e91396d34972d64c3d7c3aedc3ef817f5a90d2af8e938c9e543a4cbd13d058e8ad3886e3548f15df2a1dc8031ccb49f6b58894c6793f75af40a3bc8aff801, 0x106838e8eeadc1e507f18f90e0ad99338e1a6dc0341961798c62726fce4661a9359ab97721736e7bb7b4f5116b0f3b36261a6c56b0a56dd3642bd1da154beb904779b4e6496406c), (2, 0x1c35fb874e2a2af0b2b3272d8d189dddd6c5f4a00217d46717f50fb97c13cf70edc51f289fa68e738abfa48d45c4971afc574dd02263070d175616cb5176f7cd65312c59492870afd, 0x3e4e4b38a75c7112abc92ec399a8d2b797758688c113e7f9fa647680321e74328b87ebb76458e46d26535a68f79e4d2b39a243ec96729e972b110084fe0a9448fec899fc70e3b266)]),
  (582, 5, 2, 1, [(97, 0x15d5a7392516b36eebab4e724a2d66ddd7569ce4945acdbbaead39c928b59b775d5a7392516b36eebab4e724a2d66ddd7569ce4945acdbbaead39c928b59b775d5a7392516b36eeba0, 0x57569ce4945acdbb), (3, 0x313846fed14d4074bbf824b61e73e36424cc42af16006f0671f4a4f901d76ef20e3a11d8dc6f87ea46655d9298aa438068d4213390d561f4722fb4dc22c2738f25de9cfed7e9d43a81, 0x94ecbd2943acc0c788f671a79b273be30a7cadf18975ced2066583b5151c9351e1850b842f453bd6a0db281a37aa743e6c4e488b5490ab3d56ae082a1b4bc12065931d3f59925767), (2, 0x325b0cd798bcc12b8042c6259f9428012dff2a8939aa4c78ab472de0ceb0c17a44a62eee912463affc914ca2db7257a052fea3bc968951dad7a6133d2f2a22916f1212961c48e54d26, 0xf323840c2b3ec02a53ea449952d556663fc3b8f088dea2ad34538de435266e02a463d266d7b80256e55e0c00b46aca0c0475187506ed3b967ae8b28f1b91d061fd0c2cb2869c5c06f)]),
  (584, 14, 13, 3, [(73, 0xb7ddd26d1034c99ac471f969c38eb1db37a9a25ead696da507758e33972c3ff86fbba4da2069933588e3f2d3871d63b66f5344bd5ad2db4a0eeb1c672e587ff0df7749b440d3265018, 0xb7ddd26d1034c99ac471f969c38eb1db37a9a25ead696da507758e33972c3ff9), (2, 0xfc8f51b3db8c95176752ff94843c4f4a51e1a60f6c3af35d00bddba6427eea08adbbb404a94f37f526e7a093145459e1eab1cc83d07bd8c8a4755a69f2913414f93c6762a87dd1ab00, 0x36ba196134ac3d928d84893ea8910a5c8f478d60751c42047d87176ae8487583cf90f47650d1d60b4aa14074937bb32501e4040f6287f35fc3e498beabf47293e0c3278931b23f0049)]),
  (586, 7, 5, 2, [(293, 0x49249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249242, 0x1), (2, 0x284edbfb42c5c9426eb5a8456a79059a0ce9268a080ce28b4312592c642a717c23ff83657018e0a412f33e2648138eef059cba8343fb0497159bf243fdd26a88736107323483b153016, 0x49f7818c78268bb871bb5ff43ed341347465d3582e892ba3f606ae5fcaf3bbc231ec3c37a5e92660dbbee72bc0eb362f3218ff2e6eb405e1d7c923d7bd2fcd6daaf7ef6faba57b5a57)]),
  (588, 14, 11, 4, [(7, 0x2b56a7b15c4a900b150ddebf9efe96aeae115fe0d0a48014b791bd1203aa5692358eea8796aa04a42f63d833c10108316948829ff617dc5cfcb50a072af21dc0be18dbcd14c4aac7dd8, 0x1b94ae2188be2fb72defc165fe541db172c152b4c92de9d64402b5e72b6d3fe9a470e2e19afec8460428edf0dc5d337c0238cbafb5dd05d0d4015316dda91f28154588cebd22c746a19), (3, 0x510aef70fcec8a6df0e3a51394f65f000edd13f79ba78620c3533e796f486aed6fccdab43fe7fa1188c22d6aa1b7b84f30e2ef879c6bc18bdc00de058b1d0ed36ddbe38a761f2eb2add, 0x10e7b283d3d7b2830f3b19b1965f37f654e418c967784f0d05c6facc5646702fc8b76f6dac5462784f4d3decd3d2e4c556302a4caf88b2b7b0bc38109ff07337e88a860defac2aa8e17), (2, 0x9b4526e2c31431bf7eba90d614a2ba3355ae57003f71ea7df220354ce382540241d16dea9e216ccbd6b7808e5369f2137f2d3d7d2e65db2f8598b877444f40c22564169c6fd02134675, 0x2fb39e2c987395fa8bcafce0c072945c5da37f5d4d7afd010726c4c862587306f88a62524e175a7a6cbe52e858504f7e733bdd231f2fccb9d4b4e9e9e72c95d108966ee3686c5492f2c)])
]
theorem check_c19 : c19.all checkEntry = true := by decide +kernel

def c20 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (590, 12, 3, 2, [(59, 0x5f2bc5f2e737e3f91601b4657206b85faefc8a9cac0e8c3505391ccc982f6eb4636eb62315d4578ad203d9c6a3be626d2b0a32e569ec4405bab67255a35c5330d75eae3de2624d6c5bd, 0x5f16685d3dd3c68e2b5e54c91fb41ac6133aa433ecb94838d1aa9d94018cf02e7f01ec3eeeaa95f18d7378e1ad2d6922a007c5d38c5457f), (5, 0x1c231128c284cd8691583aa58578e901253262628d694ca83c46ad7d0cd3d5bb0e3c17d57a8fdcea0870d1b38ad84aac90cd4bd1844000469b14a7e31a252db49bf45b77edfc175b524a, 0xe258b352ecafbd94cee6284a54772e1aade743a2bdebce23e285177a5d8fc72515ba9c1c1494e8ce32ba89c754a9578bdf31b8f4356b639c706dc5dce130a69e0da9ca7bfbe39952737), (2, 0x35f51d71161e7858dbce86332106e825e842ea667abc4a16a3d0f440aeb1a79c4c691bc66524d4d25b6b28a630d607132ecbd1379a5fd621acec029e011d9b09d3c230e98ca36cb8883d, 0x16391e2c08909d68e6c2db0350c8b120b2b6590f25f8db49c6003468d1aa68ead9230a13ed4c7b0c3444d4a11e3ce4c268b379e50b875084999668d322b6d0e13b79e441b02ffe5eeff4)]),
  (592, 13, 6, 3, [(37, 0x1ae47be79509969bd008b7872ae4baeac46c321e8b3412d552b5e347672485c7a4d480d0732434180e7ec5341d79aba91e35784c3734be519d71dc346659fd8a97819ad038359f5fceee, 0xf226a01ccb40b2c5875c6acb3c9619c2ddfc23b4621f8f5085fa9393a11357506ee72c094c0791be77cb1a3b1f48d053a68d576780cd3f121019f0f1229389aec10fba95cda216ebd33), (2, 0x11745dcd0db29b1a2293a7aec6bfa55360e0a627409a0cbce74427a5f637dcb0fb4d04acb2c0fcf0ffb376c3c5691191a087bc0f48680d99453e4937a88c25bc906e5dd7e836f1a4af8e, 0xd418ccae6210b6d5dc3432f8865f9f9c6a70acb8063821c929e1c824d7a367f17374ceadcfbe94ed3f411893b48e12a0798e9b7b23fa3d1a2a97c8516576769d632cdb2beedb076748f)]),
  (594, 11, 10, 8, [(11, 0x3cb54af1b21f2407184118a53b9d45060733c68d3005f1d8b5e085f35254ac3318b21b85aa9522b357b5f0f9f23de42ce2cab8f60329d874670ed87d09f9717d433f8557aeec971cb3f9d, 0x3836026fef714032e5a4232c9b7863a46e4fa8625cff67df2a4c2d0b5fee95996c126527598fa0734b0ba47d600309000428e905cbebe633936a1257d584c2015d63c95c50fe2f8a4e02), (3, 0x35257648fc9e717f1f7512ab6325e103f50b769d56f0b482bb7d9c3882fabd99c4045bc029d185dee9070c42367980f86025c994fa74d9ff76aefa5d5680b96590775efe7949e0782c7bc, 0xd7c4c3645d97dd887249d53c9182fb9da35d7bb1a6e26cd104c5b032339e901462c61ce3cabbd5dfd45d6036283b8b8c8e162c3195c2250fbf741f882667abcc92dfbbe084058fd98cd), (2, 0x10c5285f97b83650cf50bcbc23844fe33fbc46b2566eba20bf602053ec69fa87b5713828951910628243e45f8137ea678776c51c5eebd1e54f9c14f740b6969b7ad2bde5af04a1585a536, 0x7afb6b566cf45a13a2683c72841d4100dba3e310eb723bd9d53a164ea8108f169e5ed1d37bd38f3b3135a8676ba505fb93a5a6b13d122fb4b69aa2cecf4533c1b92f5df607b526f42d91)]),
  (596, 6, 5, 4, [(149, 0x3ccb7996f32de65bccb7996f32de65bccb7996f32de65bccb7996f32de65bccb7996f32de65bccb7996f32de65bccb7996f32de65bccb7996f32de65bccb7996f32de65bccb7996f32ded, 0x3ccb), (2, 0x61d75c0b6e863935f2f7d0720b8d104aaa50bcd5d48734a120a54550343339b1c075e13b5775a537010bcb8a484fec230aeba61ac753d8373bc57ea83f024f5e8eca89904e418f03f70de, 0xd5bd183ab05eca0ea66017bcdef7e89379319e488a6615f1d3362bb0dfa910d5c3dffb03ebf4d7c8a481d2985e355d4cd850a2c1e3a27a96d7615921e72842886b24e413be3fb3ef709)]),
  (598, 7, 6, 1, [(23, 0x3a5bd288244870cda92506d153f438c8ee55026e791eac7368c078a21ae51e4cfd536526febafebc64632a34764cc0732a1ba6b9c0a7736e343ae10e0dce8caa2749e470f380ea595a389b, 0x2806439329b3b2a01fe7b63e6704435914ad912acb7fb2e92b920d7c129a9adb8a1a9ebedb2f99da69b38e03541686dbe4c7c391c08d1edabf8e5567e0f1728ec2bf97e5c3bdcf5dbea2d), (13, 0x1b52f1b8aed71c1545fb67baaffa3feb46374afdc1cd7ec65a19eb08f5a0fed20ccec7bb725c1b861d222ad2532fec4386803006705465f1dd77ce168f540c6d531f9e97e9ee211868b659, 0x949a9d869ffe3a8ba8e527123b462097154146c62729f103ffb95d645caca71b443e083e7d0fd53a833bd079ed932d3bc727250459867ca0ba6f254d434dd9cfbd8cb3cbc555f31a98aad), (2, 0x3abbf4adb9c6a6173f1546a36bafa2a6ef5bdf788da4ed35df3b40443d126a586347dc9f6d5238d887d8d1327b7e57c6e97aa1d71881662610b214a12c11c62a2711ebffb0e8512cd1d615, 0xc00f0f40c1e150c4224979596ca863341d3454c5d2276e1e7859c390e7f275df54807878e9117d06b15192021e7d23f6df7f5a894ec9c8351765e88efd4e6720aca45c854113599609416)]),
  (600, 9, 5, 2, [(5, 0x44191fb3be6b4a63ac5e479faa33ec6f08902a53071954d1515e06b5a4ae5f6a61c8d70d966570228b354fa40869b319a612c329fd76d7dfa4c95fea0bf94e0c7a12e4afcab0eeb3c805b3, 0x18034312206de038fdc0d9cd0022f535076e2ef5977002e98f7a755c9a7f2d9c192b1f9e79345df70f4fb6cd12a3b2d44226dcfcd72bbf3a744ad2e3b59ee8d9268714bdf3e6f5b21cfbba), (3, 0x6b4e3ed9525f84df7cc591a13de0e2e3343299355d0512ec7b92127e61bdb41a89bc28a6b4ec6ec5f90c2224f94d50a192b341531300ed2c1dda7454891b0ed9ba8a8728443a7625435725, 0x111125f73dac44d9ef36900538a62dd0d988af118b0532104b641c6587cb7e804139b29922898ea5b609191eded06993a33730e018f0928be28dbf02c7d82213c79d1015fb8366910b5a1b), (2, 0xeeee14a4cbee0d97e784641911c0703f03663e8b7c0ce6800fcf35c9e9c63895ba2868aa5b2ff8836e05db881d6675d831b421ac3e8e96dd1faa8f22312e55f77688749d97d80778f7bac6, 0x7413f74cda175b2dcbc808b0d20a98bb6f982faf4baae30b47fbd901349d1508135b9dcb1520a463606de00f9de8e54074389defd17b0e3be0e41eb6308f374d009d12026b40798e02aaed)]),
  (602, 6, 3, 2, [(43, 0x1736dc0772a7171a33ef21eb653ae54066d9c44c10aab28294ce3d302e21a18ffbf579ad93b6bc74794b0ff3c262ea55b540087005eae1817df05930b0062a421a87df5266678d4da95e492, 0x52e7feb6801180abba99a847a6be09b459fc8cea60056eb62dc391477f7777793a6ff4f09), (7, 0x3f882a5eeb55a292aadaa89cd97cc00c1eed0baea34a3ee9321795d496aec269d83e40c3a01d31ce94aba8e5e077778d7cf6628f81e1411d536402a7176a19f4146ae668aef40321049d592, 0x2deeec118a391fc25e56a5471a328d1cced1b9ff6dc0d1f367677b51fceea711e95e19132a773750428b4127b6b8a2ddb591998833c2fa6fe6e7cd1e742a4f2f7218372dc39990c31d20af), (2, 0x1473f00e86a83ec3d71c689d7c0a9296b66fd84c09a993a50fc10550ffc8f61536046b99973ba06bd5ac7d5d0c2aefd58c0b24d89a2851e09cc6c474e4f777062eb1a6fc2d66020baa9b951, 0xa644d2eba55513a6a01d496ba0263c7877d2af28641005a6a58533a0fbef386fdf39c41ee8ab8c4972d3fde921bce3c25f38c74e0835b14af282ae26ddca31864f16102ffb6d8eae5fa518)])
]
theorem check_c20 : c20.all checkEntry = true := by decide +kernel

def c21 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (604, 15, 6, 4, [(151, 0x8200040008001000200040008001000200040008001000200040008001000200040008001000200040008001000200040008001000200040008001000200040008001000200040008005128, 0x8201), (2, 0x57c301c5865b8ffc703dac69061be130f1b4ba22599579528c1feade47e846af7fdf22c8d06f0911722160291d0a4364555bb76edce947fdb22dee813c7b2af9c41963929b37dd54a60002, 0x2a302545cc0b8bbcd45c215dea8ab32d3edaf44c621bdd75f017107499733368d2372acc71b862eb9dddd51ad1d45a0aabc58b93c7a7b33ac4265ef121287eb7d4beadc320f63a0b4da7d1)]),
  (606, 15, 7, 4, [(101, 0x2241f65c943b17ef8483ecb928762fdf0907d97250ec5fbe120fb2e4a1d8bf7c241f65c943b17ef8483ecb928762fdf0907d97250ec5fbe120fb2e4a1d8bf7c241f65c943b17ef8483ecfde7, 0x8907d97250ec5fbf), (3, 0x31935850bcff18e4dcb318ce28096e912233febfff805baea8d6caf78bfda846b6bcb6436ebfa5bb5b808f844a43e5c4971c51b76880302411040acd506443ccfb011f048a9a4d8bdeb037bc, 0xc9e359b551a79c83d5629a7c5ad980560412707152f5a1cb580499cc8b03aa3d89f6653c69a12e8621e030c98623a1783aa91768a9fcb3a400f444efc5f92f30b398c80253762b9fc7be511), (2, 0x12bffa277b02080ac6d1a50caa81b0bd3db19994ca41d2b6a083d12142a6584ff47f33dbadb68696bb029d5b3cf4d29a1cdb9261321ca335d5c8e8cdca50c8fc3bdd3d057b180e43b62fb799, 0x3ea59770021d2d0b92e471360845890055a918b3b0e4af57b640fe943810f540fdcfc0e9b33845edb149c23c27e0ec490818ec2f77c952d91fe64d2f14b8240ad812e7f7b901dac5c6a6185)]),
  (608, 19, 13, 6, [(19, 0xb06ff3b410f6e0247554f1fcc3a305f2ba8c43314b089975bdb6b45173fe9c181c774214898bb903236b2ad5211fb47dc4c0fa57c9da663198e605ae58547bc5535671e0f4409316299ca29c, 0x7c0c3539c6cb05539a54de7839380da0b5e894f89df8b7269dcab010abce9394401531c1268d801c50c0d17526ce02c992baf82940b4222d4174fdb2aa1a47d22d0d2bac30d93bfe715c82a5), (2, 0xb707de9c0c9dfc4ae53ef516f0c66fd05e20dd7f6d67879490bd0ab826826ca95c6830d0d4ff7562a874239c3b1c1c40e0f0cc71cf058a6a297450ae294185c71219847c5e931dbe1955ebf1, 0x25e177cd9e9b56e0293bffc6bb5949f365320ca772ff80e94ff8eeed484b5f849608609936fa40416b22d4cee12e4e748bd2ed76aed91ccfe6d4cf88247ac3b302e3df2e7b1e432be3dd0250)]),
  (610, 11, 10, 8, [(61, 0xa1165116cc51896c4aaa95b31f4479e7884a866a32f9b0e4bd26fa61ec475e1e57477d7d7409cb3d2790792b25abccb09bc9161c26a14d678d15825cd61d7b8da43603667871a0cd6b58f65c, 0x72d5c8baa8957b636591ec4722b69153c0cbce61504e00de34437e6135e8c91cbae36241e7914b7ebb875c4a7b57f303a9a3e379b9), (5, 0x28b549ac7085c9e5cdb8a8f9cd8f4bd8bcf93502d999be3f965edea7bf1910ba35a93128c88d85c4b1b825d1071c4ae73a442a868d1690bbc7dbc3300e3f87582b0e45bb091f79b7c09482ec2, 0x11377e9e6b992eeed5d8b3e86728992f5fcd8b275a0e5a42c338c55f75f7c66501cd562085c6c039c7920a6d46fb4e25ab516a747a43678ce5bbc11cf91c6e9b05948383f07ba7213efe6c577), (2, 0x333484c705d9dd8d2e8dcad12ba5bba3bc5ff87c29e699285e55d13f0216986f2693e80a322bf0039a3973e213c4c36d404201b9cf0df27003b5802c5267cdfe1d9c9a39f47970d6a723564c4, 0x6a73dd85acd3e3c08e21e97c7b094daa42a5fdd6181701fc4a411195a3ea0abe1f2ac0c8fa88b66c417189742a98ba9bbc848767fac2913687ab883d1f46f56ba1efea8e38d9e3454a489cd5)]),
  (612, 11, 10, 1, [(17, 0xbac4542c6bd8f23cb927da1b73d0052cfc9ea1e74f3b8a4aa5c1b27762278144cb06d0cf162bce2004388fcdcb1933cd86b57563178d1001f9a2645da9946fec6d7cfc7a236aaf13e69117944, 0x1f3ff1f7799dea3a4e7d444d78959522a6d69aee75233a350df5f3d4616f010c908c49131ac1cb2e086b4fe03cce07cc5cde05d88b041a148e867c365aa30b552042d1cc1050c46937bada687), (3, 0x33bb338085257ad0e3ba526bd2f766cac400e63463a6c0f3b014c396c5949fe49e6d46a5e18c5122c0a07b0dcc5a3d1cfb38cbe5b618893b4dbc277e2221009c6dd0c37d702005549001ccba6, 0x606f9c6b9d65fd2e2f1edce914e65d18ead2892ae319c3edd1e5dd4ae30a9184303055565b301903f0a7c2c5ba3bcc3bec713f925e253640f7d2d57fae9fafc57cb3ada8fbade8f26c0db973), (2, 0xec7a256f15e97880eda0cb30cbb9078767b0c853c7296ebb2e58eec239de117ffb12aa87f25b9be54f0e7bb0e3235d02badd7af84d527b1fda36f1c3ba9b94fca4901a569cb9dd648ee469730, 0x2a37d3234667f7a15a5527da7816ccff0dac9468a21d72224d637b9e2e85d1be8c0fc3df86fe0edf017d54f9d51ccb47306e1d50f4932520b5296ff3633b4b246282ba6c29fa507c6dc23217f)]),
  (614, 7, 2, 1, [(307, 0x49249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249b, 0x1), (2, 0x22ccdcef81550baeca53ba16ab490b140ff3d54d625ae7b347129a5c8db4ddad5e1e3b993a79f10ab3bfba268a80b06f84f4ead2e3ed03f42228c0fc92b215e9490f4d1cf950e104a49d230ec5, 0xaae10811b6e0d07c673afc0c229bbf5351f424b8e723d5be8f60745a3c631d87a50aa2ddf7749e3edd2e2eab965f6d760bd52d9cad8aac8b0e8811c1305602c5d16a2252d79406c9ad3d1e3)]),
  (616, 19, 10, 3, [(11, 0xa87d0d6500d1ec549b5b6d602232073efdd06d0a399d5556e818e231ed820fc47fbc54c48cc2a408a551d02780b1fc7a548311a8dc6b535206ced8b098c33c532a8955e0dc7496736f4731a3cc, 0x117d72e1c1b2c9e83c366597ccd96711a30971d16765be8fde2cab7f9e398163f99f2a3e2462014563f6d603aeb613ec395b2fdd5802d6293e1363732bfe5c9a58c3fe1a5c196dcfea3da00a3d), (7, 0x3ed4326f6262c1e768b4918621f8f0a3f6e32460f15c3d023357a9a7dc5e592111b42bb316b233db940a887628865fd46da56c6d6d741227d12db2ed0d7f59172a7e6212136a55360b39d21155, 0x810b6000fa115fb59ca53927293e799858daeda66a919dedfce6e3e109c6aea8fbcaf6e51efb29a0de20aa07d3ff17e85199d809127b05e390526b46463e724f62a83d3bf7de4c17592ca74f5), (2, 0x9b281bf5cebbe39dd6f722b70a172e8c5c17502de39d44c2198c24dca5ebaac308b784c768698fad1348165d0c5958104afd1810a0c95b173d328e270d8e0ce083003aeb88cd18e3e4431916cd, 0x70f2815279ba65649701cf2ddae976f5bde95cab9ffd495d481364c644921078b4b826fe57554ed8d425da5592fc4711054dee231930be52a6b00bd323bc7e1015f2cea0b69182d714fd0fa58d)])
]
theorem check_c21 : c21.all checkEntry = true := by decide +kernel

def allChunks : List (List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ))) :=
  [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21]

def allEntries : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := allChunks.flatten

theorem allEntries_check : ∀ e ∈ allEntries, checkEntry e = true := by
  intro e he
  rw [allEntries, List.mem_flatten] at he
  obtain ⟨c, hc, hec⟩ := he
  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp check_c0 e hec
  · exact List.all_eq_true.mp check_c1 e hec
  · exact List.all_eq_true.mp check_c2 e hec
  · exact List.all_eq_true.mp check_c3 e hec
  · exact List.all_eq_true.mp check_c4 e hec
  · exact List.all_eq_true.mp check_c5 e hec
  · exact List.all_eq_true.mp check_c6 e hec
  · exact List.all_eq_true.mp check_c7 e hec
  · exact List.all_eq_true.mp check_c8 e hec
  · exact List.all_eq_true.mp check_c9 e hec
  · exact List.all_eq_true.mp check_c10 e hec
  · exact List.all_eq_true.mp check_c11 e hec
  · exact List.all_eq_true.mp check_c12 e hec
  · exact List.all_eq_true.mp check_c13 e hec
  · exact List.all_eq_true.mp check_c14 e hec
  · exact List.all_eq_true.mp check_c15 e hec
  · exact List.all_eq_true.mp check_c16 e hec
  · exact List.all_eq_true.mp check_c17 e hec
  · exact List.all_eq_true.mp check_c18 e hec
  · exact List.all_eq_true.mp check_c19 e hec
  · exact List.all_eq_true.mp check_c20 e hec
  · exact List.all_eq_true.mp check_c21 e hec

theorem allEntries_len : allEntries.length = 154 := by decide +kernel

theorem allEntries_deg :
    (List.range 154).all (fun k => (allEntries.getD k (0, 0, 0, 0, [])).1 == 310 + 2 * k) = true := by
  decide +kernel

theorem h1_proof : OMA.R_oeis_a344142_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi heven
  obtain ⟨m, rfl⟩ := heven
  set k := m - 155
  have hk : k < 154 := by omega
  have hk_mem : k ∈ List.range 154 := List.mem_range.mpr hk
  have hdeg_k : (allEntries.getD k (0, 0, 0, 0, [])).1 = 310 + 2 * k := by
    have h := List.all_eq_true.mp allEntries_deg k hk_mem
    simpa using h
  have hlen : k < allEntries.length := by rw [allEntries_len]; exact hk
  have hmem : allEntries.getD k (0, 0, 0, 0, []) ∈ allEntries := by
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen
  have hchk : checkEntry (allEntries.getD k (0, 0, 0, 0, [])) = true :=
    allEntries_check _ hmem
  have hdeg_eq : (allEntries.getD k (0, 0, 0, 0, [])).1 = m + m := by omega
  rw [← hdeg_eq]
  exact exists_of_rabinCheck hchk

end OMA.P_oeis_a344142_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a344142_R1_H1_R1_H2_R1.H1 :=
  OMA.P_oeis_a344142_R1_H1_R1_H2_R1_H1.h1_proof
