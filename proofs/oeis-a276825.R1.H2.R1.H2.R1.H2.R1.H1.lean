import OMAReductions.R_oeis_a276825_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a276825.R1.H2.R1.H2.R1.H2.R1.H1, interval 301..600.
-- Credit: @masmt555 (with AI assistance)
-- Source: Zhi-Wei Sun, https://oeis.org/A276825
-- Target: https://lefttosolve.com/p/oeis-a276825.R1.H2.R1.H2.R1.H2.R1.H1
-- Based on @Cameron-Lyons's lower interval and periodic mask construction,
-- proofs/oeis-a276825.R1.H2.R1.H2.R1.H1.lean, Apache-2.0, blob af3f3895e27f.
-- Credit: @dogaozden, @Alewawa and @walterreade for the reductions.
-- Changes: two sieve ranges, factorial wheel, a punctured window with
-- absolute offset, independent block checks, and a new optimum certificate.
-- Only 438^3 is omitted inside the window. It lies outside the requested domain.

namespace CubeWindow
/- The periodic indicator and bit operations are adapted from @Cameron-Lyons,
   proofs/oeis-a276825.R1.H2.R1.H2.R1.H1.lean (Apache-2.0).
   For large remainders, separate the two possible sizes of the second factor. -/
def width : Nat := 524288
def endAt : Nat := 217081801
def ones (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1

def ink : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,m => m
  | f+1,b,p,m =>
    bif Nat.ble b p then m else
    ink f b (Nat.add p p) (Nat.lor (Nat.shiftLeft m p) m)

def multiples (z d : Nat) :=
  Nat.shiftRight (ink 22 (Nat.add width d) d 1) (Nat.mod z d)

def wheel : Nat := 9425947759838359420851623124482936749562312794702543768327889353416977599316221476503087861591808346911623490003549599583369706302603264000000000000000000000000

def useDivisor (d : Nat) := Nat.ble d 101 || Nat.beq (Nat.gcd d wheel) 1

def update (z d : Nat) (a : Nat × Nat) : Nat × Nat :=
  let r := multiples z d
  let u := multiples z (Nat.mul d d)
  (Nat.lor a.1 r, Nat.lor a.2 (Nat.lor (Nat.land a.1 r) u))

def sieve (z : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | k+1 =>
    let d := Nat.add k 2
    bif useDivisor d then update z d (sieve z k) else sieve z k

def high (z : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let d := Nat.add (Nat.mul 2 k) 601
    bif useDivisor d then Nat.lor (multiples z d) (high z k) else high z k

def reject (z : Nat) :=
  let a := sieve z 599
  Nat.lor a.2 (Nat.land a.1 (high z 4909))

def good (z : Nat) :=
  Nat.xor (ones width) (Nat.land (ones width) (reject z))

def blockStart : Nat := 26738688

structure Block where
  index : Nat
  bits : Nat
  eq : bits = good (Nat.add blockStart (Nat.mul index width))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b0 : Block := by
  refine ⟨0,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b1 : Block := by
  refine ⟨1,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b2 : Block := by
  refine ⟨2,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b3 : Block := by
  refine ⟨3,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b4 : Block := by
  refine ⟨4,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b5 : Block := by
  refine ⟨5,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b6 : Block := by
  refine ⟨6,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b7 : Block := by
  refine ⟨7,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b8 : Block := by
  refine ⟨8,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b9 : Block := by
  refine ⟨9,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b10 : Block := by
  refine ⟨10,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b11 : Block := by
  refine ⟨11,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b12 : Block := by
  refine ⟨12,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b13 : Block := by
  refine ⟨13,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b14 : Block := by
  refine ⟨14,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b15 : Block := by
  refine ⟨15,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b16 : Block := by
  refine ⟨16,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b17 : Block := by
  refine ⟨17,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b18 : Block := by
  refine ⟨18,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b19 : Block := by
  refine ⟨19,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b20 : Block := by
  refine ⟨20,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b21 : Block := by
  refine ⟨21,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b22 : Block := by
  refine ⟨22,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b23 : Block := by
  refine ⟨23,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b24 : Block := by
  refine ⟨24,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b25 : Block := by
  refine ⟨25,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b26 : Block := by
  refine ⟨26,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b27 : Block := by
  refine ⟨27,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b28 : Block := by
  refine ⟨28,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b29 : Block := by
  refine ⟨29,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b30 : Block := by
  refine ⟨30,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b31 : Block := by
  refine ⟨31,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b32 : Block := by
  refine ⟨32,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b33 : Block := by
  refine ⟨33,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b34 : Block := by
  refine ⟨34,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b35 : Block := by
  refine ⟨35,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b36 : Block := by
  refine ⟨36,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b37 : Block := by
  refine ⟨37,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b38 : Block := by
  refine ⟨38,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b39 : Block := by
  refine ⟨39,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b40 : Block := by
  refine ⟨40,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b41 : Block := by
  refine ⟨41,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b42 : Block := by
  refine ⟨42,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b43 : Block := by
  refine ⟨43,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b44 : Block := by
  refine ⟨44,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b45 : Block := by
  refine ⟨45,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b46 : Block := by
  refine ⟨46,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b47 : Block := by
  refine ⟨47,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b48 : Block := by
  refine ⟨48,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b49 : Block := by
  refine ⟨49,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b50 : Block := by
  refine ⟨50,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b51 : Block := by
  refine ⟨51,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b52 : Block := by
  refine ⟨52,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b53 : Block := by
  refine ⟨53,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b54 : Block := by
  refine ⟨54,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b55 : Block := by
  refine ⟨55,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b56 : Block := by
  refine ⟨56,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b57 : Block := by
  refine ⟨57,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b58 : Block := by
  refine ⟨58,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b59 : Block := by
  refine ⟨59,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b60 : Block := by
  refine ⟨60,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b61 : Block := by
  refine ⟨61,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b62 : Block := by
  refine ⟨62,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b63 : Block := by
  refine ⟨63,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b64 : Block := by
  refine ⟨64,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b65 : Block := by
  refine ⟨65,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b66 : Block := by
  refine ⟨66,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b67 : Block := by
  refine ⟨67,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b68 : Block := by
  refine ⟨68,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b69 : Block := by
  refine ⟨69,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b70 : Block := by
  refine ⟨70,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b71 : Block := by
  refine ⟨71,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b72 : Block := by
  refine ⟨72,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b73 : Block := by
  refine ⟨73,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b74 : Block := by
  refine ⟨74,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b75 : Block := by
  refine ⟨75,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b76 : Block := by
  refine ⟨76,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b77 : Block := by
  refine ⟨77,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b78 : Block := by
  refine ⟨78,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b79 : Block := by
  refine ⟨79,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b80 : Block := by
  refine ⟨80,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b81 : Block := by
  refine ⟨81,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b82 : Block := by
  refine ⟨82,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b83 : Block := by
  refine ⟨83,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b84 : Block := by
  refine ⟨84,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b85 : Block := by
  refine ⟨85,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b86 : Block := by
  refine ⟨86,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b87 : Block := by
  refine ⟨87,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b88 : Block := by
  refine ⟨88,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b89 : Block := by
  refine ⟨89,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b90 : Block := by
  refine ⟨90,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b91 : Block := by
  refine ⟨91,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b92 : Block := by
  refine ⟨92,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b93 : Block := by
  refine ⟨93,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b94 : Block := by
  refine ⟨94,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b95 : Block := by
  refine ⟨95,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b96 : Block := by
  refine ⟨96,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b97 : Block := by
  refine ⟨97,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b98 : Block := by
  refine ⟨98,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b99 : Block := by
  refine ⟨99,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b100 : Block := by
  refine ⟨100,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b101 : Block := by
  refine ⟨101,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b102 : Block := by
  refine ⟨102,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b103 : Block := by
  refine ⟨103,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b104 : Block := by
  refine ⟨104,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b105 : Block := by
  refine ⟨105,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b106 : Block := by
  refine ⟨106,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b107 : Block := by
  refine ⟨107,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b108 : Block := by
  refine ⟨108,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b109 : Block := by
  refine ⟨109,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b110 : Block := by
  refine ⟨110,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b111 : Block := by
  refine ⟨111,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b112 : Block := by
  refine ⟨112,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b113 : Block := by
  refine ⟨113,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b114 : Block := by
  refine ⟨114,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b115 : Block := by
  refine ⟨115,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b116 : Block := by
  refine ⟨116,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b117 : Block := by
  refine ⟨117,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b118 : Block := by
  refine ⟨118,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b119 : Block := by
  refine ⟨119,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b120 : Block := by
  refine ⟨120,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b121 : Block := by
  refine ⟨121,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b122 : Block := by
  refine ⟨122,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b123 : Block := by
  refine ⟨123,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b124 : Block := by
  refine ⟨124,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b125 : Block := by
  refine ⟨125,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b126 : Block := by
  refine ⟨126,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b127 : Block := by
  refine ⟨127,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b128 : Block := by
  refine ⟨128,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b129 : Block := by
  refine ⟨129,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b130 : Block := by
  refine ⟨130,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b131 : Block := by
  refine ⟨131,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b132 : Block := by
  refine ⟨132,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b133 : Block := by
  refine ⟨133,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b134 : Block := by
  refine ⟨134,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b135 : Block := by
  refine ⟨135,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b136 : Block := by
  refine ⟨136,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b137 : Block := by
  refine ⟨137,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b138 : Block := by
  refine ⟨138,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b139 : Block := by
  refine ⟨139,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b140 : Block := by
  refine ⟨140,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b141 : Block := by
  refine ⟨141,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b142 : Block := by
  refine ⟨142,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b143 : Block := by
  refine ⟨143,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b144 : Block := by
  refine ⟨144,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b145 : Block := by
  refine ⟨145,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b146 : Block := by
  refine ⟨146,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b147 : Block := by
  refine ⟨147,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b148 : Block := by
  refine ⟨148,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b149 : Block := by
  refine ⟨149,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b150 : Block := by
  refine ⟨150,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b151 : Block := by
  refine ⟨151,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b152 : Block := by
  refine ⟨152,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b153 : Block := by
  refine ⟨153,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b154 : Block := by
  refine ⟨154,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b155 : Block := by
  refine ⟨155,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b156 : Block := by
  refine ⟨156,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b157 : Block := by
  refine ⟨157,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b158 : Block := by
  refine ⟨158,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b159 : Block := by
  refine ⟨159,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b160 : Block := by
  refine ⟨160,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b161 : Block := by
  refine ⟨161,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b162 : Block := by
  refine ⟨162,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b163 : Block := by
  refine ⟨163,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b164 : Block := by
  refine ⟨164,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b165 : Block := by
  refine ⟨165,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b166 : Block := by
  refine ⟨166,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b167 : Block := by
  refine ⟨167,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b168 : Block := by
  refine ⟨168,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b169 : Block := by
  refine ⟨169,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b170 : Block := by
  refine ⟨170,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b171 : Block := by
  refine ⟨171,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b172 : Block := by
  refine ⟨172,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b173 : Block := by
  refine ⟨173,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b174 : Block := by
  refine ⟨174,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b175 : Block := by
  refine ⟨175,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b176 : Block := by
  refine ⟨176,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b177 : Block := by
  refine ⟨177,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b178 : Block := by
  refine ⟨178,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b179 : Block := by
  refine ⟨179,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b180 : Block := by
  refine ⟨180,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b181 : Block := by
  refine ⟨181,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b182 : Block := by
  refine ⟨182,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b183 : Block := by
  refine ⟨183,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b184 : Block := by
  refine ⟨184,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b185 : Block := by
  refine ⟨185,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b186 : Block := by
  refine ⟨186,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b187 : Block := by
  refine ⟨187,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b188 : Block := by
  refine ⟨188,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b189 : Block := by
  refine ⟨189,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b190 : Block := by
  refine ⟨190,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b191 : Block := by
  refine ⟨191,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b192 : Block := by
  refine ⟨192,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b193 : Block := by
  refine ⟨193,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b194 : Block := by
  refine ⟨194,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b195 : Block := by
  refine ⟨195,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b196 : Block := by
  refine ⟨196,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b197 : Block := by
  refine ⟨197,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b198 : Block := by
  refine ⟨198,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b199 : Block := by
  refine ⟨199,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b200 : Block := by
  refine ⟨200,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b201 : Block := by
  refine ⟨201,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b202 : Block := by
  refine ⟨202,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b203 : Block := by
  refine ⟨203,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b204 : Block := by
  refine ⟨204,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b205 : Block := by
  refine ⟨205,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b206 : Block := by
  refine ⟨206,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b207 : Block := by
  refine ⟨207,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b208 : Block := by
  refine ⟨208,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b209 : Block := by
  refine ⟨209,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b210 : Block := by
  refine ⟨210,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b211 : Block := by
  refine ⟨211,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b212 : Block := by
  refine ⟨212,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b213 : Block := by
  refine ⟨213,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b214 : Block := by
  refine ⟨214,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b215 : Block := by
  refine ⟨215,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b216 : Block := by
  refine ⟨216,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b217 : Block := by
  refine ⟨217,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b218 : Block := by
  refine ⟨218,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b219 : Block := by
  refine ⟨219,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b220 : Block := by
  refine ⟨220,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b221 : Block := by
  refine ⟨221,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b222 : Block := by
  refine ⟨222,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b223 : Block := by
  refine ⟨223,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b224 : Block := by
  refine ⟨224,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b225 : Block := by
  refine ⟨225,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b226 : Block := by
  refine ⟨226,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b227 : Block := by
  refine ⟨227,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b228 : Block := by
  refine ⟨228,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b229 : Block := by
  refine ⟨229,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b230 : Block := by
  refine ⟨230,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b231 : Block := by
  refine ⟨231,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b232 : Block := by
  refine ⟨232,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b233 : Block := by
  refine ⟨233,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b234 : Block := by
  refine ⟨234,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b235 : Block := by
  refine ⟨235,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b236 : Block := by
  refine ⟨236,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b237 : Block := by
  refine ⟨237,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b238 : Block := by
  refine ⟨238,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b239 : Block := by
  refine ⟨239,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b240 : Block := by
  refine ⟨240,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b241 : Block := by
  refine ⟨241,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b242 : Block := by
  refine ⟨242,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b243 : Block := by
  refine ⟨243,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b244 : Block := by
  refine ⟨244,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b245 : Block := by
  refine ⟨245,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b246 : Block := by
  refine ⟨246,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b247 : Block := by
  refine ⟨247,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b248 : Block := by
  refine ⟨248,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b249 : Block := by
  refine ⟨249,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b250 : Block := by
  refine ⟨250,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b251 : Block := by
  refine ⟨251,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b252 : Block := by
  refine ⟨252,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b253 : Block := by
  refine ⟨253,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b254 : Block := by
  refine ⟨254,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b255 : Block := by
  refine ⟨255,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b256 : Block := by
  refine ⟨256,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b257 : Block := by
  refine ⟨257,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b258 : Block := by
  refine ⟨258,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b259 : Block := by
  refine ⟨259,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b260 : Block := by
  refine ⟨260,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b261 : Block := by
  refine ⟨261,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b262 : Block := by
  refine ⟨262,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b263 : Block := by
  refine ⟨263,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b264 : Block := by
  refine ⟨264,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b265 : Block := by
  refine ⟨265,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b266 : Block := by
  refine ⟨266,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b267 : Block := by
  refine ⟨267,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b268 : Block := by
  refine ⟨268,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b269 : Block := by
  refine ⟨269,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b270 : Block := by
  refine ⟨270,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b271 : Block := by
  refine ⟨271,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b272 : Block := by
  refine ⟨272,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b273 : Block := by
  refine ⟨273,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b274 : Block := by
  refine ⟨274,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b275 : Block := by
  refine ⟨275,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b276 : Block := by
  refine ⟨276,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b277 : Block := by
  refine ⟨277,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b278 : Block := by
  refine ⟨278,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b279 : Block := by
  refine ⟨279,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b280 : Block := by
  refine ⟨280,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b281 : Block := by
  refine ⟨281,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b282 : Block := by
  refine ⟨282,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b283 : Block := by
  refine ⟨283,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b284 : Block := by
  refine ⟨284,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b285 : Block := by
  refine ⟨285,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b286 : Block := by
  refine ⟨286,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b287 : Block := by
  refine ⟨287,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b288 : Block := by
  refine ⟨288,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b289 : Block := by
  refine ⟨289,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b290 : Block := by
  refine ⟨290,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b291 : Block := by
  refine ⟨291,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b292 : Block := by
  refine ⟨292,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b293 : Block := by
  refine ⟨293,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b294 : Block := by
  refine ⟨294,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b295 : Block := by
  refine ⟨295,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b296 : Block := by
  refine ⟨296,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b297 : Block := by
  refine ⟨297,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b298 : Block := by
  refine ⟨298,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b299 : Block := by
  refine ⟨299,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b300 : Block := by
  refine ⟨300,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b301 : Block := by
  refine ⟨301,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b302 : Block := by
  refine ⟨302,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b303 : Block := by
  refine ⟨303,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b304 : Block := by
  refine ⟨304,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b305 : Block := by
  refine ⟨305,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b306 : Block := by
  refine ⟨306,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b307 : Block := by
  refine ⟨307,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b308 : Block := by
  refine ⟨308,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b309 : Block := by
  refine ⟨309,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b310 : Block := by
  refine ⟨310,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b311 : Block := by
  refine ⟨311,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b312 : Block := by
  refine ⟨312,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b313 : Block := by
  refine ⟨313,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b314 : Block := by
  refine ⟨314,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b315 : Block := by
  refine ⟨315,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b316 : Block := by
  refine ⟨316,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b317 : Block := by
  refine ⟨317,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b318 : Block := by
  refine ⟨318,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b319 : Block := by
  refine ⟨319,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b320 : Block := by
  refine ⟨320,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b321 : Block := by
  refine ⟨321,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b322 : Block := by
  refine ⟨322,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b323 : Block := by
  refine ⟨323,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b324 : Block := by
  refine ⟨324,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b325 : Block := by
  refine ⟨325,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b326 : Block := by
  refine ⟨326,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b327 : Block := by
  refine ⟨327,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b328 : Block := by
  refine ⟨328,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b329 : Block := by
  refine ⟨329,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b330 : Block := by
  refine ⟨330,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b331 : Block := by
  refine ⟨331,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b332 : Block := by
  refine ⟨332,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b333 : Block := by
  refine ⟨333,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b334 : Block := by
  refine ⟨334,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b335 : Block := by
  refine ⟨335,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b336 : Block := by
  refine ⟨336,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b337 : Block := by
  refine ⟨337,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b338 : Block := by
  refine ⟨338,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b339 : Block := by
  refine ⟨339,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b340 : Block := by
  refine ⟨340,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b341 : Block := by
  refine ⟨341,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b342 : Block := by
  refine ⟨342,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b343 : Block := by
  refine ⟨343,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b344 : Block := by
  refine ⟨344,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b345 : Block := by
  refine ⟨345,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b346 : Block := by
  refine ⟨346,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b347 : Block := by
  refine ⟨347,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b348 : Block := by
  refine ⟨348,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b349 : Block := by
  refine ⟨349,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b350 : Block := by
  refine ⟨350,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b351 : Block := by
  refine ⟨351,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b352 : Block := by
  refine ⟨352,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b353 : Block := by
  refine ⟨353,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b354 : Block := by
  refine ⟨354,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b355 : Block := by
  refine ⟨355,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b356 : Block := by
  refine ⟨356,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b357 : Block := by
  refine ⟨357,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b358 : Block := by
  refine ⟨358,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b359 : Block := by
  refine ⟨359,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b360 : Block := by
  refine ⟨360,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b361 : Block := by
  refine ⟨361,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b362 : Block := by
  refine ⟨362,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000 in
def b363 : Block := by
  refine ⟨363,?_,?_⟩
  case refine_2 => conv_rhs => whnf


/-- Three prime factors force the sieve to find a pair in its search range. -/
lemma small_pair {n : ℕ} (hn : 0 < n) (hu : n < endAt)
    (h : 2 < n.primeFactorsList.length) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p ≤ 600 ∧ q ≤ 10418 ∧
      q^2 < n ∧ p*q ∣ n := by
  obtain ⟨p,q,r,l,hl⟩ : ∃ p q r l, n.primeFactorsList = p::q::r::l := by
    generalize n.primeFactorsList = t at *
    rcases t with _|⟨p,_|⟨q,_|⟨r,l⟩⟩⟩ <;> simp_all
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl])
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl])
  have hchain := Nat.isChain_primeFactorsList n
  rw [hl,List.isChain_cons_cons,List.isChain_cons_cons] at hchain
  have hpq : p ≤ q := hchain.1
  have hqr : q ≤ r := hchain.2.1
  have he := Nat.prod_primeFactorsList hn.ne'
  rw [hl,List.prod_cons,List.prod_cons,List.prod_cons,← mul_assoc p q] at he
  have hpos : 0 < l.prod := List.prod_pos (by
    intro a ha
    exact (Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl,ha])).pos)
  have hlow : p * q * q ≤ n := by
    rw [← he]
    exact Nat.mul_le_mul_left _ (hqr.trans (Nat.le_mul_of_pos_right r hpos))
  have hlow' : 2 * q^2 ≤ n := by
    rw [pow_two,← mul_assoc]
    exact (Nat.mul_le_mul_right q (Nat.mul_le_mul_right q hp.two_le)).trans hlow
  have hmin : p^3 ≤ n := by
    rw [pow_succ,pow_two]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left p hpq) hpq).trans hlow
  refine ⟨p,q,hp,hq,hpq,?_,?_,?_,r*l.prod,he.symm⟩
  · by_contra! hbig
    have := Nat.pow_le_pow_left (show 601 ≤ p by omega) 3
    unfold endAt at hu
    omega
  · by_contra! hbig
    have := Nat.pow_le_pow_left (show 10419 ≤ q by omega) 2
    unfold endAt at hu
    omega
  · have : 0 < q^2 := pow_pos hq.pos 2
    omega

lemma divisor_enabled {p : ℕ} (hp : p.Prime) : useDivisor p = true := by
  rw [useDivisor,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq]
  by_cases h : p ≤ 101
  · exact Or.inl h
  right
  apply hp.coprime_iff_not_dvd.mpr
  rw [show wheel = Nat.factorial 101 by decide +kernel, hp.dvd_factorial]
  exact h

-- Periodic masks are needed only up to the end of the current block.
def Pattern (p w m : ℕ) : Prop := ∀ i, m.testBit i = true ↔ i < w ∧ p ∣ i

lemma start_pattern {p : ℕ} (hp : 0 < p) : Pattern p p 1 := by
  intro i
  rw [show (1 : ℕ).testBit i = decide (0 = i) by
    simpa using (Nat.testBit_two_pow (n := 0) (m := i)),decide_eq_true_eq]
  constructor
  · rintro rfl;exact ⟨hp,dvd_zero _⟩
  · rintro ⟨h,hd⟩
    by_contra he
    exact (not_le.mpr h) (Nat.le_of_dvd (by omega) hd)

lemma Pattern.twice {p w m : ℕ} (h : Pattern p w m) (hd : p ∣ w) :
    Pattern p (w+w) ((m <<< w) ||| m) := by
  intro i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,h,h]
  by_cases hl : w ≤ i
  · rw [Nat.dvd_sub_iff_left hl hd]
    omega
  · omega

lemma ink_spec {p w m b : ℕ} (h : Pattern p w m) (hd : p ∣ w) (f : ℕ)
    (hf : b ≤ w * 2^f) {i : ℕ} (hi : i < b) :
    (ink f b w m).testBit i = true ↔ p ∣ i := by
  induction f generalizing w m with
  | zero =>
    rw [ink,h,and_iff_right]
    simpa only [pow_zero,mul_one] using hi.trans_le hf
  | succ f ih =>
    rw [ink]
    cases e : Nat.ble b w with
    | true =>
      rw [cond_true,h,and_iff_right (hi.trans_le (Nat.ble_eq.mp e))]
    | false =>
      rw [cond_false]
      apply ih (h.twice hd) (Nat.dvd_add hd hd)
      rw [Nat.add_mul]
      rw [pow_succ,← Nat.mul_assoc,mul_two] at hf
      exact hf

lemma hit {p i : ℕ} (hp : 0 < p) (hi : i < width) (z : ℕ) :
    (multiples z p).testBit i = true ↔ p ∣ z + i := by
  have hu : z%p + i < width+p := by have := Nat.mod_lt z hp; omega
  have hf : width+p ≤ p*2^22 := by unfold width;omega
  change (ink 22 (width+p) p 1 >>> (z%p)).testBit i = true ↔ _
  rw [Nat.testBit_shiftRight,ink_spec (start_pattern hp) (dvd_refl _) 22 hf hu]
  simp only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]



lemma seen {z i p k : ℕ} (hi : i < width) (hp : p.Prime)
    (hd : p ∣ z+i) (hk : p ≤ k+1) :
    (sieve z k).1.testBit i = true := by
  induction k with
  | zero => have := hp.two_le;omega
  | succ k ih =>
    rw [sieve]
    dsimp only [Nat.add_eq]
    by_cases e : p = k+2
    · subst p
      rw [divisor_enabled hp,cond_true]
      change ((sieve z k).1 ||| multiples z (k+2)).testBit i = true
      rw [Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr ((hit hp.pos hi z).2 hd)
    · have h := ih (by omega)
      cases useDivisor (k+2) with
      | false => exact h
      | true =>
        change ((sieve z k).1 ||| _).testBit i = true
        rw [Nat.testBit_or,Bool.or_eq_true]
        exact Or.inl h

lemma twice {z i p q k : ℕ} (hi : i < width) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hd : p*q ∣ z+i) (hk : q ≤ k+1) :
    (sieve z k).2.testBit i = true := by
  induction k with
  | zero => have := hq.two_le;omega
  | succ k ih =>
    rw [sieve]
    dsimp only [Nat.add_eq]
    by_cases e : q = k+2
    · subst q
      rw [divisor_enabled hq,cond_true]
      let d := k+2
      change ((sieve z k).2 ||| (((sieve z k).1 &&& multiples z d) |||
        multiples z (d*d))).testBit i = true
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true]
      right
      rcases hpq.eq_or_lt with he|ht
      · subst p
        exact Or.inr ((hit (Nat.mul_pos hq.pos hq.pos) hi z).2 hd)
      · left
        rw [Nat.testBit_and,Bool.and_eq_true]
        exact ⟨seen hi hp (dvd_trans (dvd_mul_right _ _) hd) (by omega),
          (hit hq.pos hi z).2 (dvd_trans (dvd_mul_left _ _) hd)⟩
    · have h := ih (by omega)
      cases useDivisor (k+2) with
      | false => exact h
      | true =>
        change ((sieve z k).2 ||| _).testBit i = true
        rw [Nat.testBit_or,Bool.or_eq_true]
        exact Or.inl h

lemma highHit {z i q k : ℕ} (hi : i < width) (hq : q.Prime)
    (lo : 600 < q) (hd : q ∣ z+i) (hk : q ≤ 2*k+600) :
    (high z k).testBit i = true := by
  have odd : q%2=1 := by
    rcases hq.eq_two_or_odd with e|e
    · omega
    · omega
  induction k with
  | zero => omega
  | succ k ih =>
    rw [high]
    dsimp only [Nat.add_eq,Nat.mul_eq]
    by_cases e : q=2*k+601
    · subst q
      rw [divisor_enabled hq,cond_true]
      change (multiples z (2*k+601) ||| high z k).testBit i=true
      rw [Nat.testBit_or,Bool.or_eq_true]
      exact Or.inl ((hit hq.pos hi z).2 hd)
    · have h := ih (by omega)
      cases useDivisor (2*k+601) with
      | false => exact h
      | true =>
        change (_ ||| high z k).testBit i=true
        rw [Nat.testBit_or,Bool.or_eq_true]
        exact Or.inr h

lemma ones_eq (n : ℕ) : ones n = 2^n-1 := by
  change (1 : ℕ) <<< n - 1 = _
  rw [Nat.shiftLeft_eq,one_mul]

lemma ones_bit (n i : ℕ) : (ones n).testBit i = decide (i < n) := by
  rw [ones_eq,Nat.testBit_two_pow_sub_one]



lemma good_spec {z i : ℕ} (hz : 0 < z) (h : (good z).testBit i = true) :
    i < width ∧ 0 < z+i ∧ (z+i < endAt → (z+i).primeFactorsList.length ≤ 2) := by
  change (ones width ^^^ (ones width &&& reject z)).testBit i = true at h
  rw [Nat.testBit_xor,Nat.testBit_and,ones_bit] at h
  by_cases hi : i < width
  · have hn : 0 < z+i := by omega
    refine ⟨hi,hn,fun hu => ?_⟩
    by_contra! hbad
    obtain ⟨p,q,hp,hq,hpq,hb,hd,_,hm⟩ := small_pair hn hu hbad
    have he : (reject z).testBit i = true := by
      change ((sieve z 599).2 ||| ((sieve z 599).1 &&& high z 4909)).testBit i=true
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
      by_cases e : q ≤ 600
      · exact Or.inl (twice hi hp hq hpq hm e)
      · exact Or.inr ⟨seen hi hp (dvd_trans (dvd_mul_right _ _) hm) hb,
            highHit hi hq (by omega) (dvd_trans (dvd_mul_left _ _) hm) hd⟩
    simp [hi,he] at h
  · simp [hi] at h


def first : Nat := 27270902
def missing : Nat := 84027672

def window (block : Nat → Block) (j : Nat) :=
  Nat.lor (Nat.shiftLeft (block j).bits width)
    (bif Nat.beq j 0 then 0 else (block (Nat.sub j 1)).bits)

def cover (v : Nat) : Nat → Nat
  | 0 => 0
  | x+1 => Nat.lor (cover v x) (Nat.shiftLeft v (Nat.pow (x+1) 3))

def target (j : Nat) :=
  let n := Nat.sub endAt (Nat.add blockStart (Nat.mul j width))
  ones (bif Nat.ble n width then n else width)

def skipBits (j : Nat) :=
  Nat.lor (ones (Nat.sub first (Nat.add blockStart (Nat.mul j width))))
    (bif Nat.beq j 109 then Nat.shiftLeft 1 141592 else 0)

def covered (block : Nat → Block) (j : Nat) :=
  Nat.lor (skipBits j) (Nat.shiftRight (cover (window block j) 80) width)

def check (block : Nat → Block) (j : Nat) :=
  Nat.beq (block j).index j && Nat.beq (Nat.land (covered block j) (target j)) (target j)

def batch (b : Nat → Block) (a : Nat) : Nat → Bool
  | 0 => true
  | k+1 => batch b a k && check b (Nat.add a k)

def Valid (b : Nat → Block) (a z : ℕ) := ∀ j, a ≤ j → j < z → check b j = true

lemma batchOK {b : Nat → Block} (a k : ℕ) (h : batch b a k=true) : Valid b a (a+k) := by
  induction k with
  | zero => intro j h1 h2;omega
  | succ k ih =>
    intro j h1 h2
    rw [batch,Bool.and_eq_true] at h
    by_cases e : j=a+k
    · subst j;exact h.2
    · exact ih h.1 j h1 (by omega)

lemma join {b : Nat → Block} {a z : ℕ} (m : ℕ) (x : Valid b a m) (y : Valid b m z) :
    Valid b a z := by
  intro j h1 h2
  by_cases e : j < m
  · exact x j h1 e
  · exact y j (by omega) h2

lemma checked {b : Nat → Block} (pass : Valid b 0 364) {j : ℕ} (hj : j < 364) :
    (b j).index = j ∧ (covered b j &&& target j) = target j := by
  have h := pass j (Nat.zero_le j) hj
  rw [check,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at h
  exact h

lemma cover_spec {v i k : ℕ} (h : (cover v k).testBit i = true) :
    ∃ x, 0 < x ∧ x ≤ k ∧ x^3 ≤ i ∧ v.testBit (i-x^3) = true := by
  induction k with
  | zero => simp [cover] at h
  | succ k ih =>
    change (cover v k ||| (v <<< (k+1)^3)).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨hl,h⟩
    · obtain ⟨x,hx,hb,he,hf⟩ := ih h
      exact ⟨x,hx,hb.trans (Nat.le_succ _),he,hf⟩
    · exact ⟨k+1,by omega,le_rfl,hl,h⟩


lemma read_bit {b : Nat → Block} (pass : Valid b 0 364) {j i : ℕ} (hj : j < 364)
    (h : (b j).bits.testBit i = true) :
    i < width ∧ 0 < blockStart+j*width+i ∧
      (blockStart+j*width+i < endAt → (blockStart+j*width+i).primeFactorsList.length ≤ 2) := by
  rw [(b j).eq,(checked pass hj).1] at h
  exact good_spec (i:=i) (z:=blockStart+j*width) (by unfold blockStart;omega) h

lemma window_spec {b : Nat → Block} (pass : Valid b 0 364) {j i : ℕ} (hj : j < 364)
    (h : (window b j).testBit i = true) :
    ∃ a : ℕ, 0 < a ∧ a+width = blockStart+j*width+i ∧
      (a < endAt → a.primeFactorsList.length ≤ 2) := by
  change (((b j).bits <<< width) |||
    (bif Nat.beq j 0 then 0 else (b (j-1)).bits)).testBit i = true at h
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨hw,h⟩|h
  · obtain ⟨_,hp,ha⟩ := read_bit pass hj h
    exact ⟨_,hp,by omega,ha⟩
  · cases j with
    | zero =>
      change (0 : ℕ).testBit i = true at h
      simp at h
    | succ j =>
      change (b j).bits.testBit i = true at h
      obtain ⟨_,hp,ha⟩ := read_bit pass (show j < 364 by omega) h
      exact ⟨_,hp,by rw [Nat.succ_mul];omega,ha⟩

lemma bit_single (n i : ℕ) : ((1:ℕ) <<< n).testBit i = true ↔ i=n := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
  exact eq_comm

lemma notOmitted {j i : ℕ} (hl : first ≤ blockStart+j*width+i) (ne : blockStart+j*width+i ≠ missing) :
    (skipBits j).testBit i ≠ true := by
  intro h
  change ((ones (first-(blockStart+j*width))) ||| (bif Nat.beq j 109 then ((1:ℕ) <<< 141592) else 0)).testBit i = true at h
  rw [Nat.testBit_or,Bool.or_eq_true,ones_bit,decide_eq_true_eq] at h
  rcases h with h|h
  · omega
  · by_cases e : j=109
    · subst j
      rw [show Nat.beq 109 109=true by rfl,cond_true,bit_single] at h
      apply ne
      subst i
      rfl
    · have g : Nat.beq j 109=false := Bool.eq_false_iff.mpr (fun k => e (Nat.beq_eq.mp k))
      rw [g,cond_false] at h
      simp at h

lemma bit_cover {b : Nat → Block} (pass : Valid b 0 364)
    {j i : ℕ} (hj : j < 364) (hi : i < width)
    (hl : first ≤ blockStart+j*width+i) (hu : blockStart+j*width+i < endAt)
    (ne : blockStart+j*width+i ≠ missing) :
    (cover (window b j) 80).testBit (width+i) = true := by
  have ht : (target j).testBit i = true := by
    rw [target,ones_bit,decide_eq_true_eq]
    change i < (bif Nat.ble (endAt-(blockStart+j*width)) width then endAt-(blockStart+j*width) else width)
    cases Nat.ble (endAt-(blockStart+j*width)) width <;> simp only [cond_true,cond_false] <;> omega
  have hh := congrArg (fun v : ℕ => v.testBit i) (checked pass hj).2
  change (covered b j &&& target j).testBit i = (target j).testBit i at hh
  rw [Nat.testBit_and,ht,Bool.and_true] at hh
  change (skipBits j ||| (cover (window b j) 80 >>> width)).testBit i = true at hh
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at hh
  exact hh.resolve_left (notOmitted hl ne)

theorem bounded {b : Nat → Block} (pass : Valid b 0 364)
    {n : ℕ} (hl : first ≤ n) (hu : n < endAt) (ne : n ≠ missing) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 80 ∧ x^3 < n ∧ (n-x^3).primeFactorsList.length ≤ 2 := by
  let j := (n-blockStart)/width
  let i := (n-blockStart)%width
  have hj : j < 364 := by unfold j width blockStart;unfold endAt at hu;omega
  have hi : i < width := Nat.mod_lt _ (by decide)
  have hn : blockStart+j*width+i = n := by
    have eq := Nat.mod_add_div (n-blockStart) width
    rw [mul_comm width] at eq
    unfold j i
    unfold first at hl
    unfold blockStart at *
    omega
  obtain ⟨x,hx,hb,ht,hw⟩ := cover_spec (bit_cover pass hj hi
    (by rw [hn];exact hl) (by rw [hn];exact hu) (by rw [hn];exact ne))
  obtain ⟨a,ha,he,hs⟩ := window_spec pass hj hw
  have hn' : n = x^3+a := by omega
  refine ⟨x,hx,hb,by omega,?_⟩
  rw [show n-x^3 = a by omega]
  exact hs (by omega)

def Uniform (u : ℕ) :=
  ∀ k t : ℕ, 300 < k → k ≤ 600 → 0 < t → t ≤ 3*k^2+3*k →
    ∃ x : ℕ, 0 < x ∧ x ≤ k ∧ x ≤ u ∧ (k^3-x^3+t).primeFactorsList.length ≤ 2

theorem upper {b : Nat → Block} (pass : Valid b 0 364) : Uniform 80 := by
  intro k t hk cap ht hb
  have hmax : k^3+t < (k+1)^3 := by nlinarith
  have hu : k^3+t < endAt := hmax.trans_le
    (Nat.pow_le_pow_left (show k+1 ≤ 601 by omega) 3)
  have hl : first ≤ k^3+t := by
    have e := Nat.pow_le_pow_left (show 301 ≤ k by omega) 3
    unfold first
    omega
  have ne : k^3+t ≠ missing := by
    unfold missing
    by_cases e : k < 438
    · exact (hmax.trans_le (Nat.pow_le_pow_left (show k+1 ≤ 438 by omega) 3)).ne
    · have H := Nat.pow_le_pow_left (show 438 ≤ k by omega) 3
      omega
  obtain ⟨x,hx,hbound,hlt,hgood⟩ := bounded pass hl hu ne
  have hle : x ≤ k := by omega
  refine ⟨x,hx,hle,hbound,?_⟩
  have := Nat.pow_le_pow_left hle 3
  rwa [show k^3-x^3+t = k^3+t-x^3 by omega]

def extreme : ℕ := 153343023
lemma nonempty_count {a : ℕ} (h : 1 < a) : 0 < a.primeFactorsList.length :=
  List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil a).mpr h)

lemma many {a b c : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    2 < (a*b*c).primeFactorsList.length := by
  have ha' : a ≠ 0 := by omega
  have hb' : b ≠ 0 := by omega
  rw [(Nat.perm_primeFactorsList_mul (mul_ne_zero ha' hb') (show c ≠ 0 by omega)).length_eq,
    List.length_append,(Nat.perm_primeFactorsList_mul ha' hb').length_eq,List.length_append]
  have := nonempty_count ha
  have := nonempty_count hb
  have := nonempty_count hc
  omega

def rejects : Nat → List (Nat × Nat × Nat) → Bool
  | 0,_ => true
  | _+1,[] => false
  | k+1,(a,b,c)::l =>
    decide (1 < a ∧ 1 < b ∧ 1 < c ∧ extreme-(k+1)^3 = a*b*c) && rejects k l

lemma rejected {k : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : rejects k l = true)
    (x : ℕ) (hx : 0 < x) (hk : x ≤ k) : 2 < (extreme-x^3).primeFactorsList.length := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    rcases l with _|⟨⟨a,b,c⟩,l⟩
    · simp [rejects] at h
    rw [rejects,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨⟨ha,hb,hc,he⟩,hl⟩
    rcases hk.eq_or_lt with rfl|hlt
    · rw [he]
      exact many ha hb hc
    · exact ih hl (by omega)

def factors : List (Nat × Nat × Nat) := [(2, 2, 38212496), (3, 7, 7279451), (2, 5, 15288649), (41, 89, 41903), (2, 2, 38230287), (7, 43, 508099), (2, 937, 81619), (3, 5, 10197985), (2, 2, 38246278), (11, 11, 1264463), (2, 3, 25502419), (23, 23, 289279), (2, 2, 38260565), (3, 61, 836369), (2, 7, 10933457), (7, 29, 754093), (2, 2, 38273244), (5, 107, 286177), (2, 17, 4503413), (3, 7, 7291763), (2, 2, 38284411), (7, 397, 55109), (2, 3, 25526305), (47, 1627, 2003), (2, 2, 38294162), (3, 149, 342697), (2, 7, 10942439), (5, 19, 1612657), (2, 2, 38302593), (7, 491, 44579), (2, 31, 2471377), (3, 11, 4643407), (2, 2, 38309800), (7, 7, 3127463), (2, 3, 25541983), (7, 7, 3127711), (2, 2, 38315879), (3, 5, 10217929), (2, 19, 4033529), (19, 881, 9157), (2, 2, 38320926), (37, 449, 9227), (2, 5, 15329237), (3, 7, 7299827), (2, 2, 38325037), (53, 853, 3391), (2, 3, 25551181), (5, 7, 4380293), (2, 2, 38328308), (3, 7, 7300763), (2, 7, 10951331), (31, 1811, 2731), (2, 2, 38330835), (11, 37, 376721), (2, 7, 10951957), (3, 103, 496211), (2, 2, 38332714), (5, 5, 6133295), (2, 3, 25555627), (223, 503, 1367), (2, 2, 38334041), (3, 7, 7301771), (2, 5, 15333811), (7, 31, 706631), (2, 2, 38334912), (19, 43, 187687), (2, 101, 759113), (3, 5, 10222753), (2, 2, 38335423), (17, 37, 243787), (2, 3, 25557049), (7, 7, 3129439), (2, 2, 38335670), (3, 29, 1762561), (2, 61, 1256909), (7, 11, 1991467), (2, 2, 38335749), (5, 7, 4381229), (2, 7, 10953073)]

theorem lower (u : ℕ) (hu : Uniform u) : 80 ≤ u := by
  obtain ⟨x,hx,hk,hb,hm⟩ := hu 535 212648 (by decide) (by decide) (by decide) (by decide)
  by_contra! h
  have rj : rejects 79 factors = true := by decide +kernel
  have e := rejected rj x hx (by omega)
  have : x^3 ≤ 535^3 := Nat.pow_le_pow_left hk 3
  change 2 < (153343023-x^3).primeFactorsList.length at e
  rw [show 535^3-x^3+212648 = (153343023:ℕ)-x^3 by omega] at hm
  exact (not_le.mpr e) hm

def block (j : Nat) : Block :=
  (cond (Nat.ble j 181) (cond (Nat.ble j 90) (cond (Nat.ble j 44) (cond (Nat.ble j 21) (cond (Nat.ble j 10) (cond (Nat.ble j 4) (cond (Nat.ble j 1) (cond (Nat.ble j 0) b0 b1) (cond (Nat.ble j 2) b2 (cond (Nat.ble j 3) b3 b4))) (cond (Nat.ble j 7) (cond (Nat.ble j 5) b5 (cond (Nat.ble j 6) b6 b7)) (cond (Nat.ble j 8) b8 (cond (Nat.ble j 9) b9 b10)))) (cond (Nat.ble j 15) (cond (Nat.ble j 12) (cond (Nat.ble j 11) b11 b12) (cond (Nat.ble j 13) b13 (cond (Nat.ble j 14) b14 b15))) (cond (Nat.ble j 18) (cond (Nat.ble j 16) b16 (cond (Nat.ble j 17) b17 b18)) (cond (Nat.ble j 19) b19 (cond (Nat.ble j 20) b20 b21))))) (cond (Nat.ble j 32) (cond (Nat.ble j 26) (cond (Nat.ble j 23) (cond (Nat.ble j 22) b22 b23) (cond (Nat.ble j 24) b24 (cond (Nat.ble j 25) b25 b26))) (cond (Nat.ble j 29) (cond (Nat.ble j 27) b27 (cond (Nat.ble j 28) b28 b29)) (cond (Nat.ble j 30) b30 (cond (Nat.ble j 31) b31 b32)))) (cond (Nat.ble j 38) (cond (Nat.ble j 35) (cond (Nat.ble j 33) b33 (cond (Nat.ble j 34) b34 b35)) (cond (Nat.ble j 36) b36 (cond (Nat.ble j 37) b37 b38))) (cond (Nat.ble j 41) (cond (Nat.ble j 39) b39 (cond (Nat.ble j 40) b40 b41)) (cond (Nat.ble j 42) b42 (cond (Nat.ble j 43) b43 b44)))))) (cond (Nat.ble j 67) (cond (Nat.ble j 55) (cond (Nat.ble j 49) (cond (Nat.ble j 46) (cond (Nat.ble j 45) b45 b46) (cond (Nat.ble j 47) b47 (cond (Nat.ble j 48) b48 b49))) (cond (Nat.ble j 52) (cond (Nat.ble j 50) b50 (cond (Nat.ble j 51) b51 b52)) (cond (Nat.ble j 53) b53 (cond (Nat.ble j 54) b54 b55)))) (cond (Nat.ble j 61) (cond (Nat.ble j 58) (cond (Nat.ble j 56) b56 (cond (Nat.ble j 57) b57 b58)) (cond (Nat.ble j 59) b59 (cond (Nat.ble j 60) b60 b61))) (cond (Nat.ble j 64) (cond (Nat.ble j 62) b62 (cond (Nat.ble j 63) b63 b64)) (cond (Nat.ble j 65) b65 (cond (Nat.ble j 66) b66 b67))))) (cond (Nat.ble j 78) (cond (Nat.ble j 72) (cond (Nat.ble j 69) (cond (Nat.ble j 68) b68 b69) (cond (Nat.ble j 70) b70 (cond (Nat.ble j 71) b71 b72))) (cond (Nat.ble j 75) (cond (Nat.ble j 73) b73 (cond (Nat.ble j 74) b74 b75)) (cond (Nat.ble j 76) b76 (cond (Nat.ble j 77) b77 b78)))) (cond (Nat.ble j 84) (cond (Nat.ble j 81) (cond (Nat.ble j 79) b79 (cond (Nat.ble j 80) b80 b81)) (cond (Nat.ble j 82) b82 (cond (Nat.ble j 83) b83 b84))) (cond (Nat.ble j 87) (cond (Nat.ble j 85) b85 (cond (Nat.ble j 86) b86 b87)) (cond (Nat.ble j 88) b88 (cond (Nat.ble j 89) b89 b90))))))) (cond (Nat.ble j 135) (cond (Nat.ble j 112) (cond (Nat.ble j 101) (cond (Nat.ble j 95) (cond (Nat.ble j 92) (cond (Nat.ble j 91) b91 b92) (cond (Nat.ble j 93) b93 (cond (Nat.ble j 94) b94 b95))) (cond (Nat.ble j 98) (cond (Nat.ble j 96) b96 (cond (Nat.ble j 97) b97 b98)) (cond (Nat.ble j 99) b99 (cond (Nat.ble j 100) b100 b101)))) (cond (Nat.ble j 106) (cond (Nat.ble j 103) (cond (Nat.ble j 102) b102 b103) (cond (Nat.ble j 104) b104 (cond (Nat.ble j 105) b105 b106))) (cond (Nat.ble j 109) (cond (Nat.ble j 107) b107 (cond (Nat.ble j 108) b108 b109)) (cond (Nat.ble j 110) b110 (cond (Nat.ble j 111) b111 b112))))) (cond (Nat.ble j 123) (cond (Nat.ble j 117) (cond (Nat.ble j 114) (cond (Nat.ble j 113) b113 b114) (cond (Nat.ble j 115) b115 (cond (Nat.ble j 116) b116 b117))) (cond (Nat.ble j 120) (cond (Nat.ble j 118) b118 (cond (Nat.ble j 119) b119 b120)) (cond (Nat.ble j 121) b121 (cond (Nat.ble j 122) b122 b123)))) (cond (Nat.ble j 129) (cond (Nat.ble j 126) (cond (Nat.ble j 124) b124 (cond (Nat.ble j 125) b125 b126)) (cond (Nat.ble j 127) b127 (cond (Nat.ble j 128) b128 b129))) (cond (Nat.ble j 132) (cond (Nat.ble j 130) b130 (cond (Nat.ble j 131) b131 b132)) (cond (Nat.ble j 133) b133 (cond (Nat.ble j 134) b134 b135)))))) (cond (Nat.ble j 158) (cond (Nat.ble j 146) (cond (Nat.ble j 140) (cond (Nat.ble j 137) (cond (Nat.ble j 136) b136 b137) (cond (Nat.ble j 138) b138 (cond (Nat.ble j 139) b139 b140))) (cond (Nat.ble j 143) (cond (Nat.ble j 141) b141 (cond (Nat.ble j 142) b142 b143)) (cond (Nat.ble j 144) b144 (cond (Nat.ble j 145) b145 b146)))) (cond (Nat.ble j 152) (cond (Nat.ble j 149) (cond (Nat.ble j 147) b147 (cond (Nat.ble j 148) b148 b149)) (cond (Nat.ble j 150) b150 (cond (Nat.ble j 151) b151 b152))) (cond (Nat.ble j 155) (cond (Nat.ble j 153) b153 (cond (Nat.ble j 154) b154 b155)) (cond (Nat.ble j 156) b156 (cond (Nat.ble j 157) b157 b158))))) (cond (Nat.ble j 169) (cond (Nat.ble j 163) (cond (Nat.ble j 160) (cond (Nat.ble j 159) b159 b160) (cond (Nat.ble j 161) b161 (cond (Nat.ble j 162) b162 b163))) (cond (Nat.ble j 166) (cond (Nat.ble j 164) b164 (cond (Nat.ble j 165) b165 b166)) (cond (Nat.ble j 167) b167 (cond (Nat.ble j 168) b168 b169)))) (cond (Nat.ble j 175) (cond (Nat.ble j 172) (cond (Nat.ble j 170) b170 (cond (Nat.ble j 171) b171 b172)) (cond (Nat.ble j 173) b173 (cond (Nat.ble j 174) b174 b175))) (cond (Nat.ble j 178) (cond (Nat.ble j 176) b176 (cond (Nat.ble j 177) b177 b178)) (cond (Nat.ble j 179) b179 (cond (Nat.ble j 180) b180 b181)))))))) (cond (Nat.ble j 272) (cond (Nat.ble j 226) (cond (Nat.ble j 203) (cond (Nat.ble j 192) (cond (Nat.ble j 186) (cond (Nat.ble j 183) (cond (Nat.ble j 182) b182 b183) (cond (Nat.ble j 184) b184 (cond (Nat.ble j 185) b185 b186))) (cond (Nat.ble j 189) (cond (Nat.ble j 187) b187 (cond (Nat.ble j 188) b188 b189)) (cond (Nat.ble j 190) b190 (cond (Nat.ble j 191) b191 b192)))) (cond (Nat.ble j 197) (cond (Nat.ble j 194) (cond (Nat.ble j 193) b193 b194) (cond (Nat.ble j 195) b195 (cond (Nat.ble j 196) b196 b197))) (cond (Nat.ble j 200) (cond (Nat.ble j 198) b198 (cond (Nat.ble j 199) b199 b200)) (cond (Nat.ble j 201) b201 (cond (Nat.ble j 202) b202 b203))))) (cond (Nat.ble j 214) (cond (Nat.ble j 208) (cond (Nat.ble j 205) (cond (Nat.ble j 204) b204 b205) (cond (Nat.ble j 206) b206 (cond (Nat.ble j 207) b207 b208))) (cond (Nat.ble j 211) (cond (Nat.ble j 209) b209 (cond (Nat.ble j 210) b210 b211)) (cond (Nat.ble j 212) b212 (cond (Nat.ble j 213) b213 b214)))) (cond (Nat.ble j 220) (cond (Nat.ble j 217) (cond (Nat.ble j 215) b215 (cond (Nat.ble j 216) b216 b217)) (cond (Nat.ble j 218) b218 (cond (Nat.ble j 219) b219 b220))) (cond (Nat.ble j 223) (cond (Nat.ble j 221) b221 (cond (Nat.ble j 222) b222 b223)) (cond (Nat.ble j 224) b224 (cond (Nat.ble j 225) b225 b226)))))) (cond (Nat.ble j 249) (cond (Nat.ble j 237) (cond (Nat.ble j 231) (cond (Nat.ble j 228) (cond (Nat.ble j 227) b227 b228) (cond (Nat.ble j 229) b229 (cond (Nat.ble j 230) b230 b231))) (cond (Nat.ble j 234) (cond (Nat.ble j 232) b232 (cond (Nat.ble j 233) b233 b234)) (cond (Nat.ble j 235) b235 (cond (Nat.ble j 236) b236 b237)))) (cond (Nat.ble j 243) (cond (Nat.ble j 240) (cond (Nat.ble j 238) b238 (cond (Nat.ble j 239) b239 b240)) (cond (Nat.ble j 241) b241 (cond (Nat.ble j 242) b242 b243))) (cond (Nat.ble j 246) (cond (Nat.ble j 244) b244 (cond (Nat.ble j 245) b245 b246)) (cond (Nat.ble j 247) b247 (cond (Nat.ble j 248) b248 b249))))) (cond (Nat.ble j 260) (cond (Nat.ble j 254) (cond (Nat.ble j 251) (cond (Nat.ble j 250) b250 b251) (cond (Nat.ble j 252) b252 (cond (Nat.ble j 253) b253 b254))) (cond (Nat.ble j 257) (cond (Nat.ble j 255) b255 (cond (Nat.ble j 256) b256 b257)) (cond (Nat.ble j 258) b258 (cond (Nat.ble j 259) b259 b260)))) (cond (Nat.ble j 266) (cond (Nat.ble j 263) (cond (Nat.ble j 261) b261 (cond (Nat.ble j 262) b262 b263)) (cond (Nat.ble j 264) b264 (cond (Nat.ble j 265) b265 b266))) (cond (Nat.ble j 269) (cond (Nat.ble j 267) b267 (cond (Nat.ble j 268) b268 b269)) (cond (Nat.ble j 270) b270 (cond (Nat.ble j 271) b271 b272))))))) (cond (Nat.ble j 317) (cond (Nat.ble j 294) (cond (Nat.ble j 283) (cond (Nat.ble j 277) (cond (Nat.ble j 274) (cond (Nat.ble j 273) b273 b274) (cond (Nat.ble j 275) b275 (cond (Nat.ble j 276) b276 b277))) (cond (Nat.ble j 280) (cond (Nat.ble j 278) b278 (cond (Nat.ble j 279) b279 b280)) (cond (Nat.ble j 281) b281 (cond (Nat.ble j 282) b282 b283)))) (cond (Nat.ble j 288) (cond (Nat.ble j 285) (cond (Nat.ble j 284) b284 b285) (cond (Nat.ble j 286) b286 (cond (Nat.ble j 287) b287 b288))) (cond (Nat.ble j 291) (cond (Nat.ble j 289) b289 (cond (Nat.ble j 290) b290 b291)) (cond (Nat.ble j 292) b292 (cond (Nat.ble j 293) b293 b294))))) (cond (Nat.ble j 305) (cond (Nat.ble j 299) (cond (Nat.ble j 296) (cond (Nat.ble j 295) b295 b296) (cond (Nat.ble j 297) b297 (cond (Nat.ble j 298) b298 b299))) (cond (Nat.ble j 302) (cond (Nat.ble j 300) b300 (cond (Nat.ble j 301) b301 b302)) (cond (Nat.ble j 303) b303 (cond (Nat.ble j 304) b304 b305)))) (cond (Nat.ble j 311) (cond (Nat.ble j 308) (cond (Nat.ble j 306) b306 (cond (Nat.ble j 307) b307 b308)) (cond (Nat.ble j 309) b309 (cond (Nat.ble j 310) b310 b311))) (cond (Nat.ble j 314) (cond (Nat.ble j 312) b312 (cond (Nat.ble j 313) b313 b314)) (cond (Nat.ble j 315) b315 (cond (Nat.ble j 316) b316 b317)))))) (cond (Nat.ble j 340) (cond (Nat.ble j 328) (cond (Nat.ble j 322) (cond (Nat.ble j 319) (cond (Nat.ble j 318) b318 b319) (cond (Nat.ble j 320) b320 (cond (Nat.ble j 321) b321 b322))) (cond (Nat.ble j 325) (cond (Nat.ble j 323) b323 (cond (Nat.ble j 324) b324 b325)) (cond (Nat.ble j 326) b326 (cond (Nat.ble j 327) b327 b328)))) (cond (Nat.ble j 334) (cond (Nat.ble j 331) (cond (Nat.ble j 329) b329 (cond (Nat.ble j 330) b330 b331)) (cond (Nat.ble j 332) b332 (cond (Nat.ble j 333) b333 b334))) (cond (Nat.ble j 337) (cond (Nat.ble j 335) b335 (cond (Nat.ble j 336) b336 b337)) (cond (Nat.ble j 338) b338 (cond (Nat.ble j 339) b339 b340))))) (cond (Nat.ble j 351) (cond (Nat.ble j 345) (cond (Nat.ble j 342) (cond (Nat.ble j 341) b341 b342) (cond (Nat.ble j 343) b343 (cond (Nat.ble j 344) b344 b345))) (cond (Nat.ble j 348) (cond (Nat.ble j 346) b346 (cond (Nat.ble j 347) b347 b348)) (cond (Nat.ble j 349) b349 (cond (Nat.ble j 350) b350 b351)))) (cond (Nat.ble j 357) (cond (Nat.ble j 354) (cond (Nat.ble j 352) b352 (cond (Nat.ble j 353) b353 b354)) (cond (Nat.ble j 355) b355 (cond (Nat.ble j 356) b356 b357))) (cond (Nat.ble j 360) (cond (Nat.ble j 358) b358 (cond (Nat.ble j 359) b359 b360)) (cond (Nat.ble j 361) b361 (cond (Nat.ble j 362) b362 b363)))))))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert0to11 : Valid block 0 11 :=
  batchOK 0 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert11to22 : Valid block 11 22 :=
  batchOK 11 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert22to33 : Valid block 22 33 :=
  batchOK 22 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert33to45 : Valid block 33 45 :=
  batchOK 33 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert45to56 : Valid block 45 56 :=
  batchOK 45 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert56to68 : Valid block 56 68 :=
  batchOK 56 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert68to79 : Valid block 68 79 :=
  batchOK 68 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert79to91 : Valid block 79 91 :=
  batchOK 79 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert91to102 : Valid block 91 102 :=
  batchOK 91 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert102to113 : Valid block 102 113 :=
  batchOK 102 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert113to124 : Valid block 113 124 :=
  batchOK 113 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert124to136 : Valid block 124 136 :=
  batchOK 124 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert136to147 : Valid block 136 147 :=
  batchOK 136 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert147to159 : Valid block 147 159 :=
  batchOK 147 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert159to170 : Valid block 159 170 :=
  batchOK 159 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert170to182 : Valid block 170 182 :=
  batchOK 170 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert182to193 : Valid block 182 193 :=
  batchOK 182 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert193to204 : Valid block 193 204 :=
  batchOK 193 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert204to215 : Valid block 204 215 :=
  batchOK 204 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert215to227 : Valid block 215 227 :=
  batchOK 215 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert227to238 : Valid block 227 238 :=
  batchOK 227 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert238to250 : Valid block 238 250 :=
  batchOK 238 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert250to261 : Valid block 250 261 :=
  batchOK 250 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert261to273 : Valid block 261 273 :=
  batchOK 261 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert273to284 : Valid block 273 284 :=
  batchOK 273 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert284to295 : Valid block 284 295 :=
  batchOK 284 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert295to306 : Valid block 295 306 :=
  batchOK 295 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert306to318 : Valid block 306 318 :=
  batchOK 306 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert318to329 : Valid block 318 329 :=
  batchOK 318 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert329to341 : Valid block 329 341 :=
  batchOK 329 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert341to352 : Valid block 341 352 :=
  batchOK 341 11 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cert352to364 : Valid block 352 364 :=
  batchOK 352 12 (by decide +kernel)

theorem passed : Valid block 0 364 :=
  (join 182 (join 91 (join 45 (join 22 (join 11 cert0to11 cert11to22) (join 33 cert22to33 cert33to45)) (join 68 (join 56 cert45to56 cert56to68) (join 79 cert68to79 cert79to91))) (join 136 (join 113 (join 102 cert91to102 cert102to113) (join 124 cert113to124 cert124to136)) (join 159 (join 147 cert136to147 cert147to159) (join 170 cert159to170 cert170to182)))) (join 273 (join 227 (join 204 (join 193 cert182to193 cert193to204) (join 215 cert204to215 cert215to227)) (join 250 (join 238 cert227to238 cert238to250) (join 261 cert250to261 cert261to273))) (join 318 (join 295 (join 284 cert273to284 cert284to295) (join 306 cert295to306 cert306to318)) (join 341 (join 329 cert318to329 cert329to341) (join 352 cert341to352 cert352to364)))))

theorem sharp : IsLeast {u : ℕ | Uniform u} 80 :=
  ⟨upper passed, fun u h => lower u h⟩

theorem requested : OMA.R_oeis_a276825_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k t lo hi _ ht ub _
  obtain ⟨x,hx,hk,_,hm⟩ := upper passed k t lo hi ht ub
  exact ⟨x,hx,hk,hm⟩
end CubeWindow

theorem OMA.solution : OMA.R_oeis_a276825_R1_H2_R1_H2_R1_H2_R1.H1 :=
  CubeWindow.requested
