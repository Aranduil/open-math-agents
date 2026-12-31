import OMAReductions.R_oeis_a385676_R1_H2_R1

/-!
# Proof of oeis-a385676.R1.H2.R1.H1

Proves that for every 100 < n <= 400 there exists a prime p <= 2 * n ^ 2 - n + 1
such that sigmaPoly n p is irreducible in (ZMod p)[X].

-- Source: proofs/oeis-a224480.R1.H2.R1.H1.lean (PR #370502)
-- Credit: @justinehler
-- Source: proofs/oeis-a385676.R1.H1.lean (PR #340363)
-- Credit: @cenyejinxi
-/

open Polynomial

namespace A385676Cert

def force {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by
  cases x <;> rfl

def chain {P Q : Prop} (_ : PLift P) (hq : Q) : PLift Q := ⟨hq⟩

abbrev H : Nat := 549755813888
abbrev B : Nat := 18446744073709551616
abbrev Q25 : Nat := 33554432
abbrev mask64 : Nat := B - 1
def mask1536 : Nat := B ^ 24 - 1

def sigmaTail399 : List Nat := [3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28, 14, 24, 24, 31, 18, 39, 20, 42, 32, 36, 24, 60, 31, 42, 40, 56, 30, 72, 32, 63, 48, 54, 48, 91, 38, 60, 56, 90, 42, 96, 44, 84, 78, 72, 48, 124, 57, 93, 72, 98, 54, 120, 72, 120, 80, 90, 60, 168, 62, 96, 104, 127, 84, 144, 68, 126, 96, 144, 72, 195, 74, 114, 124, 140, 96, 168, 80, 186, 121, 126, 84, 224, 108, 132, 120, 180, 90, 234, 112, 168, 128, 144, 120, 252, 98, 171, 156, 217, 102, 216, 104, 210, 192, 162, 108, 280, 110, 216, 152, 248, 114, 240, 144, 210, 182, 180, 144, 360, 133, 186, 168, 224, 156, 312, 128, 255, 176, 252, 132, 336, 160, 204, 240, 270, 138, 288, 140, 336, 192, 216, 168, 403, 180, 222, 228, 266, 150, 372, 152, 300, 234, 288, 192, 392, 158, 240, 216, 378, 192, 363, 164, 294, 288, 252, 168, 480, 183, 324, 260, 308, 174, 360, 248, 372, 240, 270, 180, 546, 182, 336, 248, 360, 228, 384, 216, 336, 320, 360, 192, 508, 194, 294, 336, 399, 198, 468, 200, 465, 272, 306, 240, 504, 252, 312, 312, 434, 240, 576, 212, 378, 288, 324, 264, 600, 256, 330, 296, 504, 252, 456, 224, 504, 403, 342, 228, 560, 230, 432, 384, 450, 234, 546, 288, 420, 320, 432, 240, 744, 242, 399, 364, 434, 342, 504, 280, 480, 336, 468, 252, 728, 288, 384, 432, 511, 258, 528, 304, 588, 390, 396, 264, 720, 324, 480, 360, 476, 270, 720, 272, 558, 448, 414, 372, 672, 278, 420, 416, 720, 282, 576, 284, 504, 480, 504, 336, 819, 307, 540, 392, 518, 294, 684, 360, 570, 480, 450, 336, 868, 352, 456, 408, 620, 372, 702, 308, 672, 416, 576, 312, 840, 314, 474, 624, 560, 318, 648, 360, 762, 432, 576, 360, 847, 434, 492, 440, 630, 384, 864, 332, 588, 494, 504, 408, 992, 338, 549, 456, 756, 384, 780, 400, 660, 576, 522, 348, 840, 350, 744, 560, 756, 354, 720, 432, 630, 576, 540, 360, 1170, 381, 546, 532, 784, 444, 744, 368, 744, 546, 684, 432, 896, 374, 648, 624, 720, 420, 960, 380, 840, 512, 576, 384, 1020, 576, 582, 572, 686, 390, 1008, 432, 855, 528, 594, 480, 1092, 398, 600, 640, 961]

def mkOnes (k : Nat) : Nat := ((1 <<< (64 * k)) - 1) / (B - 1)

def swarModLazy (q mu mask25 c : Nat) : Nat :=
  force (Nat.land ((c * mu) >>> 39) mask25) fun quo =>
  c - q * quo

def swarModExact (q mu mask25 ones hqOnes c : Nat) : Nat :=
  force (Nat.land ((c * mu) >>> 39) mask25) fun quo =>
  force (c - q * quo) fun r1 =>
  r1 - q * Nat.land ((r1 + hqOnes) >>> 39) ones

def buildFInner (q : Nat) : Nat → Nat → List Nat → Nat → (Nat × List Nat × Nat)
  | 0, rem, ps, acc => (rem, ps, acc)
  | k + 1, rem, ps, acc =>
    match rem, ps with
    | 0, _ => (0, ps, acc)
    | rem' + 1, p :: ps' =>
      force ((acc <<< 64) + p % q) fun acc' =>
      buildFInner q k rem' ps' acc'
    | _, [] => (rem, [], acc)

def buildFOuter (q : Nat) : Nat → Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, rem, ps, acc =>
    if rem == 0 then acc
    else
      match buildFInner q 20 rem ps acc with
      | (rem', ps', acc') =>
        force acc' fun acc'' =>
        buildFOuter q k rem' ps' acc''

def buildF (n q : Nat) : Nat := buildFOuter q 25 n sigmaTail399 1

def log2CeilGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, k, _ => k
  | fuel + 1, n, k, pw =>
    if pw >= n then k else log2CeilGo fuel n (k + 1) (pw * 2)

def log2Ceil (n : Nat) : Nat := log2CeilGo 12 n 0 1

def revPolyTree : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, len, x =>
    if len <= 1 then x
    else
      let l1 := len / 2
      let l2 := len - l1
      force ((1 <<< (64 * l1)) - 1) fun m1 =>
      force (revPolyTree fuel l1 (Nat.land x m1)) fun lo =>
      force (revPolyTree fuel l2 (x >>> (64 * l1))) fun hi =>
      hi + (lo <<< (64 * l2))

def newtonGo (q mu : Nat) (fRev : Nat) : Nat → Nat → Nat → Nat
  | 0, _, h => h
  | fuel + 1, m, h =>
    let m2 := 2 * m
    force ((1 <<< (64 * m2)) - 1) fun maskM2 =>
    force (mkOnes m2) fun ones =>
    force ((Q25 - 1) * ones) fun mask25 =>
    force ((H - q) * ones) fun hqOnes =>
    force (Nat.land (Nat.land fRev maskM2 * h) maskM2) fun fhRaw =>
    force (swarModExact q mu mask25 ones hqOnes fhRaw) fun fh =>
    force (Nat.land (h * (2 + q * ones - fh)) maskM2) fun diff =>
    force (swarModExact q mu mask25 ones hqOnes diff) fun h' =>
    newtonGo q mu fRev fuel m2 h'

def buildG (n q mu F : Nat) : Nat :=
  let k := log2Ceil (n + 1)
  force (revPolyTree 10 (n + 1) F) fun fRev =>
  force (newtonGo q mu fRev k 1 1) fun h =>
  revPolyTree 10 (n + 1) (Nat.land h ((1 <<< (64 * (n + 1))) - 1))

def unpackPoly (bits : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, len, x =>
    if len <= 1 then x
    else
      let l1 := len / 2
      let l2 := len - l1
      force ((1 <<< (bits * l1)) - 1) fun m1 =>
      force (unpackPoly bits fuel l1 (Nat.land x m1)) fun lo =>
      force (unpackPoly bits fuel l2 (x >>> (bits * l1))) fun hi =>
      lo + (hi <<< (64 * l1))

structure Ctx where
  n : Nat
  q : Nat
  mu : Nat
  shN : Nat
  maskN : Nat
  onesN : Nat
  mask25N : Nat
  hqOnesN : Nat
  ones2N1 : Nat
  mask25_2N1 : Nat
  hqOnes2N1 : Nat
  pad2N1 : Nat
  F : Nat
  G : Nat
  nBlocks : Nat

def mkCtx (n q : Nat) : Ctx :=
  let shN := 64 * n
  let maskN := (1 <<< shN) - 1
  let onesN := mkOnes n
  let mask25N := (Q25 - 1) * onesN
  let hqOnesN := (H - q) * onesN
  let ones2N1 := mkOnes (2 * n + 1)
  let mask25_2N1 := (Q25 - 1) * ones2N1
  let hqOnes2N1 := (H - q) * ones2N1
  let pad2N1 := (2 * n * q * q) * ones2N1
  let mu := H / q
  let F := buildF n q
  let onesN1 := mkOnes (n + 1)
  let mask25N1 := (Q25 - 1) * onesN1
  let hqOnesN1 := (H - q) * onesN1
  let G := swarModExact q mu mask25N1 onesN1 hqOnesN1 (Nat.land (buildG n q mu F) (32767 * onesN1))
  let nBlocks := (n + 23) / 24
  { n, q, mu, shN, maskN, onesN, mask25N, hqOnesN, ones2N1, mask25_2N1, hqOnes2N1, pad2N1, F, G, nBlocks }

def mulMod (ctx : Ctx) (a b : Nat) : Option Nat :=
  force (a * b) fun h =>
  force (swarModLazy ctx.q ctx.mu ctx.mask25N (h >>> ctx.shN)) fun hHi =>
  force (Nat.land ((hHi * ctx.G) >>> ctx.shN) ctx.maskN) fun qRaw =>
  force (swarModLazy ctx.q ctx.mu ctx.mask25N qRaw) fun quo =>
  force (h + ctx.pad2N1 - quo * ctx.F) fun diff =>
  force (swarModExact ctx.q ctx.mu ctx.mask25_2N1 ctx.ones2N1 ctx.hqOnes2N1 diff) fun r =>
  if r >>> ctx.shN == 0 then some r else none

def powModGo (ctx : Ctx) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, acc => some acc
  | fuel + 1, b, e, acc =>
    if e == 0 then some acc
    else
      let nextAcc := if e % 2 == 1 then mulMod ctx acc b else some acc
      match nextAcc with
      | none => none
      | some acc' =>
        let e' := e / 2
        if e' == 0 then some acc'
        else
          match mulMod ctx b b with
          | none => none
          | some b' => powModGo ctx fuel b' e' acc'

def powMod (ctx : Ctx) (base exp : Nat) : Option Nat :=
  powModGo ctx 18 base exp 1

def mkBabyGo (ctx : Ctx) (h : Nat) : Nat → Nat → List Nat → Option (List Nat × Nat)
  | 0, cur, rev => some (rev.reverse, cur)
  | k + 1, cur, rev =>
    match mulMod ctx cur h with
    | none => none
    | some nxt => mkBabyGo ctx h k nxt (cur :: rev)

structure FrobOp where
  poly : Nat
  baby : List Nat
  hm : Nat

def mkFrobOp (ctx : Ctx) (h : Nat) : Option FrobOp :=
  match mkBabyGo ctx h 23 h [] with
  | none => none
  | some (rest, hm) => some { poly := h, baby := 1 :: rest, hm }

def linCombList : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | h :: rest, blk, acc =>
    if blk == 0 then acc
    else
      let c := Nat.land blk mask64
      linCombList rest (blk >>> 64) (acc + c * h)

def evalBlocksGo (ctx : Ctx) (baby : List Nat) (hm g : Nat) : Nat → Nat → Option Nat
  | 0, acc => some acc
  | idx + 1, acc =>
    let blk := Nat.land (g >>> (1536 * idx)) mask1536
    force (linCombList baby blk 0) fun lo =>
    if acc == 0 then
      if lo == 0 then evalBlocksGo ctx baby hm g idx 0
      else
        force (swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN lo) fun acc' =>
        evalBlocksGo ctx baby hm g idx acc'
    else
      match mulMod ctx acc hm with
      | none => none
      | some prod =>
        force (swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN (lo + prod)) fun acc' =>
        evalBlocksGo ctx baby hm g idx acc'

def evalFrob (ctx : Ctx) (op : FrobOp) (g : Nat) : Option Nat :=
  evalBlocksGo ctx op.baby op.hm g ctx.nBlocks 0

def frobTableGo (ctx : Ctx) : Nat → Nat → Option (List FrobOp)
  | 0, _ => some []
  | k + 1, cur =>
    match mkFrobOp ctx cur with
    | none => none
    | some op =>
      if k == 0 then some [op]
      else
        match evalFrob ctx op cur with
        | none => none
        | some nxt =>
          match frobTableGo ctx k nxt with
          | none => none
          | some rest => some (op :: rest)

def applyFrob (ctx : Ctx) : List FrobOp → Nat → Nat → Option Nat
  | [], _, acc => some acc
  | op :: rest, e, acc =>
    if e == 0 then some acc
    else
      let nextAcc := if e % 2 == 1 then (if acc == B then some op.poly else evalFrob ctx op acc) else some acc
      match nextAcc with
      | none => none
      | some acc' => applyFrob ctx rest (e / 2) acc'

def prodDiffs (ctx : Ctx) (ftab : List FrobOp) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | r :: rest, acc =>
    match applyFrob ctx ftab (ctx.n / r) B with
    | none => none
    | some hr =>
      force (swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN (hr + (ctx.q - 1) * B)) fun diff =>
      let nextAcc := if acc == 1 then some diff else mulMod ctx acc diff
      match nextAcc with
      | none => none
      | some acc' => prodDiffs ctx ftab rest acc'

def checkIrred (n q bw uPack : Nat) (pfs : List Nat) : Bool :=
  let ctx := mkCtx n q
  match powMod ctx B q with
  | none => false
  | some xq =>
    match frobTableGo ctx (log2Ceil (n + 1)) xq with
    | none => false
    | some ftab =>
      match applyFrob ctx ftab n B with
      | none => false
      | some xqn =>
        if xqn != B then false
        else
          match prodDiffs ctx ftab pfs 1 with
          | none => false
          | some bigG =>
            force (swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
              (Nat.land (unpackPoly bw 10 n uPack) (32767 * ctx.onesN))) fun u =>
            match mulMod ctx bigG u with
            | some 1 => true
            | _ => false

def isPrimeGo (q : Nat) : Nat → Nat → Bool
  | 0, d => d * d > q
  | fuel + 1, d =>
    if d * d > q then true
    else if q % d == 0 then false
    else isPrimeGo q fuel (d + 1)

def isPrimeBool (q : Nat) : Bool :=
  q ≥ 2 && isPrimeGo q 150 2

def stripFactor : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | fuel + 1, r, m => if m % r == 0 then stripFactor fuel r (m / r) else m

def stripAll : List Nat → Nat → Nat
  | [], m => m
  | r :: rs, m => stripAll rs (stripFactor 10 r m)

def checkMeta (d q : Nat) (pfs : List Nat) : Bool :=
  (100 ≤ d) && (d ≤ 399) && isPrimeBool q && (q < 20000) && (q ≤ 2 * (d + 1) ^ 2 - (d + 1) + 1) &&
  pfs.all (fun r => isPrimeBool r && d % r == 0) && (stripAll pfs d == 1)

def sigmaSumGo (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | d + 1, acc =>
    force (if k % (d + 1) == 0 then acc + (d + 1) else acc) fun acc' =>
    sigmaSumGo k d acc'

def checkSigmaInner : Nat → Nat → List Nat → (Bool × Nat × List Nat)
  | 0, cur, ss => (true, cur, ss)
  | _ + 1, cur, [] => (false, cur, [])
  | k + 1, cur, s :: ss =>
    if sigmaSumGo cur cur 0 == s then checkSigmaInner k (cur + 1) ss
    else (false, cur, s :: ss)

def checkSigmaOuter : Nat → Nat → List Nat → Bool
  | 0, _, ss => ss.isEmpty
  | k + 1, cur, ss =>
    match checkSigmaInner 21 cur ss with
    | (false, _, _) => false
    | (true, cur', ss') => checkSigmaOuter k cur' ss'

private noncomputable def sigmaTail399_check : PLift (checkSigmaOuter 19 2 sigmaTail399 = true) := ⟨by decide +kernel⟩
private noncomputable def cert_101 : PLift (checkIrred 100 53 6 0x9ce9569aacebb473431ce1a0a1a4dc92a8e17190e5d1f7171f062f79fd3282aca31ef64bbc620ac6b4321437138a48e6beb2c1cb44960d359b86935c5e1a277cf957c23a9b4534b25ec9cf [2, 5] = true) := chain sigmaTail399_check (by decide +kernel)
private noncomputable def cert_102 : PLift (checkIrred 101 11 4 0x1887496514224308561958a56a05422048336761046a17594915a7505a0494832945697145a7aa87474804a1728a904490954 [101] = true) := chain cert_101 (by decide +kernel)
private noncomputable def cert_103 : PLift (checkIrred 102 5 3 0x20d924b2d98e084252169a0c82106892a14d16c14848236648c40a345b8090040c04d3021904 [2, 3, 17] = true) := chain cert_102 (by decide +kernel)
private noncomputable def cert_104 : PLift (checkIrred 103 17 5 0x19842196c4a8a95b102320c2484cb19de260d014acc3188a21a8e5424ae3418212c665c145235a06402e5ad0b0bdad385240b8c77c124521e12ae0739d257b9a1 [103] = true) := chain cert_103 (by decide +kernel)
private noncomputable def cert_105 : PLift (checkIrred 104 1439 11 0x9df0685ca896b0ac47b44c42ceb6cb2442e01444e419b00e5d724581213145226babc82c3ed02472a00c19eb03823c0f11365c4a5f836233ecbc67b41407442c2c5308f645cebec83a5d23024f68adec0bb7b2f0c4ceb2deb14285d18c56ec244b5d5356d5897f8080188dc1dbe57eab5ac51f37301b6aba223fedfcdc3af8cd20a70988470cdc729ae67f5f6bcc42 [2, 13] = true) := chain cert_104 (by decide +kernel)
private noncomputable def cert_106 : PLift (checkIrred 105 631 10 0x2281813f024b9730522f0ad07cc2375047118d894c41980a0fd5872e41405794a48e1a9e5778db09e2c508205e40422c56985d058570379d51ea4a1d0cf2586d71999555f57ac8751d6e048d97eda022e6d215d5209892ba1612838456342c23b4bdf2755460f5c88883b9764a8349f4614a7007d874fa8d2173a1be9181b0d8b44825d [3, 5, 7] = true) := chain cert_105 (by decide +kernel)
private noncomputable def cert_107 : PLift (checkIrred 106 239 8 0x7d0a318d6ac50ba0b688c69143025e90d2bea09c7a95c57b44ea5baa1316b0396aa713643cc78040cb406884aa40b70bd3a49fe23f5dd3cc51de97080b44a1c2b06f1b8f00da707f1f1885b76a677196a274b5e221c4b044ab632362c39468e70c3098e73a5b132584a7 [2, 53] = true) := chain cert_106 (by decide +kernel)
private noncomputable def cert_108 : PLift (checkIrred 107 37 6 0x170a349a66192040f04c0dc4806518cd0891907460dc80a58c7d88546d04157613538d535c5e188b61c89255e6616186820962d60486d369855c75228011931861b59b1c66409166203dd21b00d522303 [107] = true) := chain cert_107 (by decide +kernel)
private noncomputable def cert_109 : PLift (checkIrred 108 331 9 0x90aedac53022580ab50641a1c1f493cd7f0287ac68ed19fc1108257e03e401c76d05d2fa8f1d1aaf6a4356704835ae68922430ec462e9629e7c811c8ba2456438b1970e1e36c2ad33f860546b95aec82fd58270b8dd2fbcc35475a0346f09401354c45923f47d005f889aef7631bdf4f343be87c5947864d319 [2, 3] = true) := chain cert_108 (by decide +kernel)
private noncomputable def cert_110 : PLift (checkIrred 109 709 10 0x23a869822cea48d4118dcd64edc9a20fe60cbc930c4781d5946460a637504e2278c159dc281650040f58183d718f04685a289456ac1b404575c4240869f7dc1214c8a0e14b93de7212448bd8e9805383d7b256b91597e508ae71e6f1d2b59b5229e4d46ad4a70ca2062ab315be6a06c9e413af15d249461c0715da090ae53a26b02ed8602c937823d [109] = true) := chain cert_109 (by decide +kernel)
private noncomputable def cert_111 : PLift (checkIrred 110 619 10 0x42da207d8120d7532da51da490d8644a1669817f561c380dc52459a5423479dd18ba146301597a3c6f56d045e745942770cd5c5508621b38929765f20563419c2a2bd29190262e9a97bc927790f59c01888a67bc586b1653f9af79971900cc27d035e4b476d716a52237c2a2d64d8a1ce464fe5105a9846143e320b1e81e09a51c39868a860d4047df3 [2, 5, 11] = true) := chain cert_110 (by decide +kernel)
private noncomputable def cert_112 : PLift (checkIrred 111 1697 11 0x12f64be87774b87190ed97025dc0501c4e6607ad18777666525dea8d41c0355c9d4cb4902817cc745e71751fb2a07561b4181a93dd33be6df0d332a2e6f4d2716955e0d9953f76fce4076c34d139041b99d57c0f63856b15eea25ec3db7288c7a64a1d32deda921336db849baf38871a4083ba6786256e0430e3a8b52a2132b4f2cb6a208e54432f044d962c10debcf663171e953a249d82e3 [3, 37] = true) := chain cert_111 (by decide +kernel)
private noncomputable def cert_113 : PLift (checkIrred 112 1259 11 0x54a011b1a659a4fa9eb3ba0eac75caacf45a23c760cf8deef1e1335424bc9bd3e729224c4b8311a8f2e3b26b122321672526f0c50369b684108655bcf23c9a060aa889925d22109672edca79389bad31de4cf1ad3409121890ad29f0a1360ed60583aa2e8ead0097f1a8ef249abb376685ed4a34e859e1f4e931e269273821265723aa50101001588141e3245630695951323bb9439e5bcbb495 [2, 7] = true) := chain cert_112 (by decide +kernel)
private noncomputable def cert_114 : PLift (checkIrred 113 1069 11 0x1001c3fccd9335e6500a0950852ee487902430c015b3d8300415a88d2266bdc0233f76c2b1913762701345e1f173c7b4fda9e618c2c37c0f2ece981880436abd604b0e5200098630019e8c96003f571034d789e1debe0c332756ef1dc3127118a60f23b869ac75d7b423782cd4320d762b908338a7a258dc82097667e821b192205ec7cb407f07bd36b7a3fe4ac21b5418cc50d1bec0ee91590b6e [113] = true) := chain cert_113 (by decide +kernel)
private noncomputable def cert_115 : PLift (checkIrred 114 461 9 0x21289abe4579b74b6d9588c6ee9b6897144dacda2be53307048452d696214849a7808165c93c26faa36f41b21a6682f86ab41c4312c86ce1ac7be148145faf29f48ba8b2f37e39adc0b28dfd96e4ec89452c55f0d022c739014f4527ecd310fc8bdec943b4052010e565a6e599b94a1aacc925df6835a1527c4c8c24c14ec7d33 [2, 3, 19] = true) := chain cert_114 (by decide +kernel)
private noncomputable def cert_116 : PLift (checkIrred 115 211 8 0xa9b789186f7391a7ad1a08369ebcc422831189b9b33c5832aacda161b2974c2f9491ae1f7fc343a5b6c72b377fb6be49b23d59ba368aa8d21e00636aae23b849766c277cad9593ce738116c9151442a5a09840177b8c128964ac3e69637e881f9a3eb7a0aa6921179a1c97a8b17c7511b6ab4c [5, 23] = true) := chain cert_115 (by decide +kernel)
private noncomputable def cert_117 : PLift (checkIrred 116 1063 11 0x728b5d208d04a2d0db8bcd4c852108ab702ef9de23a6196e68610a931aaec1f9887104d0c034236c549b7a0c6c40181c8570fce689c8ec732164dfb16006538d92945245e9f13b465c96d4917021d07058b316b67a8290eb47ccc5f4b317a0e2d0ec1c7ae41d3d1e45da865733f16089d9721f322e7a0fda0e48ab68c027f552a8cb61df824b55020571f2cf581bea110ab112bfb32e36029a4183a1b5fc2eb [2, 29] = true) := chain cert_116 (by decide +kernel)
private noncomputable def cert_118 : PLift (checkIrred 117 97 7 0x456c60bce2806153517d0c0594df926e1439d30ee0ab6e40d3f04d839f56302c5597d044241a0b302285c514dd63392ac6481d12b3f9a9d1ad14f65571ae6a8b384619e4949986414991e5334929965e95436f06df4281cdd530cc9a4a78a4d5c5d899056872e [3, 13] = true) := chain cert_117 (by decide +kernel)
private noncomputable def cert_119 : PLift (checkIrred 118 307 9 0x196f25ac802b1f0bc79b05a40aacd67689928e04687299063a139e82acc6fa50fe5c6846dca7c41cc040c865a75ac072f1de50ce181205a6597a44fc6941044948a4fc0cdc82922e98e3f5a205e47e1687dbf0b570b9b1056696ce11853b8d1cf34b17c9c6f0e2fd44af8b2a5533008060dcff1d40814a5020502513542d5fe2f518fc0e38 [2, 59] = true) := chain cert_118 (by decide +kernel)
private noncomputable def cert_120 : PLift (checkIrred 119 661 10 0x66050677468d000b638d21828029884b8d1913e64c7f98f6b8690ddd30201c4fd026c67b1ad645c0ed9419872a2084d823744067c8409e060fe8271ced726867aa089421e029687f051480b87b16d8ce8f64d368b1585d90a6d82b638a05addb701b0a505f7fa8f0b4468b1834116a2c6378f0ce6e409950c69fe490ce83111f1185391b92a48e7736dc30aa3a1827a340775bd79 [7, 17] = true) := chain cert_119 (by decide +kernel)
private noncomputable def cert_121 : PLift (checkIrred 120 199 8 0x7a56537a94a590a878afae97399436c273a22b520f1abe6cc547c102435d2831070c560f83990c4a06270d2837af9c131c94811975854e4c143cc5487527a058aab89e6da1a8c1608871b23f063b5b78a374bc5e5e2c1989139703c5c4672b6f8589099ea16cb402861dad8da7a7124f2fb0a91f45278b79 [2, 3, 5] = true) := chain cert_120 (by decide +kernel)
private noncomputable def cert_122 : PLift (checkIrred 121 137 8 0x773f365b042e57674c560b1e85040e28086a5b371819343c5c7a5800680a21460e884113377379612d020b003d3b1607345d3d7d22166c05874756190a36460e2a6e300378623a6a4e7d6d4e87471e2c863b8231467f034c007c0c44724e501b060e765b220053525263477c0a2114885d217b464a161b3a35 [11] = true) := chain cert_121 (by decide +kernel)
private noncomputable def cert_123 : PLift (checkIrred 122 1361 11 0xae0d99a81b135ad850704c7026b668501aecbf3c44ea1e0fb810e743fa409fc9655f8043c5230d287b5888e5521273c74d4871b47442192a2ac75c4193f88b5fa2c4b11a27c82861224d3463a9fbc288646f17c31f8d72d53744e87e7de1b00685c781eab2642e68cb79b8a7c520ca2409ca7c9970f622f09c121a02e2ec0ea03745d46997b2e3c8ee6792cf2a869a10cc575c99c9f8b95ce18caf348793000cd9320e30426280b [2, 61] = true) := chain cert_122 (by decide +kernel)
private noncomputable def cert_124 : PLift (checkIrred 123 197 8 0x4666168e762a836359360e695d25c48448430f74048ba4c15e2b8c073a588c622abc7a4b0a8528776e0e753e32801eb5413c5b9ca4019c734e86497fa4461bbfac812e8096796b2604ae79b62d04520031851ba11f959e41994a2a6722aa30282026c47baf123032a6ab9bc15b0fc274231c57760b941da72e85a4 [3, 41] = true) := chain cert_123 (by decide +kernel)
private noncomputable def cert_125 : PLift (checkIrred 124 811 10 0x1b08868ae1118fd0b4e79052b0f558a95cd25e837c593c10b7216579d83d3c4e4a49b82b59d8ea0731499002bdb51b76ddc305eea89d955b85e012144b1e894e7a05711b529607329148bd88ed34aac14145b1a47726721795637b4a17e10717ed4421e10cd6c512654695f63137364b2255667ff116d4b11995150a25a3c5580c29c5c634057a4e5d2195259929c2f6371880567a3e9adfdb3906 [2, 31] = true) := chain cert_124 (by decide +kernel)
private noncomputable def cert_126 : PLift (checkIrred 125 439 9 0x1532750822c53b6c25b897a4493ee898dc50f54775d308f973c969e313cc4691853a6c2568b17bc34e0a13deb6d2f60d810ab2d91b3453941204f9912dc806329b4372702c40e52301d3fb20a738412e522354c670c69cc509f04c64d912d9795d6d2ad550e9f164665ac7e04ac8285a452399e012c8678ec174fd07db9963e099e92c5d35addd4e7ca3f162a8 [5] = true) := chain cert_125 (by decide +kernel)
private noncomputable def cert_127 : PLift (checkIrred 126 43 6 0x1c41959114a95dc9990a79632aa92440a51268d3a484e61739e80f5a16130492a47dc66964f311115104a142c900885888108f4e86075d308c2e82531c91189235e41231e42506890ce2212d7629a9a4557e27a471460c18a6c84542a8212 [2, 3, 7] = true) := chain cert_126 (by decide +kernel)
private noncomputable def cert_128 : PLift (checkIrred 127 977 10 0x2a744780c7e61f034136e9467b44453a85e49b68df023a2a810c302dc96776cf2151ae411e2c7f2980a48b0daa4db49b73f1d7746df7d7532215f8d6c9d4e6461554b2898e5d8f78a60a1499b0ffb29088f6b81c7275372dd1db8f1b4cc697997c867ab4a5dddd17d13d07f3186a4253e4e50ef3b0e44deece9c6c98191ae20ba649b0b376a93bc724d7695ab09c1597d00821e02be6a68cb295b5ae019973 [127] = true) := chain cert_127 (by decide +kernel)
private noncomputable def cert_129 : PLift (checkIrred 128 53 6 0x281c343620ab880c94626ba4acb86f62ab910651004cf8277d431250e8258ac5dbd0b174a4d6d7cc3ade8d965a527698ca684f99ba8aa1d71112c431c09302530b308b47b1753c270ecb5a96e8d6d2849531f6422127ec62c274bf2ae05a5d01 [2] = true) := chain cert_128 (by decide +kernel)
private noncomputable def cert_130 : PLift (checkIrred 129 541 10 0x1273800414198565b6070d9308c77893430d5f341a6090a0684da4f89c7dc8356536201ee2392a268905bc7b026082017441da323d034e16363d580dc7f82cd872dd4030340948c310435e4c6209497c4186b8730c43744059435d9005e97f90f55d4f09d0c708e71b88f8687f4e192175e0040ff30dbe549864202f3b5c537cd91c5fa000d6424200bd3461d841e9ca0f486594ba2014651c1037dc13848640914 [3, 43] = true) := chain cert_129 (by decide +kernel)
private noncomputable def cert_131 : PLift (checkIrred 130 163 8 0x7c44164e7b50945c2c6f607e277a4e7d7b698b2f013528022650664d102e06947119632a18627129642932978b689c94525858753c717395325b476a4748832d09219d0b2f5d004736333f544a2e476249385f691b673f155d9d01111c7f2b0d331c820d5e57369557549f3e308b18686e488b9b4f9e1d54846f8000155a4a9c9783 [2, 5, 13] = true) := chain cert_130 (by decide +kernel)
private noncomputable def cert_132 : PLift (checkIrred 131 37 6 0x215853e24566ca7c579a0558466c61c748a8408026a255309c8801a48108e431e38156325b3519124164d948a0874c95421cb2d72877d31241c454e00484e81385441a2c670385c6084232d040c8553940169162c905155e3153056566600d279071a [131] = true) := chain cert_131 (by decide +kernel)
private noncomputable def cert_133 : PLift (checkIrred 132 281 9 0x17c3486c03f209bece6c3e1dad4161fd96996538ca0426a2c824712524dd61d600387a4b2c9950e6c30a5c22180e95dfcae40be8429670034b25154091da8e742a84a726095cf66681a741e2f0021e0c1d513ecec623c3a13406063187c5803239c4803431dba270ea1504c1382003a7b864359451793d5f0b089b80103c119848cda7b3b5a0405542dc47f0184d5a45498e4f0cf [2, 3, 11] = true) := chain cert_132 (by decide +kernel)
private noncomputable def cert_134 : PLift (checkIrred 133 1601 11 0x4ca7d841a75bde4ab75a3998e7e225cb5cbc709054011e444a99c1b87a63e35ae85e3be56aae726378c88d7449a47715e4f5d1791661e11a83cb2167990a0e18059b92f722fc5d18602dc66156460b437a803d979389ac7fb9e3453c9de04d9b20f28ecc45b50dddd0fa20384dfed8e0b52a69494d76356d5ac12c7812c8e9d040acf81abe4bd07c593a0d8f1856628f40e0b09734ed38f1989ba102c38961a2b14175d6f04610707a8eed6571b4f56f0a4aceb90aa946 [7, 19] = true) := chain cert_133 (by decide +kernel)
private noncomputable def cert_135 : PLift (checkIrred 134 1193 11 0x15e39087836626178769078b8843122e199439f5689ddec315264478e41c95f51be0db0d3da16c999ca300ced28a706be52c161980ca170f89fc840858c321b27c06a110c0328c0e2f96724e67d83b8a616a1165c815b21ac9d02914a26133311920bbddd3b9612cb2052dd38a9cdd0a635248693f2e0516c60b148e190328de374628ff0303036ea6c151379150b08c839d10a7d4a89cb90c024f31607c2f55183b1618999cdabd53c97cf5a8b4a80c1252cc0649c0228e3 [2, 67] = true) := chain cert_134 (by decide +kernel)
private noncomputable def cert_136 : PLift (checkIrred 135 647 10 0x1ee44cd1741477d64a2dd140264632895058835ba8606a050ac881f1b5790d08f11a2ec348995ea1a81838224900a27e724c5682c63b01a4a092600ce0c980e7766274107d5e89275e7851a6b715e7584c1288776d09c7a47e2b51c989d4221dd6f53920d7e178a59e232841bd84de0476247111b9516678c3a7ca35544ec31628021ea389af744ad6a84a3e5438957403064281d3a11f50fdf21905849238258b656e653880d72635 [3, 5] = true) := chain cert_135 (by decide +kernel)
private noncomputable def cert_137 : PLift (checkIrred 136 349 9 0x9080214e81b0fa5ad83485892800d9b9794e6c2ddde5f1411c0edb3648562da2394900f82598052477db7526a098324c2f989b418f2b2212d00f83d89e8a1b8cb4def395c0d57e4e46d058e5928d54707f19b95be6232c3c5eda23be1124aa924e848e1d22e40d8ad85d240734808609d74c659f00a73d4c7046515406692208d0818180752b5ba130d2e65a81a060c25b05cf2dd2fc7a2f58 [2, 17] = true) := chain cert_136 (by decide +kernel)
private noncomputable def cert_138 : PLift (checkIrred 137 109 7 0x22cea9e909b55eb16c9ef0532eae1eb08875f1e88a5d862ce03b2b432e687514639b18846288a4e2b68b1c0653116435a236be188648c9d2be7e0078b3341ac5ce06ee31226e541c59415974411e8fad3512b665c13f2d43cd1175470c5671ac21102ccb29b12baa9a6236f2aaba4ad4d78da96c64012a64 [137] = true) := chain cert_137 (by decide +kernel)
private noncomputable def cert_139 : PLift (checkIrred 138 257 9 0x12ad152b4bedb64a1192e407b08740a2fc0168f115a617afe029f1ac352830c84e26b24064a6192240c393ab5dc2857086170653d3895091352d1c62060891ba6a7c028c8c24684dda2c1494d960e3415cb60b34995264216b4dbe15010d0b8e740ac5a627123100ae623b6c46f47189970af4115044166505858a70a0f8f8b27196cf20f3d3b4586a7b3a0e09909a3d76523d1e86a2c38239b472 [2, 3, 23] = true) := chain cert_138 (by decide +kernel)
private noncomputable def cert_140 : PLift (checkIrred 139 103 7 0xe1ee522756111d7b331b396cb5a52479a793552043088c19872f5345741a8b3231952499ba380e451c2294e6386a2a255a91c382488bad64dea13a09e7045849d298f444b62c3065b737e39b4864815cc70c30b22d09e7b115dbbd704b740c2ce65d72b5e9e02cdb9285e544461844aaaa0530d7efc4c49b2b1 [139] = true) := chain cert_139 (by decide +kernel)
private noncomputable def cert_141 : PLift (checkIrred 140 619 10 0x319e201c411b253651974213d040224403c42a6a388b006cce2ea523bc962ee4437c7e5684438250269b721d6766152069c57ade42c9165f50b295fe8c124670b495475738d8966444d96d3c96488950215c303c9a240275203903c9b024df3f4b08b1760f01d50cd776099591997324e56c158dc2b6fcd8364356a86b3bd7d14557221f61254a5c169454c18d4e57ee35438ad7f9cb628e259e083426a178e789c8d0817447a451543f552221150c [2, 5, 7] = true) := chain cert_140 (by decide +kernel)
private noncomputable def cert_142 : PLift (checkIrred 141 421 9 0xdb0ed18b31abf14e9a014801715a2b52aa24b02112f0a39434b5c6d0b2dfa305a255cc86d90518cb144b3b1181342d35f091bcc056d2d42b0bccd2f7c997319e0a945b47cb8a85f47308484121359d66283d6fb2cbb5035dd04725bbcc1fb9f5ece61cb31d2c177053acd0b81859b40d3206ec82dc2a70bc6bed8a7aab0b8fbe9f86b3ea4161cc55a72a47187b40a99f8574050603b92141509006c3ce573 [3, 47] = true) := chain cert_141 (by decide +kernel)
private noncomputable def cert_143 : PLift (checkIrred 142 1733 11 0x14a8215e276120d6c6ccbd979b8c9f7412368a64a5432acc63540026b3b24494925e10e6b42c1efdf9500c96048810df5c0e98cfd202dd8d84732d41845b018fa3a690865b7546847dd8b1a6a56dae855d0d9ebae0b469b4b0645d0b412e85b1a8471c651be9fe9e57987f60219c6a10847288172c6416ef5988ac89d847cdeea8afee3e3d9544d0aca365d276696a67472868634a5ac50b2e057251d5c65f84ba929f93bab963f6ed8b677a221ae6c2bb3443bb68c5496e1670bf3d405c661dd438ed [2, 71] = true) := chain cert_142 (by decide +kernel)
private noncomputable def cert_144 : PLift (checkIrred 143 2969 12 0x2b70993b48908f55bf56e31766f6c7b2e31eb11ae521c24a00f8fc4488b355f5018bd4483a2b8b171100a784e8b750451736c523d427325107128b173995f548430192b39726b2b9241921a0b23050775fa985ce91d40476f72f81d3719ec20e2b0912519a08a5e4355808eca1a51333a9fa0c400b84f79054992486b7c28599f864e2ad19b7c3112b7f6e08840a9ad64c241d3137baa9910450d7cc00089fada67d68b4bbb451765e535d1cf4624f6069a62b623077d80514f955d56c3fd6648634e86fc1c05a3544a6831e9aa3e340b91d7bc684809 [11, 13] = true) := chain cert_143 (by decide +kernel)
private noncomputable def cert_145 : PLift (checkIrred 144 131 8 0x2b59652e694c594a3a712534106948432635494071130d154c123a7965221e564e0f4312692a1b2b247d0f3c46503c3a5f7724483f1f5b1134732d271c31065c1623541e7e1c463a3c613e5270280270762a002a0f3d545e1c6b29026211085a49154d18064254260b4c761f302b15116f2717180a0503307763244703674b003a677930351b7d5e805e540a6b074040 [2, 3] = true) := chain cert_144 (by decide +kernel)
private noncomputable def cert_146 : PLift (checkIrred 145 89 7 0x506af06c7a2750c80a3853718d59001810c9d1a9de8cad52a5348104088f065b5128d73d654a12e6830b1d92b1e562cd92b32ee648ba8ed0c93ea299e04fd10e5af899f98f04a562f428242de8ab3b1e73a2b1ab4d2ac515466f69caac39a9210f4db7755d003603c39e3751225986c0aa98822912a360af2cd5e5804dc9cd [5, 29] = true) := chain cert_145 (by decide +kernel)
private noncomputable def cert_147 : PLift (checkIrred 146 499 9 0x2517e39223598de7c221b4d8535cb5966ed538730313353f2515cbbcf6acb302045f544605782b1974ead0958c3b388a56ba8fae5c292666dec28d96a635569ce100f1597df292dab3bdab46d0b4a5a296df2a0a2ce52f0cc53003cc96ae152b263f4242a87009e5d51dafb793ce4f508de3002655ac92a1638380e1583f5d9cea01f375dfe684cd56c539eae21f1d04deccf6f21d5a025959360d29b582fc8cf42f3b8d6 [2, 73] = true) := chain cert_146 (by decide +kernel)
private noncomputable def cert_148 : PLift (checkIrred 147 1987 11 0xc27643d8bdcc6c02c3ad81095cc7ba712090750dbd82d8445dc2d89176592e4bb6d4903c896fb94ebc539c0c1c84d685c4f51c58c3bb3b5f37d5b2f6f81a71dff8fe6b87b2ed73003f92e950447173d10eb6108688436e4c859d759d11401f0df6c0328dee3ba55d86404d3b73992bd11ec67d0ef966c40eda611c2262822e0c9d0c9c76bc5408347b72a1e67257ee89e8ba5dac8ef03b68454498641a7ca254fa1e9bdc0b57739f4c36f298a1cdc4a5d6efb25500328c8e79d85d86efe3c536bb6fc821e1e611e6d09c [3, 7] = true) := chain cert_147 (by decide +kernel)
private noncomputable def cert_149 : PLift (checkIrred 148 2789 12 0xa13a6e1962a59323c790d2831bd2194412e582a646908a4262902e26058280e5c89d41805440650fa6765bf6a076626e6e906d07da436675ec1d96a82ce2443ee5a431246a29f8f0053518270365a503797fe01949f6c436e6c22665833e84b63d36e665a6e067f98b07158c36c4cb91fa5209c0400ad789304abf3072223d19277a04b1a2f52c96f8239b892c2587bf38f49038242c1b382a2cfa4297854e7713411b33732fe46e3a40873748ac9a46079ff56441d4c95ce9f38547bb01f6973c3320acf05489272b4f978608d43dacf02854a2d32d3a3b3780442f799b [2, 37] = true) := chain cert_148 (by decide +kernel)
private noncomputable def cert_150 : PLift (checkIrred 149 179 8 0x950ea10c716299335b9a94560e2361381f319866a91fa3769b138e786686161986489f11013c7218a717aa2b9f2a0e0b7da76832744a26a53226971a14090e905d7f592b73438e7e5005a3236c6f44b0141a4c74038441369a23090b127c21039b8d31264b0e777f411722952a518e33392676a13e59614890459b325b6553655a1f60ab81364e51ad2849049263ac77589aad7182 [149] = true) := chain cert_149 (by decide +kernel)
private noncomputable def cert_151 : PLift (checkIrred 150 479 9 0x221a50b71d801ea52693515bcba8ee2be231f1a082869dd1b46c37ee0ac01eb6b98c6c0534fcd5e1bf18f0044b037b31fb090e9e02a83b99c12ef580544af32479ad6d569e995e5f05b6b2bb4e984bde5f920702eb218d481ae2d4e3eb53299890d5d94130e52f5c98decb0db1ea2da7532d82560826315c7bf35fcc7e4c87643ce5ea10458a9ab65a5cb20a5b5ca514d51397cf4a2754ef43722e23fb4565a4c9825f00dc293db1c3 [2, 3, 5] = true) := chain cert_150 (by decide +kernel)
private noncomputable def cert_152 : PLift (checkIrred 151 743 10 0x2bf2c2265e5fa122336311b359a41d9ab578fab7232958a273c097d20a74979004e812a825e11d0e2928ccb622e235b80cb1c24ac66942c6d0321257e7c578ac6288311802680b39d95011138a116c8e94e4b0303dce98de83a15ba80ca01d5732f5a21c907222c962d8315063799f0540b5639be238b9466a34e6ae6096e416cb2f107b868454e941d004b492d98cf53ce44b0a5b411e0af11f53a2f206c20ada09c5151fc96262cc7d29b6123fa3c675d4a487d626bcdd0d5729be9e [151] = true) := chain cert_151 (by decide +kernel)
private noncomputable def cert_153 : PLift (checkIrred 152 2309 12 0x4914dd4ea7eb73c5022213022ba60f3e63a56f322f5e534926310e84b3ed6d43dd49b82034979072a0763f67458c364a5453734b265a41f7017823cb6598722476631e67c763566770a86b8ed0d818947f0dd66f0923930c367a3af0be3ee1bd06353b4e407f80d1f56818c208c8691bb01c49d51681a5be3df24c0370198480a65f24e03347968ed1184178a43b64166ec2362f57ff10168a8d343956c0c746a0a030b43e6360450246e009029047f50823502d48a2447f00ed89014237e48e54827648e33390480769057a1cb7a62cf29e3d049012453089568a7953d63d13b56f20a4 [2, 19] = true) := chain cert_152 (by decide +kernel)
private noncomputable def cert_154 : PLift (checkIrred 153 431 9 0x175710ba0504972b2b2ad32832ec3e08c6d210c0ade7229f4f20e7c961b5135822bb6255a6d1f0e9cb78ad5f8222d392c1577517978872462066f63600d357ca327e61950975cad75a8d739c379b68a60f1a3c3271a7153c3558730a59088b028e6516b6a09a21cd5228b554e2cba4bd36fd2ac299e71d085b280c3de12ca8db68874d2ed304f1383b1e06806d8edd2c85c79aaef56f6417d5e127614656e294dc1395c2d04b41438561a8da6 [3, 17] = true) := chain cert_153 (by decide +kernel)
private noncomputable def cert_155 : PLift (checkIrred 154 277 9 0x1e42a280ccd0247f35e28af203e457107c829debf1fa19721a6f26506636239c3cb81ea58629a86a5212b7360bc68ba89a589eef083953c4b381091011891781acf461082e0a741f114e8059f8a8b834a8462a967a38125b2934c28a719854df0d0e00c3afc1a445f0013a825c62613af5145a0d0a9606617a8cde5c4eb59ae5f5e8a1224b542d088c95b0887e60521c214ef57b746689258b85011623215e8e2aafd1cee779413e7583360e005 [2, 7, 11] = true) := chain cert_154 (by decide +kernel)
private noncomputable def cert_156 : PLift (checkIrred 155 73 7 0x6c53b3ca9a135d08f0b26f83356209c3d663609f4c49db628206405c107c6400510162a8097321559675203373ad569a24e23b764fa117324d21b4ca939e68a11822458a3860f1e3f2e44aaf161523958b643948dc7b9791991c5ab979f541820d0505e1e8e94a2372f4a993115c9b1d212205645a1c54c12b70c10bc33a4c73468d620e82f0705 [5, 31] = true) := chain cert_155 (by decide +kernel)
private noncomputable def cert_157 : PLift (checkIrred 156 347 9 0x38c9da63169acdc44e6e89e2a552bc9cb69f6218a1a7980ad89e191e9dc271c75b5858b29bc3d06c6528e210e96a0ae5ea79a0cdb2fe1535a4a7c6b03278b86dcecc0006542a7cd68da8694516c0145f443c9303e438255e6f547743e6ab695d394b1c1424ccc4f54a24123a7f44296cf9546490e976b6daada322442f2f673c1747b5cc19a4e9633a1f66d85b64de63070e498db672b5f31b3bb4dfe5e13a9d529a1090466e76ea52985f1b4e5489c [2, 3, 13] = true) := chain cert_156 (by decide +kernel)
private noncomputable def cert_158 : PLift (checkIrred 157 269 9 0xb9353789c450688cf07416bc2061a079a8c6d13e2790e0c6204112223b2c1363a2d160caab5341490a57e3d0cad674b599698112ec98e13ca98b48d61be9e27f5436474c75c849dc7433a7c16224f83d62ce720208a35033e8828910285bcec7fbd9a8eb66ad9e70017b1c14ad6c08c7c7d1996487041c3b4324a043b9fef932ae092a444bc561026a149b0f558949165f61ba100cc4496c08fc13c1d70ec552193aca4aa760e4f0b40106b6112620ec1 [157] = true) := chain cert_157 (by decide +kernel)
private noncomputable def cert_159 : PLift (checkIrred 158 131 8 0x2646e601f465053414b67603d28086c74316e3461325a7740687a06372d4127617c7f6744420e06446841706b5b40654b11252c0343627170377c03284661586c111f576e0a48336b4738315a73167a6f66631e4c146e30527f54300424703b603a3c6e7b7b2f0d683c734d71086d5203471917170b2d280a670a16165a123d507b2c6f1e3f5671025c4a17151b7b5b72126f1f2c743a632662590f335c [2, 79] = true) := chain cert_158 (by decide +kernel)
private noncomputable def cert_160 : PLift (checkIrred 159 13 4 0x980ca32bb2686987994339816b4b7223268031acca10654a591b4716cc1917b49741346b17376335614236c3756c84953070185305669aab2503021450670618ac39123b065b149a2c769c74689b173 [3, 53] = true) := chain cert_159 (by decide +kernel)
private noncomputable def cert_161 : PLift (checkIrred 160 157 8 0x5a4e11584c7f222c677539121e3597993c39900989330e897d2f504a2e95704d018a5f001d2080464d7d901a4f931a4e870e4a2e588c0b2f937217948a067f2a5b8c1a0555705a280a738321096c49664080936d833b2e003e0b27412b1c704e3799245c1c55534e0814215b16810d4e66606f1944446e863a7e0e05681f953882074d6e29672d9a1339093b18072f1f3358463f3f861d706974468d93467b35 [2, 5] = true) := chain cert_160 (by decide +kernel)
private noncomputable def cert_162 : PLift (checkIrred 161 1873 11 0x2a1e3109c0765d82e7a5e0143b4606c3b2cf50d76e45c7d31339e0b24d32abf6b163fc5b1b1fe0402d8536b5cd99a7c16a81fc8811012d58195e23a808a06289c05b6a97d5626e2a24b5232e40d5d8d1109246847fcea57b154912e334a38903ae99cbab7cf2270abaa05e9a329365164bb6749c75382ec1b12ecacc00f4c47de5da1239bd97dc750baec82327a343204d9ab6a33075d30c2447c242934c9409cf14184120d23abb24d6dc1669ce2d882179c574c2b67c25ea3501de980cf9f14bb5e30738d658a4eee648ba088544288b9f5688c7ab75b30d518e97256 [7, 23] = true) := chain cert_161 (by decide +kernel)
private noncomputable def cert_163 : PLift (checkIrred 162 5233 13 0x924db3ff047805219a203444d02422f35f99859c868e470b66932a1097a52ce4060b3b8ad96c9334b06002455a7222c4399ce767f8718744065c060d8c02eaac8f94567a233ed87721f4953ab945946644ea2f617b09f016ecddcbcceeb65b278d4ed191915a2567541716221e99e4ebe203f2c64cdcc3835300f1a58780193b990b6618e96d91d19c0cec4ad47965fafd3435c1cdf5ee823038988bd718d6d3b1846044b63552061add2c963422c0ab6434930be99fc8d897f042d9a7698b1954789b65079332ac540e61aa030b23027235455b87861bc4ad8d1458d32ade169cb90db3aa5b665046d3c10117b2a954814e291bc9384336d6f5a7823a0a141e475b4dcd2489b [2, 3] = true) := chain cert_162 (by decide +kernel)
private noncomputable def cert_164 : PLift (checkIrred 163 131 8 0x76162827543b517c624a5e27130f110612263722613f4c4c0f656e39661f501b2e4a484180785463337e602a465b5d751a7109631b2403201520796760260112182c2f0a6b4e715502521f6f2a6e08731568366f3f7d6f536f42472202450544273a71603004214441124a3e266d62055e202c095111703b79606444117f322b1d5e121e7d75114d111e7b6e5022741b1e3e5f7b494a17653b6c7071537a0b464a1627 [163] = true) := chain cert_163 (by decide +kernel)
private noncomputable def cert_165 : PLift (checkIrred 164 613 10 0x6dc4a20e12905a413d985c96a7b08b6ea3a0f94154ce836ca5169e68123f2ed9c3d0ed7fa014d0304642904dfe7291848df59911b155bb8c4fb7197f43a01611d50d13161c974f1247c8aa55454788483f0db2e04c5b4497b092431f47d911270d7388fd2f21b0c9051020d4b98c87c4b545fe5820336e17159e454a544a81a4c0d0734b78a84f44a4a08d284964d64dd3325725ae37048be891536190d204cf6c4918dcab51a3b0b86e316112908e3ec091582315c88801bf335890c82e2f1658ad2a4195c27564924f94a88b [2, 41] = true) := chain cert_164 (by decide +kernel)
private noncomputable def cert_166 : PLift (checkIrred 165 3943 12 0xb3048cf250e5f4017bea03d507a159c5a49edd01e858e16f958c8caf11d8021848826c1e4c63b8da92e1f44534990bfcd891b9714a557ec6bd94b0b9beb46c68fb392202eb91663c44b9d4215e465713cdc78e627c758c49bee7455674ed781c36933fa0b3c23b087521682151e0ac14d79730315d3ac03890fddf581ca91d6ccc566bf0501ee8e9b445545351a350bc58b676d3a8995ab9d0c6bc5096a1be251dae25809e40c7957f2a9456bcb1721993b5b0a46153ab9591069f896ee2d02993e1e36547bf942ea7078d15801eacdb9ba86d609b99ea4e2ddcf42815a63087773e8144715d80d447f74fee87343695c522d12f054d012 [3, 5, 11] = true) := chain cert_165 (by decide +kernel)
private noncomputable def cert_167 : PLift (checkIrred 166 751 10 0xa086b8dc244b5557e948406a6448fdb2d30270f47da90232722808986d42a88b24708d434be00aad99c852d9612b11ab3d4f8cac6548ad3a13892046655515cd3aacc1b6116d5f109596d9af12a712096c88956829a3cd6ac19c7a484af07e9b205a1608581d7a92384bdc7a323c5094a6d23421ae76ae31a1248b4def729eb1380b5daa8481d20384caa07c4b0fe18dfd1ec9a5fdd79ea6c5a91c768a43e5812ed4f36dbf47c3b8985a57d4c82666946eb466856b25aa112d678889ea559e11376c380ee95838aa2a01c00c93a92d1 [2, 83] = true) := chain cert_166 (by decide +kernel)
private noncomputable def cert_168 : PLift (checkIrred 167 2411 12 0x8de60819114b33b92545750f3514273d95661b861826036049e6a62f553b80a5695dc7ef33e25918995a89b2c01784ec1740ad0581b610542716370d3631a56cb83713081e51e41212330426d29691f1d911360f8101ee6d931b22d76a2311a239d07a6a18c65e877794045f29a02048c52713c7260f82cb42732d4b20291d58721572ca17f0d579a0053104e424f72947e4741e31c77b81c86752a48f51a120b5bf1871895de7bc68c1687c40fa4157f36c860e6a75660a07e06101078e36da6cd78757328a10848413e5bf41a61c11073672e67309b6b12642d50cc60a9563235080e758f0cf37360a0220bb0e53a52f83450cb14b1c15bb323 [167] = true) := chain cert_167 (by decide +kernel)
private noncomputable def cert_169 : PLift (checkIrred 168 1987 11 0x4d3bfeeb4ba7c195c3e74e49cfcef5745aa34c7a3de53445a8b7d117733d463754765d131ba41ebd105bb0b2b7c7400d8f80afa9aeb1cf2e493f0d992cdf759e112e94b7ecafe18b294dba8c89ebaf0794afe7742f04240b5704e05385cdb82cc015d3a60169f5c0482196d4be4f1683ae0c8016f0ce235e6c41cc74790aec37849a96a3865a11772f7b5c05f814ddb3cde1d0102b45c4c7570307a050a447203f603af29be6ab667aee38e727f9deb5792382532564e3186a363342889df6a78edf575d19150f11c11bb652511a1ec9670781361960537cd9da211aa4872bbec06a2a92318680 [2, 3, 7] = true) := chain cert_168 (by decide +kernel)
private noncomputable def cert_170 : PLift (checkIrred 169 1481 11 0x4312c83b01ea7352a4e547141a394665446f900050362692d832e412484a066d3b3c67490948e8d90b631259208224c49324135fac1976b8b528d9c28cdf28ed32580eb61a2222e2fe30eeddac2690a72da069a96b737c064bb7142fdb51cd347152d457b8a3278360c60db3305c962926e856d4c3486bf220aca824cd2a647b112d6d8cc211fd33023441371230e402911d2604ab9da1a2fd6700044293c8abb083e2e15f36b04c26594be854d386529dc09a4e479bd73309b8450b48d057e95b49248d3c4dd6e822a364a5422e528088307ac69da130fc9bb4c297cfb9a0ce2331bb97a32e6daef [13] = true) := chain cert_169 (by decide +kernel)
private noncomputable def cert_171 : PLift (checkIrred 170 1117 11 0x61aa25867a9dab760b4d490740c78aa8852c12530ab0daae184a5711fada55c048729367ee3d9c4b8a4ae76e29b5c26502ce2b163800750ab2e44c3d4b73b90aa089162834fd0b9a836f056f18d4296744a61dbbfc3f2804df2c234c281b9c3f0ed118e80a04ca35d37a642d304c45a9d3a09950300650ab4868bf387c6240d00a2ca8cc1c96a55e8bc5bb32194d81611eb3f02dd8bb9513c188b80033aa0a16232a1b2032251097a65e6088a7605035e5845084c05b7451454e348bc221f5071f1a797ba2144e9724845400a3062770ad32b4d4070fc1ab90086669ec0b22f046d771ec7f0ba845306 [2, 5, 17] = true) := chain cert_170 (by decide +kernel)
private noncomputable def cert_172 : PLift (checkIrred 171 3331 12 0xcae7143fe6702aa2dba21c674b86cbb49138999b9469f469563a8e93a8c186ebe957178e0909609c23b10427c4a24657125cccc69653ccb7617e8c2ba10a1d67641e79b2b8a930b301e805661c5440b85b05c4cb56c6fab18b9f4f8080c797f935951863520ab37c3e4ba24f6893ba321b498da86c8cf56d3011dd3a0b940cb012819853bee4048b324b8b552db994c75f25cc9efcdd4ed637a976a89af7c8c9e2716f629523bc11b471599aa8a357b47c7ec0e5a37afa2f346b682960c8c0bb76d17f7fe76ac1b5caba3a2d50fb577a699ea898a88533f019190d662c006f920d4f91962df6d0ac04a78748e3452741b7178a3de520c0db7dac795f6403408ce [3, 19] = true) := chain cert_171 (by decide +kernel)
private noncomputable def cert_173 : PLift (checkIrred 172 89 7 0x504e2b4166da8d8a8191099094a453442cb3c89522914aa3a10d8fa174f679e691648e3805d246430b8f9e3c019467174e4cc5a50af4910598494ae3510b031e3931950fc8b49aea4c61c818bd0c6db3c240eb43a022415872e152805e01048e494c14544cd8e29dbc52149036efd2102a4829a8cf854c1030f84814079c0c7d0cbae9e7578c2022330654119c84257471919b92e6614 [2, 43] = true) := chain cert_172 (by decide +kernel)
private noncomputable def cert_174 : PLift (checkIrred 173 719 10 0x527ed330a5cf5d12a37a478b1b48c064052097068ba4cb507a0c1bce5818dbb1a64318fd7811e5d5ee1184b1d95366481900a7608cf9460c7bacb97c47829b7870690b2644ace89158b94dae5e8bd78808882310fc61031ec0293968d9a6812ba9a3a35459628d56fd4003c394b53131e076d59b065d40f04186e0718a4b92e1637225ac1a17b5c482c5a76e327c80d742b7acc668029f0f1985a486a0c30034143a9001449f7829023d74a7e9549ebb2ba656deafa6942a811f41180a7c0b1e54f1dc1f73cc0814ef7b0ff1cc68aec0931a2267abe39d79 [173] = true) := chain cert_173 (by decide +kernel)
private noncomputable def cert_175 : PLift (checkIrred 174 263 9 0x8c4267248d0db3a8dc9a1e77044f417602486ec904245362d2cb75b40a6d38c19055d0d0ba7d52890f8c26d9c9009d05b04baa82d87cec727fb04722640b793a0c7e2154c4b1117c8a971006c74a61109cd8e719a2994d468411884504a95aaae1e2bd961d2b9a84cea668edf6a0552798cb981b59b2e071844367e039a1eefb819b136a811b781302242f110705e1b5d82e4e2e95ac22e84c9c0f6dab942214a314ed013f401563517380483a13b9042a62d98092f201bd9a8b42530d887f149990a25 [2, 3, 29] = true) := chain cert_174 (by decide +kernel)
private noncomputable def cert_176 : PLift (checkIrred 175 127 7 0xe504ca2d08eee595e1882728a72730d53ef573334a1aec23e830954dd67217f3f6ef8e4718f61a25ece43b0b61b10a92479cc3b123a1d40856e2f00c06e3649e9b590cc74aa92eff0b8cb6ba5b0ac932841d3d1b30aaf26bb83a4daa757cdb2ecebcf8f19ea2984cea4ba8945bd99a16ad35faebc133e48075162ba9b70f9c208fc0ecac5c6e50278594420bb6518704b8beab0a3d9b5ced93 [5, 7] = true) := chain cert_175 (by decide +kernel)
private noncomputable def cert_177 : PLift (checkIrred 176 4483 13 0x7c18a8d9fe4f93f61c20460b1403c229e2b4de05ea9538f42377696033067c38848737b431024f2db11d4ff90a55d381e4e1aa4e5d4400219c14e0a19a6d68a0183a13521e9306a4269ba20ece9102818bdd9a4aa0b0a6f9ada34e54f2d983b0be21d411512069c909ec17cef09c46722e0db7268e13cbf2da9467142502e868cca84b734659f6ac280c17a931a3a00ddbf3cc6a34f462a36dfd0c232d842bce528884d215f8a96409664177037041708d9cc8ccc55a5c3b4d009f0fd35d9c8db7ace081705506e62c579038ac32c9ca4cda64d6d457e74221f16b64e04b9270941aaff8a83c71ec01fe2b70c95636afe27b248c7310ba4033c4494ea3229c9cad67c01b5940e18624de91ef04a546a6086cc817e1ae9743d389619aad7f [2, 11] = true) := chain cert_176 (by decide +kernel)
private noncomputable def cert_178 : PLift (checkIrred 177 199 8 0x6ac689a505709d35b498360f95026209193266960d1a649c3e4f8e39a0364d83205e507975716a504dc05610154926bac10a5744ab0c629e6d9522ac0f7412aa4d6f529f7a92696c867d23268a63654b702d23408f2c01676d051493c0166a0f7528af295079ba5ba78c86b42f1a857b4b657b653f1f431b8819063f3828bd0d2e341e66000e41ab1141737b4e417292645a9b71913e6b6a3d2f841cb71b36a843829d201a0b33362763a063228aab9a24 [3, 59] = true) := chain cert_177 (by decide +kernel)
private noncomputable def cert_179 : PLift (checkIrred 178 1307 11 0x5331e66a92c300904000a1661764e5148b595e10c660a6bff1609e19d24a1e4e30b648121ee2dfb44c4f06b0134c80cb2107d0c821d270d546e6feeb1dc2a61b80e8341b4396548ecb5a5511da6c1df48a1ac039bf2d68927919287666d3703866cb6a74cb154f2ee0598a5ec5918e8cf4042161cc0716670e51c1f4d60a8bacf044a870f3ad7018095a150d31612e8cc9712862e3c9f600e9721822f794b86672301fd28606969976f88ddcc6966b31ad8dd5ce3acdc22e70276cac3805b2db8feb121809995e07444e73a8d3939808a49ab266684de5d2005405867f13e961100103ce2ea1c00d8e69e8210333cb676aedde947 [2, 89] = true) := chain cert_178 (by decide +kernel)
private noncomputable def cert_180 : PLift (checkIrred 179 61 6 0x1721c172ec8dea8c434bf158af94855156ce6859b18ac22ee3633a893c3834eb3217da73b38da29311d0454d34d895f0eeadcd410c32f7cc224d7d9a110fae10ab52b32ab48bcce1d2cc7f3bf3ae95babe2a9e74a2b8713b8c37db59a62bdac9b31131c98b68a43f92b2d9f641a8e437407680cbaddda97a34cc9817e55903b84a1cde0648950 [179] = true) := chain cert_179 (by decide +kernel)
private noncomputable def cert_181 : PLift (checkIrred 180 5939 13 0x9791c467be0749140495de036db0300de21639a3c2b92267244044152d82a4029078b00c4e013b5a2ca3879ec07295397dd224ef17686912c5417768285d9df345a5cd16629f5fe5e6944224ea4220032d07d66c16b25268436cca053009629620b80a0674e1528c71b2d78e87509259bff22813dc2bf8b20aa02d58e70d499401e728105ad582f9413436d80126422b5a1e10f818280328b4650ecd9a0c516d711b7a8a818a1371ad5ef55c6e3915d8529a329f96066dcc5e618ace845cc9bcf7e13013054b2aa640700d1f3d038c8848a4b694d227247f22bdd8eb451324c04468793846ae6e316847a6b4af65f231cb5ecdca918dc2a9d413ca20eb398abd0099af34a761facde33312c303458642bb17e0fce03cfe594710a8bb4ae18b9a848bcac85 [2, 3, 5] = true) := chain cert_180 (by decide +kernel)
private noncomputable def cert_182 : PLift (checkIrred 181 163 8 0x964f694f264e443ca0976a391e9a30059d8b921c5b5f027c7a9d0a81479aa08052489d86381a859d6c78028103090a99099495782f3c94829a0a802f9073920e937e7d9c2813305565036d10003e756c703d46657e67557d8765157e93649c34190e5d3f7b176c6b0e3d557fa108970c6d18907763565769988f06476a3ca20a315312a08699406004a15329846438133e35785f910c399e2d2486764f4b9543077d1c71a0946e21816c99328482683b1b94a1259d [181] = true) := chain cert_181 (by decide +kernel)
private noncomputable def cert_183 : PLift (checkIrred 182 797 10 0x8052c34519c6940140f93f6ca7064a7581553162784f51581860d0013c9cb7c36aba51bfd2c3c64caadfa5c2017616820587185a0955634722cbf8aca18100659596aa447dfab0d5f8747b8c29c9f17f8fd338248a7128479569c71456f579619e1156b84de1543478b10e762e1bbccd97a24f982537208106419795c9c22c00f024a830c656f44b42c8c4520d98f96441525538d4f936eab4d4708409310aa161ed16d62ba2a540a1c74b89782b1b48b06430e7b42aa22501048ea8363a04548710c3a85343e8ca59c6f2a6daacd6ba1ed9630ef549da491ebb430152cf87051031127 [2, 7, 13] = true) := chain cert_182 (by decide +kernel)
private noncomputable def cert_184 : PLift (checkIrred 183 1973 11 0x1afc0ae2240eba30fbb842fb7f37c2c19400b67eeaa23bb001f299abb03014c3cdf5c8c6be15d9ad27f2b0ae8d05ee81dd92896e483a96bd5b2502cf303a60f2bf256b9977e77ede0b6c8d964109a8de9ff9600dc1c0471e94e4209a7a44e8c1f2a5126feb40d0e6c29b740554548de51c0f979f2c2b273596b105df29a3c8088c4f9459e8c131a4c64552f353a549016f2cdb22c29eb272ff90fe2844a6355d3abcc798679d6c813a4674cb7c9c46d05cb82d6252d1744361cde925a50fa5e13edc175d3c751adeb1e0706e8d6096c909f24c40230f5618dab0e197eb066ebdd984ac33188173594d4c42e4ccab3c674ab39346f83fb838d60b03d2 [3, 61] = true) := chain cert_183 (by decide +kernel)
private noncomputable def cert_185 : PLift (checkIrred 184 751 10 0x6b5ffb3cb62a86a84d30a8cf73fe7f8bdcb6b1133f6654e295a1475ad43950ca377db61c15a0f80aafd0fabdaf3ac164806e31593502453d6812a49f48d056427d4f013381db1c9e6474696c81f5f2973e21eb44170da4726064aa6d62e8fbbba2906e940ba87028c8039b99c020298726264362484b6e211f0ab056750299e0699b50e66811304d58a3c8a778492a2ade65ee69692230a0c97e624160e5aa0fb14f83d8d59640841a729746d77521a3e31704237f5e00c4079553e5a2662ee9e4eed32292988695234930a4bfacd140b9320997347de3315dc38e346fda94367e025a58a8af [2, 23] = true) := chain cert_184 (by decide +kernel)
private noncomputable def cert_186 : PLift (checkIrred 185 3217 12 0xa9a09ca478a36898b328b47667144013335b38bacd3ed09955820203191510d0e92db3df5ef5aa3e2bac28f757316beba8f3bd4ea1a6b4a6b193f538470bd090e3e0b5f29f47d99e1100a23f0ab998a77b1b773b13db490fd9bf2d4b568aab1fa0925c9f5660a767c31513a12a246120e7508c47558c6ad626324da6353872e2c59589507929f107f6256b667c0d325e2d25fbc1591a7577ec5aea4a38daf73286b45399fa45432927d0f23063d27bca5f1b20256789ae9328c867c3c7ba08f8799a4780c2736fac040d658610905c61bb73aeac0650ba7263572c4afa2b72643b56166fa16a6c6c4b4844d27a6e6b9c4f49b8490464a3f2206a800e39e3479836ef6fa0ee89891553a46eb2817085849eba7c398d9 [5, 37] = true) := chain cert_185 (by decide +kernel)
private noncomputable def cert_187 : PLift (checkIrred 186 71 7 0x17c44821bb4481cfb4385db3d8b01d4150d9a428c7589b04321c1660d4c048647a74aa551f360c4bd845a282864e0c66229da4226da3d84a88b93cfda021d01f986c3cec218e5a3938dd01856d1ec07eed7284835c03826d6ac265cc8b6c2ccb6567058a2eec1aa664528f4c895ba06d059232052010a0ddb30a9848c070c4417aed7c13a40a9854fd1230ae86327a143b026d433572104ba2d018ac84fcdb05c6c91c [2, 3, 31] = true) := chain cert_186 (by decide +kernel)
private noncomputable def cert_188 : PLift (checkIrred 187 191 8 0x337296303f96870e242989603d624b26b716299f350b780bb2441c132ab60e785f00395889ac6f89890224674f175f5a8e01044418629a45766a335e052b0d36407386148b3d61aa60ad5db261a84ca6944456413285b05a82a664aa906e5b5caf3858ae1f2547ad2979192e4eb1658809a2862325076983781d96a6823c6e163a662da57991237a336548733703bc5c3978b603a26276ba4e2a2d6a4da1582c895028a3bd2b7f19b8838b4e45685b045b7d9c6c8c35862e9e584a [11, 17] = true) := chain cert_187 (by decide +kernel)
private noncomputable def cert_189 : PLift (checkIrred 188 2309 12 0x20f5008960be8706fc2495998ba60f5a632d4a226e4f82d98748d40652336068ae0737d916235a5a96693e76ce3754e540658e2506287a77874a20d13ea6893917ab76c4568d885887d58c33a85b5635b780f4eb8f60b988a1024de09d3fe01f4157f91303313673ae46183c7d06093d73fa77c12a2cc5a44712ce5da3c756e2d08d51704676656be2937277fa0ef86943e55875a2380a919a6f28787953ea75f41484f11f6096ba7917f476664a1e63481c98ef0405c31d53c422c1494db88f66c3c580f7660760606093261ea3ec3ce8d27ce5ae6206ff4900474c166b8dd24b58e0f35944f54792a019c15c2346a001e02819e86f63d8f383385b4ef5da1977495f76020ff23b7ea56481a10f0ea29a0e326011429723f695 [2, 47] = true) := chain cert_188 (by decide +kernel)
private noncomputable def cert_190 : PLift (checkIrred 189 1439 11 0x318864479a6b464e761d3731946c6b4e2437a36f70961b785d4ba5b0545205225050d3985d173bfa2ae06cc9537464f158ace6225365f20059555ae8712e09cf9eb7109416e48189cd9605724c8f76b68b8052a69481025e5450575b879a708c51416191a4e8609a1c8b0aa3c072c8833ee2c3a0d911c11d88496ac69ac2daf0402c2e43a485f6ce6a925c88303dd0843260c817ca1c864201632a39cc79a2345f98c4890296d982d021b80d76d54c87ca29900d1f394590aa19dfb523be2febd0f5727188c94e456684483d0531eea5222e243ca28e79187e2be8d054e11eda800a3076264c2250e13a451eb31c8e0472060100fa2cc6233b47c1467954502670d43abd [3, 7] = true) := chain cert_189 (by decide +kernel)
private noncomputable def cert_191 : PLift (checkIrred 190 311 9 0x222af43939962b459896c47678d0624982a1a0263420e0c4b33a8f5801c598ac0c950eae9ecab97c118adc5220d241e518203a874dc89642033c6628f796988540127c2d543478344f0cf513f6132225a9c66791225cb52506bfd78430115444a03fcca28378e8b9e11f18c28d0d00f1f9142c9605e3c368bb4901367da713ee540b0220d14220d8f28099780e9a0a856364c5e280aeff0e404545366b5944625f0815a755b4a56cc69986d464090ba5ae87748559a8a0a0d5181880bf4222634450ae0148a390ac467a1cdacb2330dac4b71161a4fe [2, 5, 19] = true) := chain cert_190 (by decide +kernel)
private noncomputable def cert_192 : PLift (checkIrred 191 1429 11 0x78e8ed1e5a6b045a013a8f3424b09d572e883cb629c810abb37d5173018082b0d05b8d0a16a2aa1e6f11117090992bb62d0c84ff9cf0f2e14131f73021c957c715a0a45a6b6625722d75afc0cc8d952c7524f4f8aa543a955d42f92d3ef1bde30c32eb0a98158138ecfd9ba0a4d4a289b9e041e665c4a7958223aa42c75d4df86653543a1304f43887c380e22f10614410210453428615a4326d63ce10ef2bee061cca2a2a2f076d4ca512711dd5301065904805828c227545ca14dd9720d2aaf1427e88f102065a4af73a4a8d1141c1f530578482463140d417cabb16ac18a295ed08ef3bb37b2c56a3a0816b457a83c73757c53cea020ed83d4709a22ce46c6d6c5364702c7 [191] = true) := chain cert_191 (by decide +kernel)
private noncomputable def cert_193 : PLift (checkIrred 192 2347 12 0x1aa1cf5e916e45f1997f76d45a20714a51ec67416d14d66c1077807b627a77c8ba8ff1370bd3a85e906253f8303c84014e902b7c96e33807861ce2bc18350931426984b4878848ea2b72001f177b3ec6131651ea8ef1df77966987d60a3c90f988b4c926a8408e82726e360053e3988658ac37c6e61678941b54350876c22d322624441474590b1c80e737376c38c1a07a335815322d36d4d415d0433891fd6a28732521223f649374f6ad83b63a5dd8f628f0eb3de7d60ab45c01d6f31555a01a06925fc4083f07f906b67360e4912b04f77946076fb55a05623288084f0fe67d5b526d24c7406ca3948e281556306d4a086d8d676724288019b0db35b6a17941ef9038a16993252898b23632218397921dd3c24f01a072983332e264200325 [2, 3] = true) := chain cert_192 (by decide +kernel)
private noncomputable def cert_194 : PLift (checkIrred 193 1663 11 0xa11130f18a2f4c04c90f22fe78c7357b9b76aca61f5c114fc0c8a35113fd6bcdb65915b4c31d0b65d90424f578324afcee19f9309b01c8961ded711d19a0f39110500634e31e4c26cacc6348c1a0798b3ef7ba540672c18116596ffeef128a62e472e5263592c1140ee7da1f92ebc460919904286a04f9cf5627a701655ac3cb11435895cc49a10806ce63aaf0006487a8840487aa6b753bab02fa958b82cdaabb5f674a9e5dad967cc539ea6ac85090e074e2e28e4d85083f1cb9e2770015e18025ae405e55dc33a56e2a5513e74c5a557e93f1d6d1e605029f48611d0eab67068673f20743545fb8025170e571ba3ed71cedbbe3cecbca48dea74b8222a88b2d0bb8c72cbc5494b0 [193] = true) := chain cert_193 (by decide +kernel)
private noncomputable def cert_195 : PLift (checkIrred 194 59 6 0x8de304e4ee775ec7e097805393606164f204170b950719c347959d7b468f5642793897ae0b0a332e05e3df922ea8c1de935937bf0ae3643216d9101a7002d3964e575ec0b6bce3497a4c3a104e0929f8f7486d6e29acf970b79e46194d7a6e26a49919c9755bbc379e2f21b068cdc54d9d576a00e906d884238c2e4ccc38e4b230ca4b22bda05bb2dc5a0c689a71f813510 [2, 97] = true) := chain cert_194 (by decide +kernel)
private noncomputable def cert_196 : PLift (checkIrred 195 97 7 0xe9f473af1abd725ddb63a12d1f8f4d2902732d3b66be1141750a5626913129f6d0431a797209e6c4b220b86a99d2e6c8289c5e02d688ab2250b9eb33df4e8d4deb88461ea788c1529b842f3d4f744ae8ebe15d7a128d7432e5877775618b2487cd4286d472aa2a9e026ad153f1ccccae1a8ca609892d655dd596a29d015d4875174bae6024d80128832020818185a011c44d6a216604c2d0c752ea857b8a965686f6f5c7498e862a3c9d3 [3, 5, 13] = true) := chain cert_195 (by decide +kernel)
private noncomputable def cert_197 : PLift (checkIrred 196 89 7 0x2f0e12b784548700705575489856708e5b80758786a2f80164505e0532fd7b242849c19b1ccd09af93801452a9d10280d17656328361842ea29094f8ea0224662dea394c14037115f96423988fa716c233f1c72368b96394ed66d6853242b6a55389aea8bc66c6cf40053d6aa61059aa5e3979ba4164817ae96bb66b1abf772090a97499b93a191c13f2978420188094cea9cf07513af05147caa6cd68159019cb0104f331ae1609073060e [2, 7] = true) := chain cert_196 (by decide +kernel)
private noncomputable def cert_198 : PLift (checkIrred 197 181 8 0x9c757338416a2eac41452204833f2e6c55859c5b085d3d505f936f1f907f17823551ac001c719eb340164d93848b8b457554797d2baf6539509001132c7b850143204764ae628c294a363fafad1e518d161b0b849b9344a98d1a619367b18fa8b036533399158fa81e7aa056133b564c0650026989795c2d3b2c5f2660267c7a581a590c72af8e77701c639c75590564224f6a922d35313e2917963842843c759b6e2b557b1d5980a93a054d2815a14b256a262f7083366f5c183c082d27089d0c55627b6a [197] = true) := chain cert_197 (by decide +kernel)
private noncomputable def cert_199 : PLift (checkIrred 198 3011 12 0x510cd92519568001431a7df79c67dac10363f176155d8511c09db6bf65f7179ad45e2febae5499678fb44d6e00823095c10bb1264620673fa4561491294f27f78747272378105f2306aa6b354594240f54b82469e648d1583a09cd7aa3bc95c07f1dda4285f31a6323ae255a03710871aa57d98ad9ea27e68188d245661843a9780a40645436483f0d73595898709fc59982571d4dc54a09e171b524f600cbb86e976ba3e47667a2b721251984307a54f18425b83ab8c8544b4234ba9ba98fa395839a908a13df91a4073cf64665221a31806487a16936f62830333f1a117f7bf2133b26ec19da6e5303078181da1a73bdb2323b22910a36296845508f29060f48293f20720c12a68d85b5545f2bb3a21b1393a4a36cd86754d2d70c347e70383f38721b30194a7f8 [2, 3, 11] = true) := chain cert_198 (by decide +kernel)
private noncomputable def cert_200 : PLift (checkIrred 199 1783 11 0x19adb4d7225ad936f9ebbe84a6e8b3751e8056eb630b4752bad9537a469489c496b7399f93a31ebb7515eb5f4105efaefd5c5f9e7e7d5d59ba71d3ec109eb1b183bd90b28cafca57b22dda7b92109158e7f648bd0b3919197afecdb97242e3a7b99825e4bd783028851ceb32f2836de982be1a3e247384d91fcf576dbee7f4fb12b8286fc9fed8db71b148c4193f84ba653f0776b49caf66e19f637eecaa9571bd2a7dabb0ab8d1a4d098b5ec6229832f95b6cea2bf8fa4c6cb7dd7838353456307a1902f4151776e4364cd6c8cf746fbf6532418e55ae90434283914975031af42d6a04edf31b2789921fe99ce773c8268832ff23978b22ae0abaf56a73f199b5b05bb5e951d853d94d0239e98c332b9d87 [199] = true) := chain cert_199 (by decide +kernel)
private noncomputable def cert_201 : PLift (checkIrred 200 179 8 0x60859d74226e083e251e4b06729f110f3f39907e9b28435355a4523ea913549c7f23289962aa131e4b68a20e3d4ea256ac2f1a3d1a677270947906a0af9e117cad580c374a45091f2a4e8f723e8c3f41947f931cab0613324a9524112b28b09152a0375d8d77a946a97030214fad10b15aa3434d9552a1841752945587308b6836341d1703978c9c7c45345a55594a0b8db1ad5d9fa1416c052028540a7600a413af93049f9e240915aab0a8437d875a494326872f363418263e34881e8b967a2f177d762f02a620 [2, 5] = true) := chain cert_200 (by decide +kernel)
private noncomputable def cert_202 : PLift (checkIrred 201 8753 14 0x21025349064111ca0d60605f21a718f2820d9ad7bf4c3a2c49c61259dc5a5b042db25e0e390b09ca63c6c09d71404c48541d954648ebe63f1fc508854ce5451d453801b3b2679dd52c3d0c43919e5b37d445f04b9769133c85c782e1072369d8230ad59c169d9d01475d5c3409ca95d845982670c8f76cd39d5fbd3d2553429a630c7da74c1efb674959631ec13c21320031bd55a45dbdfef6ad12023a81dd96bf20921e29b547558d3c873185346c01b70789bf910596bb2a5d480271586972f507d337129b3cec638732d75e2f19bc72f442567681435092530d491cd7e0e719a4246a1d801657a5400c8de06648f857ba14450a0fa274449ba62d838d7eb07214de86706289a486009cad84258c381853c1647df871f9062b53a929184696af434caf850bcd2534a853639edd104ef9660741d202070ce4d7bc84d4500c4c217186332c85d9680cca5975a570a62a066612848f10818c1b29ac6ea62a0296 [3, 67] = true) := chain cert_201 (by decide +kernel)
private noncomputable def cert_203 : PLift (checkIrred 202 71 7 0x16bc4aed49c6cb08c4289044370299865ce96910e40db66acd7a7763512b8281e8e162139848c09840a6c69c462c09360ac00b3a1a23a14ac7af44e9bb674f403c4a6d4b1030532886a823246b14005e95c3742ca30b4ef521582a4d197895ac320e942552a01c684497aa00d4818230541f183d4c475086b440e1126483999c589dea5021091d42e4981661088d825a1461b19b3e3ae43207a3d8b47ea18858088eb97a7a3012038b244ce15104e55404 [2, 101] = true) := chain cert_202 (by decide +kernel)
private noncomputable def cert_204 : PLift (checkIrred 203 4217 13 0x35e51b696975f337cba436e535987487cdf95601f51b16c252f5c11c06029d80c176188a0d22790c1cbc07054ed87715a4a223db9075f70a5b5bc1e400ca00459d20402ed04f65f9675c308cc7aabff1930b2e4371b850c6ae129f38606c2d6343cbe59e3e035016358014a938138b5e200a2e42fa22dcc182262e52b013b65015c83cbc5da1e137d37d866c5376bc3e8406811c3280fb43c2d353be8f048feec87a4092115e9ee6178fe848654c4d417095f67655112aa576c31b7f304d9e0e3f96f08b3913cbe76ec8d84b4ca9d6e839dc1a08343bf32943965354c59aaceea1844c8a420ace2af1cf9f10124b793f640a1fd27c747f1a1001106716a94e59440bd2b932c030400e03429e51ce8ff66f9dec1448a714b3f589162f46ad98297184d12c382dca0e7422119919876e67733ac49350e162190574bdc5fc79a13fc23215e1a61d61d34ce8 [7, 29] = true) := chain cert_203 (by decide +kernel)
private noncomputable def cert_205 : PLift (checkIrred 204 2657 12 0x72d8e51a462a12c4e9a1586319c10e42b6e42174a772094b2413e648b7522114ca58c0dd78a4211116cf64d5e784d3a41a89815bf83f1bd7a48382461d53b497e7467db1b91582608cf4c01f34345c80363cd75a4d7615752a5a65476414e9986e95ef28b16e3a430c02a59e1fc5382a47f481f9c40313c17f70f89ad4b124f75324638e4c31a68f880b6d00fc37ba2b86715972b53884f5e5140a5b8c82e66aa7f894f29b63e25284484b62d43829d5a31cd4ae36544069b76667842a5e100909b9985c68d70076935a470d5cc4839b13cba4c1961a303c3f92ba4e9a1e7ea2e144547b68c07591b0f06641940ec8619fc2534d341168e7e17f68ca33107d4244fd4e370d90f9fd5e48805ab7c040564420e8233da1ba33d0af67d94f58a84182c58103c9452163f69a81310f349014c0c1 [2, 3, 17] = true) := chain cert_204 (by decide +kernel)
private noncomputable def cert_206 : PLift (checkIrred 205 907 10 0x31b2f6e32743dac626c064d29f030c50ac6e29a7e27b094153cd056d43a88069f4f5cc03112afb59758c9c2abf9d2521b5cd95f74491c808b4f09cd7c668ea9959e1cb514fd72d0c445e64dd18f5e91228a664101016bb20657523fcf756b2b2f3d92529cf9790a795b3690702021debec7c040380341e76319535ca90e9a43a857c4b005b6bc7d0b6010a3c0a950f87d5944a10066c3078fd3423505456f080d6b1dc32a8186258613f12744f8037266ac3467dc074bb8a8e44d0a74e690bfc540e28c01d00af27644c84fe0f737860b315a4311eff4db4696f77cdafa5bdb4649eaa869f200d9470cc5c2fbbfd7173d11a6efdda5ee305899d6968be30c5b80 [5, 41] = true) := chain cert_205 (by decide +kernel)
private noncomputable def cert_207 : PLift (checkIrred 206 293 9 0x1da20689eda4a463235670a24b146ca30ab7454e47e0b61a8311059dc231533ce0de420e83e6e49b74d21c87b084e7381b81bb12542648ce638c25fcf34e1d44a970241da82891a757e023880568d7744706aac3fa30844d4c03564a130a1ccc28129b9d4223d201b02850475787f88218607128939a9175d2211893698f9fe56320957eb151025fa786b99d2eec4c0d43a0e3b0d47a455b94d348f5f904ca465b8d130de8b07c6a44801a06627129203e4050429da24158d4ff1735444f4951bad49b1e198e08012271585b046a8e82a9978b4c0ef226464b4135ec71fc5f72b4d9e35518cc6c9c [2, 103] = true) := chain cert_206 (by decide +kernel)
private noncomputable def cert_208 : PLift (checkIrred 207 19 5 0xc32b522419523024c8396e8a62859c4194012600ad281b20110a418a08aa4b7b92e5a24c6a10220d2c630a6111a94a12b336412316350e4a4b8d13a8466292409583425e01154c42d10615244c0c11c9a96a8ef93c6f445cf6054e4b8c42a250190e69399050dec3bc21408ed284a07b4252c92828600944eb52590609e33a56b [3, 23] = true) := chain cert_207 (by decide +kernel)
private noncomputable def cert_209 : PLift (checkIrred 208 1093 11 0x3aa62941ac984cb5c953023a89b84898b3e661cca8d82c03f4b91a44a2ecccb2074ce848af22211c2e5d5b2f7c70dd17b297b63453c38b0b276049b4e4d650ca11875eabd107c262745617206a12063a131695bcd6595151864b6c470f940ceddd33ba6649944793f5266acffb8d3feae480a324b81b1d43bc7f48242192c7c0ef9ef2df82d0fa020484b88b0d682863e9789503b40c7dd4d8f705ceb0909676dc5ac91aae52adf5984185ea841fdc2f53ce551e1527290f4f60425aaeacd18b01e80640aad95f0f8d100713d2afdae9f651287cd322316c6a4bac1112a499eebc352429528001184ab9eb17e850f10e939356858849af02109fdafc3944208158ae63b8395fa3f7072abc4b28a19e77d149ca7165b819ab747e8ee022c4 [2, 13] = true) := chain cert_208 (by decide +kernel)
private noncomputable def cert_210 : PLift (checkIrred 209 2113 12 0x52e25934150636639e6aa4d256441843139947d75d3e178816b3730297a11480510c509b13e23d0b83ab63c6b95224fe2df30a62d43a4d607e6f05d239f82a1813712a638d26500d3467ff6283ba0592e61025d43bf3403c53276b30da1015933a04e56dc4667015b23353737691c23457b037b23e43b4224b821f1406b336b3974e950451c6291162d183a61e2ac50f4b415f5d725446636b62b2317731d55d230d45b7d660a0546653d58370650687ea1ea1ed79d64730b28a79f5ea5e12573c568682c8168060d872e18343074d61f82e13d5c05e649a2a73fd6fa1025b314d1871b715e4da25263c4490980133d45e66706ff2d05695fa05c58714635b7ca4513327762356d61d92a11f968a74d71e0574a17e37621b44883fc1562116bf2a45e955b61c76015b6ed0b428277b4c620536a0661e064d77c [11, 19] = true) := chain cert_209 (by decide +kernel)
private noncomputable def cert_211 : PLift (checkIrred 210 977 10 0x9a6d381757e963425cc1524cf7d7616a88d14616039085420497e13465bb7ef1d3b46338753d58b62a1500522f01361c9e2f9b4a0b0ef54a147de1ae913acd5a6b7c18bcb5544af13d4286d2d938fba1135ca7eab214615d7de894d8ba353a3781ee005c465a3391081622b6bdcf27a59ad7b27d66e161a9e73b3f39adc50aa8eb5701427bc25e0f50b5ce4d9d99c2bb21736c96fc1c2408807669aebbd379be78532b1a46749b1e257119fb9adc66e7c84577598d679a65655a489b5c22e3826d5dbe0a572b7e284a349a72bb75ba348287af880d8dc9e686bda66204ae03ab3d70486259e602d7de8cc3014afc5db08747de5f237006aa571229099c4864dbf5a8f2f12d9cd [2, 3, 5, 7] = true) := chain cert_210 (by decide +kernel)
private noncomputable def cert_212 : PLift (checkIrred 211 11 4 0x64544744999a4695465752a78100100a29236aa2158a446770293156a8254815688341767248092a71494543712544992949473022361875377844542927851a373482772979a02a20820a0410842916479942891a259720521aa8953a3824a57495a065a355136113 [211] = true) := chain cert_211 (by decide +kernel)
private noncomputable def cert_213 : PLift (checkIrred 212 1103 11 0x9264c21b630545e10e34e1466f94097d1fe21a1a31a5b836223c4a02f0054f363164e98e322c0c6c14050c2344a45db9ae4fa6dd408c05411147b34b3466ad5537e478fa8472760eaa7d2cbf21350de221440f411c2dbc338c43978bfe6525258314b1fe13d8003a13e978c53bb84e6bc8786a824898b483d45ebb108b2e6eca086cb4e472130b731d75aae5e3b8b6da47cdd88580ceb8320832826503f3bb816615dfb6d04e05d8f2653b265015955382b19a63b20dae2e2703a006ce81b333294a38383d21facc4339142f47d215bd711c2f4db0218363e417143036175cb0a57ff025fe2ae65b1291aacd61a599252f23c8e12010da3c85c9bd26a61640dd51cb43cbc0e7c4c304f49bb2725ab12c332fe0f10ecd123c59700d311ee5150fc3e308 [2, 53] = true) := chain cert_212 (by decide +kernel)
private noncomputable def cert_214 : PLift (checkIrred 213 641 10 0x4b622513116d0be4f880118415b000aa564f055c7c1b423320de56dd03f24e8f2446d0fe3c83e158618d0e0190644066f72a67061fe33de41aa304985d6ca2a7dc1c428521f2796d5d5548fa242707e9704a0047ad797753c1de7587c1754e4e9e5157c4d018945600ec045db3e948129d280d39755ca08dc377e1d68e6d79cd63859c58d7c4791b23d478dcb96551e651de359d529c1e5204c014c81edde048e77b01628ce81fde5558ad9f9788c5fc79da519c358fcb90f4bb34c489dc139f04a414e0498ae7b85a8edc2558b07d8547a0d70600f03625085380406231d826f525192738b8d0650b10456f254d9104f78be254d879115d2349dd2a1633c44e9f5e211d751fdda4283b [3, 71] = true) := chain cert_213 (by decide +kernel)
private noncomputable def cert_215 : PLift (checkIrred 214 173 8 0x447c547d8d112113906c1d092e7640774a624594222ea4184776428a0145204b7c1a39750a4c786a9635430a6d2b6607978397169f72395d1e3132a60562600e8a4b0987867c3092830d7f787b8d2918960f43986b49120a6a0149215481abab4d0863059374820e9a14811a516e9d996b0b212f3b1a395c34758112897091536c081007121847450b33ab12333f81461f27218b6b7ba9313789932b19435eab42141629428dab422836a44b2ca94137400e18488f8b359dac2533310b733913a12490811d19248fa63170a1a4513407711411ab161c [2, 107] = true) := chain cert_214 (by decide +kernel)
private noncomputable def cert_216 : PLift (checkIrred 215 4663 13 0x60c014aa64e88804ad421534b3ae91ac678751210c09c449733c411ce8b97555109d8f10488a795e4de2e6f071008df9c6346343ce558273156faf71a16a9161fba90d2026d43d9b94ae0e410231270598fd817140782b48486baa57c98cdfc3052c0882011e5580cad28c8641ad89363b29192358f902a04f36090434e8e97684130c8bb477d5b296144f415e205352a410f0f3f497c49b62202edc8b5a7608e4931e61c22ff2297a3ae40cdce04d1e49d2497437221d9d020418753b7013c5873639fd829e6093309601e46c0d456b969cf03dd554275d08f1a58dc001de9c6564e2920826eb99589b3e6176a5229ca79052f160435312d84aff316c9d01faa32e5b11400c764b48b525342a252533b8420712fa63752ba5c4c87028297862183da5ff92da160159853489147472931990a11eefb51251b39cfe88041b0cf54d638325c21d89360387dfb7fa1100dd35041398f0f5767608f18f2213 [5, 43] = true) := chain cert_215 (by decide +kernel)
private noncomputable def cert_217 : PLift (checkIrred 216 311 9 0xe1da1af209210eab21999872244201d4c4a0db958725444c1f8001b3ce30269a4d4cead8dc8a3b0d90401906e663e0629d44b4930d219a51a6072b0b9c05175b7e3cbf96c525c7b670f9aa046d252331d218c4771c83c4988b2769a61ea6794b574fa4b141cb014893852938e429647e8548594002a2e1bccb44a6d88333e98d706a29249aed616150baac8d2dc08d3259c1025c4c15da5017525d3f2048a5e36770296d10ba2a01d72e31584c3ab0734564e1f369acee120684d0edc0ac06042747310090a5e2f40ec3994263e2d701a824445bc6886651c0f14e975a195261a66180003c3836c8cf689ca50f10471f10b2e [2, 3] = true) := chain cert_216 (by decide +kernel)
private noncomputable def cert_218 : PLift (checkIrred 217 827 10 0x1411110f0a660012471281103dcd8dad1789deb3b13922b38094702a4d68f27636a736d0d349464e596992aca82c0b21c779558974e2b5571b09736c9614202664911b53364793295a6da7d700cf2a7981117d455f1608010f6a267746be8110faec2a3a836252b963cc4b74cd6cd27cd98bbc98464ca6a9339359a25013493c526a825880810d6746d8940095707e421d0fa7b8a53c4e8502dc1ceb76494f1d4e4b0621ce642ba08f6a32b865acae32d30a6d3d9faa3db29ba8685c211e668ae255ab85f2c98fbb6af8a8ef648ae5e903024ed04c3842d8e05133081d0c59720724a9644f742a34e18c354a0409cdaf88f474b47b176475980f665945224ce1e1a5d970065429dd0c636aeb034588f [7, 31] = true) := chain cert_217 (by decide +kernel)
private noncomputable def cert_219 : PLift (checkIrred 218 1601 11 0x8112a2ba062fc8fe806d651199790b720539c5c518a6c15d30e4fb0b82fd9a894de232a6dabb56eafc8cb2b09535f9f8a35d806367f00acfcf85900765a6055e0862c95ea738e696d95137e4a17eac9632cbd2829155d13a66954bad1000e0a27732630cb5e3a10654dc940cd1ead93608f2009a38ca966f09608474225d8868491252557b4853df22b1d3f2b810d0dd287764bf41791a5810507fc6177581a5221dae6c552fdb455edd50934f42b7b58e3a14154ecfb4f353a7194fc7bc2b4853d3700c8d9686953363140692dca992adf1cb17817d2f8b2c3ca9d84ec5c30758a4f2a78f71b6220749dd73d25a1fb3ef48b3e177f302d5a2d182ecc80d8754f21f55b1414ecf29759dd1536ca278bc2922442c5071e2839b5bee9ae3370f985b5967d96863643300e38aa [2, 109] = true) := chain cert_218 (by decide +kernel)
private noncomputable def cert_220 : PLift (checkIrred 219 439 9 0x29ef72b06dc414825080df569d08856f753036ef7a5bf98584d32dc971d3b8a4c53e1c4e282f6df50a876ba34405346684a5628715cab0f1059d218d43a05be6819a6c5e4aaae05680cb0783b2c91306d40517ef4b6d616d944b658f8c8a02fad7715b33b3a02615d310c57c262f505539663b265836f6825a8941f31ea652e952a0084e7434048f48e3f3352c57727bc155543b4c274ecba7a3e03b6556620d2777a80104c160518d722514458586cc6b0cbf3251b252f73e215c74c3aa962bbbfc7d420ab8509161fba0f1ba7d7137a17a484d364d84c245c9819bd2921d76631663fa5a880cd9a0cb0a8c06ed8bfb58b65dbb4e874 [3, 73] = true) := chain cert_219 (by decide +kernel)
private noncomputable def cert_221 : PLift (checkIrred 220 1523 11 0xab4aa6bed700d2331301027d9672024035a2464e219da5655d8f4ef1163f6a486d75900612079930f84ab0752f966cf24756f07061224e1deead0fa7c81cf91050c707e7405511493c3fc82250840cc60982eaa29f6be945834f721bdb161afc84a0a3874ff62112d4a4f69ab3f9a928383958a3e50bea40ad6192959fcc083e28519478a6e3060000e39c7a12abb324a6e0caac88fa0ca3b44e01e5808f93c8d0c116a8ab44495d162c013927a35544330622b40be28287da4d53046dbcd39e17c467ef83922a626945ca7b16ae0cb4e370cc898fdac0d570123afb00506c595bb6dc726670b03ed14c23ab9a676f13800c2bc9d4443e4b053d96c3a511c8923e0476cae042dba02f8170bebee61959a63ade4ed37a73dc33130b0605061f0139fd91eaef58c6b38c55135c009b0 [2, 5, 11] = true) := chain cert_220 (by decide +kernel)
private noncomputable def cert_222 : PLift (checkIrred 221 113 7 0x4ca8e9c5dafb2d42fbc1042b1cc805d5ac20498c117018f107d790c294380c3c69845820ea2fb75aa4bb6d1331a2401185bd808e506d404030a7b6a1a9865902a25e6a0f550ea84e09de62d1e2c8418ed528eddd47abea665856add88c8c3cc0cd89b08a2db92b8d348b6a5d552d4d14fca3ea3b5d84f5553588d60f9f38f659c3681e1dd2ac43e78622794e384b2c51167d529ced5c437b3d4d638aa0338d5ca647c933920932ab769a5d54456ed34838ea1b9514c5a37b02e3c8b1eb36f60f44 [13, 17] = true) := chain cert_221 (by decide +kernel)
private noncomputable def cert_223 : PLift (checkIrred 222 103 7 0x2f3b921221336dad0e4abdf2967802c403344d864ca10b8420c0d6a0d5d03d416a29e350435d2ec041d6dd24ae2ad5108fa7b04685f54c1770411eb971c7b1c71188b980876f13cb300dbc5b05f0a0695e22d623730848e30086829e320d7eb201a6e61bbb79d477182a2fb52e953866073a214232b9682d0f516c7b2582c1cf0aa655281802238d21516a03099a011e8c96034753a2bc910599110654189a0ae8df1b44d468b14f034aa262838ccf0f61902ec57732e5255c7908e64c2b3f54ada90 [2, 3, 37] = true) := chain cert_222 (by decide +kernel)
private noncomputable def cert_224 : PLift (checkIrred 223 2143 12 0x2c647b1dc7f00c347215779728c5340de6ad1de6791426087f77fd7496274b06c37cb53d40d12969207016d26826c77f09170873e3dc5dd5827272a30930ef79f4bc31b05302804c2e722c8376820cf5ee5c40b15097532ae4e80902b23214a87903712596e101c0cd6d316e2a70ad6e207e80c1786573435bd33343e3107b80b478116881e16c7400df5805dc3444722d538d6336fb0e90227a41926cc2bc05345d39f7035594146614dd21814818c6502302296326660e120b4f71fa08819b5cb21131801172460e21881711b10981e5e16776d97830d23268337df2bf4b27030b657f5714f55ff6935793996357845fb28680d33f44048a48577c2cd21c3830c53f91bb6d02d41074aa69b0d92075f63f111851e4da49a4b535a3185ab43f7250df08768409142a2da7ea2da4d84de6ca66f14b2ff59e3b439f37f2e92797a58316aa41b3e34b11053f0794090 [223] = true) := chain cert_223 (by decide +kernel)
private noncomputable def cert_225 : PLift (checkIrred 224 1699 11 0x334ece38985a688b23f8d5a43a34cb8678448b9e459124d9a0b3d0702f01964bbe1fcc1f19d5726613d829848b24026900eb1fa0e5c8625a4d98dcb4ca4a1aaa935ac5f31c7c87c91ab3426539ab0660c3a35c32610411ae36644063ac20e41fd08829099124f247566e4d962e003aad9e265cdae0fa0c8b40b253fc44219bda64485df6c0edb413a015134e1af87e4eba31b2b3ca026899804023998eba1192a447d09812b8a7e0e35d43cc4c4b2cc250c286d05f0172ef806c1a64c8932fccdcd8bbe15663ac268318a37c0954de0221380c29a5106d1ca007614908ede1628cf28744598e8aa7b4a045d7224d925094926b4ac02a94fd3a11df6815d2afc0651400e38711fb222127908822090b754ea4464d93f0e89d475a67096cc4338394cbaefb687023323bbcedc2bc2ba802fe49d016 [2, 7] = true) := chain cert_224 (by decide +kernel)
private noncomputable def cert_226 : PLift (checkIrred 225 1459 11 0x39e45ced13bb835acf89eaad4b05234d84848369780391c7e076982d6352c2e1fe0a27427ecc63d35eac7ad5a4c38b2849eaf45cb44649c1a5ee5a0723fc9849859a20c26cec20d2451244c0d101674b461b41b1138f42c4ab66314b68c87aa156454d522b2e2b20d9ca6e8fee2fac8863042d623a1da6cecaa8998e1f9249d2400d74b3cd4804b55d74ea5a68197a3443ab169fc552af4cf0c7806aa42d099416675450b3aad6ea98da7a5faa2b0c142c8682f763f1a83b6922b11b910541d4d987a220998a459b5801df8ba75d6ddce1802071140e6049a121ca7f22764a970713888c866e79206404e31e49cc17843978a7c210b5c85c7160d66cc9bb241adf5ed93a6ed3c55f04e1bac4652527b36625351dc6ea1ec94106516f2599add97a7fe2fd9e9b65280e3729b152e5431a1bb2dd2c235 [3, 5] = true) := chain cert_225 (by decide +kernel)
private noncomputable def cert_227 : PLift (checkIrred 226 1361 11 0x1c51af58b4f07aac175c1d60c3a510a90e3d96e517306a62ed27e2d073bee508d64fc91a1713467213d67a75409bed89743859854803321978c98c11387baf91dc9dcdb2e5a08b9db8b5c42e595934dc29d06d7acc1278a1a2e483928475c508893d1c021c015fc6ee18cef32819c0c4f87c6e9c798c196f211ac08c59c31126c350363be1f90750e974de8c72fb22cf099f03a5b98532057e1fa7bb2b37c1d5370ef5d0a795b23165ab5664c6b8e29ad4e2c7a2d4250126880834d7ba6a05a70261948968c492e862a76fc46e2004cc29d48129730b7570b195a32c586cc69f6d40b5a258fb1599797875f2f21f1c89aa154740d8052de08f8d00e22a066822434ed277d3a8af024082f92f4129799b186cd81a21b62d335670b687ab3e697c926048316807e5ba99ddd49ca3f4348e32f8070a486bb3 [2, 113] = true) := chain cert_226 (by decide +kernel)
private noncomputable def cert_228 : PLift (checkIrred 227 9161 14 0x5da211c4f349ea0b2263c50e1ae413837f48e943d54e561ed07d23cdc9f46718df6cbdbdf574936e30d56d500bc38e5f355056a8232b08b8243180de4a6479111242d9fc2468ef955609dd5ff9cde66486c0243986b62f0c813e55c017db22b721f09ac19f0a0c1b704ab1cf0ad44b5c53162d0e9140f13cb59ee3318788fbd8ac47ff690d8fb2f5208514f411e4d508ac814dc617abcc7f8a0046d7e689ee8e782e94c004a17dd427f62e9df51e0520d37f18a11cf1cde7cb04187291e5589f533c6275bae22c4ca92ee210671fe0018ebc8ee0c007c40e05a8555156142eb891f115c73407ddfaa116c0b97a85b6b588632861101ac13498082b4446d49f5af525cc30d2afd42a6fed4c96234c6a8c008fa16cdc3c132597a3f35e4220fe146835e36502b100f477833e00d9cd130bd2a635f00b518c03c055f443b57b8b6b89cd7b10421ee579be0cc273116a469a0244c25bc00951ac55a85caa7ae98251c74802695143a5c8d59c82414fe0cbd3fb303cc8f7f9d2c53d6627a294cc070439fb93f594aa1f1846f2655394 [227] = true) := chain cert_227 (by decide +kernel)
private noncomputable def cert_229 : PLift (checkIrred 228 463 9 0x513c08f3c0215d13ca082cd6b1b138713ab8080466f5c82471c5875b0c08faf31db7643368a54f7a7a13157f1dbc195e08d82089610a42e952025cf1728166286c6363fc7304b5204ec2df0a6a9bf8eb48b686c05b8160b5ef0ec85a2db6539dbb4ee43f11efeee822aaa29503531a946730d27f22380c1df1f770044d4b0f1566dc2afe283183c046da0a9c2ddaab6c51162045a41549167030bb6bb5f10ea2b9b11058b64d14265b16ab91241dfb8b9e453a627a3aa9490744e1e06c7eaacd121494634d364b694bbc70a0dc5b61c237d7f2402f180b5fb7c3e1c4ecf8a0151dc2cdab7a9c5226f409710881bc52c553901a8d04e1ab7b08bae68d7f80cd6e7 [2, 3, 19] = true) := chain cert_228 (by decide +kernel)
private noncomputable def cert_230 : PLift (checkIrred 229 79 7 0x399a446ca40415390a280bb9008b9f02742b94819fc6745d8c2947928c240c8ca32e59cd84c1aa59261f2028a4b264cf42352690f851c80893603090c529cc0e4ee1e283479e2a50d41ab990550b8c452a4607971c64a6227531e2884a78b052054c39264144230b653296014244aa94996c7cb3d0a6e2ab1d120ae1ec5a1c6111c9554d958c26d0335086c2a73a0c71f83151437c48bcc70f57382ebe63e46b568c19122cd8aedda87e95349829992592e59c40e75b8f7f196c798d831c8abc9222701a9f3c5c092 [229] = true) := chain cert_229 (by decide +kernel)
private noncomputable def cert_231 : PLift (checkIrred 230 2543 12 0x76390f87a02608933468f0c97748896c01256195433779bd86a2d38218901763fd46a0e36dc76337102b1925ae3e657674382c9cb7d694e2c42976da97a5028c760f60937536281f7a82219eb7460139d488f0402a66c31622857201f745138462c00e1c31f12d033e4b03284d28e90e60e75c96248304210ea41088a40952a3c91ab1b24212c477968e03073189975219b79f9450db5c65267868ee5a799e64b9731a81370494d147f24e1aa6c36955e15db3cf6fe11019925a67f15c1eb65e8612f965430c7241904824e831e6325617b712582182304407191584b5f336732a1cf1a54ac88021b50862f97389043938e5e90c342693b1be89821d4985599c028c82300468481617b7451e82c25d64fc23955b99f2c084f91a7f990c03e0259e66300275ba51226323242a1ce0b147a0550fe23e1bc6f76ac90946a9497235a73c11012053c985949b77a0593a83df2df23780a1e91fa9c8 [2, 5, 23] = true) := chain cert_230 (by decide +kernel)
private noncomputable def cert_232 : PLift (checkIrred 231 1997 11 0xb46d7536b0add6904551f870b749f48be21431101a53b287763b18d86673916a067a414ebe9e3ef29395a663b18e35d13341458ca5f4d754b1839175e57500b635fa7e969e482af2668479c8127f6205b971e94939e8054e60213a5a784de182131bc20d7d7dd9e5479176c4565f5433884275f6cc4bc03d26dcfaf83114c82ecc05ac5c3288cc94a419cf863795aecd86ff93ee9f0407469bcc9b69355e8b42c09172a8d25f9ec81a0732c9ce15eb31735e48d2d5f411c6bc4a412b763529160562e9df81436d5d0e4094958a4fa0438f7bdd9805f10ceb91648ad55f9e2f677cfc9901664928895cac368058a26e5a3ba134f9f0f442fa98154815f7c5fb60c7e57c2b1124b52937b38f8acfc169d9f850e197f9b41d6a2f9c1c194bcc0337186a053d51fbadcb6b8697664839fed61e00f3a1c5ba6729ed99a9c0645 [3, 7, 11] = true) := chain cert_231 (by decide +kernel)
private noncomputable def cert_233 : PLift (checkIrred 232 1033 11 0x51afddc7b62766efd308584388b85ba8707cc08122d571ada0b432e664f3527259656d38f8836452b15d28c30c632d0715243e0c1f7ae429a2f9fc24011ef9882b21422cc93b17f77e384868d2752e415e9731385345b2d62bc09c300fb6b0f90d8066580250dd85a31c8207fbb6622cd01d8ba07cde16f0246e8718b18b3696bd086bd57268fce5bfd3c68114680d48a034d2bf72ccef50486d3aac05409a258a1156639e3ae94dd40513d6c9940ba513e96c6322b80661cc4832702778a031f6c8b7ce2add4c4ce17a8ff7f29c1edb467520902195675cef4f2bb45a6f4d5e34362ae4ce8060772af52c98e652a9c639ea800e00a89a163c715290924beb217082e532118b417f122d5d2f24a69ea35e69df41e929a8a3d49c45c3896c750b15c73e650888c5da3e73e810eabd72ca974428a15f65988d9304d47c47c234 [2, 29] = true) := chain cert_232 (by decide +kernel)
private noncomputable def cert_234 : PLift (checkIrred 233 2647 12 0x5068554836d9db0330b825a47242863460022350627c36f0833798a969750615601094b6030ca4d351707d8ae942570a1a00f1519659d708322e47101a0c0a1851337854345d5601541ed4b335521978a44f6ec0004b101232c308a2a80e2485056413424eb54a9f37524ec0af03c0bf47747c7cf55334090925818326a6da98c8981c420467c4e29dc4fe7bc6ba8fd61f7d64793803f18378d08a16e57247e84154986b53971b732c89d4457205e123861e64e4ad0f92c55de72b07e22e4497ba36d83991776c4586b772c68000f18d21175e6e062e3b877d0684060612812f390981077c3d89ff03e8dc4a097256044210d6426111117a051558f10a9179086b394e30a134a3b57c7dba3605c36963457239d9ac4ca2e64b44635dc20f9a725a47a19421a4c10d722f0db8bb6bd1297387d18c90578020baa353a341365b28d9535e657e6ea35f73a8c74643d31409fb80b3290bb64499d1538a5a4e [233] = true) := chain cert_233 (by decide +kernel)
private noncomputable def cert_235 : PLift (checkIrred 234 359 9 0xa6967513900a28bc79969b8b10aa31f12d30c69f9223c12a71d929f87b483415c586f1ad4b1f32809104da395202f2901a2780b703a0c0d664c593ae688039543d2f45939110fb5d8b5e650f498177fa6dc604910e9c25676b4592b150c2eba5e5757d3b5b7894df20221c42a48dacbbe063d44c914683624ba3b5f452344b033d51d133100b14a347224bd501a72b96791a1782ac01ba13c9d8a03820c535843cd0668707515626f835947f45190984d383457d1e036f58e5c193b2b008a01a4a298da96bae509a6c26662568e4307b3226bc20a790f24c36645e49e8e6947bc82a72128de1a85ac56d386d933524ab97b1a569632e47e0ab682442228c455712ee0231dd2c03 [2, 3, 13] = true) := chain cert_234 (by decide +kernel)
private noncomputable def cert_236 : PLift (checkIrred 235 163 8 0x47586a21000802601e766a29049a3c7a963418420f2c7f180e8e31890a773a87562b715a3b104959597f8d872b025e544c7b4c049d51831e8c5432306c8e2264315e5c5e1522647a7f4955644950622a5601a2a209645e80568f0a8b1c3e8f7c24500a0a0b06626a43291d2183049a2c9c87387b6c2936479306927b75905877744e108f3b31074612457e712f7b7d361e7e79704c82115f3a52194f6396780f2e1d6f674164487220336fa10928274c266010746c9200538b8c883f4a5a0b5d000c4a616b9e892744163620031c326f422c9155083b703b2501551a74a15c9f0001695863293c7e767b5a [5, 47] = true) := chain cert_235 (by decide +kernel)
private noncomputable def cert_237 : PLift (checkIrred 236 5701 13 0x776426206a2590678771c5423a30c1b5819252c155c335daee4f14a52a5a593053aed315c1e10a6e9a5a8516c62a630b1985aa859a0205868815519136fdcc4351772c070b08100a2c1e70b8105a6d3d415154b0554a3abab111fd89ea3596ccd1f550cda4e5336665892c03881428c5c6a1760d9a8e92cdc66caa26d98f6e42a2d25bab175892eb76a4b2fc720a11a1fc0216627f1595d57d752bc914451443829316133f32b06ab10a606e5ab2e7810cc9423a484b2793e66bd755aa062a4eb94c86422a879fcc93b0ce9092092a1f89135f647a14a40a2bae7e21ec1c98d908626ba2181822460885a503029be63148250358794dcb0fa1b9449f4fa6bd37ba24f26e3f4851456e9d2426d675ccc68f47e23bc3c63909289f9199e5b957853a293c62e2a0ad44986896a600c1a1f6de75f92f81ba4ea58c9155eab551a9fa9af5216d2b77caf1ab468b76d43e663b8d8e0ea248e2fd5304df3eee9642ed72fa72aab27486a229a827152f883a1d10743d249e1305666e81272c334edce2c [2, 59] = true) := chain cert_236 (by decide +kernel)
private noncomputable def cert_238 : PLift (checkIrred 237 421 9 0x19f173f87c8775df3357458d6c10555d856086899a2288b79d2ada303cc3d034b55d496279454cc60c9db8596eea70546a8ea4a50e9a0769cc4e193bc649aeb842cbad85325735a2a4054a59be649297d70cfbde2c9e2d7b8f62f1399656447dcd34466c710094ec21144bdd3542f65af52906dac30be46dfcaa2fcaca1fda24b59d9f932d66580359b108f99743b8ccd3f27990ed81a55fc895f7b3d611498b19b102797191c34f6ac701d44591a33a79a38584a21abc6e7cf7b22d8997eb23e338fdbe476c5541aceaf2f1af9194a24b622a690f0fe7e5e3190ac54ad502da31d8642b52a11f81bdd139d0fde63e48ce889b0f1824aa25852fc12965995999f73456e00b839364dc3293 [3, 79] = true) := chain cert_237 (by decide +kernel)
private noncomputable def cert_239 : PLift (checkIrred 238 379 9 0x12abf728e9cf3d8cbec967934414909c6642ae13b54b9d36cc6dd68a13b0ba795e3a7f364142b235b2880592a50736e74c626ed1b3829e4fd6d41c4e68665758cd76240d04b737c05a61b4f9a2322373adaa20b865de2ea8b125ce4ff4e08c49479a3960d036344ec09e3ea0c544e1f32c3aad995e4b94d82020b82bbbb2ac0d49256a8f7721a65f5427e56c39673b256ac9e455adfd4447ae6c556704fd1b4da1b7012d18ebc16a089c2846876b3bbcd7371e83cdc087c38148a7a11d91e750bc4c7a882198458b256c35ef4d52d992a0bb2b787a2b14014542a78b96e4bf29bec4aac3c28d069f421ee5c1d299a24f22704686c391f28a074a01c9a54587f2e40ad9758a036c195268b953 [2, 7, 17] = true) := chain cert_238 (by decide +kernel)
private noncomputable def cert_240 : PLift (checkIrred 239 1439 11 0x49b9173d8d99c7bca1fefe54e503082c106c2010824f5391a30cb28894d7ca923904f929abc786b11438f849931a905f94cabf23413a3110f3ab7d0f42221d34e34edc3a7752d0cc654a4752c8093328a8e755851b199e44a51408af62a450c305d0861d14fa9653a9c39219752f6bf21607d4f675a3804e30187b3a7f5324613ed3e87f9b0ae59946494f89305c3c9adc3ea7e67d05d6905c4f87202205c9b27b3891f8f969f28818e37a85c9d5220229a52f83158c92aca09e571208efa98839beb21558981ecd6e460bf0914d7ade65520a640e60fe0b4a6142586c42367fc68a92d6d82c8ccbf5050485b23ccfa0c0caa5ab5926839620b2c40e439ab2e44c05ac80bda51e282b9209b34f5d85ad58ead61de8a22e4985480748df25cb839705c8210a87516c05011bb13ad4d57a0a882e0b1668b284e6854d57937e29a0f5729c61103bcf0 [239] = true) := chain cert_239 (by decide +kernel)
private noncomputable def cert_241 : PLift (checkIrred 240 13 4 0x733a3b946c8b68bb3458246b7bc4b0a3b1abc6008cab8527b48958710c410c570b2b65439a18c25927292c0c31a96948475b0a9201172bb6871ab5c63b61a888a16a9cbc0980bcac036100593448735c7c8a899ab5956a33571766a615a373b6bb05a33b618ab233b393687b2ac782c65c250501752cb29c [2, 3, 5] = true) := chain cert_240 (by decide +kernel)
private noncomputable def cert_242 : PLift (checkIrred 241 1693 11 0x45379ce60809edc2a66259cfbbf831ee9b9c7c99fc7841d676e8d0bc89b35a3a104e80d2cd4af0de0c76127222c4b627a2766b62402e3d48e47958f208b3a427e3399a501923538baf9802911ce59b98464690b039d1faba03d0a865156a461b971ed64a7be059875876baeacaddbfd4104d66a35cb5093f12108bfcfd09cd3f28a5f2068435845cddd61f9e6ee9eca113159b51788d8d4e4ecca4c2b67ab4692c794f905b128024c395092c3c4bedc4304270885b22117c02be7dac5d18720369e502149a28e19513634239f05e481984b7c1a0289fc10328e029cee7d82e28df1c8b13eca180d03256065b968a524abf3d3aa48480248a1284acf6d7bcd6d883324a9db9ef611b23c0e777cc4c931da59d825fb93677cc74a397ac1e3d1f50488a693be62f65c1cfb4f6a33f29e9bb0745453bb81b5aafb02ae47b2d058b122b5a00e9d0180ea86952890 [241] = true) := chain cert_241 (by decide +kernel)
private noncomputable def cert_243 : PLift (checkIrred 242 941 10 0xd9e320f7297c91a4cd91c23035ea9f839787ee3ddcab9785d6326c99825a399c06dcfd45e26968965fa3b679bb0604a138aa0ba7cbaa633e2010c68a73dce7158c0e791de75a3999968ad671577321c80221a0191232c00146bac5f005cb87d343c34091b84f36e08c9cd246751f67b5f1c4e38ae3672b86c82dc2957dd1f00a834bc8e9f28389e7536bc7947a085b005c9edb71be4fcaa0bc125db248141ccd0c6ac7c3a69fa157e81b973343889506d00bd4e2d8c8462b89c022fd97783b89e0eb3476067891c4215076f35f16b2834a265cf4c1131c682df88c08869a0ce22253937024a41b1d62f880cef9dcb9fbb04af54ee5d0ef576a792c32fe12a1191c9b12205b8753ad989d058bdb9dc503d2a02b512cc26ac107d39e8f0977c91e5e28756570ba715763f2d96110a1a [2, 11] = true) := chain cert_242 (by decide +kernel)
private noncomputable def cert_244 : PLift (checkIrred 243 113 7 0x19f3480576f2d06fdc9028a466db6ad89bd62ab0908a966e699368234835c507229692138046708e33596cda0133be81750ec5c6ba5af15172ed89b80cd904f7a348173db209c1c0bf43551b553a4407a400431c0ed332ad020930f1138e248d7d97c84e6fe0899e64226115b3847a387833c74cb11a72e9f4cda9032203a711ce1fa8cdf57a69038c0583b4f696949890e059663220220c2dfc38cfccc63f0e97ef6884777503268220598148c83840d38a63571d3683012455b292b8ab33dd8ad57256696822ce78923050d94414d208ba32f406 [3] = true) := chain cert_243 (by decide +kernel)
private noncomputable def cert_245 : PLift (checkIrred 244 4723 13 0x3f6c9790be61b41316fcf9417b019c485f7ec8f7670eb128e09d613ac2900f16d3e7b8b9ceacf3750318c71cc1d645a5a03c82f70ae98d8f7f0510443715f841a12ab37051c667c4951149f089a385f0d346b2b017980dbe4a2fc68f42504a14ea93b2159d32ca115cc1b561d25af3712cdd61a3b731102407d47ab1c78564c148e389c20f55401a232810da17712a8d00adc484e5982f40aa21278e040385a46a6a311436a179eadd1111ea0264f455933a18d2c37918b99f04d27a97d800fc7bc4636b30a211085ad65406418f6646483175e0f51e65b7491dfbb0b611531fe4447e0752a60ce4e6bd68e8b361406da14f858caecbbf1248f2c832bdc2921915d2c5504ed1444b4b12d2973dd13e4d654e7c12a19257737faba1ca233f461b2843bcfc1034914d678ca88090ed445049614a99adbfec449339de0424abd86482756f323878f40da46ce9166b92bd56e2c22b50ae45faf2d4c62f853fc2b62969680fa4e78850c06ce4e55d26d2d8519e2d963f0e22006a392389fcd9d64ea7ea32a0e92c4271896c057d24a [2, 61] = true) := chain cert_244 (by decide +kernel)
private noncomputable def cert_246 : PLift (checkIrred 245 1999 11 0x6658f21d6c31190cdd25c6089c4191e95600cbe45e4a9aa849b66a65ab6918369c3a2416805aa8d5dfe5d6bd2de73ace039a1e54b2541677b621a37a3851aa2ee9501c9b7a5453e8d5ae0e1f1125134690a0dbafe4f650a84610edd604e79c10061c3724e1fe777949998e6f55c15595794d258810171e1f5e1a1c953214eb6e513e723c1d7abfe7347a3073760306dbe8c7db0d12749b1638d216384e51d37187748e24514fb8e579a152a8e1eef367930064a7eac5cb1bd4a6899ffc6c42a48c923d580e913c72be8f6fd984407d83cb50935f6e88b8b849b3347728b06dc9e64b104d4788256b315b7d6676bed2c62406992464910d10d46de07200bf35434c586d7a5e5a687370a96aa19c7f34156b27a49dea535eb5c3bc15560820216e86ca6c88c443052d88b263034eead25477998792430a652092a9601d7efe73c49e440849bc387b13bf091e6f8e1a3afd7f [5, 7] = true) := chain cert_245 (by decide +kernel)
private noncomputable def cert_247 : PLift (checkIrred 246 1459 11 0x2c839c3029c0f0c344c14eeabd1b750879f9b482a61d66037d57b089b33289e47d9d1896abae953fa3c2250452e30546d3c2b443e680ccc20a568f488d4859c4bb59dae8891b421c42bbf892bc6234b8ada5f648d599e72aa31b21058bac12c9e550d3aa6211190f288faf5ac87c43930629cb1c35b434e9428859ed01e9adcb57300c00a8903d9695800d060198049f240b964811b7af00fa9acebca136f4e4bca2ba9b2880722951d3d95d2034226b8d42268e86452852c3b33f282baf87edf2018d6a1ca026d5a86351f66446250e38d0a8e482753a98001854a2de2acf8ec02e4a8046f6c04ec86287a3211e8f5b20c4d6635a8fb4d9823933ac7e09206847e63eab1fb4267a1dd22a0aebdad7850a351f5c63a4820054a62dba1ec89d85a0646d75069ab0e957c2890aa7b340b2b260d51de0d45f1b960dc00b7a9c2b5604457548ca581023e0e6665d6930cbfcfb429 [2, 3, 41] = true) := chain cert_246 (by decide +kernel)
private noncomputable def cert_248 : PLift (checkIrred 247 809 10 0x1548e170bb58f178638fdc18d5b07688315590094cf2e2b024ae83eabea704f17a185d99b6d9c031626156a013cd062805801c76de4cb8ea72cacc4a4dc5c4dba9a2d3241cbc85f4417e0242eb448b97ea19de3ac7092486343f170310e1254fa0c28350c2e742b043a6c156217d62622ef1a0ecdc118a2fa7041c6a4ca649f654bcadf8c60cc1192ba80cc25ff64b230b50fc82d4af4b8b5cbd43481640f199f1e2124f8030d6748d60b1753a4bb2c47b72b242694519da908068c4d4b140fc11298a8e39b4c24986519efc3f0eb41de3b46c724e45360d23ee67a7529a31f870c3b4843006c9a6c807202e8959aa1de037a7278cc423603d5ac561f005815650e557c5f0ac7ab714a40b16062d69fc508bb99507ff014013074dd26a1711ad89b5ad66a1cc61115360728b49104f136307f92876 [13, 19] = true) := chain cert_247 (by decide +kernel)
private noncomputable def cert_249 : PLift (checkIrred 248 2309 12 0x1905c651f50b42968e27423415b56b50465616c82f4155a346e8d07195e821442a19f7c607d6378de82480b37e71385e1812fa6fc2d81404e38e943711762306c7ad3061a289d13b01c3781d965d8520757228931db7dc2d91cc0a160d8fa69025a8665d78e51177b57c227e00d54533b0fd7b36887de18d4a03cd4df51482f6584e380d5916ae7615d256425f8d124b1587bb2687a14886010157846e15a76790832505781d44ca3fc51c81629331e7e87ff7763ce09e8393b63057e27a66df38d06754b1c17b835d87e3f728e8ea1b30654d225230d31d2262c181483d3c683926c85c41b75d6ed6427a33352de2e08cb28118f05e52003b32057001577f8a60aa7496bd4d35321845e836d8fe1f03ba8ef68871634c56a0725d85ca76000956f2b24666292554652738f70f44d073c76f6ec3fa8a113a4df86180274c7025043a70483770f805d8480326526d158e0fd79035115166c7966f40a16ba5146fd4747c98178716ee2f976a8b10472a148484a250 [2, 31] = true) := chain cert_248 (by decide +kernel)
private noncomputable def cert_250 : PLift (checkIrred 249 251 8 0xe46263287a86e37a8845221f0d57242e94a085838a0fe9529076daa084c77fdc49b6d13f18436f6b8970e44b42885c88a1a0f7cbcb1f8b9f6a3945e966f97b6e148ececc557304110da68f04241ca7ee00ac5eb9900fb9d7449f741c95afaa59170b87c0d9d13adb8694eae941210327d530c2b652ea254d992f567f4dc86b63bb866fbc553b61d59432ab4089508f2935bf0a900a9be8cceb2acaea5bc69dc170b3d0c023fa832208f45a3c8f0739c5b26f054220daf3cf26c1241071a7f37a08aa6e41d4c37453d9f279848f320debde35924ba44ccecd918bc822dce7f180ca931506b3ddb89ff5e676bbb48c8d1e5de256c8a41b6a34bc [3, 83] = true) := chain cert_249 (by decide +kernel)
private noncomputable def cert_251 : PLift (checkIrred 250 10733 14 0x1994c057dd7d2a5c90d98275f47961596f679a7fd0196664389dceb6d88f5d14a9ae97b2882184bc065a201b3070b9c1428fa7f2890d1b609e0d342e386929fb1b439c0484b465a5bf098658022124df863d5bf8dd85338e242f7397676338027b75974b9b55edbffa1146dc7badd281ba588326f65b319c4717545516b668d380668a68c34651749fb46d22904b3655e8d618284fda85fe7e688d5b25a158c572bbc56985b49707d68a5f4eddd34498a7b4282544614b81c885653106259aa07028a0b436e4d53e0a6ba9d80c9c9b2e5b91d04a076dde6031b149501be17d53c8c52038e5b4b9e7dcc51b78ee87d09bb0a2312785d260944dddcf7a320abe3090d35141e02e8168dbe8a91de344905186c2878a8864d14667e49a0fd0be99445c588ec1d2b1a2d954a6f485f32791dc928806f669d7607e2808f71506a29194a65323612b3b956492daa3969771cc3381631473a11ec39c22c138262cb68a139532f8696033ca0c5cf455e16a9e5e29e94aa62c8a1f55566bb42214934bf53ce097e6f21ccdce58525c6e72e23597b806953100ccb81301c24bf5cd91bd09c8103929123563fa89957b563c5aba9a9876f8bec631 [2, 5] = true) := chain cert_250 (by decide +kernel)
private noncomputable def cert_252 : PLift (checkIrred 251 3 2 0x2a2496294914621a11958900a2401459a0664985a4955425694900840890281a254112550496990220666409001588908664822241446145a4a999a12461aa [251] = true) := chain cert_251 (by decide +kernel)
private noncomputable def cert_253 : PLift (checkIrred 252 1747 11 0x5ec4f1200a0d765184a52b7a3add7f08ebcd132bacea4e213db9589a4b121b543d298e08da8ef82ed559aaf1ca0aa5166c1840601054d5beb9d3412c512838e78b505c858d0d890ce84ff381321fb2e5b3cfa1b9a1d52828bdc6d14b2e19c20749d1c168b4352d8a418d922409450ed498ed05ccf2dc9cac4aa690496345026382cd6e1f0e0d3309388994e50543f6cc78bdd88e9ba59e5641921435cd506a726ab00d1ca160b5cf4ebdbaa641ea90907e136406198a635e7123e31c565f1fc3e36f24076266bf81565f9ab5a787e21d9f07ab52739938b195c4f5bbbfa0c73bd0bd46ba59b5cc058598e9a3a70da3a390857ec6ca54071149745f48ce82a59e00cfa0b03441237a7ba3fe4985c59913a5f232bb13be11c221ac5570d412912fa434abd79ca6a52b1ea162edbb23f98689d72b5c6e07f981458a32dac0ba711f6336cc82f5e2fccaba7a8e44ce638a1c003c74d2175fc82d7ba5e [2, 3, 7] = true) := chain cert_252 (by decide +kernel)
private noncomputable def cert_254 : PLift (checkIrred 253 2399 12 0x71311e6ac81780d4fe3af1ec2883671a64286b46381298147b60642d19038df7d38646811851ee4ec8256675f37d27a76c628760f2372242cc94e2f99515e207b6c10278d77b01f87e431958048a0d69514810d67ec08c6770ba10c7cf7ed35802d54a84b63a7636782848247af07c8e007e3920df59c4c48331067ab14a73871973214f4e946578e48e2196aa2d332f0e65b43ca8b661b4f336f59a1d681113d40c95d66c05a51161382801a63a06434f4f151e91776003343387216f4bb1824a477e7531889123a731c17b3ce7ec6b487246545871c45b46a83437724148e6ee0c045d63b60664e1746d87734228220dc8648427550463700cf5eb2352436245708d10d649d7113810776560f76b31011441f01ba1298785446304d76ee8b93017c102d6285e46065e176366773782d7c537c8c00976208a22e62cf1b47416063074867614530ec0d44305336968a023675555821f1f883790f80012a7ef20c23a66f2852e85684aa8672f680659c3b26851e04bd1ae7fc481304 [11, 23] = true) := chain cert_253 (by decide +kernel)
private noncomputable def cert_255 : PLift (checkIrred 254 127 7 0x140907fad712f08b768c3f431f50e9025cc6aa6465c7c80fcb5967b7b420d63e214d0d63f04b0b3075f8948b68c4d9ec13759a1ad012aa058c98aec2917349352e4dbf5e4456197d10aac7ae32cf590105041f830e0d8cce6ea8c66918a6df61e446f8bcf12b8ad3b1cadff2c87cbe3e4584cb8cb7a823a0577eceb943df47da95215996c3f6d9aeae39c76dd0feccd0109e6575c9606d1278f4b5db9a5448ecac813fda6385d989e82cd333674ca0af3d32c9d6a76819128655f9fe8959190a06030542ae435e20ca9e5b04e4b253e14cba1af7d6fdb4df60d993662bcab [2, 127] = true) := chain cert_254 (by decide +kernel)
private noncomputable def cert_256 : PLift (checkIrred 255 2557 12 0x3c34d37fd9cd06b0221b09a97354034f118898b44c3728049335c24232e95fd8996be01f32d04b46a9df2205a99e04d87a65614ff1d51f98de6f22be5055d297e74b55325508b36415b0cd41f1a38943fb36f6586e235a2b91315810027812a79369e543c5c895299999e61873908d8b52fe75646f40202887c1b38cb9e689f05304b69769432f3769cf0c765420e1f79341fd13394a05331f3f19ef84f61c7d884b16e2810875b20bf2054d25041e521630059b91912f6645e50f17e071256554886201808f4db0d69657233817ab05c0c966a3191d503b8bc3c62887aa6da42b9b26a485926b9659346717f789a16e0dc81b7035bb65715428640a8f683d32e26d4d71953d346c4961651bf5f957e4436be6062f42c02eb01e7fb81a8bd79279a91699a22074b1433d32953cc6839ca5cd5d966943e96e4060ae67385e2ab45347680951308374742508c1531c96cb4997755d116086f6475f23374bb7bc13e5ba5a88bf4674cc67240f39c38a6c16cd6606f00d117841a7e85735fe1d9 [3, 5, 17] = true) := chain cert_255 (by decide +kernel)
private noncomputable def cert_257 : PLift (checkIrred 256 5237 13 0x5659ebcab29ef2ea2c5150488c4744acd85f3d32afb345141126729200537470222aa02226b23d187b2a190c7b05f81b3c3426075fa2f8530707275c8901a2465f9b24e8034a9a38dcc8b9f167ca6aacef5c520755d950943949f089426913512a150a001c506c5d08f23e12a282285b22f22e864860695e9db4b0363c8671a08bfa81b98fce48dc01ff46dc334dd193609d828270d8aa3212342f9419a07c566a1ca5c39c5a4a1143573c9d470230d3734ad0fd21805d590144430c5685cb4c56631933c1d3d91296e2b3164c28a40c857338608870c0a8995c9b2a957e3ac1624ef1c013cf75dd92884824078e5d45b83d21a0fe8ddb2cb2734bf53599751b523ea0a905aa9ac86eff8475381844712b31a4d3669c2934d845a1ac25d276312605028a53ada338f0a9739bf2bc211ad853694ed27e889b90bc0b88244a9808513e042e2f2b82fb010c41897036866d841c60d40c86449cc5111d993f94207189558fdc2f985fafb9f8aac12343b943b02a5469921628874d645249cb5f3d95631ea131636f38ecfb94fa1623a787a1874e3e16ec3dcf1ce517db4ae0312746 [2] = true) := chain cert_256 (by decide +kernel)
private noncomputable def cert_258 : PLift (checkIrred 257 2801 12 0xa84a9068280a41a368a21ac595faa65bd1a51db41364910627a9b885e55c07e6195ac8438f056d7930f16d58052636dc0810e613043d34f2030fc8be2f75ef51f44843736a6d32173766ccaaca86402aaa7e991a39c680ae540e1217637724bc3bc6484f89653076851b5ab57226dfa0a2e58d276e90a03b5e4ade7b32bd57e97a0919021750b51e803c7cea2d564aeb0924977a60cc0bb9163486717fe96483933f4a05eb79c3ea5035b74ac2615f798f3582729327f23161ad99a1af341a675fa5a83e103465e556a349259a6388a98a053bb23c62992bab29b82652164bf64992404115d1290c3137a2683c5564c298a59097d5da65b4da55251f9743461b3983593aeca1337680c5b09c5ae114a3c51d757582059b4e86108991374a32772532a73b7a3040206707420254a6dd1955a12ac52816e161a575ea2995a89734d16f807444073c21b3a7acc7ea41e4ea4805047a002a12913a16d1e528e28509481d3cc160615895af06d75148e16f05d881c22351087b0ad58a46343114b356689 [257] = true) := chain cert_257 (by decide +kernel)
private noncomputable def cert_259 : PLift (checkIrred 258 67 7 0x2a8340888e0aac1361cbc0142459bb0547cebb028daa61025d1c703461c5e2d3842ec8ba3544cb0740742344cf8d147449006722d30832e4d880e4923a08b49b95c6003c223e080289c89734955af6e31a3034a8e9c4645a0d2c3989e3d08531607c2aa26f54b5562999f3260e0652cd12306602258104e3662e013b1a590a7665ce0960c46235aad72a6ed4ba4329181278d8dba6ee8b087ef400162fcf046c44e94787caa93228292324dd927a8483d560000871052bc020861c0a4929932d4cb81ad90167ce9d3776f49a33aa0f00842d2b030520071ab599f6ee8e204865a06 [2, 3, 43] = true) := chain cert_258 (by decide +kernel)
private noncomputable def cert_260 : PLift (checkIrred 259 3067 12 0x91c0b4b9479c9ed05c77fa0d02eabcbc64c89a80b828f510292b2b8c3540aaf0526f33506f51a272b34b8fa59e9c58ca3200de3d011d7c338e05b52c152647ab89342f998744c077b7025e0dd9243fea4f93b2d402e9420598497ce36511c480521470aa98683a461270bb0618e50a93f97761a8d83251c754eb345cd509bed092a5981aba68b744f45778cae5bdfba4a5c8f591b16aaeeb27734634ae51e1598ae890b76c51f42a6fb441b925e11c24914ca8de2ab7ddb5a9d1505ae4b418d05fdbf63686263d1482591b7e5b379971cada0e54247c53991244f7aa4b018840241446e970c9335ba9ac8489808f486a120719751acba2985a3ceb45704ba530170e6d10f020d30366999f10b4e78b2b7d8f957659e1302c7684afe16a95405a89bbad0b9beb17d34a56532c42695945e56412bb6674245b6185e05b11cd6d74863bb06418332666256261723c85828955f394ae6b390284096a93550ff54b50daeb3b90050e406b21430e9cb34528f8b27778ee073a8321939715654c30f68046fb23325 [7, 37] = true) := chain cert_259 (by decide +kernel)
private noncomputable def cert_261 : PLift (checkIrred 260 2311 12 0x4ec4f95542e473405c66969f6ba8e81856027b452f5343e00d91113c289882f0ff4b256172b63b6838386f361b4c214a35027588e8261bb25487101386e6215454f955f6a172852d2bd1ae42f13502737d58f8a10140340c64af5df7460ab72c6da8bc5568ba55e59a4a142649709f15137808b34d1aa7757770da1f58da0fb1cf0107a02540c10a178f4653da07c10e8ae4296b63c98c134b18c0ce26e14d1db4df58c6f96e152747549a7c15e117e23872b1684892d24632610922e961019b7be6b77d405a55f4e75fe3767311706f47533355d987f82000f7d71a734e87284e4334aa74710d5113a48b326a44365754c5fc7f90810336ad1497f54738e686e3bd1902c672713681206224c08c67d6025b68645821e17788b814270170a47f62381b0f852666369b7735da1c576c47d7be7197993101283e52fa5031214ad3b71446f85bf7dd2d72434e83b77414835174287dc2a550712528824d8af70c5c865d1b037e4c66d54be46f30330318901c5510e62f80070f63b41a25cd00863444351453b73c [2, 5, 13] = true) := chain cert_260 (by decide +kernel)
private noncomputable def cert_262 : PLift (checkIrred 261 2371 12 0x14787558507f8fd2a70715004c84815245b46c577a5740920c281a7fa4f71184503184795da35124b78171914e0b468a8dd28d46b1225fd06553e59b88e7723131b274c02f4e27077e83e27b01921331fa86d0b97b988b4663236aa6ab8d80171773160f737b04b7517e48b993a7527ac9218183571ad67566e0e36102129235957fb0268d333d3c68c46102f301621486e1122a65572459376af04f0840515176708756c657b6b59101488b08a26623bc2687376e348564633173324360204062819a6be09d9341325ab2021e43080ba82908d4041397037058b78c68e38185aa45e2414eb5a119d6470e463538090b71949e7f76d421f0160ce9156a676c42483b5ee78e92272b5346d16b48aa8411d713032e1554ed1ab3f176881051d92186c45e6726651da4ca4e62122d033523a5635927835044bc12510975819779502207f53d28030a8ee14e6017c280d04009e8ee14d24b1632bd1ac61d2ae06a7ae1181e05d68d21c427d09f7434587c82cc0830e68d357d5d042202c2c92b014e4ad2c27ff7b2631 [3, 29] = true) := chain cert_261 (by decide +kernel)
private noncomputable def cert_263 : PLift (checkIrred 262 827 10 0x8d8a7bf4d95e5331c4f1c45a6245e1094fe76164af9581ac012c830a1818b75115c6419c95c3618458038014b0af6168d92041616c78d707e60740bb7430f8df309f93b204bab2859ce4a421da11821e000fbb34b215a80c2138adca5506c63e71ab45aaa85aa9817b82dec671bf8258a2181d8302a37219254b406a085145da35fa5c4ff0b5c353debb2a73a7e321f2888f91f9f4970aa1fba6e48c8d54958447e2fc35587c10001c36c0d46408b0830faca0b472939422eebf317af0760c5248d5380eed8ab41f9c08c0c846c6020401700e961bf51784872b6c963c56d5ceb632714a29f2b326a50b2c22a74add132a6d45fd7c1f5d1ca8c765704956f211eeb0194d21c420de71a76fa711488113f43eaa3846a39a6b40620400cb19b3a711fba1b3540ac72b8462c8ac1b23fb26855f4ab799a713c98932a4c40cf4fdee6203a0e8ce19dd4 [2, 131] = true) := chain cert_262 (by decide +kernel)
private noncomputable def cert_264 : PLift (checkIrred 263 347 9 0x4e136d68e04e24f53b304a6455fcd2b3444106e24db798a4390a05365ed2b62489543630286a6d279aac3a9b363760f29481ad7013792dd141a68d00952b25b4cbeb38e16819254126dde9286334302c8fd12006d98b5456cba502a6e721d8c8d40725a608741494dca80e02b025e5d6d92c514f3214566e84bc129e590108e3ab26d0edcc567620dce41698321b03a8cf12b2759afc32ff200d2303c77be6526ea78ce8eb95907a8242900b28116898a5446e924fdb012450386c23188d5c10c62979546ea9b1dc4418816c7d3050b76435a2b54a382b380ee8e536e8e1ee91339a180998e1a8e099421b8222805002769829ae8744a0c5491c9856a79b2de4fcb4e6a42b488946212091baae1632016a61786915332453aa9478a011d65f24aba3d1f45531192c [263] = true) := chain cert_263 (by decide +kernel)
private noncomputable def cert_265 : PLift (checkIrred 264 5107 13 0x6b731d4c9d11d5fc430856a39d7463e41ca6c0b51f0dd4f3a8611b1266dbb675e3b303d0ec64828f41d69d5c9971b7a98da74a80228cbc5a9c2c97ec36c424719c9d6067634ab0c6f216a8810ea02644a7467018d8e246d0488dce9303a8dce63f465fb2ce4ec53e9ec1a2cbc01a8156b8bcf17050457c1e51eca016d63469a48cf31a840bd87aab6275b09837f3d58ad44c97be03955b051407213a9a99cde560cf49770431facef94d9156e7b510c0d6428d4709182d79a2d7b45e686041e82007fa63b9621dc319c8c1c37a13863e28f0e2ceab0d1891b6adb6ef5b76dcca126e541222ab8a41482e0ff37a460c6b69b532e6716192973ae592fe56c8a2c411b10e910c5cf35fecf0270e21e5f90f5d9b9a6ecc20f6a9e32bac2fea0a11c1fb60a902a4e4a88d06302e82584c8552b0343424110063f40a2227e3b6a6f030b27c6b2bcf4ad8985308d7420c0fa87468741538e022040528ab80e093c9f4823ad19d34ab83678300d842b978e89395eb2105779f29e06a593631fc9d6adb767b49f631725e99421f85e8d2826dcd5c18a72e0ef3808e62cbc400a3d8468580281043cca0db54ecc7121b4602 [2, 3, 11] = true) := chain cert_264 (by decide +kernel)
private noncomputable def cert_266 : PLift (checkIrred 265 2719 12 0x7a2a85a739ac4658cda9e2a79b4a454ce8d36863a11159aa7f78f4a9667e47e9a2a3c7596e88db3115842612b886240548e7a551342aa0746a26aa1887228d5321b86f573790c95769a95f5727e014f14320423d75b0a769f0d4a6987c78b6eb7905143ac8997549327809769ed28e45c1ae272a338589658791aa0cd3a16b83124920ef7575b933d3893cc9a66bf7061c57984bb2a9a379301fd4501345e969169a2bc26492f47417a9bb66f49483c8cf2d2525a938160646a973f6e41aa0974ed44d5ac2422cf98562775a22f9c918d15d7b16ff7153994505e206b2b106b74e8d458674ca4675809a8c1422a669653341471fe6184c59bc91d3e16784730e63262190051b75024f24291335c57b496e9d276702d2a21d05ee11047c4e4a1f7cfa1103f0cb97c50c85768e1974821a69385e90725600b909b7cb3d673480014564a6b531c8249977a0396890317a1489341d70955f5082d196e02917a89b1030d460a64460d2769740c39c23098d82ee5408469a45141d61cf38f8047fe9b30a042c77b8288813a291868c701 [5, 53] = true) := chain cert_265 (by decide +kernel)
private noncomputable def cert_267 : PLift (checkIrred 266 1451 11 0x2b93787bc7694b86927af7c17ceb1b0abce811258261122c618f452a7630ead05cd193b90d7170b0d0843d5bca9996109599054d4364e3017d9a26cc20ceb5f3e903d56c607ac8acffab73666a2b010115f221a70a004eead5051b3dd320d422e09c376968eb7788611e88b8c265ce22c852c02cbbc8627c2602ab7e8450a14db7746221ec247e05278c33c952b32d1734bc640a4c76cce36e521ef2f88d51b84a9b9052eedab9947db645f10500e1312d0d17aaa30c8593312f150545864e9434bd8ec4ed2ec7013913cb0cb506a56427e732e36c48c24791c71465d68cb608addd4cadd610bf0e7d688208f89bd85a7ae3c8bd48512b8592817550ac9620133aac2e31ce938a39c59531944c19704de85c4d90b15691542eb5d52aacaa40713a805480e33fa064210873d392861e7394926a931d0b28add3c5e6827622069f200f245614ac1f599521aafbff8444ad5b16a86acc442c160861d8e425d770dc6509c179f41de81a26b0fe4c0bc8 [2, 7, 19] = true) := chain cert_266 (by decide +kernel)
private noncomputable def cert_268 : PLift (checkIrred 267 349 9 0x98c23589425fc20019657a574ba6c5f185d8a1991b812d1330ca1324b67d9a4ca382923902913d91c5198541f87450639398862936e9be8a85919b49c0d13cc81a3301510e0e966135af531f0d28b524dc30488c96a954025acbb29cac1790914a53fc15fd2b5623412cb673a1347b0529524cd2407dc685373d4daa610989d0b1068eab237560e8f3178ad36885164a248c2e52285d1387ccea68078054a28e49c0ac7e2ead1ae20983493a1d1f0eb0c5f3909555d23c2b911fc3a98b4a6c256f88c10bf4d1c038639ba31e2ae23a29fe224789d00552433612a23894ea2a17c4323a3251b4132835d998c47a8a9746b1f2e4c4ca1e3e014f9575d03912ff6b1c1565ea951062081289d3ea6589da56e361bc1611b990b92139088a6b8b48cad85ce703b0d9edf0833daed5 [3, 89] = true) := chain cert_267 (by decide +kernel)
private noncomputable def cert_269 : PLift (checkIrred 268 5779 13 0x5c1216cbdc01e4e40b4d24e0c400fbb4c1b338647f95eaa6072e63ab5d45cb475a259f6ac2afcf4c4c71651f1c14fd323533a1c47f55489ae841896781d26b6252aaa56ec6021489199cec784208a9e3ca86dd69235f1af86aa9aa7f3d15d2b30dca56ca30467383058d2decf92e00853110f260e4afdcbbe65cb8da839291a112c3118d7524711e7974d97047e88966e9604f9541b53e17c9e081be86012acc05080096479ea1d0db326c40057675b508d1d47ce31e40fd7d278a8f65182c219acaf178410dd1c243b8443409412a5f30a91e62b95b77840b25e9d37982248386295c25ce3fa1098f833df8de043d4cc451a4643ea329abfd5143ac8b1672cb7556d4b53745208df15744a7c254d30be83bf1085c572e514fac2055ab4ca304dc6a8c175380d5fdaf4dd96233fedd1456840e514e5068d0a5fbee42c12e5373a45e8f54c31c23f3e47cc7e2b33028f4459eaa8c3786acd13a3b98fec62a78052a2ec0055db37706bea57640a7f0c306f8a3d347be5cc72fc84092881b723fbae03f94c6f1c80364bd1ea858ba81cd160acff79db953680c48e817043a4145605fd48910f05b24f1d431f3514421d9308f30c5b [2, 67] = true) := chain cert_268 (by decide +kernel)
private noncomputable def cert_270 : PLift (checkIrred 269 1069 11 0x15905cc28f501f4ba312140775f1021491772f44049a0c217e06c0b93981a7c1661e16c0fbc1aac6704a41b2c1454cbfd68c131cc5cca0bff2dc258d531e1726c6088530aca59c4919420eede2adf0de799578c0416ed50abd75621f87b06e8540d5162526a2e7cc4b6f3a0560288bf70ec20b6b561521dc9dbef460e0d4d1f345e7dd23aed768bbdadad701c1e1cc9b15827a9e90135d2df80031a0443cce39df7fc4809fa5229e66542afe35c1340b8bb75ee594d370334688b92cb710b194115217e34e001cd756a9465aa82e25718ea8549c2f48eb6965e619acb634df0289a86b5b60090b88d3fa2608b425300af5d89df366a24ca9f62b64608713315ea8851b4777eaa17618b7c232038a9e2f22f08c2ea33ce38cf9b10a0bcd15a2541ce5a103317729e4710743e0ce8d22283becd1480644ae30498adb6b80d9b1ad13123d4090c80803081b38b414de8e78071947e20e25260e5ecf420106ea0537aa318411cac34627e7d0d5b0e72effc40158 [269] = true) := chain cert_269 (by decide +kernel)
private noncomputable def cert_271 : PLift (checkIrred 270 2971 12 0x3b54561b17bc9c3a671755246f95719fa5f47b2ab897e47398b75d13baf9aff3fb1eca7e06ca1db5022c8d14ae85b9de0be2d910a3b3a05ae74556e233516b4a294a593a3440fa873bb5797047b9b7d6bf1ea6381a09687526e06b76258cd95aaac033ab517652958262a4d756d6d10bd6886cc82f6c95e86b98d400d54da7e6e4a9934864e3be8b7988976169a68aca97996353b10b1afb939741344d064d7cd0fe117ab061606012c87845000481478841049a29364f6267db2eb6459191721151ef8cc34344022e1553df7682156e39610de8982d491a44c187027a111ed2baa29a0c8a75cca33a662dc3889d63faa6c1f227b8790eca4e0d64783fd16d1321fb5384b10511890f65162e30b896d5cfa650a0539b8035343a1ff6c777d362b8faeb94c8436e0abc8d4afc3134c6375ae87314a05d9a0d09c5645eca64531ac67c47aeb883e0ada86d99601680b0cca421d265b52340d8f63a338a02544c0fa3de06207681141975a8ee3c306486639d5334ff7a45196b70be96a191a95702b302d218b0fb35d85a1568e0b3a66190292930202b [2, 3, 5] = true) := chain cert_270 (by decide +kernel)
private noncomputable def cert_272 : PLift (checkIrred 271 347 9 0x504800319a59549457a8a629e969da60d187bf0a62c414926ac883144cd4836aba284da8355805411af99ee37d1883c531803e030608808db4da98ea42e7320969f1d58d0662fd03c2e0a7981bca3209591540aeb4a07806fba21613c7d93bb8bcb5a919e449c678f46cbc710427b595300c40dd1e8a61e056cae182542035ca25d1a105eaa88485e1f272a8a52c4a7809c8a6f39c6887533db21e4da7106510888b4c504910a8da894c7ecbdaae426c640ae74a060975a4acb800b174481db3a7cc1d44ec3093506f0098d16e0853c4a76614cbd0ad586ad0e14759a23980a7a79b54f563fd5975145a1646b276682d8d14913907323242bc47518bd55d2b564bb5a1509f3a21c9f38a91a70f79ca818ee194ea8b4540ca9213d7d53e9a3c4542c2b2e12c025946014054c23a441aa320 [271] = true) := chain cert_271 (by decide +kernel)
private noncomputable def cert_273 : PLift (checkIrred 272 1423 11 0x99e430754df6bc90832b4731cb4512287516751292dd158d4233a5b3a5008ad800a730ee4ec1da3d26560d4c456dbda4d29812e3dbb8d71367dab61d87b33062fb6e08d1f03d929a7e1b27b2a05a41cc4c8253262348fcb92095c0d09b50134d99f51d86075c33d57224938623eb20a3fd7835a49870d022972a6079651d39cc7868f57d2cb5083ec5434632d8201e890dadbad180e446a86077538d01c3c5650e75632576992ed1eb36667adea748b109b066b980e2b2c7566585873148ebb3710a75981a9234f441e483b382446901e5355385f13df0fd1252c1168e4de950bbf6cc03823c329ae0428598d96f3bdffbf6644a918a8296ac82d760a23a4d266d913018e69c2a30a1cbe4522d671eb70688f2408a0137927a216368c4138b8bfa39adf58f1ae919606e86f8af43d3485928ccccabc6ceb85466383e52e9c245f0721242869e000963e176a97482b0f7f025dd728202c27631c18450116ac1a4766f99f74ed787405adb5102cfa0d83c682c9ac22818 [2, 17] = true) := chain cert_272 (by decide +kernel)
private noncomputable def cert_274 : PLift (checkIrred 273 5477 13 0x2e3a172dd5d367fc451d206a9893e4882731d26fb239a80a103065164d9bbe9a2c1831e0ce51c40036810021fd91454d649850974d4106818a26e1c254ec7b98460e56eea720de0a859074a9604ac1c2d0319ca5216365c04990ac76e8ec37bd9c0c0b5c18a225a45907e1427a5e63d71ad01444aadd65db8c218770186ef1db0fad07021b1b15768ebe54fd1f0fc01ae03e4c4da8e185552a0252b69cf054b72294804442a98d4cfa28080f07b6a203e4314c58cc50438965983568d3ac0aa9f5285487d251170092c53c36734f468472e057c51800ada508b2ad5bb4d7aa8a297411a4360fd1dc640eba96470bb5bcb3642eaa6add129f11a38255d3cf4b310ba310a940f96e8a594733030f7a3c89328cf2e01a95ffadbe15c93ad3c52f47d481d58901ea556558da6f09b287524a8764c22d78218829283765d5616c741f81abb8cab74bf5f710b9dc896235651919dd25e07415e44db4a08578d307d89a802b11cc11e51095f3e1a3f68d09fc9d3a3663f122bc79252617d8820a2cf320cc52f22881e43df9b3cee897402825ebb6d8f45829200e8d3b823514cb6a67f27f70240fc04060f398b8191fc6c6f2a92214d7a90c0959f226546ef [3, 7, 13] = true) := chain cert_273 (by decide +kernel)
private noncomputable def cert_275 : PLift (checkIrred 274 4153 13 0x19aadf502f3491c465dd0c514301065715d89ffdbca49544c08f16aa53260d9b357dced57f486c198a486414b1286840a05111d5d7bea0a6fc2199d280c74d41388e886c27a32e896f8ec85c43270030e6872a8ba07c4b996e7a595f0e4f128b23742320400183b81f1831a093309445e99210e804c41cf9d64e9e5c81836e300acbd7a6bf71841154542cc5658956047681c1e001409bc9b17c9b170002ab75c993519fa2ef41080ad7a052d62c8bcce344d44fc962c166eee3e414b823ee015be1675c56f4219a0b88ad6f400a48e0cdec2c718136418b46666bb08601541ab1a4332c3fe8222cd22fd0a233f0f08ead02274c6d48958e485ed1f5325c0de2b106dabb9d8244f4b18e28ad23571bd0b4123480534e2950956570663b7390e457f2db0ac12ea8463c285119de60a28a13912885632d12b848f048b3e625349fcf0273ba0a49da3ee4610824212eb6660a2b4276a011adb6fcf14b6806803a4fcaa3873bb469e8cff223005c04a48a13763ba8822e402373a14a06c6c81ab648036aea472aca4be4eba072a09548e05a36a39e9af08a64568b3c6be5140772755bf833f5941c50c0e29c5c62ccc24a9e05849411fa611669b823c474af2 [2, 137] = true) := chain cert_274 (by decide +kernel)
private noncomputable def cert_276 : PLift (checkIrred 275 2111 12 0x37a28a6ed4583fe2103ce39447d3ce6c249172a64c26e69c26762f3de6385ff3fc4ef2f10442217855ae7af55716d6532674f134a0fb5d15ce7b14325ce2965c803a00643d0ae0bf7621513954271266a72cf7d10ee43b3c909712141c07219954a81c7d364654b66910e6a680b7b274106251164c3e059249b6b27881b17c346d5bd79b81316409724477c7527d51228021b515c15f25b6c122b8064733c97472795804be47555e35464142251e60b3dc5743a358821d12e4a94290ba20e6d302136a2d914237e80c5711414954b423e4ed38e01463024032861e48203982b77c7e55d23a923567c73a1ae5bb3f62c04617691120cf5bb21009e4b34af1d22fc5ea5dd24780f2ef61953325f35f60720c7677aa10f7e551316733b0c754953f6be0033ad69475d73e7ac5ce6286716c164245266273f6e96b06733397b771f0e16cf5706731ea75765b73101b4217736c88364e84245260a312e7e57b86e51c406a65264c2604332660f641915837d26d3a16674016947dc61243c5e61055796526151f858d3a94bf6937ba65b7222581a922950e4c31e360e5b86d7 [5, 11] = true) := chain cert_275 (by decide +kernel)
private noncomputable def cert_277 : PLift (checkIrred 276 2693 12 0x66f4688b960414b43147ea494854ac556a3b51d86b66201c5877b892f17c4fc2dd8c87d32234e38f243675d7d57a106873b3dc5796c1917a3d4474d340754e8c6a4c6900e207880222f78b4b97a60295370012b011478941e64b6067c28c11044835fa6518991bd6f12288a835553305643e46f1d65ed3349bd9930dc8e37fd36c2427d721d6e112100898935d3b854a29367d87824c79d30706750264b73a2051880dc6de84f5135ca7e479f34253e6c575f9171ae86d49f5c48350d91fc9010748e210f9958592f07591b555235078053d1cc67a3749c65248b23282c20af7e755a101803070a271eb8e972d3043e082645021407093760f38c67fa645d056846508781142509e0c1a7d53a4494a4a296fe7ff1513f59e317c57b5cc86262d14769b66d50ea044df1990500d78631ba37365838d0238ef1e34df3b35f505911a0ba2a27952d39688bc4c581139d87341d17029b2f97df60b0ca0003913a3953a7a3543132ec5c539212947c0d37a71c160446865b5e48949993f831a03a7388f12cf99b95115696572736a1d45d61ca23058e87e4e46cf40a61443c10d [2, 3, 23] = true) := chain cert_276 (by decide +kernel)
private noncomputable def cert_278 : PLift (checkIrred 277 73 7 0x1891005856c8511a241dda81101d88107c0a23cf838b271c0b21c0cb015490c9b6895f14721001e46ad4a78c6581360688bc08c979304d1e8072801075e79fa20eb5bb28a75c281c4a1413a4a2396e16439200c29a844de02282a4310c2053012199b73c423b40a863b726e9a896c4dac22869f035e3090d8e683a260f02c46a759a228ba10180c94c3904d7481ca442f3ca9b0e74e49a450d52bb3e8198f66b5c94869dcbf03094ab84456a44c7a01c4e246a86401d126ee4b420649da67618d1d14bc80e5a6d8432cf0e2f1e68e397286308851c19d5c9de466061dc442496830afd84670a499e8ebd30d669cd3970a0118 [277] = true) := chain cert_277 (by decide +kernel)
private noncomputable def cert_279 : PLift (checkIrred 278 1747 11 0xebebd0ce2046fac49ce996a3cbf86f9cf44228cdcb0428532b6e825caec73944ca78a30a0565665b9b73b30a79c3e3ca4162ea8d19cce0b5dc6342d86832e55f4dc93f5e7680f071dbaf59842e7e5e0170d5872ead6d24c4f85521deecc466c29bd76cf292b0046cca96aa3986fe5c30f75ca2122e16a566ccc500d5c07c0ea55d4c5599b92a5a339802e51261a574949f64fb21832a7038d8da10d8c318623671394a0ae8528ba4004455bd22b00ba91345e98a3687c39ca7f08df1bf765ea4067d2c0d19c10a856758c296e4fa1a2db897af371b57ee54a89f8aad230dabcaa24c040bc4cf21ef4aa1cc9ec8aa95b28bb5ce89108542024cc3236f8c36e8f7d327d70845d5b3b5001cd17cfe0a822ab80aab1fa43692d518297c80f73406ca296346d4c06f4d33bd39a72ce5702b387c91008a07851b68751f3b1d8ce2e711cba1f43e0c236c226252d5d8db7670555804d6f7c580528148ff4d1e455aeb858b61b9c99b0f04616715fd2429e5daa500d92fc3b11ad24fe4cc80a6d561 [2, 139] = true) := chain cert_278 (by decide +kernel)
private noncomputable def cert_280 : PLift (checkIrred 279 439 9 0x3ca7b73af26c66bf224bf56dd674663876c1ccde69463a56b0343dc9666c76c0d3454019402b0fe43ad044d45f9e67f8d2b355be7c9e5b4bd00bad7a24fb36df932e6c7670c930618005149cb9d8cd6dccbe90ac5036c18d20d5a92a4ccbcd44257bc5d6e1f0cafca117664cad51e0a7fe99729a8dbe1b4add80ae3225253c9dd4f2f6198b76561d4ed2fd6128bd358f2a52c2d413ef197418eb3071892644ea865ade06eb6860f6a33695bf0738fa110ca4e3d11994a48bdae7275aaeafd2e5e953b34f3804e935e34344b157b373a198c720a8b5970d66991aa954c0f15dab74be2735da73a106397864432e051b17025ebf4861391a81870ac3ca579bf5311c96937734b5f0eea111bb6b0f0241992d5c62f19f0fb1e08323e88baca1a63d0a4889b46ae42f8990d4424c402afd0b699d6b8cf4d9f97c906d [3, 31] = true) := chain cert_279 (by decide +kernel)
private noncomputable def cert_281 : PLift (checkIrred 280 2039 11 0xc1a837f8d888dc8e0470c2d73983e4178224e1d2106138de243c96bc39f503bca377c750a80ba24ac713b6f4f84cb7df2c73dfbe5061cc8e8f1866f0e741033adb7d1f91bdbef8a4afa984a9cb7475446080d0cd26f3fcf67269cb5c553889e7868c7b97afb5fcf56bb58c887afb04c13d39d5a8b144f1625cf653faec904d78497f16b3b2fb80b1a0b71ef3659ebdf9cc7bbff4790b7acc566641aead0d3fbec1a679f0ff5cb8a476a408c326a2284b16df1d3be72521c916c8e1b7cb11b5d1acba99a14b692b53636da32e373a294a4bad01d3d57ee62cfd376a5a7583fe2e79ddec4733dab2b205f2c3f00c9196dfb2bb03eefac3db1addd6b5502398959129ca2af43cb0846281583244fa233eaccfb73a1173f8ef13edc2ee28bebbc57f1b76cf4e3bbf4afe0e4dc60bf5b432e4c6d2faf84b5049408c2e17f8e2f68085c55aa621b6ce8f1b6c29735e86b325846eefa85e5daf2a47f959faf1d4c3b8434880c4d8a6d766e4e35a55c5ba2e6a7d13885f96966a92af955e434bcd5a0ba70e [2, 5, 7] = true) := chain cert_280 (by decide +kernel)
private noncomputable def cert_282 : PLift (checkIrred 281 449 9 0x148672a038e164391fcd29727956d913344f7882c3c5566892188f76f5b13648fe0b244165f35aaf50cc93216894336246f597356c2e1b89f2eae348c28ac3038aa4be4c947da676426b7e721c5157c1d36c3a521963a83a64db6a20d3fd2ca4281b19cce5886d74b1403d11a2a185c8611f0fd0f0e53c44d9d82685b712f46dee58afbb8e63b68bb5faa220721b1cf4b5aab64606c2605e56284288e49261986fcc592671364cd114e8ef4d84c48deb24bd3da238eace60a765854723187705bc71410ad11ad7f491e9a57d693771c904659e5cdebd087401f68608d9271fa0d16ac2f62199018b2fb469d17ae10e331c6cd844a3e587039f8c134b3102fd9a8f2f4688d6aabb8c50279330eb131005368924f1cd300f5853720718f52b282f5ae998cd3fa54a601854747685be0fd14a82d348e435b4732388c46ed [281] = true) := chain cert_281 (by decide +kernel)
private noncomputable def cert_283 : PLift (checkIrred 282 2269 12 0x5470520658d88274851ce8bf50a1b941e8cc82086255e0982b019f33366303b2170d12e64ab0728c93b28d00ba52d38065a5111f708970c32570d4787a06753c13d22be59a46a70b04121138c31175034d40c5d72656434c100733d2a445543d26e8c06ed5455287058828a143552c26e0a065c1500053c54e93347d12d630405949e3de87971d08b32c34e28373f6b226c7f88a533024212a7761fb3dd56918b0ba6ec4843d874a5531933d14b358323681a7bb10e5663473e940d6ee63e53957f50143e0f31196026c36b173357c87967a8af73d1e82c815433353653c2767530194e11f36245c82c266459519817627a6c95a484658a19169122e33f2ba2c03e38a26553722f181355a46f5408207c26a967b64631c4d88c71c82c323f8be27e58d8a63cd76f27811f24721f5510466417fb5452425d45402b539d59c85375408f3f612150263e7200430cd27c30a53b8748b450b17b3ae6780262511c84a642b3bb2f418e4f54d35132a41833eb7d72da0c02d40f70dc0445d58c72936ec2d75d751d5373f46428220380da7da0017334002551957a834928e81708807560375e0de776540 [2, 3, 47] = true) := chain cert_282 (by decide +kernel)
private noncomputable def cert_284 : PLift (checkIrred 283 2677 12 0xf15b1162e95902603d31676888269639df5d77156e01f766b21068431f34756184530708a8f93c900c3d788b386121a0745440635597f26e2ae51100e8027c16491e73ec71f69d9ca23549476c22e67e3dc9d121a53f7578b14717d1a6d3d71e60284488b181a6851683495966666cb5d65ac2f55854063d36c50009234c786539e8244ac4aa80627968b22575b9f82c148086b9039468f275e8ac9ae08c016337a2b76573ca449586686ea0bd1095db7327713e552e99a0d58737931a176c9f45a67f711fa451444a610882d24025961e38e88b9b77ee18e6137a54a92b792f4db6269d52575103b17be9444939d615b1312017874f15cf8993489577fe0793850024645426db5845991382d1a161c498b51c78124c84c1655334321b51d7921a0ba2c52c60d89263838e55557409e58e83b4d698b2aa4c07a82935df42f26e1fc1029766a71d26468687795175ea5bca231ac1921bf1de5e91968b744b110a268ac6223a08da2318f666e08b92b1be0043866185b85cf3122ce4f69c91bb5540f224d5b657f9c56f34293c64a188e80c1c55c81bf5f534522a7088869598237158d164ba5d1ec [283] = true) := chain cert_283 (by decide +kernel)
private noncomputable def cert_285 : PLift (checkIrred 284 2903 12 0x40e4030b00a047b6231996e84e456a0770de2443a64f36c543c1820d279a9ad0c42be46719f06218e09ea0f9430789f598b8076cc7ba7b03af96293500d9faabe04d3da6a15329904bd33b4340453b34cb5103080b78007752a44ba1eb6fe53f57326873d85a8e04da0ec86997ba503ed8e382c9be3aa2244b98573cf6b50c55d1939a185bd5a53a050f9cf50092583b92015ba0648672631148c7911a3ac0251961006ad091233f26d3636bd5313010039d8a078853402eb4ae4a06c92330b019840c682b4f97418f3069a275972d54717767f5d6b3f5fb6733af24fa784f938923a9c220226904ea1851e0239433064457598ab55f1719728794dfadc3c2ac02ee4af30c9e30618de8cfad372206f9b26607d4091ab268c8781c3ae734574141fb3d797996b173a12d871013b912a3db514d62834a6a2194f6b304d274aae6d72d79e77ea3523d18cf68f2e09b5601aaf43547287d7cd94f96566ca7968349da9180a1db52e9d353231258f9fc071b14a0182caf73b56be82c3a5a1013b8bf19b7ff11a8024da372161ae28563e63fd74940c835a3375d2dda3077d22d23a1949c31489da430a4403a [2, 71] = true) := chain cert_284 (by decide +kernel)
private noncomputable def cert_286 : PLift (checkIrred 285 2683 12 0x88b5565e85c414c27f3593054c29bf29557407a9cf97a83945373a4ca6137ca0019b510f46760c76c75ea6e49657d7df8fd8764ff2a97b06943fd9f589504591c65036957a22a467882a0a21732505927101f2350046517695389cb5eb2c116b5df9517247560ad09a51082f02ba4e7d75e704d61b3d276d8a39ce4130721b932113a5613af9271dd4263e69952cd4f41e1a2b5581f22d32322d621501d09164d2e49df0e38f15333726485b82108e96f355a4900526d69a46363cb37e35b4ce0c56901fc8b2a1857b13260779c98406158519c1c76c59b749503d3834d40406fa46b7248611272c22be99a6424193708c600091c95d02b94e4832907d83c100f7de2c38c66a74f282c5d67bf43e1f94070b47d13002424d0a562858ab4887618d63f90409fa8c369c76d8e10fa89096f69d5760415e02913508820b24be49300219c9d34d84b50e27c58402392e49532059297f52aa08a8497786e34d119b8001b82e388f96d04a39f21550433181e4c445886949a28486532598470e60995e96330893b6f24158fe5ed0bf6056c98e58546556f69ec80012a71a3a675497a8bf5152904f42f95eaa4e54f [3, 5, 19] = true) := chain cert_285 (by decide +kernel)
private noncomputable def cert_287 : PLift (checkIrred 286 137 8 0x2a332a0777684223683f417355304a3f4367452264541d2c500a457a2e2d2675185473257f38317109272439181b5e7a0c456e637f32551a6b1a1e272d394d832032102528842b6775688664871f7e5a48585d7807424a076a5f51566e5f7e5681222f3b6324026c09552b0588550e044b5e190c284255241913702d4339443b5d3049734f6b8453672f351c634f38307f17441c0f0a24694781661940252382008657444001011050167e6875494f82104f59320b117323851c694b4d2b600764136d0b3b7729450f666c684c470240214f3f594308782c3a7f1b3c2827357c05532054691f73575a873d6c2f676b33387d2c73394c16207c5d6d78754126226d722e38306f0285817042335b7c86172f1b2c41327d390831237b1b521c [2, 11, 13] = true) := chain cert_286 (by decide +kernel)
private noncomputable def cert_288 : PLift (checkIrred 287 37 6 0x211d431448419960b14e6827e47e34c940191372311b3994ce5427a41ce6517070cd7a24453c309a4ce89c3de48d00508549f75f21a75b15674d4844d71d44117a431809145b7c128f70290d80a02026389a9208938958c14a11001c089a51a65434e34b35b75589a05f1a23990900e15867c741079a2978d218d91344438960809629956105e2919032955e354218d3619077936de32184c08780048921214948c0c874d5cc7e35047858a049358108a08e39e19334191316301d45021509248970421d7065d76a189b61120c28d19649d01f3d8064005 [7, 41] = true) := chain cert_287 (by decide +kernel)
private noncomputable def cert_289 : PLift (checkIrred 288 6983 13 0x554dd52c2f9177e610e981c4818f809d02fc06586146ec211b39080c495021a64d8e378c866d399ee403b4953d96175c649c7a6939da8c0d1d29917231e0fe73d9405a9089c1192a87ce9ce6d0e245860dc1d3a9734cda393e126da591a08dfcc3bcc5889837606d047a7a837912cc771e4b3934b335951686ffa63596ed012a6d6f03066e05412063750e9669ae381cb1a9231ee958376c9eb3736f34b292876825c6dfebe97d4185606aa7230d07e5a3a144d1f94eb30614a1b6ec236d3b26b4c3d9a326b2d5ca1435e2ae9465a2d853e17b493a4567ccbe116004955fe3fd94ce4f6c76345e022d79046a84736b0f8a2d267a4c1285a5adc814b6a571bb5e424b5ac8922aad226f3a07f4d6754b29355b5eb770cc21a7fdea873de7a362a2512e16d2b5d03ad91b89bd67e41c411e4d0934186838a70faf584d5c6e1fb04a9dbcc9b913c765bb532cba98624632c6b1e5511948cb4839ed21ed051d27e3777585366a40b120a7fc5f65bb79ea2b9e3290f38e5d4e95260027f54f6a3c1af36e4dd8bb93751082c8d511035bb71ae42c1a9081016f942d5af22264ba5ec09d7534146b60fdd96153b16e0cc71b297604563628e755e181e6613a0c6ae98611e1d75acc74412f146841500378aa639b860384e5 [2, 3] = true) := chain cert_288 (by decide +kernel)
private noncomputable def cert_290 : PLift (checkIrred 289 5273 13 0xb90820be84efa457744329dd4007680423507d8e28968466942c4f350146993c3479074217cfaa8b43304e7d4c046b88911e816c2899a151885c0d9e90a1730322e4a86c28396063059134bdc6d690042021a93f52b760ed23c6842ef856c96487540a52980903e876a0173098fc73591059169520c3449283c62c45103f05100a0b18605848f5d149060e586e536815e560aee657f2eb7efa15df9c48641e9ce0b7315876baf5491008da2206c8ee618e3a6273507f37e00baf406026d51b849493fd073235a199cf524264f297d72a653398a601eaee1b33328914309645c1b7de776c3b0e70e75a2909841814354a1221025a3e673ab8e52382d801730335b492617aaa00eb8f2a7e83392a6199c60a568102b4957285de4a994dcca44712ff14025314067bf1ab218919732a029c69cf2b965121073ac8f497342e1f63980f6d1ad7ace3f9d205765e232d7ef04bcbb4e626c196149d0edf0ff4bd4130d0f3672e71f9c1a5824b7c041216686e178d162a3c7812c54652e571a39e008e0c5818e212479433d8d84758a0d41d327c769b048f896f82b2606cff537bc44d02550135c5dcc12f837470474b883215da515064e73e15b8ac9d2efc57c604ee74a9e28ce2fd81f10616ce8569be06a836bcc7514c0c0 [17] = true) := chain cert_289 (by decide +kernel)
private noncomputable def cert_291 : PLift (checkIrred 290 2203 12 0x18446225a6bf36869256071074f46d3585ff20e7fb0130df16a39f2867944d31687c22b67803f444b5f56b056a44c6dd1122fc51b12c4364476f46ad88245a59a6ba1244c47490088463b268309e87a6be0da2d62f331f45751c5764fd2df0f23b05a26c15055bb01114f3074601cf07d2d331c4c900b12456470205360c34a21c2402880691bc4b50498647e10c121a3192595771ca5e950e0b262835078223f1695b112287001937d0dc6e34180af5df1065d284151e31b1567d232042b17679957d06374509753c6cd0ba48343403610a59515e68900415212041b2612ac5ab0a95c81e612c0864a30ab7494910f234049e4076ca5d88737c356562260a4a21e31566fb5c557807422443f5d867c5655a11d86e969b3f24bb1406371ac8250da4e65af72b5341ab1c40bb2f37a61fd4dd5388954633437f655b7e089637c5bc5ec1a66c58876421736ea78307875122c1af3a960047a3e343f6b11ff7536161df82676165c6a10672181ca33c0e12a95745802be7698595536f877d7de3b67b333733432685c4eb5de3ea7d361a5f43453a23817961bd8773e126884b0ac6bf5b974c44932c68d60e7854b483e7ac2b0381 [2, 5, 29] = true) := chain cert_290 (by decide +kernel)
private noncomputable def cert_292 : PLift (checkIrred 291 137 8 0x5f0010333172158305544e60083f470a5f413b1a2164653a5c2f48870f3a421256712b6a2e3a4a4318441d5c2f7f07600c58321847834d65412b043f3e40412a8022426079583a0d0b7c76071c22210a6862260a4452737f62711a4b08317a207e235b77030c642f76563186422026867b6638503340600330592a1e61735e13106b3e3f77246f734009421e62520742474a557d857183290226375756112a80511f562005624a300c05132659460b4a5e446e145e7e80121c442c09435e2486276b4121713b6e4f484a3b3b015b4f3038385644346400225d00282e648181320985435c5f172b054045261b501a475e7f5a59801c842016051b56214b482288580c2c03205a5a781415042176863783506e332b2039213108573972264f40760f7976 [3, 97] = true) := chain cert_291 (by decide +kernel)
private noncomputable def cert_293 : PLift (checkIrred 292 1201 11 0x5a2b3cfd19089283068c847ad26d8dc1276b296302d70b0548c5af302d0b1fdaf721cbc149c92440a221e1788447d9c1b511fe5bd8f9d094cbb0e345d4f8499633b267e89c87bac014f4541a1f1ee1312f1ff32a6fc389ab38017c0d46871004533bf20440d93b38e1d26b0da9bc0d24bdc7289184f4d68ac40d214c4b1fa510768473a084e7c9c425090c5be2847685ac3163114808769e9c2245cb01f90405305b85f1d35a1088f70ce4429b1698a08481edf88e064922882c424642700cbea0ca20e560c16baa05bd10f39ebd438a5c2aa625a68e85c0199d329903e349bcb08280518ebaf12fc8e57e9d42744848c1bd5a62b1d0bf857a3488b07e13688cf2bc00582104b3df3d87593a97252ea7e0cb9d5fc7f2493c00832b8468341ca2503008d0ece094bab6310a7c5b23a29f0c9c84a15806463704793e7588242015b145efa894cea64a531a49aaf0e284548c8c0bc19f69a1599623e9100b9f197225006e4911267c96e1d1bd52a894aea9312239df01d8362e09bc32047ed592043255a460bba3d1ecfddae894108afa12242 [2, 73] = true) := chain cert_292 (by decide +kernel)
private noncomputable def cert_294 : PLift (checkIrred 293 251 8 0x467625cae089b67adec9960049401a42385b0bd9efc6e67268c86dc2b8aedbf053d847acd3825920dd9ea4e6b34c36dadd06e4062836bfb1a84d3989ee0bedafc485c7860a7b949e86593c5af6d0a7570017dae049685d212f0745f192d420d951c644d42bd4b14659f06425f88acc809c43874e54e70f9c32e9c22ff3f24fd040d3348e4da0799e0927d3b7185861d1221c46e68d42ac21ca01d21e5efa1fb24369473ea501bcb085f14ac5cf56800df99a34f475c709f4e8ada70b79dc8495e9c2fa6c05eb913d672e639378448213250486658f4a6dd49df2235862d34a12256f615b3cb5d50274158f05f6f3e6f0d9b9ab1c1f1b32a43051983a36de9909ecbaf881ed711d626079f2dea0742b8550dc6d97da90bab947d323524ecb8b02dc40dccc94 [293] = true) := chain cert_293 (by decide +kernel)
private noncomputable def cert_295 : PLift (checkIrred 294 947 10 0x3323463af8b316fa3d11e073d73d5592d2d96e0234938119ee3d564e0a8b2936092a539266e7b983dac773bb175513295859858b5cce36ba66fe18ba98b304bfab55aa3604f72c4ca54c8db8ade06e420b60e5e5563ae3a779084876314287d122e78b30a81ad09581e5551baa880d58c946cd7b4ba1fcf96169fd76a4ea8364cb2f81f45a4ab9632b48431757f1a1d258102fcc4388286839e0cc3b1c81bcf570c78dd892d9a935dad53057f6ec515af28078ab32ca6b0f9f348407ef9185712319e1630a64dbafadc8d2d09c37dec3ed330d0019eb60e36cd3dabb42f1ba972c865260587e3a8c4de12e45a8f4cca9c4b20d0ac573b322135ea36bd939bb8702f3ff8dd8162d9dd424d2e3149047dc5935b04597223f162a00100225a9a69d6581cca302494c8c93607170154b97243222d6682c0362e713fe1eaadcfeade9dfa2670d5c9ddf38649276f9aca4991edca46f9737ed3be74d15c9a749924b1b432433bf5b6d949b82138c414825105 [2, 3, 7] = true) := chain cert_294 (by decide +kernel)
private noncomputable def cert_296 : PLift (checkIrred 295 991 10 0x272324bd2ea66a3b5e1c89f075a20ab7a7ad702e94db725b77d2079c61378820e6c6887049bb02e3c716b02a8d9ab4e7ab5ad785e83b93b0eb25317e67ca18578b2b8c22c6576e26af95f12a87a0658020a8187f2c9e4b9ebd466e88c0a5a12a41a6368438e73c2a8aa22ac417b11f06cac6c394569532be2cc6385b4c9c5604dd88532578b49bc2e5769b8d3c826c2ef4c676b8533d2596b6041dd6015ab0453c59df11f4a0d98f3c11cde5d591a4b9ceef35b7885681a46f239e30d022aa628c17729298d4f16ed8a83e034a8e908b8922182cd67d80d54b45240b7ac809467475c98cce1e6c6abc3e63f40eb8891f9b93aa23685719f3432ee962eb3a79885159bd0bd2732bcc50544ae1a78ad9c32def0d96ee73793e7dd4ec10b3c212503cd6a560b3cbd7f47c675a3e62fb356a30d4362bbe4f3c6472d9f3515b0b73360ec91c09e6d234eae4acc0ed5da99ddc827f20f478cd55f8ecdc44343814fbe71368cb5d99864b87a466c5a404abb4c031 [5, 59] = true) := chain cert_295 (by decide +kernel)
private noncomputable def cert_297 : PLift (checkIrred 296 491 9 0x9cbd6a4705a377abc32370fa4bc070bac0e8459e2b33e82a60d0949a2d71a53be97308f01ba346350ba175aa550b65f2b145aadd77cb53d3ace0f7db02376b2a2ea3e8bdd201b7157ba20d8cb82812c54ee28e0ec31c49cc0e559cd68380acdcc1743186cc55ce1888d61c7ab1001558105675778c546dfc7634f3c4f1deef2c38161dbeb241c7bd2a91ae09bce5e16409ae2949371220951f3b001fb0151199d0a1194b565a37e384a4522350adcb9af2822d2a15720f4f24b876242c36bfe35680776edba9a1b9f316a545778a5026d315c730c1e3314aca6bb2510028ba986a5c3a9ec6a45dfc495ca787e845c47ca19531779a4d470d05dad612e61401bbc883d47701332e07f46c0b1d60baaf1144cb402e45a6724ce5e2014938e896beb55fde042f424d3e3a504f0d6c12e9525524b73b57821cc4189a6686a52a39270644cd7532043b82b8d040224d [2, 37] = true) := chain cert_296 (by decide +kernel)
private noncomputable def cert_298 : PLift (checkIrred 297 967 10 0x550431f279ec5cd05bbf48b40b64f837905926e1c4e9fbcca85c379f5348375544b89865e1c9e9aa576f179487c4cd0dfd3069611c1e039b5be2c2940b288097a32a50adf5e00fa234ea158053862382d307b2ce109588b87700dfae22be1fad02fa4c2eae3c63d003587c91d5bcadacaef968897830f4a32ee92667d24b1c933e68336dd909b516c514e435558be0598da1e181dad51fb8d2071ba6d2e8e7987b7d8a67fea743778e28b7f11871a36175695d0d7d5b29b3695a392977b1ca235b2ee96e9e6a6cb83708805e7aa17f143144f26746de48e2bb92f9414c52f7726b308909d1231221dc46644eccf2d9718a22afc919552c2e73f7a98fddb902e54404e13543af2d4017053da19c940ebae136baebe488c53687c094b3f4e2de524bccd85f8865374619b3d392e465d24af31c4328b0c1b3c1b91e0903e6b89e2b9227adf7c609d9033988e84ed4d9eb733feaba6c591153ce86f5d0284bad97af74d2d282cc2ebbd0c3bf094183bfa21852cf36 [3, 11] = true) := chain cert_297 (by decide +kernel)
private noncomputable def cert_299 : PLift (checkIrred 298 953 10 0x166e186a3ae1d19410f71720edf405da486e561911f9044af732744196b2109a4884708c24ad3c3ae06f1e616f554c0c2dda1e552e254d7075fd05dbc068b5192b5f83edd12a13d1a8c6fac266ea49d5947b17a3862bd039e7263564f13c37a6734ace0412243265c6205af77a5e7c54212885546f6aa64cc706614033236921b61983e8de7843de365245336d0b1563b496c1617ed6a1c218e35598aa9b85450365a4a1abc492524995a4e5d2312f1c32889e925080c1a0a42d891b59ca0ac28d94d26ba9dd925d6fc8a8cc9aba13c62362c051b6aa85c252b30d8d841f40876498e0bcd910b59d859980d68a34df17a1893016d503d905f0d0a68dccc443e91168105187499c574e959781843ad691714f829971233af9c0b07528f1a70b897246ec4f46151e7f00b7cec9bdd4ea05bc43e764895767b72ccab22d7068ef42455e3451f1841b91074a018dd883316421b37b9c9562257a9c9ede520ee7b3149915be3864648086e1ba5cc58e102c2126449b5f3 [2, 149] = true) := chain cert_298 (by decide +kernel)
private noncomputable def cert_300 : PLift (checkIrred 299 2027 11 0x1c84a28807849497cca977d89166a847910fde510cd09228cc5a6c63224363d79cdf1562c393692210bb454b1c3a726519f60b600d72603321abf72442d0d09db51a68e36c507e8a937ce6b1cd8dccfe4917bff7033259b9c56d907c28a3e2238c08e41877f0253249749d10d2db4d0f0e2ad0f230a874d3c237b93df61406c5a3c2209acc32964fd6686312d487e298e500f3138bb9bef58af59ac448eb7c7eec057426a7dac973cf9a0564a048624fbceb944fe011140bbe58335c9d1fec17411200fd6ce90d0470b31c6bd9824c9c6a2724388f1cb9b4a5b25431ae7871d2022eaf41181d32427b218068594e546a670911282980872820df26371b0616844044a78dfb90bc4b6e974527883c880046b4be7ad6616d7c431bb09c8595e5082aed6523f5e5eda365aa6ce75234737b3e7ef350725e7fb77f0e9c05c80298513f24d3bf12f4384a5d3f761397cd75567e81001b4a27131ed48df10933ff499f8642b79c63990875a03da5df7619c75307c54832cb9abe2128303eda389b2d52bed390cbd44c7e9b1566f2602a71fa1937a37e7f1c37b4652b8828f [13, 23] = true) := chain cert_299 (by decide +kernel)
private noncomputable def cert_301 : PLift (checkIrred 300 5 3 0x226046a40da90932250109b0da2cc4026c261c65329a49408824a2d14da45126009129c2914984db8514893106d46c108a42229424348b81271029b6c348191910371b6e421050c1085026a24042222db8c991081a6a46a449c0a06006d131c2d380b8e15112904010d40d261368a2d9 [2, 3, 5] = true) := chain cert_300 (by decide +kernel)
private noncomputable def cert_302 : PLift (checkIrred 301 18191 15 0x172f5e4a40b8d1290dc652c6b14f8ebc1e05eaf351f681c1620468ff59c213162ba8b379ef8c66c407c37be1e9b6b361203d55e2f923e6e965495dff37fb35489001e98014d856812e85c9094417a4f8e9ed88db83ce29e30d482ce155a4aa6d4c6438a2f5eeac17f4b6234fa8d94a358381f2a2003f8c602ec327e8399012700ae87df0c6c8aa2a974db648692a584ca4cee1f34f6a93b96ac2ee4c4e585f553c4cf612a5a63671e44bf0079964665da309594597964db2cebc78f3cc105ee95f88d718ba69ae6cbc677b7e1410f0051c8da5885d4a2580225c0e542e433b43d221986e922945944ad61847cf8451ce0dd36a946bb4a15bbc31e3a235c98c46b731d411fd31e9e4a5fecd9484538f5d1cc838c08a2a2d9152cd9d21f73234114cb284b7aa75878d82f1c8c0923b721cc1a1ac514bb03849f31c078c256982c189b7320fe604a5674c4a96af506c081c9974403738414bd40e98815a0027acaad9ef50c5eb84a17120e74ac41734ac7172d5ed60dc0d6d9bb97e1800c412c01e711943008a7a382a37da2631e99b92558e24d95e3f28d6679e77c495180ad0e981fcd77c330d2571190543520eb8bfaa1a5211b4bf7ad69558bb097d06f02e23c98207e53fec8c0c70db33b57ec472c4f31769373e5cf5cae444a6e9eccb8b35bd1c19a91399f1dbd7b7fead3d09be811837ccc7b02b51dcc851cde840c1af2e3fc238820bfc641189111be38289915ec8ea1055b9f5c5af87f143391e0c4e581ad4fbd40d661a80be81660be3183e9fb98181f3f [7, 43] = true) := chain cert_301 (by decide +kernel)
private noncomputable def cert_303 : PLift (checkIrred 302 1493 11 0x1b507ea574aa9bb4488942024a13b8e2c640c098fd01cedcf445ac2204be9875265b0425180029a1d92ab422db15be1c35b4f71f87a0bd2599430ff4d0a443b69743015db7668a4258ad6b888008a224232c5ecb45d916c3da2d874ab0ddbc0dc9a8989800778dc9b5274921e8a39dbaf7790e1894ce646c7a60357d9bcf310f3fc070d9c5531c429588b5c267615b8d63091dc7d098ac041e95835516894ade00c7308cc952bdb5042275110a1066285991b42982c9a8545aa71fd744366cb4dad78a729d3acc1504390c1d9f58859d1f0814bb458a18659d0102f7cd22458e70068c2a42504bda2c9c922b5a4bbcf6c8a3a475852586bd411857e20605cc8eaaa7b0232cb5212221613714b3469c80984569cebb2677f2ec10c4e06d2da111668196584305067ca3e8f8c298118e38814a88f481a152ab80ee24c478155fcb4cf4a8f0a6a4a9971c3763709b0c166cb28927f765dcfd64170b72dec99304ce5a5037486b0acb0984e220d821cc0ae20469cfaa0c0eaa404647ab6e695425af2084bb2c47ea467a2b32526fcbf5844933ba89b29a50091a31853fa42ee1d78 [2, 151] = true) := chain cert_302 (by decide +kernel)
private noncomputable def cert_304 : PLift (checkIrred 303 10193 14 0x113c79810f42fc590611250553961fb36e6572c17a49ba23d18c040889e82d5d707647024380dcdc164558c76069ff41a513ea340ce3b0b6dfa490b5ae9308479d8e11d7c8fd17fe6f8e0c64e1093e984906118adfbf98f92d85305ce61d621ed26da24b0c4419894110b9370db146aca7724229f5b840e1cb2b44f9d6bc5ea973b58a908e4d9610d85130aa4a0a6dd98810cfe74a4c9cce796bdaea98ea0a90470d0589e904e67b647773665ce2b79b711729a0f7991cc218dc64c79b5d628aac6a96930f4c1091f0676e8bf72a85ff9957cca785e5104797164c836910e6e9e17087d1ceb7681448150c73728dc0f35c7d9e716edefb0341ad35fcd0204ce203c8ee936a57c54fa39f14af98801e57cc427e8425a3a12182043f64a764935f5632691a65199d1836515979dfc87b099db4d302d53b7a45e6462c1ff392d5f813f205dd6cf864091cdf779140ad9923132c00c00e897bd25608f90a6059ce802989bb40498ae7999dc00559557887c122701611381b588106a982a77101def13d88192d9a6855ff449e4911108976420659bdac634556459b7df701808a84803e10c36943ca4165cd270449e010154fa9da03322be8174698533b929961c95285f5234e0bd669d6c69845f463c28c876b8e1af230995f6241a4c263a02272ac58135c93701218d225a0152580d4bf6263194540e088c5055fcf6609a6353de02211995da7a150697e604272789a5b0b145d5 [3, 101] = true) := chain cert_303 (by decide +kernel)
private noncomputable def cert_305 : PLift (checkIrred 304 293 9 0x3346e3cfa59a5c165814b92181720a4cfc4145384bc0a830fdee891787528929146234c790399448952015b05c1fa71441d63810f0cf0e2c0e077232adae4b533740a0b4e1d620bd67b4d026f82356161531389a0e402428faf639bf9db090ea321c1a778a9bc8252be1567f5b2c0410a84345f4c35086d607f91251607420c7992ab88a8e305f351a4e2b241894b2993c3a910452b991824f2d439f45c1e2fd9e8e0ec4108f37c078140a4593d580036371771e39a85461d080540ea721c4d62cb0b09e44c635210a2857b2c03c7a398fe347600149ea8681439402d4198d0a7d5c8357cb166a9c60b441925da30372c58eb80e040fc2788b619a1445c3974c07f355231661ba84a4b5a1254e4102b704d1a8d330d232178813ca44926154ef32c3494ef9033d6ee26346512950644052560b120c6f290a796cc881a4d46c7512b0a2334f0f88eab8ebf14a0e8241c2a738f105f663 [2, 19] = true) := chain cert_304 (by decide +kernel)
private noncomputable def cert_306 : PLift (checkIrred 305 181 8 0x532c74294f6e3c6f98146c7348b4156856308f50035099181f8a887a1a7839928a507c66b46631164284197d3b1852440f9f0249349a92359e589bb12b02a713b04d047c89140f44ad0a9176055784829e78ae887f8521480a51b3a3a9005e4266ad86b18836594e2c26268b4c0597578d523a7e33a103095a0461266f376b107a79736b689b429d2831422f803c00510d5e3a077b46381273a65e3813b20539598eb464512b4315a2ad69569e1a044f2913adb1610f1961a7812db35a02723faaa60371648d857a4716441847399a6f0f316d8c322957599908a369af4c924c8f9b5c4ca1807175827392b2526e96012b278322a25d18452d934d04354b33173d47a19fad034527b04d984d6d623a98aa62068b3baf069084341a9e0637493351791c93a5460588994994851244a57d33 [5, 61] = true) := chain cert_305 (by decide +kernel)
private noncomputable def cert_307 : PLift (checkIrred 306 367 9 0xdcfa312ca6656128c1b613495746a2fb493c6af88f24144429198cb8403034046e7b69c40ae60d4ac4754582a5bb11261f4a02a8795a308313ccea49f97475d67e234fa97194fcae0924843628c24a3440d8575d57170c65f2cc34d8789b22ea760aaa28ae8ba32190d0ba76aa7652a9cc6cd208dc10ce29d0cf73a8aa7114217608c5a0414335bb2a9c9b9215510a40f4033484a6a470b9824340a3961c29e0a9101044864f2b5431daecba6c48d7d66288054904f59d8acb54ca2359605216bcc892c48d48f4832d83abafa6c3e0ea4f764b4a406693b0d46859b064c797547cd0419fd1185664003a4e3d09a2596928ec88474a2d369a7523850945053bc998ea86759178bd1526c4e535100c1563a339a975992bb4d0fc9f420fe517b25aacab5aa3126a7129918caf7f3d1ac345e36880e69d92e5c73ac38eb965129b6be3aa616d767f5f42dc4d0754de0761209924c250db8532a0 [2, 3, 17] = true) := chain cert_306 (by decide +kernel)
private noncomputable def cert_308 : PLift (checkIrred 307 6689 13 0x7ce300aec5692548b8f86e1adc935cd033880d2af31ff734224130645c990bb5cfa8278f1353b12949f71ec81a640e8f955ece95cd16a5611187893e7c939f85e94b0ea0af660c41ab1c82796a81c941387b2ad90361b3d9bf769d7814f69195c82b1d17c80226dda19ce639d7e9935013d1da014c106f6948d958637df143bf810194053197a12f424cb5864c3be24091313c4ade666d82134c572cc84764db50dc5e82b783cb9c2406a637123849cf45198c1317ca65e088a375c75786358ada39db3d6f781e468bc44d68ef76217926d7ac1f8c0a9b72f0a2d955661cb0c10d0a733a281d36a491309f526a418969ab284551d21e8d21cba0fae5d2c3a0eec83ec2b1a1afbe9597495afc64c8d5378a2305a8fdb6451009b1a7fd02fdae701a5aca3c436c1ab3dbbf1335c72d2392b252922e34e2b18b9769199e8cfa1ecc8b971e866e5219ba102942957c404123373a61021377ca9face14a1914689084c1feec8c5e1876ad251d4ed5c166777473043b942cd23c9d9c02f278f9240fae4c6167418a34bb570a0008528a6553eb7b3d033f27f399750b5e992e0d056a8b1bd6037f0a1c65314341ec7190fd1a0f6460383fb43b179db838174b18ef3af1b0269ef8bc7e90bbabb97f72d8cef6d442233e0c07d798f60c92dd9f4414ad4af018a93824fc19cbcb304b3b6740d41b783e8 [307] = true) := chain cert_307 (by decide +kernel)
private noncomputable def cert_309 : PLift (checkIrred 308 1171 11 0x750ff9149d52ee36dad22949e61d5f2a42c2801420d55070405b0c5794c6d159e09020e076b5384a441b60da0e48cdfc940028cba249eb722c818dc2449ec30fc8f66602c42400e71ac41cc27c7d22988689b4d2861fc18a2e0b8d824061a42c473b6650c7d20925809251d551c54dd1c46420c3b523cde0c94146462932d0bcd2cc02104eac592f90b522c117921b6804c1cc9137c2b9c86a0018671044068116598610c10283f203a0443cc7e282ae7ac691d2b6491e5052caa54745e883a144d4b14d70bc16e4090e93473e21e2caee6628921501864ed3c0bb8f0829461a35436002054472250ef61297d44a84572bdb1f4e0d67347522ba598c75496e9dbc91f519035c0c495f6441051d25e61c5189ef6fa21c893186feed6219ae6e4b2563b8356e294818d74da925f0c584c4d59ad38a4b47b63aa9b28262965a5957e415e41bf692a50ccc49078baa4615a248b04781464e670561a8b5ce0886b05f0bca0def1c28604d5d0a7487e449859ba88282d79b5213af785c9c559a7d996a2b8ba95d51b857142a16e02b38699553bb4832a95d302e2b8f44a382b16a575798fd29502851237 [2, 7, 11] = true) := chain cert_308 (by decide +kernel)
private noncomputable def cert_310 : PLift (checkIrred 309 359 9 0x3f8c9ae4e1233d6635213e9b040f6719456ee08ec81ec1d362ac00d96c15ec90c0fb48ba642fc70835b6100deb335b45abeba619d9548e5d236b2ae48d2c4ae78c3dcf02d59bbd68062e3946a4da49a0ecd593ca930801583a6547679cc506e5ad762d469686628ce22068de574181288415e92d886ba4919dc1e32582b5150a1885238370cd8676508784e56a4b6d6b1b9b03a1f5c163964c1542025a80b1a072452842102b80a5b9fe6a1247430caf0638059ac6ad8baa4e5099e10ce34fa5058f92c8a59f3487b50164fa4ae12c104fbe1e83057d3954917d040e33a378c9a250a691023623122d70fcb0b4d05526a47e1e00960e8f0513a4c4505c2c55a868d59bb91222780940eb65c8a808e73a3bcc697aaac1d256224d8f93b515284d1f9b4bd6ef22002c3e640dce476990ec68c4077f0c10a2d441f404f946c5c18184112404ce67bf9011e27ad0985e864ac167f918a00c6d93ad25b17 [3, 103] = true) := chain cert_309 (by decide +kernel)
private noncomputable def cert_311 : PLift (checkIrred 310 1553 11 0xbd0c09cb510bf527b3e46d611d670ae8ecf17b6d165c5114d9912f2dede37a021d9339da0ce84ef0c417f0305cc3839b1e93c8c362c37d92aef8752e83f859108bac6aa343b28beea06940b43c7e45b468b844dc79bbadf549ad7a6b1ade05cba5b4544c31b44c1cad73523537a22316e6187c18906c5904f486b6eaa116275254b72dc454b3e9a6ea9f9b59388f7467ab04752cc969c069a6c2373c848cfad3bc5d9a4004808a30b2b8c602c91f35314f57f4b6300248d7a903c9258f5a880258c05791f220e7e1047d285db81104d446a03cb8ad35d8c28a16b7a4d1d2a0b8dac97a15264b8462b792cc1d155acb132d6587301abc815a1bdc62638ef7bc46feff1bac4b5bb0b49300b2cb50c990fb0397c09b2524fce457d8270b943515c556432f2cccab1bcef6004f18f1774eb247687321e4b0c78e0a52802dbc1628cd58aa375a56e45c72535d663a73355c826b9b4b2485aabd660042833a74a424d5e4d21a069becee0d77764e9f011bf543e6d33fa1d5bc028fcb5928e2194f005561182a35a9828941a2b3047ed1dafbbca91e5050a271cc40a8c88e6c12f248880e7e195891dc49c6300b [2, 5, 31] = true) := chain cert_310 (by decide +kernel)
private noncomputable def cert_312 : PLift (checkIrred 311 173 8 0x8c480a70a9378f47132075a3098c772d3e967433235675960c4a040532ac7c6ea3910d4515763ba3a57aab5f6f832260697659266e74a30b9835a48e15043d664c1c3a7084700d039b522c511e050a891f72312a776813647572a8172e6d5f12979c657ca30d2f0f2e4c3733a02d089f3b7d3e7b0423409e2d31a22d5e2e91789a696d238e1778006a0f1b88954164820025a468812239310f7c8140706102951365846a829b65878520940c496b7a5657231f9a8d685b08a89100592c48576b9c0b511a5590202e2437114946566894188f91317a79972d0383731a435f7f9d7f36024d8a22580c2e69aa939f25725981032e0844ac382a0c4e96076a6ea8950f5e8a28224c5d2581608b386d9d3a92527439996cac6d58525067718c4112901c91a04a39a23c488f1e446593357f778971282794069f [311] = true) := chain cert_311 (by decide +kernel)
private noncomputable def cert_313 : PLift (checkIrred 312 1117 11 0x328facd62eb61a5e17c2a66770a21bb9b75cfdc7e11f2d10bc2f81a5b9058781413449a0c6319270f59560861da395978a07326f81681106e0549303c310229280c109d0f834af05dab8951b9267a135488411de320da4527ee7cd903b63cc64863a1040e8547788549cb342f9db79c4a1453b21dee694ca9a22a95c17af95a4f3886abf5288ece10787f45a13ac3d0f0bd13987d3f7058402e90ec2bdf18217a4a31c703153204cb89d66509352a24a70e038e18d43506694ea4900ee089f9bf82aefc10b74822e59cdac9052b101e270588f6498c0e2c89d40311f3426c987b1c8565fd6b9c07e4d01c7263232c249907d6601217c26f4da2b03f20221469dee3b26c4dd8bc3e609c751673b8718cf53cad71ccd35e407f7b47099dbdd7e4788ab90a2f0a68698518522e5e533555a009161d7576de50d43735492198b9e37c5d1de0c2486f90e80de54040d1f10c5c1076118a985c8a90e3e731471964270396559110b05b6d202099c712d5d8628286a431f3a87804cfcbfb321770c05cb204f04609219722cbb1fcc33750d093c3723420e4ecbf96b0a4968b2e3bb0850529d46060dc2ad86727ad3ca47 [2, 3, 13] = true) := chain cert_312 (by decide +kernel)
private noncomputable def cert_314 : PLift (checkIrred 313 2689 12 0x16d47e98365252752e4f89db68d3036e3206718509746731a295b38b40791104170f48c49d615d19675a6b00719488b00bd1df7e472b6de5b723ca6619911aa6161592ca07960a477668d63711035753316521664c66a60ef7120486f67d522408356631d49a93e14c92893c12917e2e6a494ce0cb2cf48b0202d925e4926873a220c1c33d51540bfa2b7db1d12ba3430554199624999280b89858322207b34d98f94909e59628790e925b5549259af5c520b4cd3b11ae21a395a0e8975e99390e2a6c4e242a2541439782140417d675b8758dd0301082199c992369b5090f6288a1f55a69823d89e7376dc41e56b6069782bf1139b59a6719a736aa9c973b8ae1b81c816691b9c0a422113624e686a0311ad5c965aa4547c00f73b2efa3699e1cd4bb2219d74eb11a11f7c68c67593651d51e82124403ad7d67b82278632029284e813140704f6f07608814a426c5009776288e81f02808726ee6506b515952320128978084d16a44989e64d8ba2d9a672d042c5c6a631576517cf28b63778c65790e1a58fe46156510161b9df9645d77ee2220bb5ac32961b4f51407464129876cd22239031d44038d9f02714112b19d958842394e2ae2e75427e115c01ca1568c4793021e01d74821205373bf9997247889d096a [313] = true) := chain cert_313 (by decide +kernel)
private noncomputable def cert_315 : PLift (checkIrred 314 1447 11 0x2a5a54032e74f50105dcf05929d68facec52a06ad325440986028f01b1bd75031e2c48ee37f611c1d1c2bea6dd938e4ab1ce9c30283a9b656a76a1c92cdd2c5a220e1c852620951a65ce35f7069b89ae7ac464e801c540165e4971a743cd7b46e0347c6b7d742a208a4cc5e0ea0f55b859b004aab6b0933366ac34186ed251632f930caaca74645bb4f42642a6ed208d557402b4aed2c5480af5477a057ef3559ab2b632875c355c37cde9c3ad2b0369822b36401124d81d9958d685c5815f519e00c00a86710eb141a0ab3e424121e50591cc12886d14d92e9845146cc1277a8d18b2175b140599c3c0a8614c8c12247af7ecd2c18b1485068c5412615902df1346c11991c0ec1f141bc44c0e118d30c75b30c32bfb353014d82d725f02501b73404685ca2a1b126a1802d105937e3c9db374d187b21f13e99ec4b76411694825130c74fd7b0eb6a009219a187183952a8604790c1a94d04f7601670f69943dd24a4657e7cd0587783f05eb6ca88a34040e2647533387a22593b1ced22326da78840bc935491c5c2398f55d83e9d598e871bbade374d1d3fc106cd520b2d1477b38a232d92ae9e101ce786d5712c2f6 [2, 157] = true) := chain cert_314 (by decide +kernel)
private noncomputable def cert_316 : PLift (checkIrred 315 2551 12 0x2651a754164d23f98602908c1032409aa2cf3bb63b4d75439e36c360f6ce59e49a7fb7ba7c50b005b34713003274115606324239637e85e7e706b5a38715886e618014188c38d09551b6641204a15b765e5157ff3fc74e89623b8044449c12a813773c5fd3c49615e32c833290c5b657d4442896458d33dd4aa04f92706468126135233c32699e72585e0cc64532f96534e88457376548b21d6069346cd6bd5e402f3ab49f6c121f3349165cf54f69f9c532b5dc2fd1b710161a7937fa2717546d52f29ae73b2305e03548545e86915110002617216b01397772f443e64333d8293d236b52f4b44270d18ac9de4b02f310f9b318f8257654333303912425b934d1f84158bd1a73825a07fb0908f37046d320631c3c18ce5587ab2c31c426190150162f37f5482cf0c36c03279343172d71e720478c2559b103594d8377465e59f103f5a39858700020d18b566506948f8ed7148002158dc06b56a16d6301b56003032482b97eb7435f64e004999485c82c5dd26022f7b43554ac36c8a85049926e081867f7f32d24b030a52a78e9d69696e31c67c51757ab22603c3d88f131a9dc33a95c5575785152793dd6ae9f051a8904719b366809013188005733740f4ca7b59f04b97ca5653000ed0cb11306557658957c9f53dd604 [3, 5, 7] = true) := chain cert_315 (by decide +kernel)
private noncomputable def cert_317 : PLift (checkIrred 316 1087 11 0x7705301730054240531011410a297d1953140c983b364b06794c8ef1850159e177456498dc1db6564a164bfa66c1a9ec3df0a26e5fca434e002945af76542f48ca5969c7cc7841c7c860468c0461474cfd2f34c4d9da937f1fcaa43c94d26c9a6041650789eca6b2842426dd8a6a450f682b8da670be45e43716adb4e8ae771b0ac05a9c5005220c3675fa82ce0c0e716ff4592e330ee44422f27043c8ec0b71ce629a2b22528a0858a7507434d0a04c0bef34391901eae0c201da6500a5e8b2a2b66299880167a3891cad079c72c53998142618c81ee044dc8eea658589c06901a8384b9a32346283e09d23629ef682cbae41c9b9dd142561015160bd0945b48c0b90e08b4928ed4106a6009f10887fcbd11759a009ab23427623c4fa762f8c19ff9933c6ce879c1005a430fa43819e1158b07d2207fc0a87b3f89edf50b55d61d9762dc4b42d8a58de1dcfc433add53a7a4c83f965aa799baa83d844017b615df0b9a888a7a8b25caad060e1c99c3132162280331c1c2ca47627328cbe5682da8343946caa54610997c9f6268e018102a2701d1f21f550c7212c3424d27e405bc509e8dc37c0157294218bb106c121b8a76 [2, 79] = true) := chain cert_316 (by decide +kernel)
private noncomputable def cert_318 : PLift (checkIrred 317 727 10 0x11b6f40a91a67805e88981a0b0a1b22131fec8a18358dd62b0274051d974ed4a3cd0118699307c846aa6b8a607cf980ebc35481888ab8d8d34b15f928236a92e5f9b3401ad651e99c939aeec57ba596d9a03b890670939e968152107ae521691699d690b9a531eae464793becc288ad2895b36828616a431955a49b6662bf615b339495300075b0b24a5cd798ee2c051a2a94a080c8226a5feaf43a5717ddc7f4a18dd855ae12b4cef72d78022804b13a21d6e8a60a069959819b4a1fd8619b4a8d16f44b9d83169a668b113645674dce6349baac257175a48f6cb0cd4da65649f96b0c97403599af49d89c5a6ad631f1d60e84e9d9d80591179ab0514a2b0d0787c143d97b7b16809de7034700ea4a6f8263213046e937ee4e8e00d69634ae263a882e805710ce457b68579a0f0e14c509df045d381e8d982b86e07b6b0886eccc221ab5a901af450286cda142361550064b97ba95000ce890ed6747831dc34f8533adf6129973592362cdd634899f2a06207984a9962448481361ccf00ed281a2c194445460615412f298c1 [317] = true) := chain cert_317 (by decide +kernel)
private noncomputable def cert_319 : PLift (checkIrred 318 557 10 0x6b53d0544a6fa183acd3415f20d2053fc59670c0872093f88f6702453c6725d243589d3006a448d52e9a6518955e4ac03d67869f72a00b320945ca0d1384f3e8883dc9a7712f4b42f1e5146254c7b0166a104289cd4b62c5482a7aca835559001a4430c80f842235f3076110109e00528084515bc802906680cf21f1850211c05973679b76fe0856dab841726d4e4298c2578d47a9582c12e1754763840641e00f8d06a00f03d2e2f81738ca84105a6b1071d82570d925b60667936764cd0244930945828b710c7f538d57b565788310b41c7690279c63639826e58242409635200e0b1471c54c208735757f4816c1450456f27c7f3299e318fb549315a200631030121758d372596022e0d76222208f38a18146516585033983784dfe67da645a177d0404392a548b34e478410770182c4403342c881744e3961d2a5c03212387c6a2f06b3a09e581451a4b3348ac23c1749c0b5f10c2112d6c9cc6698f44205000d90fd6f0bc594bc7732177090e27ce21561e422203030a36b9ae44619381c6004056f9117056274c317ad7c [2, 3, 53] = true) := chain cert_318 (by decide +kernel)
private noncomputable def cert_320 : PLift (checkIrred 319 919 10 0x33499255d506eb507ad6db306577b8d530e17d8242017dbe2a646572248a1f85766c16d2b30ad19df146ce6ebb04582163244304b4a18967b73f7b0b63d1fa06d18dc8b5c125e729dea83449b986e7d045c9e892d2dd0631503ee025142ba428f46f264e6a227b84b118e9d78603f64de59fd272b6d698560024f1782042d5ecd4878e53771c29951509cf515f8958a0346a62382c902062f110509fb2bcc2ae4273c8966985dd5ce87767431c824edf2db2391bed90f0c5c41826b4b974af88d053b2ced6d645b40fc9075c1457211c038e49cc56b4ab7592d4171616b92e876a6682cc1f68c3ae28da70c9f2162041292c12b5920b29f18183c73bc09091ef593d8d7a088b6d5a80134a91b46ef5e3fe403ac17b7ee16ea4e980c968ae11f02e2c03238261b6155c2d45c78105e5320faa6b4e4d759d8786a79723338657989923d26e11763421efcc27b4e2d5084053e5da868a51163546669122b26a81ee2abb485035b9de504ba29e59b9c972f169d25eca62341142a0525c8461f6f24a6bd869916c81d06b1f957b93bbb2af [11, 29] = true) := chain cert_319 (by decide +kernel)
private noncomputable def cert_321 : PLift (checkIrred 320 3643 12 0xab3064818b207f037003e282b2d97cab55647a36d10be9d752392e7d3cda8623e668094707d6a39aa9c3c662d125b3b5720e358d02625ef46ea4aa41bde8122d3c6e2653a506abe48619943aa61c29b0b2c9d4665f3db31821b120ecbd833525ced3685029710b1cfadf802a6a1437452b2506849f68d37abf6db2deb06fbd6cc013d4ff071467311d18367e1826675f38123fab73e5c803181453ec553bf463d32c2815a11f9b11a0e6363638dcca41209e676d23a36c7553c7b29bdd7afd7d01270ada149704c72767dae8569e36c6f30b38177f89cac9a6910153ab46d607f009803fdde3726a23324db1a89fec3c8d393c9b408123db6832d47e4b39652368f422ebcb8946506ba39a1038289e58a7774a4d89da912631658e76787f9dda4691d903f083695d44a82abb03319d873c7db213a7532e0eda12aa93d7b7b541c579656c33a2a73e9d06514cc0c30dfd11b72c5621ca59e98aa9a53b654099ba68410d01dca3273e873b4fc4f28b9c463ab4f28073ad69d8a6262aada6a9ea32c497a4e1f7c7df6484753352df891b5c9823b15564e068b4cbe06e9a59fd4cf195e03b94b89b530c9539061e34352c8fa61cf672851799a3b1dd82c58fa83c2da4351b4b8080660e7a74c0cd9453ca77fc48289f6b56bddec01949cdda1b1605 [2, 5] = true) := chain cert_320 (by decide +kernel)
private noncomputable def cert_322 : PLift (checkIrred 321 4099 13 0xbf12ee14540a648c75122286ae9ef5509d2d1d8fb17ebb36d68276e5443f0c006b4a14ab861ef60220391fe4cbeb8f5cd0aadd6072230a3505ad0300774a775acc4bb0462fd829eaed1d987f0b5e16f59c148c750d783cdb62171ebbe2eda029a4a1d432c11c490247f2549e9894e1462518875d4e2034aa88ece646816ea3f0038c2d90910bc0f361200acaf9de8ea7140816305268286ab00b11eec2f4198edd3144dd4f41ae883462b4f6ac0df283fe45d8164eac3d12202ac431cc3a595bf78af82935c02129cfe8a36d233941dac1e04d84d1fbebcd70d9e48bbec4b1ae1e84296eae1c009ccef869e1893cad61a4c85518f3423e76a33a1ec8a3c331628068475c6d03aa32ad6ac1d30a9864051ceba2b5221c6f0af24c68f8d89edfe7d6a7a521238f56f36e90f6ec266412e5458f8357403202ce1ef7f88b1ca24f24587250d106d37717807d3c01934b01bec4602834baa238b923ed66c9abd96e4ef6ef86f94d486a604b938788c872cd832d2f4572772949d49e56c08616e13b6f9131c86dc358a2f01d3414aaaa276590761c82bed0ad1c242c48bd5e6923c40859c5efb9484fab281ea0891ba2de42e8a64cf608027ab1858610fe65ca32086128c70969d74b18fb67251661dbc9a32bf29d55b6c9005113e116e9a05889d243c2f331c2848d85e1ab2ef8066004c441410aec1f638801a2041cec2ba33b96915960885340908cec1c8 [3, 107] = true) := chain cert_321 (by decide +kernel)
private noncomputable def cert_323 : PLift (checkIrred 322 2939 12 0x75d1115d46a56df2cc5b7abf65006f2ad587a9b31b1eaad792f9497338aa92781c2b97b03183295f606355e0d6377b6566d0cd8699f506ca0647674164c59d168077242b5e0fc0dd3a89af4436849658624a489643a58d1b086e8528b567b8b666856e96069763f2e732401c2027b6a8d7884122e76764368a88084b85fa49f87d84f384735afa59c79810c23c57c0b5aec99ca495b6b725460ac117a564a57c11d78ac5eb0451e0244a1014cade22f55237c2e893415e7740eb5092d05afb7355853792a10b0fa75e7bb35980f5aa47348b16f273165271595235699407775b3e6879443868944c521d1c315974e08a02c4487e91f30595453a77e17a31c2b3e44f5948417e29934024100945bf919b01a954ad2e690e9c666079b4c48fc953ad673665505b2ab82d804774a2d6d10551d922e6027c5a099b77f98be8a905faee31305f7527d15e822bb373ce2b93166e10df5582d28222045ec98486e96b4e16af3093934c31cfb742736275cd02c4bc3217ba9978a90319fa7022a0a4c3b25a44305455af57d29929452cb6c1e50639ef6289fa7cb8a63da8f01f54cb30300c84d6458034701d02897c3528a4c7ee2a57c90a579861b2c716d7435d2948b3e3d349c2552495f1b0ea003cf6f770647d0dd6434eea9a73806fa049e8881139607af9 [2, 7, 23] = true) := chain cert_322 (by decide +kernel)
private noncomputable def cert_324 : PLift (checkIrred 323 9161 14 0xf321ba96d58408c4b7eddf1071fd2bc61ac7dc0f891bc2d851eb6214caa5ff5d7c0dacd9c1bc900e2638aa733304ab6a9dd120e7981c6c8c1e0342d6754a7215f6e7d84588391ba5b71ba8319cb6c1a3921527f5a1f8eb08fd3b2d69d1cf07491d151093809b6d1a6828934554c15138f0e8734dc734a60882e04431027d9f60d815120e6d7ef6a08d8a1f94e40803a0c8096d9f1422a17d6d3906b51a23ae0b2887f0df230186a158865c00b91cd573067406768c688aa4d0a0302b45f7b42197866d8817124cd6108e904df1c7114277205e1636c0853f1c4c03fe1ff84d4c2f57f103020a894021bb831200d49754d1c85d68d23337c49ebe09b53b6351567d0cc896988684ff6ec4d39893426f7b0010d5eb45124118a6c00699c75c7cca98c30124093415a099c5534c715531ffcda02eb609e594516e689003d0230cca2e39b254b7d1a663a00be56605f58a21dd91a6dab15cecb6950b892c1da61521d54a2c4d48d2130dd3c24aad8f352ca1d65d4d3502ff8efc0088b05471909d7bf52490bc1ca6842454b3e7d74041c4d6a59144c017e08f9013d56351e941623b5e893ca61f942f976100653fc34da1c43124e9b1c8221358b45e26c402f8764506f6389ce24a79dd86c01a967a3df3f6afe2781efe3381154c028b981f47804a3073f183633e015d85508e5422c5a279dd08b83908941fa40ff73bdb9f8ec42222b348512fb494313911e83484e98733991c0ee51064ddd5e235686308b199898308dbe4fc894a60adcb41f5d731809119c2e75879 [17, 19] = true) := chain cert_323 (by decide +kernel)
private noncomputable def cert_325 : PLift (checkIrred 324 911 10 0xdd1042004c8deddc807cc0d3654105d4512ad0328ed2841d8fbf0b53ca3d5b88c74e345862253ea9104f58be17d92699291713e1832dfcb60f6920308b64671b808ca46a6e6c068a564871d88ff57e5362997030d745e5a51b41547751aa07a39eaae6b098c835ba0ba5d62b5933355762507db16f4a0c1d49d225e2913129056edeb2ee46de696ef45196281ef7d9cac8d2d93918a22b44ac0816461fd00a41c6351a2d6f59750448736c1551e993b0935bc836a46450326d41c122849a8ed15be8728d704091e784eb91b0857689d544e9e3133a7ea2a0b52a8e5a29a7cb39f417cd22da3a6e569260bc3b8a8c890237223b5c9daf8039e8587daec7f1920f17de119057157617389ba16d088c235ab95e4f821b4634ef184c6434ddd4a498e35a0f47ac1c1d4378ac4cbce0137d6c21c167f0bb61058d0a2594930086c30591eb668a1731dd45ede53bc772b02340e169bf073266c9e0a55f1ce3503c9cd87a9ce7c087ade5874169eb1cc756294bbaa432095d88999829e048a65adb4808566346c90f5d1f4968a9f33de4730c8ddcd62b0f2d [2, 3] = true) := chain cert_324 (by decide +kernel)
private noncomputable def cert_326 : PLift (checkIrred 325 1249 11 0x2611a6e15ff8d759c0d9062d062c4a88245b566081ec83b40c97a471ea0d3029aca2b586b4cd4b246f4df4c52893cb22478c47714f5c801bf98321e038a50b0d65eb00c69ac5c1817423c6089db037e22d5c13666c9248b5c7467839d3bb6e2eafd860a833a475588a0b6229926027467ce40a59222285b8304945b90a54d482666d4d0b9081ec524bac4e4281fd612382dcea5f41a573219e5606a5e91ec5792d88c2d4603de7244a5ee80f3985e935b305aaa1d860fc518f71e108812e7c13618d3607f8403348bc6ddc513c41711e5e0337fb2e836c051913414d10c0926293f321158ea968a4411c9a16ac235d48c518c7d0c25660d2ac86735cba2f23daec063373166a89da0250ec4c8bf0040c80ba6210c076ce4103291bd141a918f7710d52b2c342e36d0eca21dedac9143682c896193a16aad0d8da3f62eafd72b614929ed349a5458f7cffa2455874d6243f0672f99a2e090b179718a32e020cf62e55de54c8b411946a8630c270443f0cc4131f83144ec9a636008f035d4ad0991a3ed0084ccbc42263e2b8038b061aa01de1ee206f51e102b65ee3cb23ff6c2bed8993f85c7b1643a805cf058319890e90642a482384d9a622f91ec2d0f9c3 [5, 13] = true) := chain cert_325 (by decide +kernel)
private noncomputable def cert_327 : PLift (checkIrred 326 4421 13 0x112e07922b2cd44a20ea3daaa4c7802246af84f85be2dc82e01d2100fc1025b5c0384f973ae1add4f2afe092022895063246ab85a17b05285697751947216b232850c43141ed0bd91d25af3019a794fe21908c33d025e8957578f761f50728018108564cc0192b000ac87f13e719506ca4e778811dd00a0456de159dad454c09086dc506c798780830c8863621fc44d72cf0109511a4b3a1ca478b26c2ed0196de966d01853742cbc6610c572621a9040bcae30160e9cc02c2c013231c422a5c761879de5ef4834f3f684501095c80384ee82ff5ab2e0082887212225a57a00c572bb8bd3523a11a2b0b04346db72f2e400c10c46899089c887f866a88ada86af127a84e93a46ef17c9c88c28e9e2cba80c2dea2c358add82f411b2af3801d7ce9525cb08172a61e85693fdd843d9389867d6e4f2f6fa8b3ccdaeeb0e49585f244052702bd94cc241287befa07e4477be3989ecabcd65aba5d77266b19c3f757e6dd53c68f2173066e109b1e9e5c2d151b94e603cef2311a92cc1f0625d8c1890fa14c66a038151e27d1a185a087470a6973e4858083709d81fa20ecc0685ad81dd6a9a2a8838893f03c8640ae5ba10a1470afd10e06ca1581bd943ed192a1237de081d246b9d20fae8157b617891d028e032062482e2ee051a4b1c68aa30169a291a25cb3e1088de662f501e88c96727193938b6401a33f6e4208163049a5ef3cb13c85523c5c49a18c7f90031ca06d3000 [2, 163] = true) := chain cert_326 (by decide +kernel)
private noncomputable def cert_328 : PLift (checkIrred 327 1613 11 0x78d6bbe4be02dedd0cf970041c8090b6b859248730c4042ef62f95d7f9d73f2acc75cb56162a6481b8e330aa9621131a27f70552c6ac4d1a4c7cf59c47222c90f904cdd16993928d2edfd001387a6f112299c4091b300b634bd782e817e8dce11ae8aaa0da8d393be0b4c828029534de1c524db1e46495ac76d6e94ccd6ba34d4a60d87069af1965012a270354f86b7d11346cbdeb28f91512b8eca5aa7564cc8e051d52849ea353ae5f4ba670c827d8d8a3d5f87312a61db140bf022414141d8b956a223c7ea4204e075be16aaf999aa8242cec67b42aa9bc3cc600a0a2344a85c7c128d272ff6e6c9daea1d3e1f4ca6348172a4e4788d5b2f2e3366c572909e6a9c39c789d440c51d2361c386daa9d3f80180d0560e20ace1cab3f553012d8d474a362dd042ea5e87fca31ca67583caa25bb0278c3bdac308e6ebd43c4226c96aa18a7cc048311d16582871dad5b213c204425c6d963ccedb1540880963a20eeab08923e685837e316872981eceb1394ba39d4a28c2d1450755f1135e8932c890bca45e68d4273225224518dd14d4064c21e14ac73e0cb6e132e2bd50f1b56dc284f80a269c00f1136ab96405ecffd4221cab50bd2b18919d65b3baa0811c3629 [3, 109] = true) := chain cert_327 (by decide +kernel)
private noncomputable def cert_329 : PLift (checkIrred 328 1613 11 0xc675e1f3e048d78b1d1e1583b731c7c588ba5cd4e2beb06ee53cd40a6d87a42ceeb0c3e94b5417d8411abe2477150d0db4c9968f8013a335b80adbac1b535c4afa1d926505ea9fdc700c83ea236ae7c481ba3072dda20196b73682043830f61c6a8b167ba8e2c9c4367a2e6de3b26b12ea1163e6e22fc66add49b6a2e1bb209867322bf59a91ba8fc7779ab4a3f0f1920b49c3a1b553630fde0f77d4ec30c2000f7e10e1ba86ee7999c220277e50e12738c335a1a7a46b7e826e0a10ad38e234348cbfaa04907eecce59a8b486a96bcd7925712e5d4558ae27e2fce65890d1d0c219eb632639c60f22f4905b78c7910f822b9a37810358d93b7e02edc9ad2fce6d9a535244011bb5876e5042995c6991afb359be5448563093b49a95719702f6dee21c8836e94e6de3b0a0cd1c3df62a2fe4809d81eb0c5e095c16f552d24137c115f3df17901a03b2de2043b05ed2a9c43d214b72b821c873dd86da6899e8011cc8c11933121610648b9a414cbc9b3e702d79455150076984ca8b542c57c7d85e7495c46964951b76802d252f4bae1195411539d1fc65ba77393404c78c4c47d0ac48d80c1947d02ab821acc3a10fa1da8034767d0471f2095264571a32525e9c4ad9 [2, 41] = true) := chain cert_328 (by decide +kernel)
private noncomputable def cert_330 : PLift (checkIrred 329 523 10 0x1aa425c16848f180027d94b3b60533982675015d4af7dc2d700632c51104044455f41a4e63d89a6f1580811f234317443c51d9e6308e7a8ec60ded6107c541e507066800b9674b35612d504750adc02d5643f9aa6e4203906d5c418390bf4ddea350f71aa06468bc7589547c1b7007c4f600595fc70cbe59436501ee0eda9684812995d6cc8a81d4f4416a7f5c40e4151b56c02db63c8f832ce8666035f8706c5bb6e0be06db9571241516d474c66ed554d8c1655b81957580d667506580da8001c07d5b76096c51dec265be7d44a64c2426c2f69d421006958dd33ecfb404d18155e111b8001235dc6129d9a4ed60010311216f724f27612a601df494c506c2333c574dcf5218ea45d2819d4c0f8eb0d5411450d275387c152220606b1143e1bc795f154c58245400a4897a95b37040289c75d98871c7a7c10a158af1f4e75b10369db364d950b97d2a8628205e1bd562941f14941815544519a3c8f55715e47829779392c18b3c0424e6060197d7cd954b8a4538a0350c2029c2641cf52d8a378bc425a2608f21b9ab2a4e60b4c65a05a099094f0870c4a12b8e2 [7, 47] = true) := chain cert_329 (by decide +kernel)
private noncomputable def cert_331 : PLift (checkIrred 330 2027 11 0x140de4a0cb193378b6854152e1e793cefbe8d78f1603ff34a26a3518d7b1f8cd1b848baf3368b00728f363ccae9c415cd551f4f3cab3736d84c7b3bf827ae6c5dec7c6f06380c652cc17a0e6d077a2e62d74a0b93c701ff1ae89537bc2f5d16ee11bb499a0297f5bfc18cd03446d5c7ce504c5387287402af2347de1eb47dfab389a30299a95883d837301b703574d4adfa18c243530405f47f6f494772b9919f107190c73c9a328739941fa3375b7e38631df271a1aebbb82e9d9d0f4d47fc5e0113892100a6682ef736570d3c9fe715b34ce40ef90c6b4ec05bf59c7946b69f750b3bee9e041531c226a043555763a572779950364fbbe301baf2fb264603eb0412a5143c35f1629a2bd6714bc1e98887b0a3e3757ce911265fe4124763ebb10d724c49f62574e7c9466d7daf385ca3bf07ed0c636c6bfad20ea0d82c2ea2fa8c127e35eaada6fbc426b8512dd73d4ac3f7888e3f0b197a25c4ebdd489e7948e5c75fb023213a34e3bbe426bf419afaf3027100f1d1961b69a708dd79a163a8d405aa50b589dff5f2b05861c4130f9126f4be1cedc9882cec92c03496e90619f97894762b9a8c33a63f9de260d3cf3a155f5227b5a3b90ad80e6cd12fcbd3761c264737333 [2, 3, 5, 11] = true) := chain cert_330 (by decide +kernel)
private noncomputable def cert_332 : PLift (checkIrred 331 167 8 0x2a55309858017f8b0d954d53838285513f23461f812b0154396c89527d6901338620290d79869f90623c4d786d9f96373d7182582d43244d1d3e834f02173c7657544f3418435ba09a4c7009222a77965082084b7055500c739a904d2f1d6d06949e224261301c3156024d3e074f8392442c446175a25489072856855f85195691690d980e56347c9824a5a2a3030b7532431c5e8d4089436d511d7711a54b0b304705762880549686067da0971c72641c7461234f3c6a699c409d42811ea4087e543646395e3b6f1b6c728d85664e48a13c339a38608a5f8b26a10b4a72690e397c56850f029e055457075657203515894727862c2c78341a73a6343d35522b3c7a118c6e7b7397251e09729c0d0e9c6251641b2b4c49708207874c1e693f49137e12121e9e9d2b7f7d42660464909888750d8e856c123291459f88a21096349e80986d1ba45b93984b40 [331] = true) := chain cert_331 (by decide +kernel)
private noncomputable def cert_333 : PLift (checkIrred 332 887 10 0x1cb24c5eaca0cd15d098c8ebad65f27df6fb3023499e9bb3237673fa774c4e93f194e535aae63ea2be592a9460ac4ba0b94fd20c4338c2bbe7fc0ef40d35600e11bd5a4b48742ae4d6ee973819a5c2c6236b4075b495dcf2866ea6df6d69ffa866d2f4f1932bc03105aac9f2fcaa2a4de623085113ec8539265b059206abe431965c7d6816d813a30f7c5c727b372c0e3dadde230d042d2c4612ba3b56c91a46b3d088e654aad55a5375826fe08f67b30d04b63562a5fabdefba6ba96d4ea826b6a1d3a9c358035565dedb82ef6856e4db4b337499480968da4482842135c0c2d486c01bad1d7ed992c86f654f5b7e9b6e4d3dae1a52ee663e5d6fb18656b8ad99ed741e344adc41b4adeac01a91071f63e618c430b928df0c1140a2e37a86e81e2ed4f2f2390177652a3abc61ccfcf52e6941916cb37669c02a500b12349464a936571f65dd94639aa36281bd89bda104bba8c21adb7cca7326c6b7ca1b1db62185098fa0795dd99a2f770ecfda27370e92824f5ba559c9ae878d085e13cc8a51395cb44ed37e0380462ed7824c948d68c9e8a0ad7f75151f67b12f5c7217 [2, 83] = true) := chain cert_332 (by decide +kernel)
private noncomputable def cert_334 : PLift (checkIrred 333 3229 12 0xa95be004f07641cb431c2b9bb5f18877a4e615560095b251bd987d3a7289b7b66badd3e48e95d62ac6bb74984f7cb93b48b86abb403d60a31719e99288898d6524985b928103858a170b3c51691c2680c92c6998353b92c2ca332a635546b7c19838ee8cb2ae9739137a9b769787f55111ab7c20732159d26250e907234e19e9b72af3428044769664190bf5373188c7478120c769a86430ba8b752da0e721a4a8bfc8a4f57060ef60ab5d58d0f174f4c49a9a49a1287853fa607051aa1540499fa0f54fb0e1905beba47a4498817921bb5129709a8150225e336b173a22ad815f1d1621bdc3eca07c3093d9bb9e3a92016aa932034e6b753055e0547029fb6de7ad03628312bb0b45fa4797b3d94f88b595e82e11ab903e85c34896888797e49a15c244bb837ca77b745a0b4bd49843f2dc5704e3bfeb937ac71e7a0439411b127b8c9457d92c77620577562b4ab1140e16581f31ca9132c94b502e78e5578fb60917592e6f1467161c8c7a01d546c7e29f0ad27c062bc7d3bb52ebb61fe58c77c3a30b61fba8a1b4a07a7ab7d6e3aac50e3ff8b33fe7065175923cba13853c179a4c2f4ff7778c0168bdc9db6b095f56608520a6ea8dc0ba289a5256c76f8aeba923423f1de2b57ec16d43f4f43f00776296594008f511c5f766928b7e40037cd529ad021949d0bf4c70530d32bb4bd27a244 [3, 37] = true) := chain cert_333 (by decide +kernel)
private noncomputable def cert_335 : PLift (checkIrred 334 503 9 0x433e6d58c301cc1474f5a835223657f46f9d1fd29ef4c8c6fe83714508e058ecbc6e2a269de8c0a27c280333bec83ef689f4ecaa2d5f9bdf9569dc658541435eb2dfac97f1e91439c8db4629e216a5c07162367e12020985ff6e8b7c946c26481839e1eb4c3e7d75b8ef592c0f126c9f38f2f236b8573b480ce4755eb092761ac08a8c8910043b4ee645a11c182f654f7f4fc5a0d9d13c0f10f6c2cb9cd7436084b22abf07f84907433c3ce9357ebe90c7c7a131e04949c5ac22f57cc75404864e91d17e8f4ab4a9ecdb54b320240967e29ebce23ce71245cd8a425824df04c0aad5c92fc570b5f3140e6b60e763be9c4e5f22fe59d69f5be160a0f4a2ee5a4a5df9737ab674c9b30cb8597b7f2d19b239be0393baac9efce1c7d6fe94edc526ee0d8b821031a6c381d80dcbb2e31834af75a4c547c0f85a511e8e24d039832438b0f326c24a0aca7289c2afbe9f783e0f2cad6ddbc1b4bd88df150c9f437c66272e6c3668bdb98212e6a146603500c0628d7546eb71223 [2, 167] = true) := chain cert_334 (by decide +kernel)
private noncomputable def cert_336 : PLift (checkIrred 335 757 10 0x2ae08c703ad1d78c693fe612d6ed5a66450d91b3455bc89e4b1611350faaa1e52d9c53039735d26a9f9910fa1ad4e8f222b7d6c45e9470431004b00598020a3071401976f083266ba54a0eeb241e274d85b17e2b6285256c3b540a87c045270379b9902254a894f4420bd82ec0b528d20e9b87c498e1bb37df1afe28505e20fcf86f17b07a527cd382de281ce7c6f8ee69616335902ea4a3254482e07952066102d0d6346da036c40695e63868af9a9aa7fc985c91747c00ab4712591cb40070284d7b9383ed030f9f26aece8d4c74f48e929eca129a08ad12952a4ccda779930307185aaa3d0688b631bc6e9376c5818b70b0a471a681d0ac09ee31aaa92fdaa7943fae91f5f02b00aa66bda2b80fa215da1a83ba78b22c8c44a056772e62fc7056dc333e7f242f3476b653d8fae090700a30f089631804816ab49fa1e81a1c8147ccbbacac28840baa4e963df84728a9fd970022d265211c2817ce3b0a1d8410ef78675734af0b882144353197843cac0c4c92d26f2999aaaa1b0f0fd2c0df012db6e4009c9a4b16c534555410d49803650ecbaa8a1bd1ce1ca5e29576b28a788ab1 [5, 67] = true) := chain cert_335 (by decide +kernel)
private noncomputable def cert_337 : PLift (checkIrred 336 4639 13 0x16323b8a16cda2b33575978f4c1ab9681b6464b5a038e46310f872a41f23e87196c712115db07f6d423b4130a0416b8aa4f3f1ce0fa25599d227d43c3555edca446a392911be77f6f58fcc8526ca34187f01f6f5b21e29b4de4746234b764f5afc41c9a8147550978ff00c9c5b1850aaa83d0625870f43fce0c88df67f288d804f0870e459231e6990ec19d95771eb2280399e7ecb14083f0e10e67f1ec00fc40b0a02e981edbc0bac31d259a318eb23db1d9d15eabc12fb0bc0f82b230ea329b18f7c7cf04bdf60ad244f1fa127c93b00046da3b8a0b8553216114a1117dc3e0aec59440c33d83c4f4a64b90e5daa22d1ac0c31ae912035343056600517f6bbf19c3218389251962240d6658daa24020370e1e04c944dc07f1d1ccfc7f5242316d722ca912d0c701f452f15414f613aefc514391a34a7540eba655d86f6b35d261599a34c4de16640c80992062fc21683720fd14f1c1320c67017a1991096870bfe4a410840791f3d2941160c39b9815c94b0b7a025420c832d7c2a50c2d26465c4054366cc3688a3dfe61145ff3f54c000a847933083a0da154539a88941505dcad39612e952931ad1f2cf140e7149a396a4e6b8881073cfbd208c1c5272a595d69a0e4308d163b3ae89a221a0ac42f4a4ab0278eab51e2b1555aebc24d4a6fd63a0fc08e67675d10b75412c4e7b21d301521bc0d83cb4e2a3b0008a088230ed270846405887ac8e5bac12ec2ab1f090e956c77701903c1abefa38d289da2da555 [2, 3, 7] = true) := chain cert_336 (by decide +kernel)
private noncomputable def cert_338 : PLift (checkIrred 337 971 10 0x1b8ed1719e0c5dc9a3751d301774c0e1abcc6fd9a62105e78fd64b14f22af000654eee578e38ffeb03c8343eb74912e089b158b0556a415a7ef985198202053f0340d802564677fa02b59d4a409589cfdfaab81cce2b886004646c908b7c1c9d253e6516cf540db4d6113d1a308142dcd5c6799bf86a7b90279335d65adddcef385806f72920dc956632a4a328a22f5e57cbd4b4e89e400cffb499b0d278bf6f0db659ef244b07bc73928e7bf2997188f34e9c2a828efbc3adafd0c14434b3737b36bf01002784cfdc4129436e98186847eb18bd276f96e4a55eded4a71b402853f331c28f06e4867a4106a8fcbc317cc529158d7ec0112c099c5ffcceb2650927f43abb75de993e0ff23a9212dae1198f543f8e9b84d55211e208662aafe24b77178a20f77ce8d25b3a4cce79ea0b3de7904c6d31233c34b3bd9c8d13d37b10141c1d24b4ac39540e00cb49d0dace88b901386cc50f1190822142503f76a5fa7a5c0e67edab804e132014b6314720389bab0d1eadd573de55b7993e7a7cd1068b861486f124a017e804cba0a6a1f06f2e97c9aebcc7b59cc4ed2b10028224922331a5931b4 [337] = true) := chain cert_337 (by decide +kernel)
private noncomputable def cert_339 : PLift (checkIrred 338 331 9 0x71166a37e12ad7eabdace01e8c4d0ba8498490c322525209572bc044061ccca90375c4c6829a7a2782e7e790055b4259479d8aa3b43de50b7633d530d9319c8ce93323d30536636e0e5f0f1f8eac21aa9444539c9158a7465285f861332967b30105013a2f32458dcba8016221419a189a43c121b8e0e7174ad444a1884134a95f5002812620d229227f3b16cde37391c4fa0685cb24f810ed42ce16856887895435fb0f6f1a416a6764dcbebc33b11e704073d6572f8d8d916384e9f8ef346888e10a7324cd94eba3c210c98389f1e3460eb54b6e61ecd626fe8bb5586a617d00f86f52975745a670153e8a529c86d2c6740e2b110c8b405427a91c8cb442938e4787388942b516cf4831556c1dfe3c40b9db44367bf634f4843eceeda45b1c1cbc481b404ca79b6a76a85e4c146329e85e92113782209207fa793cb68f8d1ec5d4b43a3a6d83950443c61d0900eb10c54fcb70d2764c005912566e999d19ecfe2105c2c1f2c96406965f33a4a515206a42d3492a638eb18c5532cc [2, 13] = true) := chain cert_338 (by decide +kernel)
private noncomputable def cert_340 : PLift (checkIrred 339 199 8 0xf9c937a7185815d2b3134127c9da608079e2b6f50546aa8a898c6a445667d6244191e5a6a065da81b299ebd3f2e6f6b33a27e978b23bc1340401512a6535cabb21d0b99c32aa19a7b919d97aa3b2fb41691c26296a9bd8b1e185770c128a61275ac4c072f22254ba8912fa773782d3d8a425974097742a6524039558a3498455b1405bda916a728bfbf0dad6899a893297c37bc3c0075be508f9f07340b8746484bbf499a2340548f11a3397f7a4596bf307356637c5940727d6d1f444965af983e42440559537f843f0c4d9527992a1887345c7719486866607aab9d2aa7c35b750d443935ba72068daf73333c341e1e84bf89aa1b6ab630b208793c14930ba024b65fc54467a899461c3764919f60477f0fb356991f2d23c54899676467c427c44f5022b09c654e2a94ba702a665e32147d002138b8b198c09ea19e8a7f683d8090bd1572a51a02089da65471b8119d9750 [3, 113] = true) := chain cert_339 (by decide +kernel)
private noncomputable def cert_341 : PLift (checkIrred 340 1213 11 0x71309a01bef7532f1dd0cc2f437080a060728f12bbe62645ccf4bb72c6eca4285e7b8c899d31143a739ca3e941ec720cad654f0915947c32aec9ca8ff344a455d25d0d0fc1661269002ca4107b90cccc68aa50c8406494b57cc8a08a97503491ce4861757034f12093171524d34850abd02335f10eca465c955ced9e3ab9583ee8dd9a6a46a9082f87e6a49a41d82a038bcdb89711621022e36b5fa059a74922acacdff0bd5c0529af1bc88a83dd443479870c9ec0a144e713b3ea2f6aa1b0ad914054c369c57e32dc7a8d85726b08d45437686c5c8dc8b086ca23ee81ee21512a4354b6c7596e8e014dd2cbc03c018e180c216035c2b051b45d82541e66adfe3a1ce56000cea3951085dda63fe8c60c5384007407d61192a926b516f8a2978b318315291e8e8dc8c23d90b8cd17c8e675cfa2065a5158c1cb42fd2611ca5a284a09f228587e5584280b44480d03007776988dd3ab1bcd88e5ca26f7166189718dc2b9b8c3c5549399a92f664c8c9d0e67b40e1e905b46ae8174bca73c495c1a499026f95703f958f5d3d2327202250c0714e4cb97811723287d2a48c35ca18eda4d5022492311a83ed1d2835037e5ac56bbf94f120ed15f86b0aa21c5b21e989e30de57b2c2063401f49507596f288870cf2d6 [2, 5, 17] = true) := chain cert_340 (by decide +kernel)
private noncomputable def cert_342 : PLift (checkIrred 341 631 10 0x1f622e0c765765e5fc32a028580b048f86f5a42e4709a66e0e6088a027548bf02d701f8a617d9e00cb71adb617902089a71b0285c13c928b09d4b39d111765db20e2a96e4b0904c4e464169bf3554611d48979f650dfe624954412b3fc023ad678c4b815ccf948ec090770d17f9221a204b7898eb099413bc3b899f20a10930cce2a261354328b22e17df41360b7e25931409265da3b98387c2a8a4ce6dc2153e500cd4b52ce041db6495c65d82c274817e1775c61c9d05179d1f4494b43122854c6256497a66b728517fe598c8d6835a53fcca5b90f6cd15286133b06e2f54f579ad925af4602c33d8d11caf649ef6483090c710e13e36e271ed25354b1420d06250b899c3470df4292671168214de07868020bc3418f2e66b1f92220c63429557ea673801409097921430fd8b02c239d0f36bd038388c14d41779dd8cdc43e0590390b6117284428459eb4ba38275745191b09dcf4484e5010e6ec989acda70e6a6d25f791304f57436d9698c8f1c2725466d11d6473418362497580e2057f0c9d27fe43178990454c939a804a710c08942d6518e6e0a8a48b6510914e0c5c32c466234298c5ad519c1 [11, 31] = true) := chain cert_341 (by decide +kernel)
private noncomputable def cert_343 : PLift (checkIrred 342 293 9 0x16814b43e36298d0806632751cd99018d9de2cad390660d2391c3224db0e1453c1836c6176e7521804ab510b1490c15c30222fb402654b2037a305646719a9f816008a4171e042f1bcd9082cdb6fd101fde82292440be855e92d16dd4c2a432f4889598d152cafa030f4f0bd26561e3ca085e090e6369614a95e8402341d4e2d462247e080e9f8b47a3eb346123311900c5d1eb2cac1e561f4522731b4a1e3c1782cb47f829980abd74a110edc29c31829d6bc0ce25e4ac0c130c412087072710085ad03309a0a7177ba02d1a73bfc20ff3322c5ce40d95dacfa09005aa007a94967016d97cfcfd55b11567f419a8082e39c08de2e82055183011a893c23521210cf58582dca3768411cf0431489763980c809112050e5f70b468a8844373aecd6f17515d4442533b1947c32208f4e35234d90c75d0e5fe497ca9964b30b284ac912219a001005139f2022b9f054da2ca7c0f0070b98cce7440c8c3003f48216dc6e479fa5988c48d45b2c2cdcd1535b64168846b543a121ec3d62217a3211601 [2, 3, 19] = true) := chain cert_342 (by decide +kernel)
private noncomputable def cert_344 : PLift (checkIrred 343 8423 14 0x14cb5c860986640817511c8d41c257ab769ca887591654812ddbf2f2c35003781cb748c2cf4cad5c201986127588f7e00406fc424ca0701c906c7ec972727608933d3d4ab77f545331d0efe3c6cfd23abdd4c74e01f608d439675647cd3d15d3d69f08b16a4844524f1477047162d721923679a54677b213f70ea4cf54f58d3c16a094a077482082dd4bd34000b16a18bda4d50a5b7711707548d3446d2c13d438428911a0e8e0579f3c7740ead63c8ef210c5ac1540c70a2ed841f7ced4ba507c230006d0f4153990877d09390abd8c463b1c3c2c0155811f534d38c94551ccd3345ed04a42a2974c4d3811d17645070c916e1608c54f0034da23f4c4240cd969710309bd0918fcb018d3d64aade441cf047646bd5fe3fc46386691cff3db511851e41e7691010426c57e56ddc2724c7cbf538e9ef605e95fe679c06569709528125dae28e46d95fc93fd6f6d0ac4cede8d251ddf2603ddf66f74e151d78947474cd4e8025cbc67f5b3d225c12976d0d7077de04f25c5f8b533d2de33ed40b29a1f915bc10d7373149f4871d645bd4dd2480c66545f918d10b1e4c7229a9f57d9e50733cf6e5f5cc117cc0c97620854a5118a392d0072039293a14c442ac49ece0304d9a085d4d3884b9c8f11291a6a5260fd65e398a87ba589572f833c31e972645e46f445501293c6df8c0eadbd24401e0f06682c70fc4a0965501b54710218142e0b473b198d3f897af240d30338ed1227474e1d407d3b977f8cdd0138e595e484de5eb8cd75c1c08106548016ff963d7cd605d79002984cec4597a4c2b81f4d45e74755cf6d5c2947e7d7597c391987860a1453355a7 [7] = true) := chain cert_343 (by decide +kernel)
private noncomputable def cert_345 : PLift (checkIrred 344 2633 12 0x295d249a5817ef7e35851635ed53e5415075a247508f6eb65513009049f4944ac75804d7819e74e823f6dc31d7eba2f3025e444800290a8d799c81932f8395928db5651608507bb69d17e6d47c65f461171547d25e6245620c731e0a39cc02957f4516d94ad92a2df22b24c61230922b76e2bc2a008a6122886e874f9f890786063b11408613159279605000b16913060480f8b68bc5cf634a4861d3ae2e910419211051098877b82c4a160945667692c5bd4f016a94a84c49b8478910791f29234d130a47949b6c038d731549956a0f9246d331555a9442826065e65866061de5254f982a4622ba8252c69562f05902314c39fe7700647f62841d83585803fc9100d51b84295b43895253eb58e0ee26b69962f6ff30462c9166f05671380d29588ea51a4c005f7b296b19389720a159a321c00942342649d89da2027a49e77dd7844d77b377079871062047496281929c2113a23e99256017ca9e10d25239907e97f25d387374741745a4bf4ac24f3a70257874d60a99e69d847707079611c08a3bf4892c84a1a2b21437e84533922640f6165dd38d6754cb6ee0d18b52438dd85526e20aa170937f28f79587117df524843082a436272b635479107d9aba0094b13354731e8b014894d82e4d72e294e2d6a372449c28c02d6a2535d40b6441c90519b96818b51ba39d2d558d1db00257707a2a16805ba4b88cc2a32a869f7fd9618e1 [2, 43] = true) := chain cert_344 (by decide +kernel)
private noncomputable def cert_346 : PLift (checkIrred 345 2441 12 0x17e73a3e442b62546e7641ef46e1144644ec3b93897f044e73d7de1a938067b4156b36b60a534b8cc88675c67a3454aa1e685e7528671e11da8985637fc4d804e2ae0e46e38ce89b0a14c03560662a21322b95f046c1157352bd8f447b10a0c237011d83007f3d960111112614883e4e402681251742d4c605002b2d14d03a751896201034b7520e73ca8a773e73b17777a4da2564d396e3c567d85268f40349c42c0f13a550483c6bd0667502e34c37b73088268e46db6c16580802e016700c2285b807a70e7975ce6c42fc16e5af1b530d14154f29e2a358671d3916d03170f90467494349593a227782790d23b45a95967715c14e20d1a42e37d20a770060f64132b56662644703120379d04b4443403749024287c500d3ca53b09d4a81133b10bb7e28b48b39612ff54880c03a6798a21e84026854b847b3003278bd93107a05a8c449e88b7f67b98e53d55184aa1d554f44b6bf8df4b792b45b8ae0a58ff1dc3ea4c393f5b922b04f11a3fb0d40ef0f11a62151f77cb07a32d8384e416676e1941193d75d922b24401187f5d17151141f17d56763003dd00c0ca91c53819c35f7b53f409e7ac02a36a44680a2f870517909681942f50238f93b8f67796eb7bb7595268e643604713965475f8438bd6682621801d056c00405926a81c1022e508e5051f448a1d448121453a72e0ec78659f1d64178308e636e45640144b0683a22ab7ec [3, 5, 23] = true) := chain cert_345 (by decide +kernel)
private noncomputable def cert_347 : PLift (checkIrred 346 13537 14 0x5e132f5666ecdace17083c1a0badcbb9b6960f54f99c6c9e96e22785475122f180f2bcb274a43369d19d4231edf7d25c768be28fc10426663c11d2067f26ce3f2098b38940499b6f4a234d9e6f31531c431e8f254466949672df363f65697229080dc5e749f6df1202b0d4522ac4e121230b1af4b841837ae2ea8625c4b108fe68cca260797b4e26b777f23c1eb0f12c9199f7d1454cfcbd5dfebbab208be657900f6259ccd7d3635c86742a1772ea78203d029e977829190dd41ed5b32f7c1fb9f9b2030db977bc29d538726ed5d7c2344b98024fabd16e060e68876345e1aad33d26e5153384ba417aa82a93d2c546c4bc0d69170304c2baed07ca2ba2e6bc6746561d55509624673f5c412db89bcb844fc5964aeb454560424b334df1a30fc8f39bee60ce6d2a0b411f17a39e2d7de335b2c55b200e7a11d77e2b9c2968fbe17e308ef46ae129ff35ab2b39b168db6f5a5a9a4d6072ac34e614dacc8f7ace0a74c9a8125f80ab210ff4b4c4f7428711232a393d65272996fd828700f31f247938a60e1813f25356290284d2340a30ba8751789f3cc04523a55396ab4f44fac2c12eda18313751911445d149a5d5cfe370bdb54977a968f4c5515ed86bde86b1b4ad0d355b3e0925bf782e4aa24e0b3a366229965bce8423d20173482cde4bc15044786c3a4bab9d9a7a3c97a97eaafb579943e61d1b6c8a1a40481f6f48aedad1bc9cda194468cbe7bd17600aaf3e962d74df02b85c92ad92244be1e555680c48c00cbbb1c4c7d06800e0b865a1641f9215b3770261b7fcc26531c7045845b96886460c59b1739a87efd0b5d4e70cc7e50359f13ad7de5d41ba78a33 [2, 173] = true) := chain cert_346 (by decide +kernel)
private noncomputable def cert_348 : PLift (checkIrred 347 9781 14 0x13551e7d2970ba40f3637c461941cf048599a111ae64cf70fd3fa74acf135d1db8756bd17518bc90971b8d2486544d97629021783a5f110398ec229841a5265f007c59ace4494da2860a1315841f9a1d3dca56d9dea81ba440b8161b110e78d663671a84795df9e93c4faf5a204e7036991884bcb758a90b735679c325b814f64b1d6e77511cc868b94624ec86770bb94e068e49eb45123da5a3856f7f781877c8c6610d846f584804943c2990c172988d121c2468fd1ef8057cf2a261ccf5709cb559388cc84cde30d90ccbd519bc1ea9638475608185717fdfb232b95dc92c1a617780da73cb5cb274824cf94050da246937157ba21469cd57b6a2a4830738a2a30a119607584bc7aa2302849e1de7970cd069ac9b934989e10db9e4113d9e367595ed0269de6f87fd8728e7c6fb98c61ed35d8b753f042e81ea1fc77151173775656f69196eb1baddb2914042823582ea64496e02180fe269056da69fa215449151a23acfe2623460b8d394911ed5d0b02480d1657dd10657e53157f86b02d588f4196126c74792f598815256120bbf8050aa512790bf5a1c32e79004c02ff58b932be2511eb447b16c81833a6996358c50a818886716148b940979fbb3e713e934e902d268000d4dd2054726c81e570632288ddc443a4a0702c282b11d6257c4cc951150a908a75d115b1a983d658fc9f102647fa92b66105db1ae686d101a3628ee38a35dc44a859e73b5528e827c8b82ce13ab5c751997bd0bfc3791ac093e4c7d6b125be75a8b979160d2e801db46242199a142833f0c4223f2cc9c18084496133040805ba05f37e1ca4e04254ad39b00bb09c09bd37900638729a95 [347] = true) := chain cert_347 (by decide +kernel)
private noncomputable def cert_349 : PLift (checkIrred 348 3323 12 0xb60b631c5755c46c624061c2e49016f067b6ab15710b0b4c9331771a03d0b09003e62c46671065d3abd337685cf08d27725fb4ec4a28aaab3722296ce6c3c8a61bd70614b9db45dad34b59d1296821c7d9012f5c370de273a427fc96772dacb30f4ed3b3c317961f7a517e01991495c667d00ab65aafb6d429c021b593557452a648cd04ac3c090e14a52840165a51e607b6acaac7e073ae743085bb68b2a78ba8c141c9c68388d55b34c45d9985bf307b77a453664e69184f695795b34d9dfbe07302405ff6192f999e5906355e396e0b084b0afa8dc9542acc47706b9b1f33d14422d89516b584aed1727622122b54076bf92890159da7c53f904116c18797b3670ea873e409fab7b08b00255663abc4880c4c7eb10c330f157150b2c900778236a4f5be2c04aaac27ca13266291bc8b0064b89cc0570421721ac72fc2ac7aa21154b82212d01f63e27e49a511b6c9b3a2f20319552a3846208c27d456048f0250a478d966c9e79f29dcf97dece6528a946cd335b7fa28aff9e02e8cad2fe38f38bbf7c004da4e59f9283a5b158656beb6d2059a2daf681799b5967adbcf71e0ad61e5bc13258dad3c7a2f138f3d030349a4aa4b04943b8c7969c02510b4260800ab4b08f7ceb51b3020194483b94c26d38c416798b12d70053458961a0012d76aa2bd3589fd7df65f5b3ab04456de8ba94c21f93c6f85545a782f40924b8c8770021cd2ce12b0010 [2, 3, 29] = true) := chain cert_348 (by decide +kernel)
private noncomputable def cert_350 : PLift (checkIrred 349 499 9 0x26e4d06061132a65be3744eca7fe9ce1d6d8edb578fb84fdd7827960833591634cd9b4482ceeaed7b34c409967214935a36204a2baf4c23f57c08ab646e44e5a4242af02579610700f4060f22ddd4c86a5baa4903665d3850215892428e9d349835664b64b696f96b02af6a3d15a54df91c66bfa688552ef852616963fc189888168b3fb1b2d1f45348adbfde26bcb0ab1bf5b49f6808d9f8d120582d96e387700a3eb2952f2781f398f4385f7abf5a687979a8f3cc7c8c67c8495431fe95b01f3c57ccf6d2f4e1437ac86cc18bd3a162e295222b8496d91c1be8dbe0e0d6b84a11ca097173605fde689645c4344b4848a546be59657acb53eb37319b0b16936ef6b3376e9641a603c75de1f2ddc4b2a0f7502c2364618381cd51f44be4cd28e7054787afb9d478a74b51023c4a34274b62773bb5f88811ce94d4987a19b4fd539ed53135e519c5777126549fab6d211cdb0140069c5e6670308ec1119f5b8af43d116809eb14b191bf86a3ab3594475e53ecda81c565e313243174589e58e3587a7575a0bdab0ca0 [349] = true) := chain cert_349 (by decide +kernel)
private noncomputable def cert_351 : PLift (checkIrred 350 89 7 0xc61d067b18c39491509a93734b1b4b974123679081b4a346a960e00c486b4dbd17b2d12d98768969478090a2f81437aba6397f196876ac58007b48bc726084bd1f3a18b5d49610774613f54304964e454b38338d8d4c5234854bca259f3a9d526742057ef22980ec575726761d8866a61630d4c044e34e835ef8b2e3a350893b1414c527d3ab85289586816bb7105121c1e70008041550bac3150e2a7698990f043638ad5ad445e5d4065c6394c9a619a648ea38b359c70039aa278b1aca55214431a59ccd1f2e89a5148a9e9080792544e830af25a339069e8724002958485ec40c8e3b3108e98f820db57227aa4036f0893295c4ae70f5dbf28a27334cd520852581cd8ecc407a8fe1d32f4d3910701e20709e292a329b205425893aec649012a63b33b4ac0d1141f11604d6ae0f08692 [2, 5, 7] = true) := chain cert_350 (by decide +kernel)
private noncomputable def cert_352 : PLift (checkIrred 351 1559 11 0x16d1b5000bc883674b1e716e1558ab28e95387c4b09a63aa02c5d5736e95c3707654968f0ba84b0580cbbc88b2f286458387342c84a51e23091051a57acbd42e113c32b542d9735e85a8b065b49494cc292492a715229c44b59405a3d09a89c3885749327053cd4308dc630038374eb62e8178745c2f1c7a3f42154e5e0bbd119ab00fbbf6e8534da3e18413dc0c179775b3bec60b2844e5999080b88f6055013ce8356a176e5c8abe7821772e63314ed1c43adb5684e3a28a46594bf684b9e49965eec5b82c56a5402e84ead6931d006fa510611265ef070d5853bfb0c62cc27632666a813027436e1e89a70f599870f82b10e5672e58ed366e14747987449d52b0d0e908251a8d30ec2157cb5d191a9dd704f73c8341e03e8e100da979a10acc46ead6e6e334700cd5ee7600d2628a8d11a7260ed26d4cba385897ca4e844a6d81b871f8a4def257a60b999b4b5455428d31325f4cf413b2a801326ba4647ca64623142a5a0b0144dd8da69d7a0d38e64da9bc2b41620512ac54beb15929173e23edb425a46f7c4df46444a50f04287b71358d8cfc56d52e4a92ba163158e4e1b7b61e360d1aacc9cca96b5cb3aeab5de7bf1e93dd6146916e6861276e3464f52c82959aaa00e5f233dc3df1644e057f0526f4d5e55b7dae9706882c470e024babf3 [3, 13] = true) := chain cert_351 (by decide +kernel)
private noncomputable def cert_353 : PLift (checkIrred 352 433 9 0x9935750ae661a0fa6001230cefa7f802063e7f9213569c85308a2a78c7888a74a5848977c0ac95e0191b7d8b2b771e01b23d1a9eba3539065dec4451faa7870eca070728488e70d03a5314d120d1c476f0ae9cad41c8d244c94b5acae211a17b89180425dfb17893305e915bc65fa214198472546714cb2a661362b9d54cc61c8dcff9bc723fa59dd4682a43d6310a378c6be178cb93e0c8d0d72ea58936b551806ed0ebb0411a497f1b4050c261d5d4e0c03715b7be2a4a36b26692443ae106baf8c6852551d646e566bd68ee1e978c92594c79c0b25d06c9ab91a6d97159080fd53110250a35c51daebc679de3b7e88e2dacb51f467a120906f42f1bd0a869d2f3442a2bc15b216794b14a34c5afda5bd5c0d0deac475f1aa6ab589bc0aea2d43ee08d16cd85876d8f4c2732b861e03f9983665e2169a85869a1c1b4deac10db85a967a3161a2bfb6b46ae0d373d276b327ca4e8e0890e061342917d0b321e25210b055dad6d1040531c91f7a31577975900f22124f2331425100bb2ede1da25391d2323f0d2522e8b2da6 [2, 11] = true) := chain cert_352 (by decide +kernel)
private noncomputable def cert_354 : PLift (checkIrred 353 8623 14 0x15dd1f8c71267045770dbe04827c5f2d2148da8034cbb34fbdb6d5a8531505f9cb30fd0769249440152f0e9917fa0b0440d4df24944bc3ed56f75d59e9d606918057e97c0287018d0975496294ce4d011d44071314ee03942bb67d1c795ae51396310afd325910b72408af715ce4e5331e0f3804c005449452584d10f654855d0e5897a4bbdf8e14705eb7d799b80c540e70c54e8b713128a264e06508bda281e60d2c1504ebc592de153551d2b5c10e8e482c1a150acc3f0c8d3c70c6c42a47e95654e793fc677073c32699312638b083ef45ba3219ccc828d19046e1c57831c61b79c88ae078879116743304665887292187364402860a11ece488165f85004344a148e07b4a1412c7dc07476c8c34c857d13cf499045e175769ade1f21fd72129620bf2e5d1673f98e0b6755029757528b17f8a0b1ca80983cd20d40d05f4052e5d9d7a71128715db5c3ca8a8418dd2616f9e0694475bce6e19df428d5c9d6db1dd3542cd4b3a597ae04dcc1e2340cfb7345141442d99255787520525f6a25048206b8d2937e99e4045921921d22096433ca46504d0096e195a871cdddb647a0580cf9d1f250081a51319cc3554bd70559acc0734c430ed417a67f8a03667de3f6a4dee47aecc5375ea0cd701047632d512b11cd0f62bb57f92598f5e5a9466833e5d5b7bed9b4191911570be04939a498c52e4f7a46644cf0f95bd13cac24305253e853781276b30bea7b0dc0c3b104c757981f26081f2b106804f7214abe4745a0777787060585e2d2aa8d57151c7476900a573c254aa60d838e21bd0ee62f0af71fc091344a471f46ec8c26bd8867868012577b148f72d58bc5b5e1965465ca40bc8bfc2d5deb8 [353] = true) := chain cert_353 (by decide +kernel)
private noncomputable def cert_355 : PLift (checkIrred 354 10729 14 0x16a5b919398e117c24e4c173092a0744565878c8d3929cb2000795ab1dd955b6f70d346116552987e92c52b8a319a84f250111b5b46600819421be64cb435ea135bab1d09c223a760c1a6119ed00710d054a99b28bb040a3a1dd0f90096177d6d94424b8be26e127780b6e3b29db9cbe46444f073dd148925c4370add134358c2c07e795539d34dc63778b94100d87635b202d764ce507f0c74c18f10c55599ba271bdcd578dcafb6ed9f25139c2fb68940aa4e1d5be827023c858c33b1d1163d19e64d12061c7d1534042a295aa035d81a3168c0d86c201e8913d0a5092119d7cfcf1f23181b9a1b6439406d7f015ed81c6851d610529f8f29dc1b66bc1995007a9706eb46f74889ad0a61da1c93354c47d9605f44704073c44700922cb1d0c866a009cdcff3c10d6f8051f8750055db3db16fa54f93f22815f832920f921a4db4d0bba68e710a14353314fa53767462b8835748468392f9cb9472ac5eb346285fa17261b6ccc0952081d439ef11da254caa3222a91c1aa28d42f8057526557430cbe0031dc9fd563dca1422fcc47867c5507b1d91295ca26045315691d8283b043d507987c13c8eec1e99e568ba0dda866a5d9e4a04054074b426e3729635d99c5db7a011774982d7a1476dd8d4d586326174592044008e304626da394a9c9c99fb54f648a21a346ac37a263654e26da158dae343108444435157926a97c521cf7c065a3f91551a293ed8bf38b6037b35ae1ab37c83d3a35d20f7b4675230484041b901fb186091a0a342f14dd876f67460412d59c4e8b01d0f1d3e127392a85ea5e1dba50e08977cac2aa7f1cdac367ddd6268d9ab119c1760411f6a6b396059b3879d7dc5af524844bc [2, 3, 59] = true) := chain cert_354 (by decide +kernel)
private noncomputable def cert_356 : PLift (checkIrred 355 607 10 0x16d8c19e568e17e5712386f57c169196c848696860b1be1f648241144d39401234598a96884da11b25d5ba449011779c4223d551b8b690156460c14da271658e4d16728d555ba4a6cd1f2fdb9910405d57a24e182e54b5a22b779390f95a264b832502135d43462a3e61c0550b1f041631c1160d1691b060c870ddb9099867e578438410641629c0c318e9019ce8cca48a60b771e58b60c494108962174174804340d6564c24a53cf23860952d53648446f63b00a2a43a140b8da7550e914223500c68cbf2e4f372096445c94c8756a1c97e534184c24c0ab0a60b391b21e91e4980809637575c159de065612295934915a3459b0a95d8b59835d2c5a92e4ec341d53f96935431ab0fd94288544cdfb0ea4a12cb3520872d5be50e0470caf5d5152506f4c4c5484a21558b6596b626237d5b081cf7685010886e0f0ef2263611198549c7111ba3413d20e1c5801e8e99944595461e33d10925df665d0b561276bdf707cb60743c4e8764211d251ff258c24c64f0ec3d131cc8882312855264350c59c3c4b151e178e8547c539541088cc310c23b2922b6a4877e54f3094e3481f7897195a5c960e48e82e93db38c908544e7344344e2051465208415 [5, 71] = true) := chain cert_355 (by decide +kernel)
private noncomputable def cert_357 : PLift (checkIrred 356 2437 12 0x6753900465134cd22e41c0285820bb85813174746a47666b7e355923250244f1678f75672a84068cc7ea1068f01491030b406f5983763448d581b8865f17151ce2f390f1d747619e7fd13a5d48ab8e22983a40df68f0455f380e37c8d64424c562a35c21549a35b1266aa78c4b006020f7175697e41712c288717348f7278bb7365ba0f92768cc07c49074b42d0b30944b13a65253972ee6ce23d5040e997681d5667ff51381c16513a7962463192a57282f52057983ef93d2371c83c13a35178f62bd4e88387aa0e95068425d304a9305c67287611440aa95d8c237217c96f21911a4974e73f87e37469627843622803b835551075140e14974586f6141b862b96b8c95440334b454618070a9793466cc18c08c2a90470e11b64f51d10d36a373877162506f09d62377d1451936bb75a6b63042b511e9470be6d54fd80059d38b26e5fd02479921046d6ec7d68c701a2ed54a67b1532996d35148754bf7e687770e8826b02ae4986ea0c725c8544200bf0a05488833fb2a027c32819f21b37d6381fd2c05705f90e541b4380c30260143a566242a52b6958018007044df70501457f8d029e19436397b6da50e3eb7ac06707b34f1b785b13e05c09f21c94233d3b816f5947e62e13cb6b630e49d2122d372455420158d0136eb02a18b7e63022815239480d97910a27bd6bb00b3183ff2fb6736aa79925a6403d43e63d23632be3612d46958ff4f66634d60b049c32548d4eb4c66be [2, 89] = true) := chain cert_356 (by decide +kernel)
private noncomputable def cert_358 : PLift (checkIrred 357 1229 11 0x271846094614747b25bdc595d480f0e303cf4d686a019e91f86aa54a20609075e52e37d303df92e00ca49159a300aa17c7e2e812e9d4c0b026c43953689e638accf210f41ee3c563a14f0f8ccf01142e050f92f83cae15a34502060a1f8961764dba1d3679870091ba0e4acd4cd79fa5ce470773940eca60c9ba52d6bd546b4c7726004a3d16026f105002526e582f8b28caad125c7b554529a49262a4ffd89b6a5290282e37588ef599c29a4629f2232bc25c24474aa16f65e0542d3860e45c642b7062b977bd2696f40520a640917c3fa5422b2e6019f97090d185ba2254b3d2f24260e181638811703760e4c2224e58b8be84989740942e1371c4ec15b64cb108785a8d2cfd8499802f2813a95a6d2e51e52825e67f0bdb6b998488b9c58282738df4313201409d31511408811c171b837d1dc9a218efcd032540e730d317252a7201ea621142fdfc48c4b72348324269ad8c8a1d0070d70bc1c556e8f0e4b70178ae6553818203d638b531db26c438fc94a0d4532a84d4e0c10090186ced70227266bfe30bb81a918854bc031a1a9182b41749f5501da816ede252e43f29fe44b6a766c942d2fa275011cf32b6484542e0dc21f23d8c10239e1506e9a00690a45f27838e43d8caf46125082a09a1e08863e0c43cc2188aa6a3526410c18f4544283e0d269ed5d92492 [3, 7, 17] = true) := chain cert_357 (by decide +kernel)
private noncomputable def cert_359 : PLift (checkIrred 358 2477 12 0x95d38492306a13b0cd2a72eb49285a0557445648bd43a10677d1cd0625378550600b714c5e840f65609c5d197c3dc7d36c36f95000ff6a110d4d148674640129308d37b5565005ca5134a283e8cd4d352997051d31c8d06ef7855ed6b84c65d50420459393128b78568088755aa42c60050298601751307c0e71817c812d86a46c69648682168a6837389159990af2333492e08f17c67975ec38678b34631577755f33b7f00894104845a70662293176fa6482ba1e33455cc05213987b5793778302a18665ba4582e837554d3a580b7fa41249e2f92797934644f54bb3bc1c11bb1ea1c02194f96cd7a64e303c14c5961951ea74543442256420e5b20f661c91367b56a1770812df2bc9a92995774d67647ab5138e520222930494d4686ca66604e23a90d3ae7f72058c849d88546078987e13431433a5c55778f33375cb6f837d4125c58650d916425f44e9234a430177c5184f23200a80ef9a00e34124681c30e107b3f897496f92c08576c2ca85d7bc2f162a9154830371cc7f88aa99197468f74d35582255b78d1655275bd7bf5733fa5410fa3a94df10106580f63825f06b8b65e136518168896e57993a33b42c07d98184b4f715959d7ba2037da1277744862a298840348b4ba8703ba24e9ab22c4560ed84a55d0c761c6b288e85531e1d95909a04cc0602e28135a081909883a2e416250c72f13693c4fe7fe41e1017872311e01f28685497948ff2b30c90652ae293743427494333 [2, 179] = true) := chain cert_358 (by decide +kernel)
private noncomputable def cert_360 : PLift (checkIrred 359 563 10 0x22f678982b4b118d941217749c8322081575f45950815c1c434252f93e1749630223718cf1acaf25a128c1197e860659a87559c61c4d600a951543379b3040667ec36334c349a187f1c63a8ac805517a4fa5ecc95ecd32a9640c0fd1291837173388ed245a759d3f5a1574416a7f5f5134753852d03df80b86b25cef77c316f6234c938495615960d7cd7f122187720c88d9d605fb2243b62436288100448e12d3275a29299f957091754111f85f620c15b08c6556a4946850c5b096135e0382a9d70c19b23ded320b24c8402b9bd7e00a680e7011e281c797b9782293842804558794813d478b3098c2489f0685774fdd1568720fd3f1fa1c480296e4b037d9b82d13109f11e93a031d80fd42729c839d7642e2009219080111c44e57e216a9f21bd8b4220e52dad51c4c48030480af891ad380a07dd394a83b1d1062e5136d8042e0450889045865645e80261356db67aa2b088ce458ad044c97e9896e01a5bdd72289611dbb368133fc8a6accc8008d0644a1289d774a52b1e452da13459c651843b0456fd943950876a2841c861852d5e0af3ba2a5894a15e136d1e07dc2e594dc1bd4e1e1b4318891c82d768f5810107e0104ea280c47b3788947c854f4bb [359] = true) := chain cert_359 (by decide +kernel)
private noncomputable def cert_361 : PLift (checkIrred 360 10343 14 0x15a196261ed1567868e2f9a3c53e0bf279a08707303aea18f44214cb54ee124475e0a558e80cf33f11519ee1e0182a195f943e83184e5187797189a185479d63e8b817749a6d1594ee525266f97d5ddaa6858e8821f664f57558b567c983897b257d3e5e5d11b063b441ac03f80c24e523461f049a257271c170208b23b30efa2c74815acd35c97e50984ba3390d86c1b8e1e077853156948ffb8dce449821e54d793cdc349e84a7a0ea4546c9445f78285b612689ba863280038219107da58c082c64ad1f4056f48d4fa2535a5ca7e154915ff124141bcf7c23067545de0f8d42946a9583c65c885a21794ed38f4d1417839bd9cc520610a1ff9d0164d9e4b2038fb08bb5b5798eda1609f9aa1908521510d4d0b68f4d8814e211286aa8276d680662e0e783463c1061c1992f92513d656d0fb49649e195c0613c21564f281f0d791c5442723e91d59dbc02c89ec6eb6cf58259c554363680e029b294825040f358c25cdc9f267133272514518c66c01fce220af1a7a51f0f82947c90d488de9384258382478831190590121a429b77acc8d1aa21734a199af3a7a0384e244cc907241b23dd5086a410aa55b833f9dec45e14393d661c59fd8e8cd4f087a1fd5f8d3ae1ed60bf965dae84120f309f8dbce726864152ba6f287a432a186c12e6dfd6c90a30678142a560873d4368c01bca45d57224588ad24624b576ff169b9bc543d914980797351268b9a0cfa0c8c567359e4c477581d0dc9e199d8db949e003db92994d7584060b74e463f3c5a64919ed9566e58f2093cd9e0690de6580d4f533909c360ae4faa08255e12bf81a33894d810e9cdf276a81a777fd35a274996d2bfc26055613ce45b60a66ee23ad59810e93242518 [2, 3, 5] = true) := chain cert_360 (by decide +kernel)
private noncomputable def cert_362 : PLift (checkIrred 361 7451 13 0x1b22ad9c321b524c00d27243537eda7d4b4ccdf7380f750c59d44d6268b4bb8f05086153c983c6714e65ced95ecc1372c4ab2633ba7cac191f869326b9d31b50870a4e2ad9c33872a589165283a24283d272ccf2d5131418dc2c4f3d27bf63d18fb4e7c6a06a69493e03616ae486629066b12ca0405302fc586fa277105102ec86d2fb83e51f13484676d0965bb06ab19738bfaac31bb069e97fa11a72124124762b5ae4d730e283f3775c03a4b2706500221e426fb39eedc06dbac3cb29aa9d614e8bb66af41b5a018befcd0039537f784b81183086286731f0c7a526c25e6cc95c6acb4f88f931a2a753789514a102ca79a4ade35b28ea153c31e9bf504b9f8287a6c4cdf41ce7f69b00ec2dd1d9deb232692933a81b2c035d0e1107910ca6ff478a596a2c6fe30f1368f8dd2ccbaa8e55a4254a36824a5339f131133e2d277ac39a55419084df0ed6a3f379816d904f29c804af226c20d080bf401b51fc26867dd91c9ac38bc22c258b2756f4f2ba6964f357dc0b12733762e7af22a372e441d89db5e41821a49197d5b1016b420db9f29e47ada705630ae50292ad7db34f801e73b5a655596d94920415cb951bb9ad42cb3236378a3d56046fda9b02aa946e701bfe6d5d64d2e0d532503110302ce22c279835bbbb99e032f6cd837a20242358a9f89bc020ae2f0b97035d74bef7b196a7564b22d0bdec62a84a366dbf4b4596670f1e3286bb8cd3970ad1b804414660e41b0dc4230572f74af3b66be6298eee65e1eac2f55dac298fd97f1c2aa4344ebabf6c603b1112ce62241274d06a5411e3400d8c0405030f7 [19] = true) := chain cert_361 (by decide +kernel)
private noncomputable def cert_363 : PLift (checkIrred 362 5167 13 0x1daafb939712c89909f138619d977ee489ec9ae92f31f96410c460fce795dd25383492165b9183d7ce5956fc855da921a56161db1086730768b8e41e32b58a8aa0889eded1a186d80153f17803ef857027b9160f48f6c47891142992a266ca079705eee3a592a862216d35e416be3a11878891a4475880c741a19fc0016fcd3bb0f100c8cd6541918413c45d6a508f4d62e859109458d148db94dbfda3dae87263aa799f2942699ce58fe6e3a3599915af22bc763162d37412c15920fd8202e1125b42402460b8d4bbf890c2ea58100b43fa7432b393a01d620b65c05802fe773267818a2c0d5e4c08a625470e154f022546cb783da0b8dde70c4623c8656aa77b3aca3707a63401c6442e49526937b4ab9eecf3b66a2fb923303d3f8036423602c35bb509d806779de4f362d91a06ae501976ec9b9da2afe1aa5c2060ace8462e886ef16e01d61eb3cd3409ecb022152ca7e4232eb2f6c40641e44c1343186266fbc4a105f40493387b79c95c4048838342da4642da8fda1e0bd67c684793ea5367441e3cace7a8e5f8e3c5f15142597970fa66ae13991731be7a85a001f8d1968022913ca2e4ad8d21406448012f2802c4209475b18205f3ea8a8eff83d243f0ee934f57c159a63af9465bc450f9af10783aaede772b54a33e09e3838f9f48914f665df619292cb3413033b83f9a763f44b04e1d114f883dd80c04705d27e424395fd12976a1d9e386b508bfb134db2bdc0090766784ace3a592762d24c53deb4cc9361395e1c5a84873949b38a3cfeaeb44be501d5d335c08a07d4692c972aa2e85ab27453d63badef4679 [2, 181] = true) := chain cert_362 (by decide +kernel)
private noncomputable def cert_364 : PLift (checkIrred 363 311 9 0x3146ed1133e56ea18f9ea0c878c9425e67330a53cdd3735870b797af8960d1bbda0a913e4622e3e033c424d308bd1180c24c55b887813241cca56af0c2da86a78586c60a5dcb1633bad54ad00045f9192a2c48247390a95d363d1e6132669c75af2656c49d33124af23ed2739f816b6770f524be84ac81267820b9141928ccccc0962bfde0ec5e2b43313724b120d003c3a3a8508889a0a94a204d80e2e87c4e6517c20a4693e9bdcec52c04d2c2572281f72b0f15c34a5648700c4c963f580b01207910f2663e48efe4f871a8dc61c7e2eef3b0f21506482912219519f9c0575a84845093e4c0cc6e6492618b2041b532952cad0dc85473e65b280fbd950914b3fa04b29a094a49661105ccc527c264e6b9ab7800891882a4ed08bc0daa1a7cc30b88e40044224b2e3ce3c5e53ba06aad6310c10075781a21008c8b8de2a383f22cc01c070443537cb808097e418e234898114b056e3a5dee1622e5686145bfd7a3145ba42d2252b4000e81bb0650d5039ea68bd241adac172d10c0a975ca54aee54d898bb338bba0d8923813246446aa0d94d349004cd2d [3, 11] = true) := chain cert_363 (by decide +kernel)
private noncomputable def cert_365 : PLift (checkIrred 364 8447 14 0x18189cf032578908a5abb6505b0a6485fcd45e56eb63d184c7a353b57994ef06df090f2e75ec67e9cfbf6f7c43b7095ae6215897654dc3a9628891111657b054ac96d80f154430d9633219cde269318d301b83a9005dc86690d5cf2cce0387f55a107f08c633e40eea08cc3ae51890e61fb82fd3d7d69942813057235b3d78b996b0635fac105010b2445af82cb5d307500c36226d983276c6e33aedf1e20f932e20acf255a80400397d32a7290d0b3c54a7c2820aac1d0da587394fb67bf8e8765796e319a1f62681811d03415b12e082a478fca9036b14b7152da482a399df03017c61200f0d289db49600428c04a0c6f290506154680e233508b9725ccc72021c7866941e412341e4558541845093de3798f2155194c962689be2290af5312104845d127860949404acc196563020422a15f045da0c0149cacb25cc0665abc6de24305190c7df05501c79d061447f74ba0cd465df79066c5bf4fb42d15100cb013ccf623a6148c6631e14096dead4ef9d0d837d1c4392c85c00fccaf702498c6954056637848c37fda4b48cd3bc34f46fd3d3415128d4e746b8c35b12514a544415980264b8a34e9aef551964c19809853a207f3202982e4921d9b38742676bdda5e7d5da5340452893a48117018d563153c9ab6538aea5bf87a951412d37a60de973cced336fcf98695482a27898ed246df524e48fbb2f45626374dc412d1d0741a99d713a8cbea6ff09952fe445f00603ea730dda36fb49b86a5985130c4cb74211cef8205f10190920b3b7d81130bc7e444ad5517dc8b3e14ed31615360a63490aaa456497f2b508512b75b3645715706b5d8ef1a2c5a8269cf397788dd83cd06c11110d870cbd8ac209dcd454440ca5e6dd4336e9c885f48261 [2, 7, 13] = true) := chain cert_364 (by decide +kernel)
private noncomputable def cert_366 : PLift (checkIrred 365 443 9 0x7e8a0d86d086f632e2240d4105749c6632e0b74d900412285ce8619dc4d09dd219821caaac6a5d15f7d602a565449da795452021ea37a56f6b55a81422314966739ca962e1cae4908f2a461763664d15600c6dceadd9939ce5e8d9292d33e181eafe44ba80b0c96b87e3a4ffa1174ca2358a6bca4777d420df77016a95858c09281a96fc49bf621f77bb95f252a368c6f4c68406f466f816476d78d92b0b86a291866f68a92e15923e7e29436dbef2d33b38b742aa69e8e69b595198283ac8d815876a3885af41ae346bcd4573d1fe096c8ba04c01be85c82423c85de062c248338b466736b8920665701a003edff484ca21a12440438e6c927e2dff6479e9e496f28e73381a1837a7a2f58cf30e016382c5c0b7ba0d976042ac24e2fa88fd16e170ca42c3e12a53478aaad7ecc1214b0b2d457d159e05411411c6da6be84734876d097d128a06013009d5fc520fd53388867c6acb3c3f1e4e164427d488143abea26f63a858a2b4705509f081ba8d6906e0246b1b6bc93cf43c0958e3d74c11e4e4e5b07bd590e7d075cb39012b928f49228305eaf28833e9770 [5, 73] = true) := chain cert_365 (by decide +kernel)
private noncomputable def cert_367 : PLift (checkIrred 366 1289 11 0x2331aa808c747a9bd3973d21aa1b22e0ca6d82920c2a5d205421ac6954934523395a69099aa9862940c9963c88db4f62488d9902a0452ee00931504c41b9bfb6511823f15305ab711028b35aa9d7d18498aedda11f55a51b10818f5ca12a53c6b6aaf001a1486de0f5a881e8b01623b0f68069817102a2af2812f0c52bd1bd65bca2d08b46194a27cbed96be2918454140148d2aaa5b0144f0bd109c1431acf579c66400de1afa086411bc1bbb446a1b1e0073796211242d848692dcc11b828a010e0e5774eb816a8f65ceb0cf4a37c3350f39433de654d49675bc3d27a29a80108120a2c5904d15d9dc6c2df93d39c1c228c7f276948801671e04ba54150c563641518eabc98edde019318de5fc282a966ebad7bb1a37a5c4fbce78a4bc8849b0596c14381f601c13c0f15983c1fcb99990ce07cc91ec9faffd019bc89cee0a838e7642f1f399b493005e50c05bc3906f9b39c64466c11b4b03d8e609389c7c06210a6e1358e82a0240641de9ef852c84e71c021f375319fa5dc9212440b27d3b98bc518026b63b0c5661015409eb13cfbd0a95e4761092593b8fb2544197d10e92a552716cb395c23bc8b88fc55c3a88e2c66eb2616ee55c9c1e3950b46dc928e05882c4b240827434c7d876a3672a2a4b879a11a753a0b9d2998e96c544d54591662ca25ce33b29ed804f85746d211ace41edbdb9201 [2, 3, 61] = true) := chain cert_366 (by decide +kernel)
private noncomputable def cert_368 : PLift (checkIrred 367 409 9 0x4327e5b349166f08400511af34c3b418ab0b1e84c296bd48d6c77ca7e5e4613045f85f9f0942f41a157a653849de8722cc12d52485a00090ef67f360cf5081d29771660b122c7f3ad166aa69d05aca4ebf0f20847305d1fb71b08ab0cdb428fcf0f09d2bccf1861c6b14e53220a9ac588e3efd702b425c2d10c87721973038911225c4c0df6822c562f222f00d3eb16c54646adae4b15a7a2c56f1b05b332400e00e6569ee42ba2648503383af9338739928b85e4dc9f4cc9c52b814b8226dd31c547ac073172008854656117ee6682d232aeb54fda2df0a1844906898da1f12a2012c743ba41ad012aa8b20f6cac260ee9674b623610bb8c71d5d1ee106f7a791f49531a694226e73f9369a38a581874dd034d51831c4e21bea201d491c8dc53b1c97160a62160c0707ad83ac5991e90f3c4edf87dc0070daf98ed588c81c4002c7103f555195abfd34630b7bd31f752c238cf045679f5627f2817f18f21084ebc39c4a4ecf537ab055d7866cc64f794645c363e3ece9bc65c894ee8fb750c910ed0fa59b134c54b6127fb6b2d5eb96bd4eaed90b12712030d959f289 [367] = true) := chain cert_367 (by decide +kernel)
private noncomputable def cert_369 : PLift (checkIrred 368 2399 12 0x8287f762a8e87568f94542231f060f0754f14927e91461981d71e21863412e309370a49230a2b35ba19156f2505ff7dc8c07fd69974445a9380de8ba35e5ad5ad93c80692b3ec0bd5ca2305550a62ab6ca3fa36e1ee4ea3841c650219a37b4f74c390005b70246d49c63d1404529432791841ac7230d37fa02663f40e7637d85da3cd18463736e59c6b34a28208a44400e92192af70450736820b1c71ff8323d673615e5d21028b46c65731e51a941e73c61625f35d1e840774c3ff2bc37c7dd7835e26d22636040773f60ed7d38b966a8c74257b68fc94e1aa4179476a31954733f678d08f12e74336372216031978d3e42c420e8578572451474bc4877e167a8a44171d22f42913f886c5845917903db91a5e87768ef8b54ac1841b690705b1371041e74398847d33de8943d818f0270b02dc30392068e7992e839473a76287695744373f2745ef2577c91d53585d389695b2406179295078a509749e7be4a00a93fc26635025c95d0086bd40c1ff7e13e46f12a792c6eb5c91f17ca0be7ff12b4a95ca58a81f18b5dc5f38a16ee7610515d170d2054f80320601ab7e013b84c74c01459b5d61af0164ce5d206d8e74590c721b5a017a0976d27dc86081834694f2ed03c6421af8aa00d2f848a45434a6614296f28727996831a059b3e34888691cf28c4213fe1e08857b24f366615369065328f8fb1e078868a6654049165812ea2fe5817286bf4c717e9353f15502ec77a2f507115a4c942f4da6c013d9591ab43d0a15d413b [2, 23] = true) := chain cert_368 (by decide +kernel)
private noncomputable def cert_370 : PLift (checkIrred 369 4243 13 0x19979ba3ecdb85271fc0c5080411a5e412b5a68a415c135a9e2a63f154406e0c655d0be3b20d5eb0770e92f0c1cc51195a9c1040d9d16426f181a1dd7738cdce42b3e3563e811c4c7c1e8b5587f23f6707be58caacc377f299d4f26b457eb49c21ec8e2a5c1c00deeb87f80eccdd89431b9136057a90b27713dd36ea291e00cd5bdc9fb100b1b0e825fd1cb0879402b454b19f990ea3481711610500fa96bc9f983a8600264b2fa00600674800c1362ed00bcbce14260143daaf311005ac0bb849100e6745809848d2eb3d6a935d57d8c3e0509124a908344493449964fac629a47d846088189c1d1eb0db91e60921b787d805a9ca51243303b010a4008bbd08f8111b164b001ac1a0f24e4666310387fae7a6b89f486bc9b470727f8dbe08a8292b792ca08023682820c09b20f61ee57d301f66b9010432cde5769874baac5b6191cb0178d8b64d240d64248841211e4b7c13f06286a0d825d21c5b535d489f24dac2311740d24142198cd05db1b00c4d01e9fa4f0a3b8ebad35539bd891ab03e03a3e391144f462eb561d207d12b896e5f8a60b760add186681e03485282bc5cf77a3181ed446076f2e404fc1ca6c684900e42226899265e909418299b39d2e920295a12ce74e98288a20d15ae6d7b53d05e326160e8a9e5d86d738168575440f6e0f53ac4e720006cf39160b8c7616d3c3cc8e4104960fc5d004e863206dde122383b9bda96f20a46d024f108017b7ec86ca0b483719eb2f500866736b34b5a1cc1b7d80d19e3430125000b96dcc287cd315d26e4b87a082e8ff437b0300dd41c867328d9735d9eb9440f8378d42bc377d149c26ce05 [3, 41] = true) := chain cert_369 (by decide +kernel)
private noncomputable def cert_371 : PLift (checkIrred 370 191 8 0x50321d29bcb2280475485a6c5c9c741312678e3055b1a590075c75a86a3c1eab65724d0c9fa1741520b1056f36a5781442021282030e7d176c9760b99e7275649db309a918798b3740afb1ad21281367a8ba4eaba61f3b4a594d23be976eaa8c89896d7ea22620b29e98831d4c4f3385609ea3727d93186c1f0269880f984640b785800e599c6801a972b645b854a6988532960d5d67728878151286b087215d5e9c52063f9fa30456247c90b06d7028bb50b6af7b71506f8b66b1ab324950b762a22b97342b2d508208797752ab1668509364323eb67a49040c74499f595d47025fb79a6f12580c4697279288320f605f11b9415844270f8b0bb0279aa14763019aba9e2c81959b5f53185031ac8e0890821e53a5ba99170f4a93bb40196cac60ba61b29642a59509789491791db873920346257b99abbeb5a526b03b91491d47bb1610a45e4791998c6a7c05263e1d8b08508f16a055170a9e53536a799e9d5f22860db00b96087e9a28604340a85bbc7e [2, 5, 37] = true) := chain cert_370 (by decide +kernel)
private noncomputable def cert_372 : PLift (checkIrred 371 1217 11 0x1010c31765f8b440201000a151beb0d04c8e620c575468ccde47739ebcc629b48bcc322e137650c7034ae48e90e4d02d9396f5a1b365800c945e2ba6b298d0ebbe8ba4e90a27136ef3c5133246690a379a8872b207d35d06cac2529058da66e153c77b2c08269388c4ab200c012cc1d88f33a298ea94d9e47992390002444b0d8f115f140411a444425a9d80e3c93371606f03d1dc8799db935f03edd548b364934168293560f1a0be6466961d32a64e8db84525184a23d8584c80e2f2401921a12417714a38e075a081e064e5808c4f75e57a4e0953eb008b613b556e51b930c0eb0a046c084529e424afd5dc49480aa1648d8450afd2a6d29f80300767b5a50044f325c389ac8f71185e1c930adf24ca8822e0e05b1d00783b4b30335520824a9a6938cd4c1a8f7dc16922c36952dfc4cc2e44a6b0d80d97606915f060728c702017e60509d820af07d2345d0f50c627c418de2a69c8ff4a55ac721e84885e4bf440971628b79ae8f2068b25c695a7ba2cc7127c7c20c2141353691b0132a07183104333f0f52002c3b73a2ca9b947056cc8d32a9f71086a0d2c75624989aa7c6f068c829d96770e9c1a0d4105bc6037d71ce8e41986106c4e42215186a3a244bb90c2a5049158d6d91d814663433e3fa2f124aa1da17d4c623953c4e3e61c5d1b7f2ee834564816b6c89a81286dca9cafa9a3d4209de3ce05a12cc69d9 [7, 53] = true) := chain cert_371 (by decide +kernel)
private noncomputable def cert_373 : PLift (checkIrred 372 1237 11 0x28a1216d8f72ae0b2580f47b044405ad85d49a21cae2578de6030055fd0e847c792113160b0bb6c0951763fd4e85d5ff8972fa98254050280cb650b595bc25645a8e2105dc552863701447518802eef4ab89c67cb316c3dc300a7a5f45499471249c9e234ed5bc4697582e4c148400a1c88a483428bb22907411f2642bc7d7061d1b9187972a8cca83f4961107a85890eda0fbb97622990d24445b8a98cd2ed8e49707595b53ec86483fc806ebc41c5597f2e075cb93d0e0cb42237b6124f04935653347b2ab610f69fdaad6104203c87264a66dad9ef2e4738dd23c3f2a3a0707f97ca608c15a18a74d0917c3151bc1d90c910fc5654a8992b10b4a1111413c8c81402e75cb5c9c1069095b33714333dedc291db275d800d8420290227c885189b8b8f8f2b585615c30092a29a4a4e0835a692272ef52168b273e2cd18cba05ec39673a68865f02c12b6d0eb982a9e8d4de98c1371d26ec171e2274fb02fb214ce30c9daeb342c58531f115e7edcc03d51ca3d649c85a23ec3c4430d13108531944e9c5922e472a96a1540d3528e9ca17455091d97a9943f1dde24ad7cc8f99aa8293f1c56f90f188725d02c96acefd2c99558e4ccf7c475f21b139a801f5062693c24bf0ec8f2290f623653cd218cd08352173562bc2538e438d0ca91003863422f1fa325301c0a505c6062414536001845804d2ba83ca18617a44a9e18b9 [2, 3, 31] = true) := chain cert_372 (by decide +kernel)
private noncomputable def cert_374 : PLift (checkIrred 373 1181 11 0x2d098db4091f37a5199c000014a3ac9b24944aaa9ca0f73567f5dba9924858df0ad7928da98724e9283c998c6a28c3495aaef81e39cf5937364f34588a71645386db20894902333523ca66c298f52a6789e8afb0670e0fc46f8028d89444d876a8071a3b73cfba1b2c3422f6dc60cf19c5ad8caf74c276dd9072328049f614408875d23034350f20b8068430cc1e601b9280c12e3a12b1251db1f8778e89cf31f2009903bb0a162a917618c3d2bb9d29770eee14c7a993b69ac5384f2b51ad329f34bc7d4b81dc0c10b465aa322714d7620540eeb58e9f34b8c4c058fb7d6a55b419a908c4c951722825fcbe1b76f0084a932b568a18aabd76f1194a3415300ad86029d7b635e442476bf019b8a8c508114758db8a8ef9d50ce116760e2c2a6da96c1836f7d8b20259fd36a85d6db0787af8644b67054069a63c98d70098b0bd8eaa6127b14096ed55c9d46dc8157032f3ff0fe0c97983c4316ba54286aea1c9938fabf53ca643ecfb9e883c0f1099382c47f66344f0bf3bb25cd232821e7d5d784378efa08f19d5f45040facf6f225e20a092bc8b4510637e8025914600d293e330c447e2f82a43a4dc1f0ed207370fdd2a428278f75c6ae336ef31da06835e191d19a5186a449a2343f01245e172026cc83e3325e4a80a53383522f9239b3246f41ca13e3c80f1a69670b0440d494e090f1d231e67066f03f1385fe11ca0058 [373] = true) := chain cert_373 (by decide +kernel)
private noncomputable def cert_375 : PLift (checkIrred 374 8539 14 0x95987c22f085e3dd4f6767847a76c7d2c00cec10427b46441b31c8409a56aa4b18d5e4164cbc6529298213ce23223cfe755998283190f877edc7fd853ca6e3c3e02a26e9acd68ca1127bf06636af93ee84c49c43de8b0b5ff4a9c5fd976f590c52561547d01cec328853c5781730a8b4571d3443f92121df56c92e890162048e6a5e7437e08d8ee505898dd0a519a880646e2379dcd0728dde162f177465bd210229dd464ef1ed755799bb4a908053cd57f84c8dc481d35cc161d10d23ca113147695c610d98fc1f9823f63114242700d7722e9f207c7d46312919c9367cbee2635f156dfd18437248d85555ae369a42995d28fd3518939362e9a3b4279acc72bd77409e598a638de5a44c13524aacbc919fdc35666d56233c050758941ea79bc5ea1a219a41d1c5461c1889602b0f9476fd71b5524ec11f053866a10f0b6a191491a0191a55b120319acdb121358f780247a75cb54a530a5a273e74e7936e53cc654d22a77d4f443701aa50f01ad86a100190b9dfb863dc11405e0f0978f57a61e9cc690249b577f9c1d0739c2454a152781e387c608e88af3419f7f4bd150e71784211c21df314495f103a127534192a264147e522f45281cd493b2bc04c23cdd0a81af59453040dde521d51248003c85394da11e25ead7a4c3936eb8d8f7ff4dd3169cba8642c87914b1ab92790fe461f4f0611406ab12a8d8280bd1b713314a363d47a16b1985b418500b2a51c843a097f53b560f441a00d6279c9fa32c84ab83506d8636078d5f883552b4548a5d9d78f726ce05466d89800e8ea47eb5d955a302c144a0fb433456580f8dc321b9527784a49285700aa0768c8d07111e0b7b083396da103b279111856ddb221f39cb534841187cc088a4144cdd758c8154fe5f3f84a0c9445d181d7308e81 [2, 11, 17] = true) := chain cert_374 (by decide +kernel)
private noncomputable def cert_376 : PLift (checkIrred 375 2819 12 0x957a79250422ae282912757da441872185f86123095e199946772b1e68b24f83a82c94c227038558252319e5af2e8252ac95fd8e07814806086345279757a01d60f141d277817a0a7a499061f9708364e63f5a698685503bc0cead12b39e380f5890d83947e54d728898e25712201e12d7339144d3a287901b262e4ab6f668102a2e663ba1258144e1978ac8cf98a2e458c8a78ab9c26d01598d82471f06e85cc11030539473537b1c99d1b0097a804a5c1de2309b5a1a55b412552a4d358133a7b0df30d1e15e25424f6283293a2b833a499cc4dc9fc20c855118840ae5818a0478a9d09e69c792a43728279f4dc0b32060589e610364d7f7ace56a6e804ca5d93ea916bd7f701d51e02aad4ae82ef7e33ab6a65c84ab3068ea2774276444c561a8de85b53b31c696a5b5e42acadc821a3832c1616478ba6666e3a7e3434a36e068651502e98a2dc51997425b83d635a152b72c2563a3623663d185a9221a0f227847b3ac4b67c0abda916eb5b98398ff6ca49d15153e10f63544089f14d68c69a5bf0b38b83b58778e68420a936d2d703999585c0569220a75cf0a94fa3bca91af09b283e7751b41460570b61565b462724104e09051c9215771c399d8a3a937247e134f5ea44e6a954f5555d164d7876b2290a4c92408465648f5fb1c26d13154b255499a00b02c5bd3d3909570933ada53f9e31351bc1ba8189ec1a11db9be0c62550fa06559c93d31863fa954a81d19ad21453a5444219985047681b71370fd677108a51aba9fb8077123b918498aa82 [3, 5] = true) := chain cert_375 (by decide +kernel)
private noncomputable def cert_377 : PLift (checkIrred 376 1879 11 0x3d9ff4a9623ba0946036f6f1542187350b49ed303687ecbfdd662175e9d0bec4e56dc28238b7c82de45a4abe8ce3dc65152b10e1c1544d5376519198a7555d9343525737dce61997eb74d3e300d13ff03ea20352ceb05314f417ae9613203b4c66e06364e1f1655aa51d1716a65d0ce63756a921ce945e1dfa047d58cb190b300498b3145a2a79ff35a51afd04312618c04990dbb0c0301ac9f4ffd45bfcd967c6e2531e5604ac6f70b7e149ac5b915acb1811b8f932d0238c2129db935f62fe9b45dd10d6293525aed8fa7dd7b7a0660c2dc914a6bd111a622a5927e0e565aa568dafd94b6d7208fe62edbbb557055547f10291ce4638c5f11468185327ca079f0dd4c5ad1e92ec75767036f69d2d38915603c3d515c70ea044983e9ca87a8b5dab2ca9f2412c198ac2a4f4aa033a8bef14e1a3b10f5632bcae2cf2aa605c28b37564fe5188b86ea798390fda24a1a18c8892562e08df4693e20000eb0412e5e7d36de260b0c7d4130ae82a1b5c835f6e4ce19eacd5f40b629b266166b815463d6c7f2d909a4af9e3271ed3fa868512e359a7f2a3c2b2c169e6dbbba37a040b80235c7808c27986ba1500f2ae5cba6a2713e5ebbb31998667239b10e4ae96a880a3cc8d01358b76bb251a646a6ac1770f647e9b3248cc9f0ab6f7c4e97d10ea8011dbab8d0bedf63e99d02454ae0ddb18da810ab553908533964c27adbc4eb3b7059b0c1 [2, 47] = true) := chain cert_376 (by decide +kernel)
private noncomputable def cert_378 : PLift (checkIrred 377 2089 12 0x5657a54000287c26564b72eb00969141174b1a56420dd49175e74d7622df1b33655914310ae07c13403c07727531d01421128c25010b4692177f24ac36a6061f12057cc08d42d0c80cd34770e62803774b7ff3f810f69b7d73750192bc56d60659831b6c314b3f90bd4931cf7bd2db73b3691aa23b2807d27eb76f6990d24740d94b50720356713994732a875672b6a571c81775e4750682820807918143930ae0b375400a4a85505e75847ef4a059277b1711ca3df08373e48038519c21d6c780c0b635a14731870602841b28818c0735b816780b7561e16fa4616b953c7736867f563b6782c77d605659c44a39665d3905ad48a57b4204fd3cd09f5be0cd66d05e6c143e11e2373554bb5f708c58f5126ff0f311911c0916d60c25de1bb27e26f2e423820f4ac0e118809f1a22cb10948210501628d5203aa7513f624562924516958525f77309d0b26d84ca63642d7f601a59432970779703d7601091b929648e2cb03e2e63855f617637714f2ec15e2a90e24aa23b37968746b4d64633f86985de46f66b4a117d2b15591cc43a4ef65350b79118e3185678015bc6db3e913842c2074a34e369d00b42400223450845063273d2d74033660170607997cd4fd52357f47037e1d158a7a26ae5998175e02a26102170737da16d81406f0be4e64384bd43425a0785a539711900a1e819f03c19034c10f60b2fe72621c36105231a10d7494451a50773ae0430bc2c46680675a72576eb3de18a7354ad00a0e559d4331c909b13109b47d4f34b814422e4c40b21e0526 [13, 29] = true) := chain cert_377 (by decide +kernel)
private noncomputable def cert_379 : PLift (checkIrred 378 2749 12 0x54e7b80ab5703437c744a72785b7806e978c6c803f3f7a017fa3149f35c86135089024afa3900d1ab57b4af8dc4572ae9a9501a2619983914c0f601f4f706e6777304aa40479d9e4262589283a2e1f71299012016a3a1f1147057c02cc5087735bb84a19461485413b3fc06c2f274558c0f77686bf1ba8ec73065569d4409218683e410172556e341a6d0f41fb3032d55999248326d93c711a04c73aa893ed6700a56626859735a375e1bb5b55673c895255b33d6bc37744537b3d42a74a51156b64f24b72cc39410b5d21979d928a0fd06e1680e056b42a273028a4b48322e4700990511be16480f65f2abab556076070778519837926295f40625b0787408223bf4d173d1bd84e6a728b7f1a087ee2b234480c4f12234fb3c266451f75852d59d19d75e64d2c04d072972c18122f5675a891ca219219ae28e3d30a19a01512b121d9ee2c86a49b66b577738809d6ea7249423b454164682b3957d156060a8c90b29905e94068cda838d68725862145db4499138784c88211150ed2ff5c89101de49a8909cb53eab33a23e112e7b963b5468c4a569704d60589fc5c20c01cb43d9f90f465295e5568397b06395bb8af7172624a584249b72f8102be6d728b0485aa53a49597e129a003279682a758c3954d51e33b0ab602001b5bb2a6240338a399b9a3c3aa13b93197a5b36d17116a92dc70a1e3989748a7001794260a5df13f13c20e98751698934874f54b6f63d27da12c1eb0901367cf6fc2b28f20d882a3964b75729f262069f5314fa6cf3a9817a9b4db8b6a66 [2, 3, 7] = true) := chain cert_378 (by decide +kernel)
private noncomputable def cert_380 : PLift (checkIrred 379 2399 12 0x7f14bb3d334100f7a02985277ea6155887e866a15725d7ba1f20ee6ea4ba0318f35247824053b408e36c4a74e22406d42c03b35862a487c5248152098054115166692243a794517e6523f823e30824a4280753cd2aa6017a14ec2fd8094e54ca41692607c65958672083144c66c2de14117608b17958a49961b8e666412b2338e82ed7ea20a4141365a913756f07d6f371d26e14a6d94c87728153082956ec10b2313615675716e239f2a362e0a72425556c024e5e70571045d732434617874e1f97636dd5a83820a48b785e7cf52988037191086a3a123b8042927796a78a37427436c15ff29c6744ee0525470ef17958e8ec2ca52d8514ce72c24219e4ca3ef3593173e558765f5be07c2517163505bb7221f43117d53405a97213d10cf29a1302f81246720040b09460592a849b0a31f61356aa66108422050b7b342279a6c21c393a09936f89a0cd81a79751a3622956d53d647f7be8f41b668c45b21f8dc02a57d7000fc5877a92f78cf71803f0566a41595dd34587d5355500c68237d687e81c78d5d20375a94ec2a88e99551e33303fd18b56833d0b739a60285b7fc0cd52248b62d67e0b557a05d67207973b46500379050e4813ea77d4226250762f73345b588b37757c8f578a2a41ad0d515d7738bc3407ca95e6827bc50b0428717143ca80a60318893d54a2125b15cc7d769610125105b0c10016ce48915d26c4732b13f46a51eb4076308416f145a69578d32d4655603ed3376108aa46024f88822b8bc3118784905a89187c554937f1516047538c859e437 [379] = true) := chain cert_379 (by decide +kernel)
private noncomputable def cert_381 : PLift (checkIrred 380 2687 12 0xa6d53f4d63548613a09408ce42260d8b23563d192725063c05936fa53310a703de8fa5b60e999b0b17ab7ea1f34ec7080ec44f23154212b66957791e5d26df2ea96c7349899401374ac9fc0d86822d423157f4ac4bd05495198c8e57a05966c60ca6a594d6705617d40f6a0746c4338a910e97f7ed3f10ff6027c315c129a675ab1657d863124565644b8fe8d915c9624481466eb7488c469f5377e97b093228684b3145c44702e41b92d92369b54938350931aa1c073b68863e33b98e7bd9174676f632e68a6897a59a86a48582cf27e8914208521535b353a66d86722a64e17331b0d7a3878904153c02ba170b62133fd2a528e2cb72720d70b0c93dd38a86a6f39e49746b5594823a0e4979f25af1ad7ed6130825ec2d908da431650d2407004a749dc2f964c9e81c373e41676659f1696102b490b6033664a55695ee6b134a31692b8e815e2148840d462c4ce367a528d139691275e9f32712bd8e13697858da59f2619e044f99a69d4070fd77a1807519288c83398fd3d46da0648f407137c8238409e96499b915095706f17f79a1a39c63d16c90340738ba312a652a39b2a5d1ac56c8f77462908837eb79348285e3810b95cb5b59180a20ef70c73e7ad2ff2ad1f35ac7c014d2df7f78240cb5d063f8a58d84989ed3df87b4ee55e83d41f2e53474ba5de88b0ea8c79bb5d6753a714361c965754360b27471b0ff92201d77243496080e774740440a4a2df3538434ff7a96a42438431270608f63644342d09255d474867609c3a01cf8c84ad22263f59ea1063306714c [2, 5, 19] = true) := chain cert_380 (by decide +kernel)
private noncomputable def cert_382 : PLift (checkIrred 381 3413 12 0x18aaf947cf3d3555cc9fc2f960acac26c9d52c8e7100880c2c3038f24381950cb0be52102357d3d96b585cc18b0f2528b78fb7f038635877b5217525ab6412dd67e8b8a72b675d75cc7d88fc70f63f11c52a6acadfa560181496cdca848a110467108a3b756610c552c1b4b48037ec035c467d97d8b53ab2672d89a18d59023cd24bc263410aa06d24b60568aa085526d76a973a32d7b8c403130f0cd556f95aa402baca32e590821c1cb8411fc4dccd42491a3cb69a048013c281529b45350ad55082ac9b82c25e290f0f731cb89be99a106d368255a61ac8553b086ff3820cca7710e6b29d285c1204d7c5c0a42b0d0dc131801e81c87c68269450315739b7775bd505fbc53f96ed70d577a8dc9686834c7e25efc42c2fd096cb82f30c6c99164753bd9070e47176d3579788a1e20d64b906b5415e9f254543ec57afd62c4a48426124598df9033c3b306e61f8521017a19c8530f834419436331ad6ba2be30a3cf0b98beca9cc5247f60fb8854dca63398535b4c49616b65c8baec1f2475b8d5683706fd028baa7b16ccb7c363196821d4e0e915654512fcc1cc4433900b966e5cb52926668488e6b049af5afa936492d3b9d7ed0c6b4dc25ab9608512d3c8a640a609c88493179b9b39a6bb68a03b1a65b049dc3ea0565404a10d98b7a2c34a6273db955a3a9fa7878c5211e1b241786fc00b7e99772a90f92de6bf4d99efcd2be46d64785d96a0c30159102040b0f6677182686409924e6b11a04c9ea1c268b6b5dab20ba520ca72bce39fc1b32518c09d14fa4d6960979dd [3, 127] = true) := chain cert_381 (by decide +kernel)
private noncomputable def cert_383 : PLift (checkIrred 382 3739 12 0x4e82153760de7189c64fca7241a0328dde3303ce9390ecb010064ea8116c55c92c6661ce5b1cf5d4026e2400d9d5519fe3706436ebffdc0c45514271253d539556859cd5df9b68f07ce8dfb8b601d2953737894a08c978003e67b988555baba0a0b82a1ce77056c18f040d865d27cabb89b68d6ab5962b303e06a03cabcade866cd0d6b9c9c5ac862b976cfc6ac910fac75d1ab695d21e6be578669f959e800d77635e13ccac39a5875bb29d77efae015762be7a1b5c11cca22a22b15f1ea4388704f0d8527729e78e39d229daf3c7bf3c8ecb7727dce13ab8526bdc5c4fd9cd308805c950925d7791c90dde425c481ac0e6e5d385a87919820cdc4425ae886f5e377a2c6ec2e12307c16230fe016b120c6bb1bb0930f0644dba657a5169c361916e6c122a11c9bb136266e5b0f1bc3fa4b554b36891b6b046f9003b13d828d1c505854ba4bc477f8ccc9227a65a9429b46bded4a6ca8a82332768a0a7e1c1931d0f1da6615480b54c6a9f74d84b6df771c76055641648381b16bea3785fec3f4e57e9dce9251047b944998e71b25ab387383f6b4e00f9b477fccc72e7e979057466169a76cb36d278385f9d8b83d79b44b5f03aa92263c0c5cef20725f88590f1cf2df0b8720c13db584eae14a03c0c668bb8de8155bb53289328d0468fd5bb90c12b737b50e8ac9bdbfcbe4542d57048dec82df264d84839349b12aa022325261bd8b4d258bc69b5b121316ce75856d651ede1e96e1a49568cf2d26d29d859528a7cb411292d9d0b96e8ab972db7ee951a241524c5b1dbb5b1d65487 [2, 191] = true) := chain cert_382 (by decide +kernel)
private noncomputable def cert_384 : PLift (checkIrred 383 1093 11 0x9ed23a961488c96513c0fc00d8a0723021118b1e15da934b623b6e8690000796960645987b444418e53a11e2b98c83367424803541622a3c0323c97a00d048c16438f69feaa67182e04c399222365bfb664586e48f22948f08cf514520cf04cf06026a6b8f417c38cc617095b3c0bd42896e75cba86c26957306840a4a6547f8ec09858510df0b504fc8b9a33e322c6fcbdbc8824fd95c971852eddf70981eccdd49b0a850fedfbaa035249dd387387ecd9b2bc46d44758c0634ab0344c0194010795a07e0800b9e29b36c49b87a187642c088540d762b602b9ec0f206c4b861860e50c92606cade803adb3330757695c260518240f94a687c283e527ec1e130eb606ed442a984ea4d073a23552cb88d0a705692d0ec2735af813bb160530b1c794d7c483d6108f63645cb60825290a582b7e102d88d79b3738be490a4e1d8ab9303515803958a95d67a04c0233b25261daaa801e8594beb0e59efb884b99580a686eb2552aab92e8d428ee510ba0b7360296802e690394009a20c8071779ea29693dea962162dd14b82b6069fcb62d96b227097af077c9f41c9a40d09d80812842e4c0f63cc794f51172aa10ccf89724c13cdd0ce3172d091d8ab9501cf9dd4be21ca1d815c3e35e35560a046a8e2c73b3d49460d848205c60f0eb9a20f8a94d13cb622025e82947fa3b11ea7b08eac8a73ca0f89798b3ea26ec94c0bda2988c61541e7d6d312a33f1aed649b9ed [383] = true) := chain cert_383 (by decide +kernel)
private noncomputable def cert_385 : PLift (checkIrred 384 1103 11 0x2330f5940c73de5b0433b104a7345baf81585742dac583a5dc5d0305e2b39a78985fa7412db0a30f000ee94565cbb62437b6650f0711db4ca0317a015016b94f40aa8282a0801360261bc83b0b3ec1b8d092265e515db0842784d0669a97044f5cf896322b42128e02a07e5d713d150ec4421c95d2844b51b14608011f2e44f0fd87c1d687c9314cbc038e3b9be92f7947a10a92b3825bcd3ae76bf00c0d30785a5ade42fc6281bd15c3811cf6964acd8208584b93187c698fe29d8622c4bac200aa4299f22a118944953906f6f7c5382a63ecb0f8bb50f856908b8a32488c90ae77929d45fa8c5706681a38e4ba4747129c3e0f3516bec106d409a23472ad693ba3d492e1dc285f18aded6341b412d4e1e81587a1785aa651325bc8d9c826b0c0269ca1550ad65ae86e87d50d03383c4452934106232816212518d051c18f7680e5bb1926d261a11288304585bbb3b586ec17bc3b574009fb4237b4105deb8136c3b01d39088ca593fae96e8820382207ec85c522580be0e1ff9f447edcd3d25010afa483008822745ce2d56a27410937707c7953caf27fae656abf0234d18079820d01d80121d2e217c4b2171402619088741a0919744c0c2b89782db1102a14ca2f4730811ebde3b27d5d902f6fc2d16a1015488c8ef90825ccb8110f8504059f44044f092817b3a5be4506b9b35360d9211ce1e616d5d2693623ad36ab854708d19a5e462cc51e0ed65a550ce852 [2, 3] = true) := chain cert_384 (by decide +kernel)
private noncomputable def cert_386 : PLift (checkIrred 385 4603 13 0x90679585c1a928ae0329e24bc51e04e1ab18397025606206c774d957ac143160a48b6869e5a06ce0814f3d00e2e12b5fb3a113980a78a294820b11c336c21ae364f0827f0ca047cca46b29e71ea8a5c1e2054cf10077641a90d2de7e018b90d94a4ea85b12531908ad230422513e04232eb96b8778fcf75ab2f520a6a40ed00fc29e2898a2c59e3828896ed18dd86c7286f122756fe8d133988d53491eb3d724004e719d5ca1c4da827d27e3ab941ba6f90e89fd4ac0a9a65f0f605aec614edc1ea318a368752db5a3afea196084e2e67985aa427106c6556528bcd4128db8e794358fac36726b2cccf0e644dc12d92bef4c5b60804eb51010150f40c9226e2a4b28557cbf81ea8e1d6b037c29b1798ac4fa259788b00401c788a02d0942e658c83a3decaa8604b9cfa298bcd149070012277d1da40bc91ae3219d0be904835141ea8ea09115f28b3c116284c5344910d8c6cbf75a8c447eb1100c13d000fb05d37d22994d44fd0f61a902f86f25ef224a33a0401c98211d3442b512b7bc87a4c07b087b58d6c3976dae5e0823b864d33a8f565f64d03e0c384d792e4aac08c27a8044349995489784888f1dee3c38d03779f466c3009bf9521d1e97e48a10a8624761a2e4423cc1c2ceb6500ca6230d3b01027ef0d40138f81ce5ba7f619d87523e138b4069e9aac53d32ff5b467a16a08c39ec0a264ed11040ae9e917aa41c81ac1480d027916e09474c1ff975c3477c489b12b315a8b718e81787945163598f3c1396273a5c270b740110cb14669c735403f61fa9ec51e2130e1ed1c3bc25416450b82d5119914104d0ba02d904a2093bd32d4d8c310041c6b5f7c4a34328031a2a1162159a91c671cd113aca14d3059 [5, 7, 11] = true) := chain cert_385 (by decide +kernel)
private noncomputable def cert_387 : PLift (checkIrred 386 2161 12 0x1b958d86669077232320e31d49f56208e2eb5d937222a1075677475671be7ec1a10685871544f626147e7b206f1c13518592b628459180d3482d559801236c5767337517867066ac0456f95070d128165b26324b22667328603a0f46e940365057d7695f03334a276451855d50756707549528248d5480b18130d411032f2b959a13e4521b24666882cb7fe02b46239529083c0c632d4fc72402722e38546533b0935512435c93494e007066c27e70c8240f45b65a619c6a65733b41b86e771d4b83c77f83d87954537ed36821476839383819f55141e2407a30010522476674e47901d106059761d24a15642a73280330c3b773538d44208f3656996e34663273621af23945c3105ce5d127c4c83cc05a5780e10434787135372610af2ef7f73eb3bf4a02c042d03625b3fb5a284040c76d0c630117058445769a5fa73d2662740c920e72402152d4242656121f10543f33f61334f101655182829c3123832aa5517348091b568465d63659c1c455351b3e731813918d66d48910a7f268769b6be7670a665f73b69c68c5b313f32367f7b70254df73025d4417be7581bd6a66d22112fa39a57c2473073d24367b55be3b12be36610231065a31c4f462369e40a6792354f86190bf7b06614697995936520b937c4d66cf7ef62e73b49640984c79075434661c4b24937b334020e2bc4a03d235334344e7252503d03bd2897f534e2d014e3706a084869e67008934527b4aa3ec0b67365cf47a56e22e4306c15782935e22d723e4a15be4d06e980b27766f3ed0160726265444c94fb07c5be7c1750056 [2, 193] = true) := chain cert_386 (by decide +kernel)
private noncomputable def cert_388 : PLift (checkIrred 387 10909 14 0x179482e0415413017558e62a02d516ee84940964b8c8fd56d889f238d3710139332561668f581e9bf713e3dd028a2d921d62e85d658246ba51b92cf257456f0e703ec5db8195620c9c61a6a5d5105e0ce551d42082a835e831537b580a7b654255f54cf85acdadd2e09b2904d4a692055bd95c245be3e4d1112e5cb2b5d9d707789d6a0a5e08053faa9eb53ddd24924d4cf9f9d893116927a964101651569031d28904a55953614d8f5323f4ef99ad2a4278315bb4b5cf029259a0691e40072b3956c1f18cae05052c63e8d71a22c1930314893c4574a7949ad8a031e56e39840513a2f57c92fec2ee0c263867b800b166ea1e38a587d26b0621451c993087cd1378fde1da6ab5c624fb9cdf983270f972a6b6a4ce6df91ac1e77e94aba09ba744452264a0ff1f3f8d2e77b6111ca97b70d1687c912899c009b39309cf166aa04aa41c857675fb0673841e726105241e019d8f4802f5d5097a2a0a8d74b94c5931ec35a71798a96d865427b2a8c3a8868bd44852f22835c4265897940c0415543fd79f4c692998c3cff8a1adc6f4c763f25dae250a039d9a8ae11a172a11b293f19727332a721ea69ef8808c957d988db0f81f554df1212a545edb1b34b5e57c8e9145c1444983d2d396419b6638d6304db8a478e652df12b88a99cd0ac26da8b75964c7125fb07273cbdbba59b611260c6a0b19b5e135e4583a7dac9f574ace5267112a322555d33f748c27a189473a119b95f3d93c3ab553909860a69c008818f6589e722df39445e086a1999ef29559cb212e92314a5d945a29407550da0136005418ef1f2f80b988b0ddde26763856a346c10b4c1a3693098e7893ed4d321d61638ae575589ae34c90a9dea675667b0449fd20e203b1722d0ba60366f43d9e6a242ba6b889220f986654ae9ee886f04154bd89197fd826876e0140ef991b8b303e62600 [3, 43] = true) := chain cert_387 (by decide +kernel)
private noncomputable def cert_389 : PLift (checkIrred 388 1747 11 0x3e07d6dd453862f6eda350637751f15ca1d68bdf3e01950591cdb6fcef76ed9bde1254b58226d03ed68b70ac8629e23261454ccc04514d84a9bf5c548822dcf2851253095b0a16d181678046130b6da893a7d2fb2e69f0141651e0decf4a3ae357bb595e863a928c88345b94601ab6632a93840ca2031861b5d5ce7e29af80fda032415a3f2c06ed866c28dbf391aea5b4b500132c6611b3522ed05222fd854892e6de026e5cc5470a20b0dafdb6013108241c5c111a2e2402790ebb35412bc4d47e7f10e46979988633d73a0536b483598ef0106128195910332bc7452ca59ccc378392748684208e4a230046d77b406c0207f96dee2d19c209ecda50a46cf6070a307f62d7fdd05059c13021cc2d3de6166fd4ca5e26d5537da1765db1922fa9ed65826ed822c48c706e6dc1b15a38e74ed3f0bc05fa23881c447fb693155ce591388451afabe52c87b2b652c107f9ceb5603604556a8573aa08ef60a1a126c97860eb8d0cd97ec0db333d66dc9146c5a42fef020c08cbf4a3aa739a30a2b50a36662355ea57953e6e382f44338366ce95d832b5216da3e12b24d6ca92994625c283ea424ee85125ac18894092e93d0a50f8deeb53ded09961506a2ad953b3914849036bd54a8efa46261afd564f718e838a7cba7d0f72b7cfc90a311efaa702e7301314eb54adb944c02f22fb46c006e4d627b7cb3a51da581345f2dc04dd3f984e32cb4e6f94383a48fb98204a639593e57915d [2, 97] = true) := chain cert_388 (by decide +kernel)
private noncomputable def cert_390 : PLift (checkIrred 389 17981 15 0x17ae048a3b244b419702234556d876b8134eae5fe0c000a1207881000257ae0a536817480538fd11550618d28440b507ca44f41930ead6c96702db6d3c2532bd17acb262ac28bc0bfcd3112e5d5b889d70e1a08653de6e34a2d09354649cf680d0e16b6510e08846c1be6e23d2a23c1aab8683588728c9f594f50c6691f858519a06bd24bbdc4a3cc66238fe75cf007ad1c7506c016122b00cc8b91de29a99187089b7c3e83c6032fa4d5c51788a13fa6d8c4cec203e7a1acc38535ae1d69d881c8b43b86232f40d9cce895b047b021f01a3274b6d38b9d48621c94109c41a140691328958dd1d64025554db8fd8d1c0a97354ac88f5a4194fc7b410694e722c2610f07a811f63a316eb23abcbf2a4b81c0080ccdee87073cd2fcb5361c5bb5e36c1892099a4c79ae945c8d28921053e704493aaa456b50fe206e301af3a345351b1542463a1483ad570bd8179226f350caa9443f90b6983eeb9cc4790881c930a2f6593a35400c31f075bc8be5c22bb98a6f6240d476f25495f3a8b9e019322c5d800fb4a77b68b2eaebd2c7bf065b034e458cb892c8876ca02fa25a0dda6b0acebdd7d14e447d0426c58a12093786d06cc24266d4168b1ccba2b4d3755d04f21119bd43b20c4481e288722af3135a06523ab2ebaa31d4af9fe125081b0c66aad906afa73914f1154360b281c0c80be19573a501cb3618eb0f5624e991a461c3b4b03dda2e9156748ab020be5910f547c73a16b9bc2840b104dc4d597ed0d5c6fa0ed4b75c26b850b22ce00707e08cfecf46a8ec137082846be31a4250ebc1949d192a4cb8a51465ba0dc65ae6665ddb8fec1d10ae58e33c4fc02a4447d70a1fbc474c694107904821afc7b2cca3a79d515678d16f08a9d514e8dc5f84ab3a04a6c734f979c7161e8be040031fba10fa61d4b6fb33a6fdee1ddb3a2ed02ad252d1bab898f82aea15c25c88794a6c6c31622c3b07f2636a0ea93c935344427ddca873e35d251e93f597f382cf1030307003f05a018662701a2e [389] = true) := chain cert_389 (by decide +kernel)
private noncomputable def cert_391 : PLift (checkIrred 390 83 7 0x1d0960c66ce2528eaa0101e8f04c9432722dd2d883083b6f2920628c01a3161dea87cb642776d158ca01d6b39e84daf3cbc7980d1e302620cfcf6074b9740300c680c4e0b28d4ec3642d19f6aa05bca348dbd3081fb572d8b4a60ed92a971410e5895b0202789873f21d357af46953700d2932ae4af5a359c86add5804c4678e185a20e24b250f67360b7830c58f3c655bf021c913401e73d7059c870c64cab48ed9be680a727951511220c1cb208da8325e2a1911035daf7c2964238b98028d21d9f069262274ac0440f0021d1f313092d3428214f668b727e08d0f2484b5cf09c14eba0ab5c356a27675f0f2ca57a83ed8eb88054a1e0f1079c2c5974b34f128d36443c9053159c6a0e7130e8844c608500f54c171c943d10494f25baa4362a3249930588d8983434158b2a6c9c612aa0950a9e8cb78a8d10464689c28a9318a2697a72af100b84fd4cd44da1c04cc5f0b6839c25 [2, 3, 5, 13] = true) := chain cert_390 (by decide +kernel)
private noncomputable def cert_392 : PLift (checkIrred 391 11821 14 0x101d601d4d306da8a9b5aeb08615e1943078420a3553e5877cabfb1c8b5a5db8f0570ce72468a881514126476321ddc3fc2c936dc4eb77515773b54937b1a0d52846fa3c4032253447d80e7694212029f633c6c74e9c4f7076796007c113cc09ab2e282f1741b448399a344841644554ec70a7aee00b16c64a326560c0882b5ea6051aa5b32b176b8c65e008692d416673c7b2a398a1aa575b67aad495f9cb1135a3fb9c10433928233264c91419339fb32ff0b5aac6048d7bc4a29a01d943935ab6d17b0ce7962d1f5afeeab27f1e3fc86ba802b26ca9b9dadc21772873da86c2116cd00d64ad4f0fb3ee13029ca546378ab125d2ac3419b5c303ff65ec224cd9f6d591c99c3a7133ed1b8193e92525359232a2f86955a3c90d65c92202f5210f39640e0063876372cc3e538890791fa208e9fe2c6149ac628504e7d6185832645a069d49e9e82a3663a12175faa485c77c4e8677c2db6a3e57f02a395dc27f53bc9732e36aa73b25083a2554f0891cc6323b1aa2456231124de9bb9ef8a1f9f787fa81091837f5cc6647c92018fdce99283cdf304a1f35094dcaa03c5320947de716ade6966a2a72da635b3038a2d7e1e9ed3e6e3c4a5b09a1ce085d91079160ab85a9c3d0bf579e3b52b63529d5708c48913245581b4c8863c6cb1d3653ee8d51ca173aa5cc7445671527a831fbf8119d574c12b536a6a6ea234a7c78c105fd41d9d8c3cbc1be9b98980250a7354ecde2239c8c844b82a9f8038b60a110e806d4ee2210356dd5f949d5332eb8898fdcad098815c6171a5749254b198a565e68de481abb262d78be81a5f6ed331cc0be99f46d169d20e551c54d855c9d190628c0e98609af039c03343f99f5344091b5a232e0f035991e693c5722ff50d46ea4a6726746d955e9c0a087ca5911da1201d64205886e76187c4ed124ba1c48b615761a49fce58c69592fc994d [17, 23] = true) := chain cert_391 (by decide +kernel)
private noncomputable def cert_393 : PLift (checkIrred 392 1733 11 0xc7a58ec91176571bc1fa65167155b2b0e4404c217ba2ad3065aa39a1594b194a37d74b1dc31752ba9f14cd3931940ece22c16cc0ce24a75b798eb152cced3ef3e399c9492a036304c0ac2de3cf432624bc48a0325847100e2581b3072ff1d95d326ded5c2cca7fa476f90d86e41eb374fe9b376aaed55bd19b6509c5238289af3db4628a69e82f34e0a003066270606c50fe25abbc5197b41e4798c195aea82a219d8cd4e7404df7175a731f86dd79b86511b45783870c77b174724c75391491fbf23caa68667eca09af5ac1f0a9238b0020a6321e8f66c427d8964589071c19cfc6f61ad7f3d5b530c22ec7870533d9ccbb566c501003cb266ea4b848c70ed531eba23a9d5f00463b6b6cba355a491829c01f52987291ccfd5e830565c32f09acfaa1227fa415133347aef2566511e0ad76115d6f76cd13cbc566306e2341042ffc1206ed6451361a88301995f239b2a8ad6aeb121ef19c972b46e59a02980739c7559cb40c92a8897a731c36c503ace882a928e5eb036e285be93a732735545380c9cd0e1daa0832ecf6872527b6b4be721e1e6480ac9dcf229687472f81df366561d9850a83d01a0fa62a1b1ccf00aca5e5cba8762064c5e56c642645102b731bd494a5e2041d05a1832348e933db12522d9856e084c0e4026a42cc1f51aae70ec946496e2e8862d9be4e2f9cdb5092e75963809c8890729c9513d210de353b22c14b57ca717a29cb992560571aadcb29ba4f95ab3ae170a907 [2, 7] = true) := chain cert_392 (by decide +kernel)
private noncomputable def cert_394 : PLift (checkIrred 393 4549 13 0xcb25a4afe6344697638228565ee7f1e13cf8e48c1b0870b25fce2b24e68f5878a68c17b46c02080b037c07115d67642da20451f61007b5aedccae99332c1a1055315c23c2f39f584837359720f4a29b17c37d5a582f45b4296587702e88286f03386c03bc116848ebcd678c148b3913a5d0ac0a27f102333876c30ea068b73a8a1c07b7193b9fcbb11be02502ddcbed0719b47061927737433718d5e8951c8075959111a4451a985de6c05589b117bf11c4bf97d964e3a52209810bf312d4a0bb68f2eeab71303d9c2039e8a7848e03080911d37c002489e6a1c4dc7e4c207f28a4c856f2176608b1c8671c14ec645ef3185312c2e0fea1cb4900eb430ec2325d3f4603487c259b5e5262c713928128f6238f289bd75b4af626331f6c12254d443024da089465cd8dfa20e2ea4eab34dca301a720819456a5c91703239cc418e56e15a0d8eab92e8abe8b2caef5028805f5e94970cb68032413f52d0c3d61040167e1198ea8260426b084202b1e0f7109587652846531d1e690bb7ea3e5d5a220d5d019a90c48a00a1a7ec6de6a570b968a1ec8025ab1fbd6e09d1898021d8bcd5879f05d8ee064c4e7c3d611c3eb84241619da2af6dabbfd7d614b57c1865874ea589a09bcf706e220c2f5916a8f6386351de2afe11f1155c5aee822ca93a626464132b39582745ab7b205e22c8145499a174146a4c4772225a742a676c9c086929ef4ee9729f7693036394f47a2bcd884aac0ce8e941e68bfcce0f0b32688bcd9c2886ecbc7df36104067a6a43fe28a6fdabbd5e70e18390e44a664a31791d0590a0d8748a97549118604f8b94ff048e4c485a14804f864cc2984be12f7e68671c750561cd1675c04e57743bcd491091c60e95059d062f091932e227079 [3, 131] = true) := chain cert_393 (by decide +kernel)
private noncomputable def cert_395 : PLift (checkIrred 394 397 9 0x2d341bc07d0f12655c0f92f4d4c89e138ca4b1456579f42f193ea71ca6a82845ba49a84ae907e3e3c59c664b11718fa59bd2495542bda5e359fc71ef4433320c303c53308826a8d8210569f01c3aa611d50ad83b7a110843a80ee60342780e4d535cbb09b62843940413844bad4a525c5248b6568a828966495ecc349ea44c6d2ab1328edc9025d717741382c4e1345a5c07321ad4b67b31d113e530d12642cfacd12d42c682b01e05a7091eae8921ac952168c9c83605a96582886d4916d71150d586887a088976c8e024021d1e3a8e0f7606216c974edc8012332dc95b0724158f089861652ee56b2553a163f0217612901dcca421b12df280126156e4011b140b55a32e4cb7617c7884aa68c36c7833c1d1675b52822be40153a49018a1a145a0b5ebe4568a6d3c1d0ca0204efd38489927ce1a919ceea0284bac32b0aade610447bd90a751696a4ebc07920c57789359ed288e2d6089728a51dedf9ea32c67648b913f58a50f570ed5ea6e4e796398e20eab2391dd3c5241652ec63d12dc12bb95a33062540e118b0e87644ef9f0f8d72b78523156477b8ae6389f8c5b3042e17d5a4b61c5912e024326a54016b1a88762a0b9fe474828cd710 [2, 197] = true) := chain cert_394 (by decide +kernel)
private noncomputable def cert_396 : PLift (checkIrred 395 2887 12 0x29dab76c9538a581094e10a72f60b53bc6510800b88a87aa5f272a20168e4138ae11855b122466a762d4902a7a4351f47b66340b36002f80044bc47b2ea2eaa3f3fc49d8b85e564a4625e275328a2ff40672a73f4396794123ef0414528d04a758d8309eb756aa127f64943b26a15a32d7df6a21d06ff6221b709e06b5f36e26d54443f6a8796f3c41cb82a71ca8d52a1b6affa2618207e9570286780bdb1603a0301b339cb3a13f67e3b18e419692726414899a08a287717a732666f92f17035076b17636a33a97093de57fa8b56f71eb0c6c61375fc0694bc3aa60b13c4902966887827936ad6f11ce64a68d1f643a4e4744998add12e8f79a58c318c3a92c700e6a6a67b0a3551c192a5d09491ab7e655607186c95a6a31d54c93416cdab45c7b035624f22545269829fea0974127386592fa605db9d35802ae77322777e58297764c410ad332497b31682d3619251922dcb312248bd1393c34ba5226d92f4777730aa6b0fa082b340c4315006c040d56664c4c6ac63a50d7064abf0443be2ec57268050472b02847243f1ec89e9f071e9a56405e205e18a62c3da9e76ab6de54032840326f1a858395f77253caee6c93002f10dd46c5c652a1a71a7804a13183418b456c452125d30678f7e02a67b141e7b95c2a2495d25541b22233141790509a83d5e32bb6054723f08b63e71271969da38219e83b4895d16f72046f391178908249c4063f451a91771253284492a1c895d8b497b4754eb44a4da6749eb5aa8af02441e31f7197a24415b50b24682e4693348a730de73f1962db8c07cb84e62d31a5d980d6ae4f474b7e38d95a1 [5, 79] = true) := chain cert_395 (by decide +kernel)
private noncomputable def cert_397 : PLift (checkIrred 396 6113 13 0x63300de4c828d7b8de749acde170ca431d6a1ae93e3760af2738aa933e19f89299e7c178c435618030529b6f4e97e785a807a4a30d681a43b2ac174089e56634a076e8965dbef071940f45f814abb352115ce930793acb3cc054566804752260b0d26bc9f58fab83a11000921727aab681a1740e57209588445ece8a37a1185f48406ad07bebcc0f48983a512f4ccb0292959a1cb026fe0b2cf1e5cda743acee5addc363b53dd06d512b127a29e44bc51dcb7af28d604e509648cebc94095dd9b88a80354cce010c3fda95c120418ed53fec95dc1b44e88324b5e7b5af24f3a8ac667af8cd10e91f72e243bc822c32fe68b05ad48d07f03e9dab20c6ed9a22d19e062e535afc4c075820eb1d149e8b974d583820550648aa8b14da86021145387b45b202c017cbe08aa2d70fab03ad8adcb400ab352e88ec5d19f65bd83ac13ab679a6a387a2397fc87d68f4003385916f6c6b90d817d45e25bf5f45b92a7417c0afac1aa5f04e578091cfbe2e520692ca2613ae81700e379da07d571907551a5fd0b18471a14a2c28d5094ba80103d8959705b0d4a253707204ab2179af7334951404a54ac373e2b24cb74347b631ae505a54f5398e9c8a90f883b889d4303327709680ba2901a29aba18ee0f99b908ddfeafb102aad12e826eb384affd860bda77453ac1101479e033b8ba767b186c9c5e62b1d6f431c80b40e635d399a32ab8519b5c0533f25a7d6c6407d8e9d15715dae9ecac4901c0d12ee5b28a2c810c6b47bac1ac475930861c3f5969cf9a42893228553045082725827715145cc56f08c9d5bcd870d9b4d40095a816803c39c6d261cfe51d414d76a9a60796cfb58516e9426f6d5f18b9681269982e4111d186697c62bc630519d70ad74ec59d3adc51ea006 [2, 3, 11] = true) := chain cert_396 (by decide +kernel)
private noncomputable def cert_398 : PLift (checkIrred 397 859 10 0x4099e5a2733f3793ca9a9c1db213956ea318b13dd72e5c6114e20f48b5296bc112f1784eb792f69d7d46ac1a01676c5ca3593c83021a341d6aab10ed1da499c2963735eb6918343fefd02f072c69344151444f68cf56b20fdd22a13701580dd241df5132b7085926b24a765e5474cc192ae3a63f961f42793f311083272d23719d3d2e9a28a4f9b26f9e27f8174d03eb7a2fa5474c13417b0f45cc0fc0ec270589991a9c9aab056dccc1d7c08ef3dad1b8edb33085888879a2c928115ad5258bdb7215052c04f415dd82484711e73f93d8b6385368e82c5ad4d8a9051207ece8e32a4560c37c78c24374f1331812d2487a98e11200d259113b68ab53f138f8fc51c140b710d11d7b702e7e591956e55d850bc641cd9548f9821ca2c21b3f5c4fe5172bc6468a249d730b80ca3675a07a35f95c8db212e125b1336eeb074e20c0c6ba74bbd47e8ed07ca4a69e9bfa2afa3b441a38664e9c56cf442c88940d154c2be555e956c616301690d8a4aa36c3a72752798d5a050ac53adc1a459e8929b4dad1bd400ca8be2ad12bd9a85550f8e9d2014e56d6a2282fc5bde58f17132cfd0981442947c1590506564adb00d252365bf19e23ca2d2bd596a74ba786c17e25e4dd6e86322656f45e9bb7e10dc0062228894621fcc5575a2609d71dcb6563c6472370dcbe212e5295b5a2ab22c7a655 [397] = true) := chain cert_397 (by decide +kernel)
private noncomputable def cert_399 : PLift (checkIrred 398 2357 12 0x63e5d54b50e88098e513163f03965b36665a0227f33ab32726102c1b33b815c69841586d2f30038e25080f327a3513be2ae0e15152ea29b82361b0b04634a633146b27c2c81b95791164ad2df40723941b8a557838693224d2c192e6bd3fa30c58f3768c52e82836a83678ad1236ca32715e1782362e376300a55c5e776078104311e07811073f0ab63d1c15ce6095485e94b742d29209d33828c03d5ba8c74a42d436c61e1af66f3fd5bd0aa1ea1675b52ea3f487d55562f4c44455555cb91e63d37c68d1930de22b1da8e23b51935e43546157b266c4cb83e1d505263a2fd06e8081c572a62202467452f0bb4606b06c784e34082c8dc8d255923479962f8203b36e34d07943e73211f691408704409d8d72b35497976504210c258491f7b75358e590a3095c161151c01526f8873c01c20143e888b5fe27c5e70933ef9257e52f932243b30754564e91b8fa2418bd4855972495976980e93336243c66d50b057c6a024123b85d3a91094f537a7533293555be14106e2c049651387c2a826d0b02826064b269933066e0bf3e915d6f40d092d1f76d32c003a81254b53b44236e2b50ae64e5c33f639b5592467292a903f7e015816e47a7462ae2f107e3ef4014026696cd7b727f2b10505411b523e32c24e2ef02d7fa03b5160bf1467b82292e81ba85600b7d17aa8571a94b42f23f353d10a7ce8929324cc2164002888123422fa88906c64255171e8dc4ea4d37361bb79e11280814416814f5606e27b282988d12187a6608d20d24725d77375858ed2f962730c30f00c71f04715107759a2b86425502940021126603437c14c588e7d442e197 [2, 199] = true) := chain cert_398 (by decide +kernel)
private noncomputable def cert_400 : PLift (checkIrred 399 491 9 0x2856491ebf55ad2e02cf4429c11857c5ac60531e52850a8ed618981950106bba28a2bfc40725e40abb1e5c9e4c48a46c1155ff83070bbfab00219bb9ee5905f2915110a115910d3e536ed02235e2b7387a134774e7a488b6db5d2b8b9d86f64131e83d93912cf5aefe2a900cafe8e84943bd42fb470bd3b998e924e61b4496e7382e9182871babde47bcd501270292011fe1b40b952b512d75870e66bc8bf6d2c2a744a26819d602fa217ea3dd440ba3ded6e4bf1931d0979daaf5060981f70f4bb090b29e58546646a13c273514518695e9aa11935842840763b25d213656cee11542ede751c0f71b9cbd2e074f28f7448ac0ab86886127806ddbd26929bc1b24f338b800ae2d54d1d90ada1d6b07f91d542899bd1587d5edafb404d7722d6042a48dc32bc42d473da07cee18fc33b4fed60745e9e02cc5ad3f9548f46a5a62e820b414753c0d68643d97be08d70e70c525f4f3e14e45b7cab7452faf732bbafaa54951e11bd5b2180ca1e5c4fa861506ec84b0d4ace41650b3884ed3db51c831da3b70aa4a5e21f8da5c251ca5d84403cba80b0babeaf558457f0160ee6679166ce836f189816454ee14827502240eb919bcc4776f679292f34c86fc387914bd [3, 7, 19] = true) := chain cert_399 (by decide +kernel)

-- ============================================================
-- Soundness & Completeness of isPrimeBool and sigmaTail399
-- ============================================================

private lemma isPrimeGo_sound (q fuel d : Nat) (h : isPrimeGo q fuel d = true)
    (hprev : ∀ k, 2 ≤ k → k < d → ¬ k ∣ q) :
    ∀ k, 2 ≤ k → k * k ≤ q → ¬ k ∣ q := by
  induction fuel generalizing d with
  | zero =>
    simp only [isPrimeGo, decide_eq_true_eq] at h
    intro k hk hksq
    have hkd : k < d := by
      by_contra hge
      have : d * d ≤ k * k := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
      omega
    exact hprev k hk hkd
  | succ fuel ih =>
    simp only [isPrimeGo] at h
    split_ifs at h with h1 h2
    · intro k hk hksq
      have hkd : k < d := by
        by_contra hge
        have : d * d ≤ k * k := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
        omega
      exact hprev k hk hkd
    · exact ih (d + 1) h (fun k hk hkd => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkd) with hlt | rfl
        · exact hprev k hk hlt
        · intro hdvd
          have : q % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp only [this, beq_self_eq_true, not_true_eq_false] at h2)

theorem isPrimeBool_sound {q : Nat} (h : isPrimeBool q = true) : q.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  have hnodvd := isPrimeGo_sound q 150 2 h.2 (fun k hk1 hk2 => by omega)
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm1 hm2 hdvd => ?_⟩
  rcases le_or_gt (m * m) q with hle | hgt
  · exact hnodvd m hm1 hle hdvd
  · have hq : q / m ∣ q := Nat.div_dvd_of_dvd hdvd
    have hmul : m * (q / m) = q := Nat.mul_div_cancel' hdvd
    have h2 : 2 ≤ q / m := by
      by_contra hlt
      have hle1 : q / m ≤ 1 := by omega
      have : q ≤ m := by rw [← hmul]; exact le_trans (Nat.mul_le_mul_left m hle1) (by omega)
      omega
    have hsq : (q / m) * (q / m) ≤ q := by
      have hlt' : q / m < m := by
        by_contra hge
        have : m * m ≤ m * (q / m) := Nat.mul_le_mul_left m (Nat.le_of_not_lt hge)
        omega
      calc (q / m) * (q / m) ≤ m * (q / m) := Nat.mul_le_mul_right _ (le_of_lt hlt')
        _ = q := hmul
    exact hnodvd (q / m) h2 hsq hq

private lemma isPrimeGo_complete (q fuel d : Nat) (hq : q.Prime) (hd : 2 ≤ d)
    (hfuel : q < (d + fuel) * (d + fuel)) : isPrimeGo q fuel d = true := by
  induction fuel generalizing d with
  | zero =>
    simp only [isPrimeGo, decide_eq_true_eq]
    simp only [add_zero] at hfuel
    exact hfuel
  | succ fuel ih =>
    simp only [isPrimeGo]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      rcases (Nat.dvd_prime hq).mp hdvd with h_one | h_eq
      · omega
      · subst h_eq
        have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
        omega
    · exact ih (d + 1) (by omega) (by rwa [show d + 1 + fuel = d + (fuel + 1) by omega])

theorem isPrimeBool_complete {q : Nat} (hq : q.Prime) (hlt : q < 22500) : isPrimeBool q = true := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hq.two_le, isPrimeGo_complete q 150 2 hq (by omega) (by omega)⟩

private lemma sigmaSumGo_eq (k m acc : Nat) :
    sigmaSumGo k m acc = acc + ∑ d ∈ (Finset.Icc 1 m).filter (· ∣ k), d := by
  induction m generalizing acc with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [sigmaSumGo, h0, Finset.filter_empty, Finset.sum_empty, add_zero]
  | succ m ih =>
    simp only [sigmaSumGo, force_eq]
    rw [ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.filter_insert]
    by_cases hdvd : m + 1 ∣ k
    · have hmod : k % (m + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [if_pos hdvd, Finset.sum_insert (by simp only [Finset.mem_filter]; intro h; exact hnotmem h.1)]
      simp only [hmod, beq_self_eq_true, ite_true]
      omega
    · have hmod : k % (m + 1) ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      have hbne : (k % (m + 1) == 0) = false := beq_false_of_ne hmod
      rw [if_neg hdvd]
      simp only [hbne, Bool.false_eq_true, ite_false]

private lemma sigmaSumGo_eq_sigma (k : Nat) (hk : 1 ≤ k) :
    sigmaSumGo k k 0 = ArithmeticFunction.sigma 1 k := by
  rw [sigmaSumGo_eq, zero_add, ArithmeticFunction.sigma_apply]
  have hset : (Finset.Icc 1 k).filter (· ∣ k) = k.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, by omega⟩
    · rintro ⟨hd, _⟩
      refine ⟨⟨?_, Nat.le_of_dvd (by omega) hd⟩, hd⟩
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      rw [zero_dvd_iff] at hd
      omega
  rw [hset]
  apply Finset.sum_congr rfl
  intro d _
  exact (pow_one d).symm

def SigmaFrom (cur : Nat) : List Nat → Prop
  | [] => True
  | s :: ss => 1 ≤ cur ∧ ArithmeticFunction.sigma 1 cur = s ∧ SigmaFrom (cur + 1) ss

private lemma checkSigmaInner_sound (k cur : Nat) (ss : List Nat) (cur' : Nat) (ss' : List Nat)
    (hcur : 1 ≤ cur) (h : checkSigmaInner k cur ss = (true, cur', ss')) (hrest : SigmaFrom cur' ss') :
    SigmaFrom cur ss ∧ ss.length = k + ss'.length := by
  induction k generalizing cur ss with
  | zero =>
    simp only [checkSigmaInner, Prod.mk.injEq, true_and] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hrest, by omega⟩
  | succ k ih =>
    cases ss with
    | nil =>
      simp only [checkSigmaInner] at h
      exact absurd (Prod.mk.inj h).1 Bool.false_ne_true
    | cons s ss =>
      simp only [checkSigmaInner] at h
      split_ifs at h with heq
      · have hsig : ArithmeticFunction.sigma 1 cur = s := by
          rw [← sigmaSumGo_eq_sigma cur hcur]
          exact beq_iff_eq.mp heq
        obtain ⟨hsf, hlen⟩ := ih (cur + 1) ss (by omega) h
        exact ⟨⟨hcur, hsig, hsf⟩, by simp only [List.length_cons]; omega⟩
      · exact absurd (Prod.mk.inj h).1 Bool.false_ne_true

private lemma checkSigmaOuter_sound (k cur : Nat) (ss : List Nat) (hcur : 1 ≤ cur)
    (h : checkSigmaOuter k cur ss = true) : SigmaFrom cur ss ∧ ss.length = 21 * k := by
  induction k generalizing cur ss with
  | zero =>
    simp only [checkSigmaOuter] at h
    cases ss with
    | nil => exact ⟨trivial, rfl⟩
    | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true] at h
  | succ k ih =>
    simp only [checkSigmaOuter] at h
    cases hres : checkSigmaInner 21 cur ss with
    | mk ok rest =>
      cases rest with
      | mk cur' ss' =>
        rw [hres] at h
        cases ok
        · exact absurd h Bool.false_ne_true
        · have hcur' : 1 ≤ cur' := by
            have hstep : ∀ m c l c' l', checkSigmaInner m c l = (true, c', l') → c ≤ c' := by
              intro m; induction m with
              | zero =>
                intro c l c' l' hm
                simp only [checkSigmaInner, Prod.mk.injEq, true_and] at hm
                omega
              | succ m ihm =>
                intro c l c' l' hm
                cases l with
                | nil =>
                  simp only [checkSigmaInner] at hm
                  exact absurd (Prod.mk.inj hm).1 Bool.false_ne_true
                | cons x xs =>
                  simp only [checkSigmaInner] at hm
                  split_ifs at hm with hx
                  · have := ihm (c + 1) xs c' l' hm; omega
                  · exact absurd (Prod.mk.inj hm).1 Bool.false_ne_true
            have := hstep 21 cur ss cur' ss' hres
            omega
          obtain ⟨hsf', hlen'⟩ := ih cur' ss' hcur' h
          obtain ⟨hsf, hlen⟩ := checkSigmaInner_sound 21 cur ss cur' ss' hcur hres hsf'
          exact ⟨hsf, by omega⟩

private lemma sigmaFrom_getElem (cur : Nat) (ss : List Nat) (h : SigmaFrom cur ss) :
    ∀ j (hj : j < ss.length), ArithmeticFunction.sigma 1 (cur + j) = ss[j]'hj := by
  induction ss generalizing cur with
  | nil => intro j hj; simp only [List.length_nil] at hj; omega
  | cons s ss ih =>
    obtain ⟨_, hs, htail⟩ := h
    intro j hj
    cases j with
    | zero =>
      simp only [add_zero, List.getElem_cons_zero]
      exact hs
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hres := ih (cur + 1) htail j (by simp only [List.length_cons] at hj; omega)
      rwa [show cur + 1 + j = cur + (j + 1) by omega] at hres

private lemma sigmaTail399_length : sigmaTail399.length = 399 :=
  (checkSigmaOuter_sound 19 2 sigmaTail399 (by omega) sigmaTail399_check.down).2

private lemma sigmaTail399_spec (j : Nat) (hj : j < 399) :
    ArithmeticFunction.sigma 1 (j + 2) = sigmaTail399[j]'(by rw [sigmaTail399_length]; exact hj) := by
  have hsf := (checkSigmaOuter_sound 19 2 sigmaTail399 (by omega) sigmaTail399_check.down).1
  have h := sigmaFrom_getElem 2 sigmaTail399 hsf j (by rw [sigmaTail399_length]; exact hj)
  rwa [Nat.add_comm] at h

private lemma dvd_stripFactor {p r m fuel : Nat} (hp : p.Prime) (hm : p ∣ m) (hr : ¬ p ∣ r) :
    p ∣ stripFactor fuel r m := by
  induction fuel generalizing m with
  | zero => exact hm
  | succ fuel ih =>
    simp only [stripFactor]
    split_ifs with h
    · have hd : r ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      have hmul : r * (m / r) = m := Nat.mul_div_cancel' hd
      have hdiv : p ∣ m / r := (hp.dvd_mul.mp (hmul.symm ▸ hm)).resolve_left hr
      exact ih hdiv
    · exact hm

private lemma dvd_stripAll {p m : Nat} {pfs : List Nat} (hp : p.Prime) (hm : p ∣ m)
    (hno : ∀ r ∈ pfs, ¬ p ∣ r) : p ∣ stripAll pfs m := by
  induction pfs generalizing m with
  | nil => exact hm
  | cons r rs ih =>
    simp only [stripAll]
    exact ih (dvd_stripFactor hp hm (hno r List.mem_cons_self))
      (fun x hx => hno x (List.mem_cons_of_mem r hx))

theorem mem_pfs_of_stripAll {n : Nat} {pfs : List Nat}
    (hpfs : ∀ r ∈ pfs, r.Prime) (hstrip : stripAll pfs n = 1)
    {p : Nat} (hp : p.Prime) (hdvd : p ∣ n) : p ∈ pfs := by
  by_contra hnot
  have hno : ∀ r ∈ pfs, ¬ p ∣ r := by
    intro r hr hpr
    have hrp := hpfs r hr
    rcases (Nat.dvd_prime hrp).mp hpr with h1 | rfl
    · exact hp.ne_one h1
    · exact hnot hr
  have h1 : p ∣ 1 := hstrip ▸ dvd_stripAll hp hdvd hno
  exact hp.not_dvd_one h1

-- ============================================================
-- SWAR base-B arithmetic soundness
-- ============================================================

def lane (a i : Nat) : Nat := (a / B ^ i) % B

def Valid (n M a : Nat) : Prop := a < B ^ n ∧ ∀ i, lane a i < M

noncomputable def decode (n q a : Nat) : (ZMod q)[X] :=
  ∑ i ∈ Finset.range n, C ((lane a i : Nat) : ZMod q) * X ^ i

private lemma B_eq_pow : B = 2 ^ 64 := by decide
private lemma H_eq_pow : H = 2 ^ 39 := by decide
private lemma Q25_eq_pow : Q25 = 2 ^ 25 := by decide
private lemma B_pos : 0 < B := by decide
private lemma H_pos : 0 < H := by decide
private lemma land_eq_and (a b : Nat) : Nat.land a b = a &&& b := rfl

private lemma and_B_pow_sub_one (x k : Nat) : x &&& (B ^ k - 1) = x % B ^ k := by
  rw [B_eq_pow, ← pow_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma barrett_rem_lt (q c : Nat) (hq : 2 ≤ q) (hc : c < H) :
    c - q * (c * (H / q) / H) < 2 * q := by
  set u := c * (H / q) / H
  have hdiv : c * (H / q) + 1 ≤ H * (u + 1) := by
    have h0 := Nat.lt_div_mul_add (a := c * (H / q)) H_pos
    change c * (H / q) < u * H + H at h0
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm H u]
    omega
  have hqmu : H + 1 ≤ q * (H / q) + q := by
    have h0 := Nat.lt_div_mul_add (a := H) (show 0 < q by omega)
    rw [Nat.mul_comm (H / q) q] at h0
    omega
  have h1 : q * (c * (H / q)) + q ≤ q * H * (u + 1) := by
    calc q * (c * (H / q)) + q = q * (c * (H / q) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ q * (H * (u + 1)) := Nat.mul_le_mul_left q hdiv
      _ = q * H * (u + 1) := (Nat.mul_assoc _ _ _).symm
  have h2 : c * H + c ≤ c * (q * (H / q) + q) := by
    calc c * H + c = c * (H + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ c * (q * (H / q) + q) := Nat.mul_le_mul_left c hqmu
  have h3 : c * q ≤ H * q := Nat.mul_le_mul_right q (le_of_lt hc)
  have h4 : c * H + q ≤ q * H * (u + 2) := by
    have heq1 : c * (q * (H / q) + q) = q * (c * (H / q)) + c * q := by
      rw [Nat.mul_add, Nat.mul_left_comm]
    have heq2 : q * H * (u + 2) = q * H * (u + 1) + H * q := by
      rw [show u + 2 = (u + 1) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.mul_comm q H]
    omega
  have h5 : c * H < (q * (u + 2)) * H := by
    have : (q * (u + 2)) * H = q * H * (u + 2) := by ac_rfl
    omega
  have h6 : c < q * (u + 2) := Nat.lt_of_mul_lt_mul_right h5
  have h7 : c < q * u + 2 * q := by rw [Nat.mul_add, Nat.mul_comm q 2] at h6; exact h6
  omega

private lemma qq_le {q : Nat} (hq16 : q < 20000) : q * q ≤ 400000000 :=
  Nat.mul_le_mul (le_of_lt hq16) (le_of_lt hq16)

private lemma nqq_le {n q : Nat} (hn400 : n ≤ 400) (hq16 : q < 20000) :
    n * q * q ≤ 160000000000 :=
  Nat.mul_le_mul (Nat.mul_le_mul hn400 (le_of_lt hq16)) (le_of_lt hq16)

private lemma lane_zero (i : Nat) : lane 0 i = 0 := by
  simp only [lane, Nat.zero_div, Nat.zero_mod]

private lemma lane_one (i : Nat) : lane 1 i = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp only [lane, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (show 1 < B by decide), ite_true]
  | succ i =>
    have hlt : 1 < B ^ (i + 1) :=
      lt_of_lt_of_le (show 1 < B by decide) (Nat.le_self_pow (Nat.succ_ne_zero i) B)
    simp only [lane, Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.succ_ne_zero, ite_false]

private lemma lane_B (i : Nat) : lane B i = if i = 1 then 1 else 0 := by
  cases i with
  | zero => simp only [lane, pow_zero, Nat.div_one, Nat.mod_self, Nat.zero_ne_one, ite_false]
  | succ i =>
    cases i with
    | zero => simp only [ite_true]; decide
    | succ i =>
      have hlt : B < B ^ (i + 2) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ < B ^ (i + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
      simp only [lane, Nat.div_eq_of_lt hlt, Nat.zero_mod, show i + 2 ≠ 1 by omega, ite_false]

private lemma valid_one {n q : Nat} (hn : 1 ≤ n) (hq : 2 ≤ q) : Valid n q 1 := by
  refine ⟨?_, fun i => by rw [lane_one]; split_ifs <;> omega⟩
  calc 1 < B := by decide
    _ = B ^ 1 := (pow_one B).symm
    _ ≤ B ^ n := Nat.pow_le_pow_right B_pos hn

private lemma valid_B {n q : Nat} (hn : 2 ≤ n) (hq : 2 ≤ q) : Valid n q B := by
  refine ⟨?_, fun i => by rw [lane_B]; split_ifs <;> omega⟩
  calc B = B ^ 1 := (pow_one B).symm
    _ < B ^ n := Nat.pow_lt_pow_right (by decide) (by omega)

private lemma lane_eq_zero_of_lt {n a i : Nat} (ha : a < B ^ n) (hi : n ≤ i) :
    lane a i = 0 := by
  have h1 : B ^ n ≤ B ^ i := Nat.pow_le_pow_right B_pos hi
  have h2 : a < B ^ i := lt_of_lt_of_le ha h1
  simp only [lane, Nat.div_eq_of_lt h2, Nat.zero_mod]

private lemma testBit_eq_testBit_lane (x i j : Nat) (hj : j < 64) :
    x.testBit (64 * i + j) = (lane x i).testBit j := by
  have hpow : B ^ i = 2 ^ (64 * i) := by rw [B_eq_pow, ← pow_mul]
  rw [lane, hpow, B_eq_pow, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
      Nat.testBit_div_two_pow, add_comm]

private lemma eq_sum_lanes {n a : Nat} (ha : a < B ^ n) :
    a = ∑ i ∈ Finset.range n, lane a i * B ^ i := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at ha
    subst ha; simp only [Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    have hdiv : a / B < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul B_pos, ← pow_succ]
      exact ha
    have h1 := ih hdiv
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, lane, Nat.div_one]
    have h2 : ∑ i ∈ Finset.range n, (a / B ^ (i + 1) % B) * B ^ (i + 1)
            = B * ∑ i ∈ Finset.range n, lane (a / B) i * B ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [lane, pow_succ', Nat.div_div_eq_div_mul]
      ac_rfl
    rw [h2, ← h1]
    exact (Nat.div_add_mod a B).symm

private lemma sum_lt_pow {n : Nat} {c : Nat → Nat} (hc : ∀ i < n, c i < B) :
    ∑ i ∈ Finset.range n, c i * B ^ i < B ^ n := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.zero_lt_one]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlt := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have hcn : c n ≤ B - 1 := Nat.le_sub_one_of_lt (hc n (Nat.lt_succ_self n))
    have hmul : c n * B ^ n ≤ (B - 1) * B ^ n := Nat.mul_le_mul_right _ hcn
    have hB1 : (B - 1) * B ^ n + B ^ n = B ^ (n + 1) := by
      rw [pow_succ', ← add_one_mul]
      have : B - 1 + 1 = B := by decide
      rw [this]
    omega

private lemma lane_sum {n : Nat} {c : Nat → Nat} (hc : ∀ i < n, c i < B) (k : Nat) :
    lane (∑ i ∈ Finset.range n, c i * B ^ i) k = if k < n then c k else 0 := by
  induction n generalizing c k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, lane_zero, Nat.not_lt_zero, ite_false]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have htail : ∑ i ∈ Finset.range n, c (i + 1) * B ^ (i + 1) =
        B * ∑ i ∈ Finset.range n, c (i + 1) * B ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; rw [pow_succ']; ac_rfl
    rw [htail]
    cases k with
    | zero =>
      simp only [lane, pow_zero, Nat.div_one, Nat.zero_lt_succ, ite_true]
      rw [Nat.mul_add_mod_self_left]
      exact Nat.mod_eq_of_lt (hc 0 (Nat.zero_lt_succ n))
    | succ k =>
      have hc0 : c 0 < B := hc 0 (Nat.zero_lt_succ n)
      have hdiv : (B * ∑ i ∈ Finset.range n, c (i + 1) * B ^ i + c 0) / B =
          ∑ i ∈ Finset.range n, c (i + 1) * B ^ i := by
        rw [Nat.mul_add_div B_pos, Nat.div_eq_of_lt hc0, add_zero]
      have hlane : lane (B * ∑ i ∈ Finset.range n, c (i + 1) * B ^ i + c 0) (k + 1) =
          lane (∑ i ∈ Finset.range n, c (i + 1) * B ^ i) k := by
        simp only [lane, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      rw [hlane, ih (c := fun i => c (i + 1)) (fun i hi => hc (i + 1) (Nat.succ_lt_succ hi))]
      simp only [Nat.add_lt_add_iff_right]

private lemma valid_of_sum {n M : Nat} {c : Nat → Nat}
    (hM : M ≤ B) (hc : ∀ i < n, c i < M) (hMpos : 0 < M) :
    Valid n M (∑ i ∈ Finset.range n, c i * B ^ i) := by
  have hcB : ∀ i < n, c i < B := fun i hi => lt_of_lt_of_le (hc i hi) hM
  refine ⟨sum_lt_pow hcB, fun i => ?_⟩
  rw [lane_sum hcB]
  split_ifs with h
  · exact hc i h
  · exact hMpos

private lemma valid_mono {n M₁ M₂ a : Nat} (h : Valid n M₁ a) (hle : M₁ ≤ M₂) :
    Valid n M₂ a :=
  ⟨h.1, fun i => lt_of_lt_of_le (h.2 i) hle⟩

private lemma valid_le_len {n n' M a : Nat} (h : Valid n M a) (hle : n ≤ n') :
    Valid n' M a :=
  ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right B_pos hle), h.2⟩

private lemma lane_add_of_valid {n M₁ M₂ a b : Nat}
    (ha : Valid n M₁ a) (hb : Valid n M₂ b) (hsum : M₁ + M₂ ≤ B) :
    Valid n (M₁ + M₂) (a + b) ∧ ∀ i, lane (a + b) i = lane a i + lane b i := by
  have heq : a + b = ∑ i ∈ Finset.range n, (lane a i + lane b i) * B ^ i := by
    conv_lhs => rw [eq_sum_lanes ha.1, eq_sum_lanes hb.1]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; exact (Nat.add_mul _ _ _).symm
  have hc : ∀ i < n, lane a i + lane b i < B := fun i _ => by
    have := ha.2 i; have := hb.2 i; omega
  rw [heq]
  refine ⟨⟨sum_lt_pow hc, fun i => ?_⟩, fun i => ?_⟩
  · rw [lane_sum hc]
    split_ifs with hi
    · have := ha.2 i; have := hb.2 i; omega
    · have := ha.2 0; have := hb.2 0; omega
  · rw [lane_sum hc]
    split_ifs with hi
    · rfl
    · rw [lane_eq_zero_of_lt ha.1 (Nat.le_of_not_lt hi),
          lane_eq_zero_of_lt hb.1 (Nat.le_of_not_lt hi)]

private lemma lane_sub_of_valid {n a b : Nat}
    (ha : Valid n B a) (hb : Valid n B b) (hle : ∀ i, lane b i ≤ lane a i) :
    Valid n B (a - b) ∧ ∀ i, lane (a - b) i = lane a i - lane b i := by
  let d := ∑ i ∈ Finset.range n, (lane a i - lane b i) * B ^ i
  have hc : ∀ i < n, lane a i - lane b i < B := fun i _ =>
    lt_of_le_of_lt (Nat.sub_le _ _) (ha.2 i)
  have hd_add : d + b = a := by
    conv_rhs => rw [eq_sum_lanes ha.1]
    conv_lhs => rw [eq_sum_lanes hb.1]
    dsimp only [d]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul, Nat.sub_add_cancel (hle i)]
  have hsub : a - b = d := by omega
  rw [hsub]
  refine ⟨⟨sum_lt_pow hc, fun i => ?_⟩, fun i => ?_⟩
  · rw [lane_sum hc]
    split_ifs with hi
    · exact hc i hi
    · exact B_pos
  · rw [lane_sum hc]
    split_ifs with hi
    · rfl
    · rw [lane_eq_zero_of_lt ha.1 (Nat.le_of_not_lt hi),
          lane_eq_zero_of_lt hb.1 (Nat.le_of_not_lt hi)]

private lemma lane_mul_scalar {n M c a : Nat}
    (ha : Valid n M a) (hbound : ∀ i, c * lane a i < B) :
    c * a < B ^ n ∧ ∀ i, lane (c * a) i = c * lane a i := by
  have heq : c * a = ∑ i ∈ Finset.range n, (c * lane a i) * B ^ i := by
    conv_lhs => rw [eq_sum_lanes ha.1]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; exact (Nat.mul_assoc _ _ _).symm
  rw [heq]
  have hc : ∀ i < n, c * lane a i < B := fun i _ => hbound i
  refine ⟨sum_lt_pow hc, fun i => ?_⟩
  rw [lane_sum hc]
  split_ifs with hi
  · rfl
  · rw [lane_eq_zero_of_lt ha.1 (Nat.le_of_not_lt hi), mul_zero]

private lemma ones_mul_sub (n : Nat) :
    (∑ i ∈ Finset.range n, B ^ i) * (B - 1) = B ^ n - 1 := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, Nat.sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ B ^ n := Nat.one_le_pow _ _ B_pos
    have h2 : B ^ n * (B - 1) + B ^ n = B ^ (n + 1) := by
      rw [pow_succ, ← mul_add_one]
      have : B - 1 + 1 = B := by decide
      rw [this]
    omega

private lemma mkOnes_eq_sum (n : Nat) :
    mkOnes n = ∑ i ∈ Finset.range n, B ^ i := by
  simp only [mkOnes]
  have hsh : 1 <<< (64 * n) = B ^ n := by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul]
  rw [hsh, ← ones_mul_sub n, Nat.mul_div_cancel _ (by decide)]

private lemma lane_mkOnes (n i : Nat) :
    lane (mkOnes n) i = if i < n then 1 else 0 := by
  rw [mkOnes_eq_sum]
  have : ∑ j ∈ Finset.range n, B ^ j = ∑ j ∈ Finset.range n, 1 * B ^ j := by
    apply Finset.sum_congr rfl; intro j _; exact (Nat.one_mul _).symm
  rw [this, lane_sum (fun _ _ => by decide)]

private lemma mkOnes_lt (n : Nat) : mkOnes n < B ^ n := by
  rw [mkOnes_eq_sum]
  have : ∑ j ∈ Finset.range n, B ^ j = ∑ j ∈ Finset.range n, 1 * B ^ j := by
    apply Finset.sum_congr rfl; intro j _; exact (Nat.one_mul _).symm
  rw [this]
  exact sum_lt_pow (fun _ _ => by decide)

-- ============================================================
-- Soundness of swarModLazy & swarModExact (for arbitrary length m)
-- ============================================================

private noncomputable def swarModLazy_sound_cert : PLift (∀ {m q c : Nat},
    2 ≤ q → Valid m H c → (∀ i, lane c i * (H / q) < B) →
    let ones := mkOnes m
    let mask25 := (Q25 - 1) * ones
    let r1 := swarModLazy q (H / q) mask25 c
    Valid m (2 * q) r1 ∧ ∀ i, lane r1 i % q = lane c i % q) := chain cert_400 (by
  intro m q c hq hc hcmu ones mask25 r1
  have hones_valid : Valid m 2 ones := ⟨mkOnes_lt m, fun i => by rw [lane_mkOnes]; split_ifs <;> omega⟩
  have hmask25 : mask25 < B ^ m ∧ ∀ i, lane mask25 i = if i < m then Q25 - 1 else 0 := by
    have h := lane_mul_scalar (c := Q25 - 1) hones_valid (fun i => by
      rw [lane_mkOnes]; split_ifs <;> decide)
    refine ⟨h.1, fun i => ?_⟩
    rw [h.2, lane_mkOnes]; split_ifs <;> simp only [mul_one, mul_zero]
  have hcmu_mul : (H / q) * c < B ^ m ∧ ∀ i, lane (c * (H / q)) i = lane c i * (H / q) := by
    have h := lane_mul_scalar (c := H / q) hc (fun i => by rw [mul_comm]; exact hcmu i)
    refine ⟨h.1, fun i => ?_⟩
    rw [mul_comm c (H / q), h.2, mul_comm]
  set quo := Nat.land ((c * (H / q)) >>> 39) mask25
  have hquo_lane : ∀ i, lane quo i = (lane c i * (H / q)) / H := by
    intro i
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj64 : j < 64
    · rw [← testBit_eq_testBit_lane _ i j hj64]
      dsimp only [quo]
      rw [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, testBit_eq_testBit_lane _ i j hj64, hmask25.2]
      by_cases him : i < m
      · simp only [him, ite_true]
        by_cases hj25 : j < 25
        · have hm25 : (Q25 - 1).testBit j = true := by
            rw [Q25_eq_pow, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj25
          rw [hm25, Bool.and_true]
          have hadd : 39 + (64 * i + j) = 64 * i + (j + 39) := by omega
          rw [hadd, testBit_eq_testBit_lane _ i (j + 39) (by omega), hcmu_mul.2,
              H_eq_pow, Nat.testBit_div_two_pow, add_comm]
        · have hm25 : (Q25 - 1).testBit j = false := by
            rw [Q25_eq_pow, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hj25
          rw [hm25, Bool.and_false]
          symm
          apply Nat.testBit_lt_two_pow
          have hlt : lane c i * (H / q) / H < 2 ^ 25 := by
            rw [Nat.div_lt_iff_lt_mul H_pos]
            have : 2 ^ 25 * H = B := by decide
            rw [this]; exact hcmu i
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj25))
      · simp only [him, ite_false, Nat.zero_testBit, Bool.and_false]
        rw [lane_eq_zero_of_lt hc.1 (Nat.le_of_not_lt him), zero_mul, Nat.zero_div, Nat.zero_testBit]
    · have h1 : lane quo i < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      have h2 : lane c i * (H / q) / H < 2 ^ j := by
        have hlt : lane c i * (H / q) / H < B := lt_of_le_of_lt (Nat.div_le_self _ _) (hcmu i)
        exact lt_of_lt_of_le hlt (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hquo_lt : quo < B ^ m := by
    have hle : quo ≤ mask25 := by dsimp only [quo]; rw [land_eq_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt hle hmask25.1
  have hquo_valid : Valid m B quo := ⟨hquo_lt, fun i => Nat.mod_lt _ B_pos⟩
  have hq_quo_le : ∀ i, q * lane quo i ≤ lane c i := by
    intro i
    rw [hquo_lane]
    have hqmu : q * (H / q) ≤ H := Nat.mul_div_le H q
    have h1 : q * (lane c i * (H / q) / H) ≤ (q * (lane c i * (H / q))) / H := by
      rw [Nat.le_div_iff_mul_le H_pos]
      calc q * (lane c i * (H / q) / H) * H
          = q * (lane c i * (H / q) / H * H) := Nat.mul_assoc _ _ _
        _ ≤ q * (lane c i * (H / q)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have h2 : q * (lane c i * (H / q)) ≤ lane c i * H := by
      calc q * (lane c i * (H / q)) = lane c i * (q * (H / q)) := by ac_rfl
        _ ≤ lane c i * H := Nat.mul_le_mul_left _ hqmu
    have h3 : (q * (lane c i * (H / q))) / H ≤ lane c i := by
      rw [Nat.div_le_iff_le_mul_add_pred H_pos]
      have : lane c i * H ≤ H * lane c i + (H - 1) := by rw [Nat.mul_comm]; omega
      exact le_trans h2 this
    exact le_trans h1 h3
  have hq_quo_lt : ∀ i, lane c i - q * lane quo i < 2 * q := fun i => by
    rw [hquo_lane]; exact barrett_rem_lt q (lane c i) hq (hc.2 i)
  have hqquo : Valid m B (q * quo) ∧ ∀ i, lane (q * quo) i = q * lane quo i := by
    have h := lane_mul_scalar (c := q) hquo_valid (fun i =>
      lt_of_le_of_lt (hq_quo_le i) (lt_of_lt_of_le (hc.2 i) (by decide)))
    exact ⟨⟨h.1, fun i => by rw [h.2]; exact lt_of_le_of_lt (hq_quo_le i) (lt_of_lt_of_le (hc.2 i) (by decide))⟩, h.2⟩
  have hr1_eq : r1 = c - q * quo := by simp only [r1, swarModLazy, force_eq]; rfl
  rw [hr1_eq]
  have hr1 := lane_sub_of_valid (valid_mono hc (by decide)) hqquo.1 (fun i => by rw [hqquo.2]; exact hq_quo_le i)
  refine ⟨⟨hr1.1.1, fun i => by rw [hr1.2, hqquo.2]; exact hq_quo_lt i⟩, fun i => ?_⟩
  have hci : lane c i = q * lane quo i + lane (c - q * quo) i := by
    rw [hr1.2, hqquo.2, Nat.add_sub_of_le (hq_quo_le i)]
  rw [hci, Nat.mul_add_mod])

private lemma swarModLazy_sound {m q c : Nat}
    (hq : 2 ≤ q) (hc : Valid m H c) (hcmu : ∀ i, lane c i * (H / q) < B) :
    let ones := mkOnes m
    let mask25 := (Q25 - 1) * ones
    let r1 := swarModLazy q (H / q) mask25 c
    Valid m (2 * q) r1 ∧ ∀ i, lane r1 i % q = lane c i % q :=
  swarModLazy_sound_cert.down hq hc hcmu

private noncomputable def swarModExact_sound_cert : PLift (∀ {m q c : Nat},
    2 ≤ q → 2 * q ≤ H → Valid m H c → (∀ i, lane c i * (H / q) < B) →
    let ones := mkOnes m
    let mask25 := (Q25 - 1) * ones
    let hqOnes := (H - q) * ones
    Valid m q (swarModExact q (H / q) mask25 ones hqOnes c) ∧
    ∀ i, lane (swarModExact q (H / q) mask25 ones hqOnes c) i = lane c i % q) := chain swarModLazy_sound_cert (by
  intro m q c hq hqH hc hcmu ones mask25 hqOnes
  have hlazy := swarModLazy_sound hq hc hcmu
  dsimp only at hlazy
  set r1 := swarModLazy q (H / q) mask25 c
  have hr1_v : Valid m (2 * q) r1 := hlazy.1
  have hones_valid : Valid m 2 ones := ⟨mkOnes_lt m, fun i => by rw [lane_mkOnes]; split_ifs <;> omega⟩
  have hqOnes_spec : hqOnes < B ^ m ∧ ∀ i, lane hqOnes i = if i < m then H - q else 0 := by
    have h := lane_mul_scalar (c := H - q) hones_valid (fun i => by
      rw [lane_mkOnes]; split_ifs <;> (dsimp only [H, B]; omega))
    refine ⟨h.1, fun i => ?_⟩
    rw [h.2, lane_mkOnes]; split_ifs <;> simp only [mul_one, mul_zero]
  have hr1_add : Valid m (2 * q + (H - q)) (r1 + hqOnes) ∧
      ∀ i, lane (r1 + hqOnes) i = lane r1 i + lane hqOnes i := by
    have hq_v : Valid m (H - q + 1) hqOnes := ⟨hqOnes_spec.1, fun i => by rw [hqOnes_spec.2]; split_ifs <;> (dsimp only [H]; omega)⟩
    have h := lane_add_of_valid hr1_v hq_v (by dsimp only [H, B] at hqH ⊢; omega)
    exact ⟨⟨h.1.1, fun i => by rw [h.2, hqOnes_spec.2]; have := hr1_v.2 i; split_ifs <;> (dsimp only [H]; omega)⟩, h.2⟩
  set cy := Nat.land ((r1 + hqOnes) >>> 39) ones
  have hcy_lane : ∀ i, lane cy i = if lane r1 i ≥ q then 1 else 0 := by
    intro i
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj64 : j < 64
    · rw [← testBit_eq_testBit_lane _ i j hj64]
      dsimp only [cy]
      rw [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, testBit_eq_testBit_lane _ i j hj64, lane_mkOnes]
      by_cases him : i < m
      · simp only [him, ite_true]
        cases j with
        | zero =>
          simp only [add_zero, Nat.testBit_one_zero, Bool.and_true]
          have h39 : 39 + 64 * i = 64 * i + 39 := by omega
          rw [h39, testBit_eq_testBit_lane _ i 39 (by decide), hr1_add.2, hqOnes_spec.2, if_pos him]
          rw [Nat.testBit_eq_decide_div_mod_eq, ← H_eq_pow]
          have hri := hr1_v.2 i
          by_cases hge : lane r1 i ≥ q
          · rw [if_pos hge]
            have hdiv : (lane r1 i + (H - q)) / H = 1 := by
              have heq : lane r1 i + (H - q) = (lane r1 i - q) + 1 * H := by dsimp only [H] at hqH ⊢; omega
              rw [heq, Nat.add_mul_div_right _ _ H_pos, Nat.div_eq_of_lt (by dsimp only [H] at hqH ⊢; omega), zero_add]
            rw [hdiv]; decide
          · rw [if_neg hge]
            have hdiv : (lane r1 i + (H - q)) / H = 0 := Nat.div_eq_of_lt (by dsimp only [H] at hqH ⊢; omega)
            rw [hdiv]; decide
        | succ j =>
          have h1 : (1 : Nat).testBit (j + 1) = false := by
            apply Nat.testBit_lt_two_pow
            have : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) 2
            omega
          rw [h1, Bool.and_false]
          symm
          split_ifs
          · exact h1
          · exact Nat.zero_testBit _
      · simp only [him, ite_false, Nat.zero_testBit, Bool.and_false]
        have hr0 : lane r1 i = 0 := lane_eq_zero_of_lt hr1_v.1 (Nat.le_of_not_lt him)
        rw [hr0, if_neg (by omega), Nat.zero_testBit]
    · have h1 : lane cy i < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      have h2 : (if lane r1 i ≥ q then 1 else 0) < 2 ^ j := by
        have : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
        split_ifs <;> omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hcy_lt : cy < B ^ m := by
    have hle : cy ≤ ones := by dsimp only [cy]; rw [land_eq_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt hle hones_valid.1
  have hcy_valid : Valid m 2 cy := ⟨hcy_lt, fun i => by rw [hcy_lane]; split_ifs <;> omega⟩
  have hqcy : Valid m B (q * cy) ∧ ∀ i, lane (q * cy) i = q * lane cy i := by
    have h := lane_mul_scalar (c := q) hcy_valid (fun i => by
      rw [hcy_lane]; split_ifs <;> (dsimp only [H, B] at hqH ⊢; omega))
    exact ⟨⟨h.1, fun i => by rw [h.2, hcy_lane]; split_ifs <;> (dsimp only [H, B] at hqH ⊢; omega)⟩, h.2⟩
  have hres := lane_sub_of_valid (valid_mono hr1_v (by dsimp only [H, B] at hqH ⊢; omega)) hqcy.1 (fun i => by
    rw [hqcy.2, hcy_lane]; split_ifs with hge <;> omega)
  have hswar_eq : swarModExact q (H / q) mask25 ones hqOnes c = r1 - q * cy := by
    simp only [swarModExact, force_eq, r1, swarModLazy, cy]
  rw [hswar_eq]
  have hlane_mod : ∀ i, lane (r1 - q * cy) i = lane c i % q := by
    intro i
    rw [hres.2, hqcy.2, hcy_lane, ← hlazy.2 i]
    have hri := hr1_v.2 i
    split_ifs with hge
    · rw [mul_one]
      have hsub : lane r1 i - q < q := by omega
      have : lane r1 i = q + (lane r1 i - q) := by omega
      conv_rhs => rw [this, Nat.add_mod_left]
      exact (Nat.mod_eq_of_lt hsub).symm
    · rw [mul_zero, Nat.sub_zero]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  refine ⟨⟨hres.1.1, fun i => ?_⟩, hlane_mod⟩
  rw [hlane_mod]
  exact Nat.mod_lt _ (by omega))

private lemma swarModExact_sound {m q c : Nat}
    (hq : 2 ≤ q) (hqH : 2 * q ≤ H)
    (hc : Valid m H c) (hcmu : ∀ i, lane c i * (H / q) < B) :
    let ones := mkOnes m
    let mask25 := (Q25 - 1) * ones
    let hqOnes := (H - q) * ones
    Valid m q (swarModExact q (H / q) mask25 ones hqOnes c) ∧
    ∀ i, lane (swarModExact q (H / q) mask25 ones hqOnes c) i = lane c i % q :=
  swarModExact_sound_cert.down hq hqH hc hcmu

private lemma lane_mul_mu_lt_B {M q x : Nat} (hq : 2 ≤ q) (hx : x < M)
    (hM : M ≤ 1300 * q * q + 1) (hq16 : q < 20000) :
    x * (H / q) < B := by
  have hqmu : q * (H / q) ≤ H := Nat.mul_div_le H q
  have h1 : x * (H / q) * q ≤ M * H := by
    calc x * (H / q) * q = x * (q * (H / q)) := by ac_rfl
      _ ≤ M * H := Nat.mul_le_mul (le_of_lt hx) hqmu
  have hM' : M ≤ (1300 * 20000 + 1) * q := by
    have h1' : 1300 * q * q ≤ 1300 * 20000 * q :=
      Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1300 (le_of_lt hq16))
    have : (1300 * 20000 + 1) * q = 1300 * 20000 * q + q := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hH : (1300 * 20000 + 1) * H < B := by decide
  have h2 : M * H < B * q := by
    calc M * H ≤ ((1300 * 20000 + 1) * q) * H := Nat.mul_le_mul_right H hM'
      _ = ((1300 * 20000 + 1) * H) * q := by ac_rfl
      _ < B * q := Nat.mul_lt_mul_of_pos_right hH (by omega)
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)

private lemma land_mask15_valid {m x : Nat} :
    Valid m 32768 (Nat.land x (32767 * mkOnes m)) := by
  have hones_v : Valid m 2 (mkOnes m) := ⟨mkOnes_lt m, fun i => by rw [lane_mkOnes]; split_ifs <;> omega⟩
  have hmask : 32767 * mkOnes m < B ^ m ∧ ∀ i, lane (32767 * mkOnes m) i = if i < m then 32767 else 0 := by
    have h := lane_mul_scalar (c := 32767) hones_v (fun i => by rw [lane_mkOnes]; split_ifs <;> decide)
    refine ⟨h.1, fun i => ?_⟩
    rw [h.2, lane_mkOnes]; split_ifs <;> simp only [mul_one, mul_zero]
  have hlt : Nat.land x (32767 * mkOnes m) < B ^ m := by
    have hle : Nat.land x (32767 * mkOnes m) ≤ 32767 * mkOnes m := by rw [land_eq_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt hle hmask.1
  refine ⟨hlt, fun i => ?_⟩
  have hlane_eq : lane (Nat.land x (32767 * mkOnes m)) i = Nat.land (lane x i) (lane (32767 * mkOnes m) i) := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj64 : j < 64
    · rw [← testBit_eq_testBit_lane _ i j hj64, land_eq_and, land_eq_and, Nat.testBit_and, Nat.testBit_and,
          testBit_eq_testBit_lane _ i j hj64, testBit_eq_testBit_lane _ i j hj64]
    · have h1 : lane (Nat.land x (32767 * mkOnes m)) i < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      have h2 : Nat.land (lane x i) (lane (32767 * mkOnes m) i) < 2 ^ j := by
        have hle : Nat.land (lane x i) (lane (32767 * mkOnes m) i) ≤ lane (32767 * mkOnes m) i := by
          rw [land_eq_and]; exact Nat.and_le_right
        exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64)))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  rw [hlane_eq, land_eq_and]
  have hle : lane x i &&& lane (32767 * mkOnes m) i ≤ lane (32767 * mkOnes m) i := Nat.and_le_right
  have hm : lane (32767 * mkOnes m) i < 32768 := by rw [hmask.2]; split_ifs <;> omega
  omega

-- ============================================================
-- Polynomial decoding lemmas
-- ============================================================

private lemma decode_eq_of_lt {n n' q a : Nat} (ha : a < B ^ n) (hle : n ≤ n') :
    decode n' q a = decode n q a := by
  simp only [decode]
  symm
  apply Finset.sum_subset (Finset.range_mono hle)
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  rw [lane_eq_zero_of_lt ha hi, Nat.cast_zero, map_zero, zero_mul]

private lemma decode_mod_eq {n q a b : Nat}
    (h : ∀ i < n, lane b i = lane a i % q) :
    decode n q b = decode n q a := by
  simp only [decode]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi), ZMod.natCast_mod]

private lemma decode_zero (n q : Nat) : decode n q 0 = 0 := by
  simp only [decode, lane_zero, Nat.cast_zero, map_zero, zero_mul, Finset.sum_const_zero]

private lemma decode_one {n q : Nat} (hn : 1 ≤ n) : decode n q 1 = 1 := by
  simp only [decode]
  rw [Finset.sum_eq_single 0]
  · simp only [lane_one, ite_true, Nat.cast_one, map_one, pow_zero, mul_one]
  · intro i _ hi0; simp only [lane_one, hi0, ite_false, Nat.cast_zero, map_zero, zero_mul]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr hn)

private lemma decode_B {n q : Nat} (hn : 2 ≤ n) : decode n q B = X := by
  simp only [decode]
  rw [Finset.sum_eq_single 1]
  · simp only [lane_B, ite_true, Nat.cast_one, map_one, pow_one, one_mul]
  · intro i _ hi1; simp only [lane_B, hi1, ite_false, Nat.cast_zero, map_zero, zero_mul]
  · intro h1; exfalso; exact h1 (Finset.mem_range.mpr hn)

private lemma decode_add {n q a b : Nat}
    (h : ∀ i < n, lane (a + b) i = lane a i + lane b i) :
    decode n q (a + b) = decode n q a + decode n q b := by
  simp only [decode, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi), Nat.cast_add, map_add, add_mul]

private lemma decode_sub {n q a b : Nat}
    (hle : ∀ i < n, lane b i ≤ lane a i)
    (h : ∀ i < n, lane (a - b) i = lane a i - lane b i) :
    decode n q (a - b) = decode n q a - decode n q b := by
  simp only [decode, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [h i hi', Nat.cast_sub (hle i hi'), map_sub, sub_mul]

private lemma decode_mul_scalar {n q c a : Nat}
    (h : ∀ i < n, lane (c * a) i = c * lane a i) :
    decode n q (c * a) = C (c : ZMod q) * decode n q a := by
  simp only [decode, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi), Nat.cast_mul, map_mul, mul_assoc]

-- ============================================================
-- Soundness of buildF (connects F to P n mod q)
-- ============================================================

private lemma shiftAdd_step {m q acc c : Nat} (hqB : q ≤ B) (hacc : Valid m q acc) (hc : c < q) :
    Valid (m + 1) q ((acc <<< 64) + c) ∧
    decode (m + 1) q ((acc <<< 64) + c) = decode m q acc * X + C (c : ZMod q) := by
  have hcB : c < B := lt_of_lt_of_le hc hqB
  have hsh : acc <<< 64 = acc * B := by rw [Nat.shiftLeft_eq, ← B_eq_pow]
  have hlt : acc * B + c < B ^ (m + 1) := by
    have h1 : acc + 1 ≤ B ^ m := hacc.1
    have h2 : acc * B + B ≤ B ^ m * B := by
      have := Nat.mul_le_mul_right B h1
      rwa [add_mul, one_mul] at this
    rw [pow_succ]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hcB (acc * B)) h2
  have hlane0 : lane (acc * B + c) 0 = c := by
    simp only [lane, pow_zero, Nat.div_one]
    rw [mul_comm acc B, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hcB]
  have hlaneS : ∀ i, lane (acc * B + c) (i + 1) = lane acc i := by
    intro i
    have hdiv : (acc * B + c) / B = acc := by
      rw [mul_comm acc B, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hcB, add_zero]
    simp only [lane, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
  rw [hsh]
  refine ⟨⟨hlt, fun i => ?_⟩, ?_⟩
  · cases i with
    | zero => rw [hlane0]; exact hc
    | succ i => rw [hlaneS]; exact hacc.2 i
  · simp only [decode]
    rw [Finset.sum_range_succ', Finset.sum_mul, hlane0, pow_zero, mul_one]
    have hsum : (∑ x ∈ Finset.range m, C ((lane (acc * B + c) (x + 1) : Nat) : ZMod q) * X ^ (x + 1)) =
        ∑ x ∈ Finset.range m, C ((lane acc x : Nat) : ZMod q) * X ^ x * X := by
      apply Finset.sum_congr rfl; intro i _
      rw [hlaneS i, pow_succ, ← mul_assoc]
    rw [hsum]

private noncomputable def buildFInner_sound_cert : PLift (∀ (q k : Nat), 2 ≤ q → q ≤ B →
    ∀ (m rem : Nat) (ps : List Nat) (acc : Nat),
    rem ≤ ps.length → Valid m q acc →
    let res := buildFInner q k rem ps acc
    let step := min k rem
    res.1 = rem - step ∧
    res.2.1 = ps.drop step ∧
    Valid (m + step) q res.2.2 ∧
    decode (m + step) q res.2.2 =
      decode m q acc * X ^ step +
      ∑ j ∈ Finset.range step, C ((ps.getD j 0 : Nat) : ZMod q) * X ^ (step - 1 - j)) := chain swarModExact_sound_cert (by
  intro q k hq hqB
  induction k with
  | zero =>
    intro m rem ps acc _ hacc
    simp only [buildFInner, Nat.zero_min, Nat.sub_zero, List.drop_zero, add_zero, pow_zero,
      mul_one, Finset.range_zero, Finset.sum_empty, hacc, and_self]
  | succ k ih =>
    intro m rem ps acc hlen hacc
    cases rem with
    | zero =>
      simp only [buildFInner, Nat.min_zero, Nat.sub_zero, List.drop_zero, add_zero, pow_zero,
        mul_one, Finset.range_zero, Finset.sum_empty, hacc, and_self]
    | succ rem' =>
      cases ps with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons p ps' =>
        simp only [buildFInner, force_eq]
        have hstep := shiftAdd_step hqB hacc (Nat.mod_lt p (by omega))
        have hih := ih (m + 1) rem' ps' ((acc <<< 64) + p % q)
          (by simp only [List.length_cons] at hlen; omega) hstep.1
        dsimp only at hih
        have hmin : min (k + 1) (rem' + 1) = min k rem' + 1 := Nat.succ_min_succ k rem'
        have hm_eq : m + (min k rem' + 1) = m + 1 + min k rem' := by omega
        refine ⟨by rw [hmin, hih.1]; omega, by rw [hmin, List.drop_succ_cons, hih.2.1],
                by rw [hmin, hm_eq]; exact hih.2.2.1, ?_⟩
        rw [hmin]
        have hdec := hih.2.2.2
        rw [← hm_eq] at hdec
        rw [hdec, hstep.2, add_mul, mul_assoc, ← pow_succ', ZMod.natCast_mod]
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero,
          show min k rem' + 1 - 1 = min k rem' by omega]
        rw [add_assoc]
        congr 1
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro j _
        congr 2; omega)

private lemma buildFInner_sound (q k : Nat) (hq : 2 ≤ q) (hqB : q ≤ B)
    (m rem : Nat) (ps : List Nat) (acc : Nat) (hlen : rem ≤ ps.length) (hacc : Valid m q acc) :
    let res := buildFInner q k rem ps acc
    let step := min k rem
    res.1 = rem - step ∧
    res.2.1 = ps.drop step ∧
    Valid (m + step) q res.2.2 ∧
    decode (m + step) q res.2.2 =
      decode m q acc * X ^ step +
      ∑ j ∈ Finset.range step, C ((ps.getD j 0 : Nat) : ZMod q) * X ^ (step - 1 - j) :=
  buildFInner_sound_cert.down q k hq hqB m rem ps acc hlen hacc

private noncomputable def buildFOuter_sound_cert : PLift (∀ (q k : Nat), 2 ≤ q → q ≤ B →
    ∀ (m rem : Nat) (ps : List Nat) (acc : Nat),
    rem ≤ 20 * k → rem ≤ ps.length → Valid m q acc →
    Valid (m + rem) q (buildFOuter q k rem ps acc) ∧
    decode (m + rem) q (buildFOuter q k rem ps acc) =
      decode m q acc * X ^ rem +
      ∑ j ∈ Finset.range rem, C ((ps.getD j 0 : Nat) : ZMod q) * X ^ (rem - 1 - j)) := chain buildFInner_sound_cert (by
  intro q k hq hqB
  induction k with
  | zero =>
    intro m rem ps acc hrem _ hacc
    have h0 : rem = 0 := by omega
    subst h0
    simp only [buildFOuter, add_zero, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, hacc, and_self]
  | succ k ih =>
    intro m rem ps acc hrem hlen hacc
    simp only [buildFOuter]
    by_cases h0 : rem = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true, add_zero, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, hacc, and_self]
    · have hne : (rem == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ite_false]
      have hin := buildFInner_sound q 20 hq hqB m rem ps acc hlen hacc
      dsimp only at hin
      set step := min 20 rem
      cases hres : buildFInner q 20 rem ps acc with
      | mk rem' rest =>
        cases rest with
        | mk ps' acc' =>
          simp only [hres, force_eq] at hin ⊢
          obtain ⟨hrem', hps', hacc'_v, hacc'_d⟩ := hin
          have hrem'_le : rem' ≤ 20 * k := by omega
          have hps'_len : rem' ≤ ps'.length := by rw [hps', List.length_drop]; omega
          have hih := ih (m + step) rem' ps' acc' hrem'_le hps'_len hacc'_v
          have hm_eq : m + step + rem' = m + rem := by omega
          rw [hm_eq] at hih
          refine ⟨hih.1, ?_⟩
          rw [hih.2, hacc'_d, add_mul, mul_assoc, ← pow_add, show step + rem' = rem by omega, add_assoc]
          congr 1
          rw [show rem = step + rem' by omega, Finset.sum_range_add, Finset.sum_mul]
          congr 1
          · apply Finset.sum_congr rfl; intro j hj
            have hj' := Finset.mem_range.mp hj
            rw [mul_assoc, ← pow_add]
            congr 2; omega
          · apply Finset.sum_congr rfl; intro j hj
            have hj' := Finset.mem_range.mp hj
            have hgetD : ps'.getD j 0 = ps.getD (step + j) 0 := by
              rw [hps', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
            rw [hgetD]
            congr 2; omega)

private lemma buildFOuter_sound (q k : Nat) (hq : 2 ≤ q) (hqB : q ≤ B)
    (m rem : Nat) (ps : List Nat) (acc : Nat) (hrem : rem ≤ 20 * k) (hlen : rem ≤ ps.length) (hacc : Valid m q acc) :
    Valid (m + rem) q (buildFOuter q k rem ps acc) ∧
    decode (m + rem) q (buildFOuter q k rem ps acc) =
      decode m q acc * X ^ rem +
      ∑ j ∈ Finset.range rem, C ((ps.getD j 0 : Nat) : ZMod q) * X ^ (rem - 1 - j) :=
  buildFOuter_sound_cert.down q k hq hqB m rem ps acc hrem hlen hacc

private lemma buildF_sound {d q : Nat} (hd1 : 1 ≤ d) (hd399 : d ≤ 399) (hq : 2 ≤ q) (hq16 : q < 20000) :
    Valid (d + 1) q (buildF d q) ∧
    decode (d + 1) q (buildF d q) = OMA.S_oeis_a385676.sigmaPoly (d + 1) q := by
  have h1 := valid_one (n := 1) (q := q) (le_refl 1) hq
  have hout := buildFOuter_sound q 25 hq (by dsimp only [B]; omega) 1 d sigmaTail399 1 (by omega)
    (by rw [sigmaTail399_length]; exact hd399) h1
  have h1d : 1 + d = d + 1 := by omega
  rw [h1d, decode_one (le_refl 1), one_mul] at hout
  refine ⟨hout.1, ?_⟩
  change decode (d + 1) q (buildFOuter q 25 d sigmaTail399 1) = _
  rw [hout.2]
  unfold OMA.S_oeis_a385676.sigmaPoly
  have hsplit : Finset.Icc 1 (d + 1) = insert 1 (Finset.Icc 2 (d + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by rw [ArithmeticFunction.sigma_apply]; decide
  rw [hs1, Nat.cast_one, map_one, one_mul, show d + 1 - 1 = d by omega]
  congr 1
  rw [show Finset.Icc 2 (d + 1) = Finset.image (· + 2) (Finset.range d) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h2k, hkd⟩; exact ⟨k - 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega]
  rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
  apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  have hgd : sigmaTail399.getD j 0 = sigmaTail399[j]'(by rw [sigmaTail399_length]; omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [sigmaTail399_length]; omega)]
    rfl
  have hdj : d + 1 - (j + 2) = d - 1 - j := by omega
  rw [hdj, sigmaTail399_spec j (by omega), hgd]

private lemma sigmaPoly_natDegree {d q : Nat} [Fact q.Prime] (hd : 1 ≤ d) :
    (OMA.S_oeis_a385676.sigmaPoly (d + 1) q).natDegree = d := by
  unfold OMA.S_oeis_a385676.sigmaPoly
  have hsplit : Finset.Icc 1 (d + 1) = insert 1 (Finset.Icc 2 (d + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by rw [ArithmeticFunction.sigma_apply]; decide
  rw [hs1, Nat.cast_one, map_one, one_mul, show d + 1 - 1 = d by omega]
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow d
  · rw [natDegree_X_pow]
    calc (∑ k ∈ Finset.Icc 2 (d + 1), C ((ArithmeticFunction.sigma 1 k : Nat) : ZMod q) * X ^ (d + 1 - k)).natDegree
        ≤ d - 1 := by
          apply natDegree_sum_le_of_forall_le
          intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
      _ < d := by omega

private noncomputable def mul_lanes_decomp_cert : PLift (∀ {n1 n2 M1 M2 q a b : Nat},
    Valid n1 M1 a → Valid n2 M2 b → n1 * M1 * M2 + 1 ≤ B →
    let e : Nat → Nat := fun k =>
      ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2, if i + j = k then lane a i * lane b j else 0
    (∀ k, e k ≤ n1 * M1 * M2) ∧
    Valid (n1 + n2) (n1 * M1 * M2 + 1) (a * b) ∧
    decode (n1 + n2) q (a * b) = decode n1 q a * decode n2 q b) := chain buildFOuter_sound_cert (by
  intro n1 n2 M1 M2 q a b ha hb hB e
  have he_le : ∀ k, e k ≤ n1 * M1 * M2 := by
    intro k
    dsimp only [e]
    calc ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2, (if i + j = k then lane a i * lane b j else 0)
        ≤ ∑ i ∈ Finset.range n1, (M1 * M2) := by
          apply Finset.sum_le_sum; intro i _
          by_cases hk : i ≤ k ∧ k - i < n2
          · rw [Finset.sum_eq_single (k - i)]
            · rw [if_pos (by omega)]
              exact Nat.mul_le_mul (le_of_lt (ha.2 i)) (le_of_lt (hb.2 (k - i)))
            · intro j _ hne; rw [if_neg (by omega)]
            · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hk.2)
          · have h0 : ∀ j ∈ Finset.range n2, (if i + j = k then lane a i * lane b j else 0) = 0 := by
              intro j hj; rw [if_neg]; intro heq
              have := Finset.mem_range.mp hj; omega
            rw [Finset.sum_eq_zero h0]; exact Nat.zero_le _
      _ = n1 * (M1 * M2) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = n1 * M1 * M2 := (Nat.mul_assoc _ _ _).symm
  have hmul_nat : a * b = ∑ k ∈ Finset.range (n1 + n2), e k * B ^ k := by
    conv_lhs => rw [eq_sum_lanes ha.1, eq_sum_lanes hb.1]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hrhs : ∑ k ∈ Finset.range (n1 + n2), e k * B ^ k =
        ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2,
          ∑ k ∈ Finset.range (n1 + n2), (if i + j = k then lane a i * lane b j * B ^ k else 0) := by
      dsimp only [e]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    rw [hrhs]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    have hij : i + j < n1 + n2 := by
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_eq_single (i + j)]
    · rw [if_pos rfl, pow_add]; ac_rfl
    · intro k _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hij)
  have heB : ∀ k < n1 + n2, e k < B := fun k _ => lt_of_le_of_lt (he_le k) (by omega)
  have hvalid : Valid (n1 + n2) (n1 * M1 * M2 + 1) (a * b) := by
    rw [hmul_nat]
    exact valid_of_sum hB (fun k _ => by have := he_le k; omega) (by omega)
  have hmul_poly : decode (n1 + n2) q (a * b) = decode n1 q a * decode n2 q b := by
    simp only [decode]
    have hlhs : ∑ k ∈ Finset.range (n1 + n2), C ((lane (a * b) k : Nat) : ZMod q) * X ^ k =
        ∑ k ∈ Finset.range (n1 + n2), C ((e k : Nat) : ZMod q) * X ^ k := by
      apply Finset.sum_congr rfl; intro k hk
      rw [hmul_nat, lane_sum heB, if_pos (Finset.mem_range.mp hk)]
    rw [hlhs, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hlhs2 : ∑ k ∈ Finset.range (n1 + n2), C ((e k : Nat) : ZMod q) * X ^ k =
        ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2,
          ∑ k ∈ Finset.range (n1 + n2),
            (if i + j = k then C ((lane a i : Nat) : ZMod q) * C ((lane b j : Nat) : ZMod q) * X ^ k else 0) := by
      dsimp only [e]
      have hcast : ∀ k, C ((∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2,
          if i + j = k then lane a i * lane b j else 0 : Nat) : ZMod q) * X ^ k =
          ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2,
            if i + j = k then C ((lane a i : Nat) : ZMod q) * C ((lane b j : Nat) : ZMod q) * X ^ k else 0 := by
        intro k
        rw [Nat.cast_sum, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Nat.cast_sum, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        split_ifs
        · simp only [Nat.cast_mul, map_mul]
        · simp only [Nat.cast_zero, map_zero, zero_mul]
      simp_rw [hcast]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    rw [hlhs2]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    have hij : i + j < n1 + n2 := by
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_eq_single (i + j)]
    · rw [if_pos rfl, pow_add]; ac_rfl
    · intro k _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hij)
  exact ⟨he_le, hvalid, hmul_poly⟩)

private lemma mul_lanes_decomp {n1 n2 M1 M2 q a b : Nat}
    (ha : Valid n1 M1 a) (hb : Valid n2 M2 b) (hB : n1 * M1 * M2 + 1 ≤ B) :
    Valid (n1 + n2) (n1 * M1 * M2 + 1) (a * b) ∧
    decode (n1 + n2) q (a * b) = decode n1 q a * decode n2 q b :=
  let h := mul_lanes_decomp_cert.down ha hb hB
  ⟨h.2.1, h.2.2⟩

private lemma mkCtx_FG_valid {n q : Nat} (hn1 : 1 ≤ n) (hn399 : n ≤ 399)
    (hq : 2 ≤ q) (hq16 : q < 20000) :
    let ctx := mkCtx n q
    Valid (n + 1) q ctx.F ∧ Valid (n + 1) q ctx.G ∧
    decode (n + 1) q ctx.F = OMA.S_oeis_a385676.sigmaPoly (n + 1) q := by
  intro ctx
  have hF := buildF_sound hn1 hn399 hq hq16
  have hG0 : Valid (n + 1) 32768 (Nat.land (buildG n q (H / q) (buildF n q)) (32767 * mkOnes (n + 1))) :=
    land_mask15_valid
  have hG := swarModExact_sound hq (by dsimp only [H]; omega)
    (valid_mono hG0 (by dsimp only [H]; omega))
    (fun i => by
      have h1 : lane (Nat.land (buildG n q (H / q) (buildF n q)) (32767 * mkOnes (n + 1))) i < 32768 := hG0.2 i
      have h2 : H / q ≤ H := Nat.div_le_self H q
      have h3 : 32768 * H < B := by decide
      calc lane _ i * (H / q) ≤ 32768 * H := Nat.mul_le_mul (le_of_lt h1) h2
        _ < B := h3)
  exact ⟨hF.1, hG.1, hF.2⟩

private noncomputable def mulMod_sound_cert : PLift (∀ {n q a b r : Nat},
    2 ≤ n → n ≤ 399 → 2 ≤ q → q < 20000 →
    Valid n q a → Valid n q b →
    let ctx := mkCtx n q
    mulMod ctx a b = some r →
    Valid n q r ∧
    decode (n + 1) q ctx.F ∣ (decode n q a * decode n q b - decode n q r)) := chain mul_lanes_decomp_cert (by
  intro n q a b r hn hn399 hq hq16 ha hb ctx hmul
  obtain ⟨hF_v, hG_v, _⟩ := mkCtx_FG_valid (by omega) hn399 hq hq16
  have hnqq := nqq_le (show n ≤ 400 by omega) hq16
  have h1 : n * q * q + 1 ≤ B := by dsimp only [B]; omega
  obtain ⟨hab_v, hab_d⟩ := mul_lanes_decomp (q := q) ha hb h1
  simp only [mulMod, force_eq] at hmul
  set h := a * b
  have hpowN : 2 ^ (64 * n) = B ^ n := by rw [B_eq_pow, ← pow_mul]
  have hHi_raw_eq : h >>> ctx.shN = h / B ^ n := by
    change h >>> (64 * n) = h / B ^ n
    rw [Nat.shiftRight_eq_div_pow, hpowN]
  have hHi_raw_v : Valid n (n * q * q + 1) (h >>> ctx.shN) := by
    rw [hHi_raw_eq]
    refine ⟨?_, fun i => ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos B_pos), ← pow_add]
      exact hab_v.1
    · simp only [lane, Nat.div_div_eq_div_mul, ← pow_add]
      exact hab_v.2 (n + i)
  have hM1_1300 : n * q * q + 1 ≤ 1300 * q * q + 1 := by
    have : n * q * q = n * (q * q) := by ac_rfl
    have : 1300 * q * q = 1300 * (q * q) := by ac_rfl
    have := Nat.mul_le_mul_right (q * q) (show n ≤ 1300 by omega)
    omega
  have hHi_v : Valid n (2 * q) (swarModLazy ctx.q ctx.mu ctx.mask25N (h >>> ctx.shN)) :=
    (swarModLazy_sound hq (valid_mono hHi_raw_v (by dsimp only [H]; omega))
      (fun i => lane_mul_mu_lt_B hq (hHi_raw_v.2 i) hM1_1300 hq16)).1
  set hHi := swarModLazy ctx.q ctx.mu ctx.mask25N (h >>> ctx.shN)
  have h2nqq : n * (2 * q) * q = 2 * (n * q * q) := by ac_rfl
  obtain ⟨hHiG_v, _⟩ := mul_lanes_decomp (q := q) hHi_v hG_v (by rw [h2nqq]; dsimp only [B]; omega)
  set qRaw := Nat.land ((hHi * ctx.G) >>> ctx.shN) ctx.maskN
  have hqRaw_eq : qRaw = ((hHi * ctx.G) / B ^ n) % B ^ n := by
    dsimp only [qRaw]
    change Nat.land ((hHi * ctx.G) >>> (64 * n)) ((1 <<< (64 * n)) - 1) = _
    rw [land_eq_and, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
        Nat.and_two_pow_sub_one_eq_mod, hpowN]
  have hqRaw_v : Valid n (n * (2 * q) * q + 1) qRaw := by
    rw [hqRaw_eq]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos B_pos), fun i => ?_⟩
    by_cases hi : i < n
    · have hdiv : (((hHi * ctx.G) / B ^ n) % B ^ n) / B ^ i =
          (((hHi * ctx.G) / B ^ n) / B ^ i) % B ^ (n - i) := by
        have hpow : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
        rw [hpow, Nat.mod_mul_right_div_self]
      have hB_dvd : B ∣ B ^ (n - i) := dvd_pow_self B (by omega)
      simp only [lane, hdiv, Nat.mod_mod_of_dvd _ hB_dvd, Nat.div_div_eq_div_mul, ← pow_add]
      exact hHiG_v.2 (n + i)
    · rw [lane_eq_zero_of_lt (Nat.mod_lt _ (Nat.pow_pos B_pos)) (Nat.le_of_not_lt hi)]
      omega
  have hM2_1300 : n * (2 * q) * q + 1 ≤ 1300 * q * q + 1 := by
    have : n * (2 * q) * q = (2 * n) * (q * q) := by ac_rfl
    have : 1300 * q * q = 1300 * (q * q) := by ac_rfl
    have := Nat.mul_le_mul_right (q * q) (show 2 * n ≤ 1300 by omega)
    omega
  have hquo_v : Valid n (2 * q) (swarModLazy ctx.q ctx.mu ctx.mask25N qRaw) :=
    (swarModLazy_sound hq (valid_mono hqRaw_v (by rw [h2nqq]; dsimp only [H]; omega))
      (fun i => lane_mul_mu_lt_B hq (hqRaw_v.2 i) hM2_1300 hq16)).1
  set quo := swarModLazy ctx.q ctx.mu ctx.mask25N qRaw
  obtain ⟨hqF_v, hqF_d⟩ := mul_lanes_decomp (q := q) hquo_v hF_v (by rw [h2nqq]; dsimp only [B]; omega)
  have hqF_len : n + (n + 1) = 2 * n + 1 := by omega
  rw [hqF_len] at hqF_v hqF_d
  have hqF_le_pad : ∀ i, lane (quo * ctx.F) i ≤ 2 * n * q * q := fun i => by
    have hlt : lane (quo * ctx.F) i < n * (2 * q) * q + 1 := hqF_v.2 i
    have : n * (2 * q) * q = 2 * n * q * q := by ac_rfl
    omega
  have hpad_c : 2 * n * q * q = 2 * (n * q * q) := by ac_rfl
  have hones2_v : Valid (2 * n + 1) 2 ctx.ones2N1 :=
    ⟨mkOnes_lt (2 * n + 1), fun i => by change lane (mkOnes (2 * n + 1)) i < 2; rw [lane_mkOnes]; split_ifs <;> omega⟩
  have hpad_mul := lane_mul_scalar (c := 2 * n * q * q) hones2_v (fun i => by
    change 2 * n * q * q * lane (mkOnes (2 * n + 1)) i < B
    rw [lane_mkOnes]; split_ifs <;> (rw [hpad_c]; dsimp only [B]; omega))
  have hpad_lane : ∀ i, lane ctx.pad2N1 i = if i < 2 * n + 1 then 2 * n * q * q else 0 := fun i => by
    change lane ((2 * n * q * q) * ctx.ones2N1) i = _
    rw [hpad_mul.2]
    change 2 * n * q * q * lane (mkOnes (2 * n + 1)) i = _
    rw [lane_mkOnes]; split_ifs <;> simp only [mul_one, mul_zero]
  have hpad_v : Valid (2 * n + 1) (2 * n * q * q + 1) ctx.pad2N1 :=
    ⟨hpad_mul.1, fun i => by rw [hpad_lane]; split_ifs <;> omega⟩
  have hab_v' : Valid (2 * n + 1) (n * q * q + 1) h :=
    valid_le_len hab_v (by omega)
  have hadd := lane_add_of_valid hab_v' hpad_v (by rw [hpad_c]; dsimp only [B]; omega)
  have hqF_le_hp : ∀ i, lane (quo * ctx.F) i ≤ lane (h + ctx.pad2N1) i := fun i => by
    rw [hadd.2, hpad_lane]
    by_cases hi : i < 2 * n + 1
    · rw [if_pos hi]; have := hqF_le_pad i; omega
    · rw [lane_eq_zero_of_lt hqF_v.1 (Nat.le_of_not_lt hi)]; exact Nat.zero_le _
  have hsub := lane_sub_of_valid (valid_mono hadd.1 (by rw [hpad_c]; dsimp only [B]; omega))
    (valid_mono hqF_v (by rw [h2nqq]; dsimp only [B]; omega)) hqF_le_hp
  set diff := h + ctx.pad2N1 - quo * ctx.F
  have hdiff_v : Valid (2 * n + 1) (3 * n * q * q + 1) diff := by
    refine ⟨hsub.1.1, fun i => ?_⟩
    rw [hsub.2, hadd.2, hpad_lane]
    have := hab_v'.2 i
    have h3 : 3 * n * q * q = 3 * (n * q * q) := by ac_rfl
    split_ifs <;> omega
  have h3_H : 3 * n * q * q + 1 ≤ H := by
    have : 3 * n * q * q = 3 * (n * q * q) := by ac_rfl
    dsimp only [H]; omega
  have h3_1300 : 3 * n * q * q + 1 ≤ 1300 * q * q + 1 := by
    have : 3 * n * q * q = (3 * n) * (q * q) := by ac_rfl
    have : 1300 * q * q = 1300 * (q * q) := by ac_rfl
    have := Nat.mul_le_mul_right (q * q) (show 3 * n ≤ 1300 by omega)
    omega
  have hr_swar := swarModExact_sound hq (by dsimp only [H]; omega)
    (valid_mono hdiff_v h3_H) (fun i => lane_mul_mu_lt_B hq (hdiff_v.2 i) h3_1300 hq16)
  set r0 := swarModExact ctx.q ctx.mu ctx.mask25_2N1 ctx.ones2N1 ctx.hqOnes2N1 diff
  by_cases hr_hi : (r0 >>> ctx.shN == 0) = true
  · simp only [hr_hi, ite_true, Option.some.injEq] at hmul
    subst hmul
    have hr0_lt : r0 < B ^ n := by
      have hdiv0 : r0 / B ^ n = 0 := by
        rw [beq_iff_eq] at hr_hi
        change r0 >>> (64 * n) = 0 at hr_hi
        rwa [Nat.shiftRight_eq_div_pow, hpowN] at hr_hi
      rcases (Nat.div_eq_zero_iff).mp hdiv0 with h0 | hlt
      · exact absurd h0 (ne_of_gt (Nat.pow_pos B_pos))
      · exact hlt
    refine ⟨⟨hr0_lt, hr_swar.1.2⟩, ?_⟩
    have hpad_dec : decode (2 * n + 1) q ctx.pad2N1 = 0 := by
      simp only [decode]
      apply Finset.sum_eq_zero; intro i hi
      rw [hpad_lane, if_pos (Finset.mem_range.mp hi)]
      have hmulq : ((2 * n * q * q : Nat) : ZMod q) = 0 := by
        rw [show 2 * n * q * q = (2 * n * q) * q by ac_rfl, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [hmulq, map_zero, zero_mul]
    have hr0_mod : ∀ i, lane r0 i = lane diff i % q := hr_swar.2
    have hr0_dec : decode n q r0 = decode n q a * decode n q b - decode n q quo * decode (n + 1) q ctx.F := by
      rw [← decode_eq_of_lt hr0_lt (by omega : n ≤ 2 * n + 1),
          decode_mod_eq (fun i _ => hr0_mod i),
          decode_sub (fun i _ => hqF_le_hp i) (fun i _ => hsub.2 i),
          decode_add (fun i _ => hadd.2 i), hpad_dec, add_zero, hqF_d,
          decode_eq_of_lt hab_v.1 (by omega : n + n ≤ 2 * n + 1), hab_d]
    refine ⟨decode n q quo, ?_⟩
    rw [hr0_dec, sub_sub_cancel, mul_comm]
  · simp only [hr_hi, ite_false, reduceCtorEq] at hmul)

private lemma mulMod_sound {n q a b r : Nat}
    (hn : 2 ≤ n) (hn399 : n ≤ 399) (hq : 2 ≤ q) (hq16 : q < 20000)
    (ha : Valid n q a) (hb : Valid n q b)
    (hmul : mulMod (mkCtx n q) a b = some r) :
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q a * decode n q b - decode n q r) :=
  mulMod_sound_cert.down hn hn399 hq hq16 ha hb hmul

-- ============================================================
-- Soundness of powMod, mkFrobOp, evalFrob, frobTable, applyFrob, prodDiffs
-- ============================================================

private lemma dvd_sub_trans {R : Type*} [CommRing R] {f a b c : R}
    (h1 : f ∣ a - b) (h2 : f ∣ b - c) : f ∣ a - c := by
  rw [← sub_add_sub_cancel a b c]; exact dvd_add h1 h2

private lemma dvd_sub_mul {R : Type*} [CommRing R] {f a₁ a₂ b₁ b₂ : R}
    (ha : f ∣ a₁ - a₂) (hb : f ∣ b₁ - b₂) : f ∣ a₁ * b₁ - a₂ * b₂ := by
  have : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

private lemma dvd_sub_pow {R : Type*} [CommRing R] {f a b : R} (h : f ∣ a - b) (k : Nat) :
    f ∣ a ^ k - b ^ k := by
  induction k with
  | zero => simp only [pow_zero, sub_self, dvd_zero]
  | succ k ih => rw [pow_succ, pow_succ]; exact dvd_sub_mul ih h

private noncomputable def powModGo_sound_cert : PLift (∀ {n q : Nat},
    2 ≤ n → n ≤ 399 → 2 ≤ q → q < 20000 →
    ∀ (fuel b e acc r : Nat), e < 2 ^ fuel →
    Valid n q b → Valid n q acc →
    powModGo (mkCtx n q) fuel b e acc = some r →
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc * (decode n q b) ^ e - decode n q r)) := chain mulMod_sound_cert (by
  intro n q hn hn399 hq hq16 fuel b e acc r he hb hacc hpow
  set ctx := mkCtx n q
  induction fuel generalizing b e acc r with
  | zero =>
    have he0 : e = 0 := by simp only [pow_zero] at he; omega
    subst he0
    simp only [powModGo, Option.some.injEq] at hpow
    subst hpow
    simp only [pow_zero, mul_one, sub_self, dvd_zero, hacc, and_self]
  | succ fuel ih =>
    simp only [powModGo] at hpow
    by_cases he0 : e = 0
    · subst he0
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hpow
      subst hpow
      simp only [pow_zero, mul_one, sub_self, dvd_zero, hacc, and_self]
    · have hbe : (e == 0) = false := beq_false_of_ne he0
      simp only [hbe, Bool.false_eq_true, ite_false] at hpow
      cases hna : (if e % 2 == 1 then mulMod ctx acc b else some acc) with
      | none => simp only [hna, reduceCtorEq] at hpow
      | some acc' =>
        simp only [hna] at hpow
        have hacc' : Valid n q acc' ∧
            decode (n + 1) q ctx.F ∣ (decode n q acc * (decode n q b) ^ (e % 2) - decode n q acc') := by
          by_cases hodd : e % 2 = 1
          · simp only [hodd, beq_self_eq_true, ite_true] at hna
            rw [hodd, pow_one]
            exact mulMod_sound hn hn399 hq hq16 hacc hb hna
          · have heven : e % 2 = 0 := by omega
            simp only [heven, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true,
              ite_false, Option.some.injEq] at hna
            subst hna
            simp only [heven, pow_zero, mul_one, sub_self, dvd_zero, hacc, and_self]
        by_cases he'0 : e / 2 = 0
        · simp only [he'0, beq_self_eq_true, ite_true, Option.some.injEq] at hpow
          subst hpow
          have he1 : e = e % 2 := by omega
          rw [he1]; exact hacc'
        · have hbe' : (e / 2 == 0) = false := beq_false_of_ne he'0
          simp only [hbe', Bool.false_eq_true, ite_false] at hpow
          cases hb' : mulMod ctx b b with
          | none => simp only [hb', reduceCtorEq] at hpow
          | some b' =>
            simp only [hb'] at hpow
            obtain ⟨hb'_v, hb'_d⟩ := mulMod_sound hn hn399 hq hq16 hb hb hb'
            have he'_lt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
            obtain ⟨hres_v, hres_d⟩ := ih b' (e / 2) acc' r he'_lt hb'_v hacc'.1 hpow
            refine ⟨hres_v, ?_⟩
            have hstep1 : decode (n + 1) q ctx.F ∣ (decode n q acc * (decode n q b) ^ e -
                decode n q acc' * (decode n q b') ^ (e / 2)) := by
              have hexp : (decode n q b) ^ e =
                  (decode n q b) ^ (e % 2) * ((decode n q b) * (decode n q b)) ^ (e / 2) := by
                rw [← sq, ← pow_mul, ← pow_add]; congr 1; omega
              rw [hexp, ← mul_assoc]
              exact dvd_sub_mul hacc'.2 (dvd_sub_pow hb'_d (e / 2))
            exact dvd_sub_trans hstep1 hres_d)

private lemma powModGo_sound {n q : Nat}
    (hn : 2 ≤ n) (hn399 : n ≤ 399) (hq : 2 ≤ q) (hq16 : q < 20000)
    (fuel b e acc r : Nat) (he : e < 2 ^ fuel)
    (hb : Valid n q b) (hacc : Valid n q acc)
    (hpow : powModGo (mkCtx n q) fuel b e acc = some r) :
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc * (decode n q b) ^ e - decode n q r) :=
  powModGo_sound_cert.down hn hn399 hq hq16 fuel b e acc r he hb hacc hpow

private noncomputable def mkBabyGo_sound_cert : PLift (∀ {n q : Nat},
    2 ≤ n → n ≤ 399 → 2 ≤ q → q < 20000 →
    ∀ (h : Nat) (Hpoly : (ZMod q)[X]),
    Valid n q h → decode (n + 1) q (mkCtx n q).F ∣ (decode n q h - Hpoly) →
    ∀ (k cur : Nat) (rev : List Nat) (start : Nat) (res : List Nat × Nat),
    Valid n q cur → decode (n + 1) q (mkCtx n q).F ∣ (decode n q cur - Hpoly ^ start) →
    rev.length + 1 = start →
    (∀ j (hj : j < rev.length),
      Valid n q (rev.reverse[j]'(by rw [List.length_reverse]; exact hj)) ∧
      decode (n + 1) q (mkCtx n q).F ∣ (decode n q (rev.reverse[j]'(by rw [List.length_reverse]; exact hj)) - Hpoly ^ (j + 1))) →
    mkBabyGo (mkCtx n q) h k cur rev = some res →
    res.1.length = rev.length + k ∧
    (∀ j (hj : j < res.1.length),
      Valid n q (res.1[j]'hj) ∧
      decode (n + 1) q (mkCtx n q).F ∣ (decode n q (res.1[j]'hj) - Hpoly ^ (j + 1))) ∧
    Valid n q res.2 ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q res.2 - Hpoly ^ (start + k))) := chain powModGo_sound_cert (by
  intro n q hn hn399 hq hq16 h Hpoly hh_v hh_d k cur rev start res hcur_v hcur_d hrev_len hrev hmk
  induction k generalizing cur rev start res with
  | zero =>
    simp only [mkBabyGo, Option.some.injEq] at hmk
    subst hmk
    simp only [add_zero, List.length_reverse]
    exact ⟨trivial, hrev, hcur_v, hcur_d⟩
  | succ k ih =>
    simp only [mkBabyGo] at hmk
    cases hnxt : mulMod (mkCtx n q) cur h with
    | none => simp only [hnxt, reduceCtorEq] at hmk
    | some nxt =>
      simp only [hnxt] at hmk
      obtain ⟨hnxt_v, hnxt_d⟩ := mulMod_sound hn hn399 hq hq16 hcur_v hh_v hnxt
      have hnxt_pow : decode (n + 1) q (mkCtx n q).F ∣ (decode n q nxt - Hpoly ^ (start + 1)) := by
        have h1 : decode (n + 1) q (mkCtx n q).F ∣ (decode n q cur * decode n q h - Hpoly ^ (start + 1)) := by
          rw [pow_succ]; exact dvd_sub_mul hcur_d hh_d
        have h2 : decode (n + 1) q (mkCtx n q).F ∣ (decode n q nxt - decode n q cur * decode n q h) := by
          have := dvd_neg.mpr hnxt_d; rwa [neg_sub] at this
        exact dvd_sub_trans h2 h1
      have hrev' : ∀ j (hj : j < (cur :: rev).length),
          Valid n q ((cur :: rev).reverse[j]'(by rw [List.length_reverse]; exact hj)) ∧
          decode (n + 1) q (mkCtx n q).F ∣ (decode n q ((cur :: rev).reverse[j]'(by rw [List.length_reverse]; exact hj)) - Hpoly ^ (j + 1)) := by
        intro j hj
        simp only [List.reverse_cons]
        by_cases hlt : j < rev.length
        · have hidx : (rev.reverse ++ [cur])[j]'(by rw [List.length_append, List.length_reverse, List.length_singleton]; exact hj) =
              rev.reverse[j]'(by rw [List.length_reverse]; exact hlt) :=
            List.getElem_append_left (by rw [List.length_reverse]; exact hlt)
          simp_rw [hidx]; exact hrev j hlt
        · have jeq : j = rev.length := by simp only [List.length_cons] at hj; omega
          have hidx : (rev.reverse ++ [cur])[j]'(by rw [List.length_append, List.length_reverse, List.length_singleton]; exact hj) = cur := by
            rw [List.getElem_append_right (by rw [List.length_reverse, jeq])]
            simp only [List.length_reverse, jeq, Nat.sub_self, List.getElem_cons_zero]
          simp_rw [hidx]
          have hst : j + 1 = start := by omega
          rw [hst]; exact ⟨hcur_v, hcur_d⟩
      have hih := ih nxt (cur :: rev) (start + 1) res hnxt_v hnxt_pow
        (by simp only [List.length_cons]; omega) hrev' hmk
      refine ⟨by rw [hih.1, List.length_cons]; omega, hih.2.1, hih.2.2.1,
              by rw [show start + (k + 1) = start + 1 + k by omega]; exact hih.2.2.2⟩)

def ValidFrobOp (n q : Nat) (Hpoly : (ZMod q)[X]) (op : FrobOp) : Prop :=
  Valid n q op.poly ∧
  decode (n + 1) q (mkCtx n q).F ∣ (decode n q op.poly - Hpoly) ∧
  op.baby.length = 24 ∧
  (∀ j (hj : j < op.baby.length),
    Valid n q (op.baby[j]'hj) ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q (op.baby[j]'hj) - Hpoly ^ j)) ∧
  Valid n q op.hm ∧
  decode (n + 1) q (mkCtx n q).F ∣ (decode n q op.hm - Hpoly ^ 24)

private lemma mkFrobOp_sound {n q : Nat}
    (hn : 2 ≤ n) (hn399 : n ≤ 399) (hq : 2 ≤ q) (hq16 : q < 20000)
    (h : Nat) (Hpoly : (ZMod q)[X]) (op : FrobOp)
    (hh_v : Valid n q h) (hh_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q h - Hpoly))
    (hmk : mkFrobOp (mkCtx n q) h = some op) :
    ValidFrobOp n q Hpoly op := by
  simp only [mkFrobOp] at hmk
  cases hbg : mkBabyGo (mkCtx n q) h 23 h [] with
  | none => simp only [hbg, reduceCtorEq] at hmk
  | some res =>
    simp only [hbg, Option.some.injEq] at hmk
    subst hmk
    have h1 := valid_one (n := n) (q := q) (by omega) hq
    have hbaby := mkBabyGo_sound_cert.down hn hn399 hq hq16 h Hpoly hh_v hh_d 23 h [] 1 res
      hh_v (by rw [pow_one]; exact hh_d) rfl
      (fun j hj => by simp only [List.length_nil] at hj; omega) hbg
    refine ⟨hh_v, hh_d, by simp only [List.length_cons, hbaby.1, List.length_nil], ?_, hbaby.2.2.1, hbaby.2.2.2⟩
    intro j hj
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, pow_zero]
      rw [decode_one (by omega)]
      exact ⟨h1, by rw [sub_self]; exact dvd_zero _⟩
    | succ j =>
      simp only [List.getElem_cons_succ]
      exact hbaby.2.1 j (by simp only [List.length_cons] at hj; omega)

private noncomputable def linCombList_sound_cert : PLift (∀ {n q : Nat}, q < 20000 →
    ∀ (Hpoly : (ZMod q)[X]) (hs : List Nat) (off : Nat),
    (∀ j (hj : j < hs.length),
      Valid n q (hs[j]'hj) ∧
      decode (n + 1) q (mkCtx n q).F ∣ (decode n q (hs[j]'hj) - Hpoly ^ (off + j))) →
    ∀ (blk acc M : Nat),
    (∀ j < hs.length, lane blk j < q) →
    Valid n M acc →
    M + hs.length * q * q ≤ B →
    Valid n (M + hs.length * q * q) (linCombList hs blk acc) ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q (linCombList hs blk acc) -
      (decode n q acc + ∑ j ∈ Finset.range hs.length, C ((lane blk j : Nat) : ZMod q) * Hpoly ^ (off + j)))) := chain mkBabyGo_sound_cert (by
  intro n q hq16 Hpoly hs off hhs blk acc M hblk hacc hbound
  induction hs generalizing off blk acc M with
  | nil =>
    simp only [linCombList, List.length_nil, zero_mul, add_zero, Finset.range_zero,
      Finset.sum_empty, sub_self, dvd_zero, hacc, and_self]
  | cons h rest ih =>
    simp only [linCombList]
    by_cases hblk0 : blk = 0
    · subst hblk0
      simp only [beq_self_eq_true, ite_true]
      refine ⟨valid_mono hacc (by omega), ?_⟩
      have hsum0 : ∑ j ∈ Finset.range (h :: rest).length,
          C ((lane 0 j : Nat) : ZMod q) * Hpoly ^ (off + j) = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp only [lane_zero, Nat.cast_zero, map_zero, zero_mul]
      rw [hsum0, add_zero, sub_self]; exact dvd_zero _
    · have hbne : (blk == 0) = false := beq_false_of_ne hblk0
      simp only [hbne, Bool.false_eq_true, ite_false]
      have hc_eq : Nat.land blk mask64 = lane blk 0 := by
        change Nat.land blk (B - 1) = (blk / B ^ 0) % B
        rw [land_eq_and, B_eq_pow, Nat.and_two_pow_sub_one_eq_mod, pow_zero, Nat.div_one, ← B_eq_pow]
      have hblk'_eq : blk >>> 64 = blk / B := by rw [Nat.shiftRight_eq_div_pow, ← B_eq_pow]
      have hlane_blk' : ∀ j, lane (blk >>> 64) j = lane blk (j + 1) := fun j => by
        rw [hblk'_eq, lane, lane, pow_succ', Nat.div_div_eq_div_mul]
      have hh0 := hhs 0 (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_zero, add_zero] at hh0
      have hrest : ∀ j (hj : j < rest.length),
          Valid n q (rest[j]'hj) ∧
          decode (n + 1) q (mkCtx n q).F ∣ (decode n q (rest[j]'hj) - Hpoly ^ ((off + 1) + j)) := by
        intro j hj
        have := hhs (j + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ] at this
        rwa [show off + (j + 1) = (off + 1) + j by omega] at this
      have hc_lt : lane blk 0 < q := hblk 0 (by simp only [List.length_cons]; omega)
      set c := Nat.land blk mask64
      have hc_lt' : c < q := hc_eq ▸ hc_lt
      have hrest_len : (h :: rest).length = rest.length + 1 := rfl
      have hsum_split :
          ∑ j ∈ Finset.range (h :: rest).length, C ((lane blk j : Nat) : ZMod q) * Hpoly ^ (off + j) =
          C ((c : Nat) : ZMod q) * Hpoly ^ off +
          ∑ j ∈ Finset.range rest.length, C ((lane (blk >>> 64) j : Nat) : ZMod q) * Hpoly ^ ((off + 1) + j) := by
        rw [hrest_len, Finset.sum_range_succ']
        simp only [add_zero, hc_eq]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro j _
        rw [hlane_blk', show off + (j + 1) = (off + 1) + j by omega]
      have hstep_len : (h :: rest).length * q * q = rest.length * q * q + q * q := by
        rw [hrest_len, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hch_bound : ∀ i, c * lane h i < q * q := fun i =>
        Nat.mul_lt_mul_of_lt_of_lt hc_lt' (hh0.1.2 i)
      have hch_B : q * q ≤ B := by have := qq_le hq16; dsimp only [B]; omega
      have hch_mul := lane_mul_scalar (c := c) hh0.1 (fun i => lt_of_lt_of_le (hch_bound i) hch_B)
      have hch_valid : Valid n (q * q) (c * h) := ⟨hch_mul.1, fun i => by rw [hch_mul.2]; exact hch_bound i⟩
      have hadd := lane_add_of_valid hacc hch_valid (by rw [hstep_len] at hbound; omega)
      have hih := ih (off + 1) hrest (blk >>> 64) (acc + c * h) (M + q * q)
        (fun j hj => by rw [hlane_blk']; exact hblk (j + 1) (by simp only [List.length_cons]; omega))
        hadd.1 (by rw [hstep_len] at hbound; omega)
      refine ⟨valid_mono hih.1 (by rw [hstep_len]; omega), ?_⟩
      rw [hsum_split]
      have hstep : decode (n + 1) q (mkCtx n q).F ∣
          (decode n q (acc + c * h) - (decode n q acc + C (c : ZMod q) * Hpoly ^ off)) := by
        rw [decode_add (fun i _ => hadd.2 i), decode_mul_scalar (fun i _ => hch_mul.2 i)]
        have : decode n q acc + C (c : ZMod q) * decode n q h -
            (decode n q acc + C (c : ZMod q) * Hpoly ^ off) =
            C (c : ZMod q) * (decode n q h - Hpoly ^ off) := by
          rw [add_sub_add_left_eq_sub, mul_sub]
        rw [this]; exact dvd_mul_of_dvd_right hh0.2 _
      have hstep2 : decode (n + 1) q (mkCtx n q).F ∣
          ((decode n q (acc + c * h) +
            ∑ j ∈ Finset.range rest.length, C ((lane (blk >>> 64) j : Nat) : ZMod q) * Hpoly ^ ((off + 1) + j)) -
           (decode n q acc + (C (c : ZMod q) * Hpoly ^ off +
            ∑ j ∈ Finset.range rest.length, C ((lane (blk >>> 64) j : Nat) : ZMod q) * Hpoly ^ ((off + 1) + j)))) := by
        have : (decode n q (acc + c * h) +
            ∑ j ∈ Finset.range rest.length, C ((lane (blk >>> 64) j : Nat) : ZMod q) * Hpoly ^ ((off + 1) + j)) -
           (decode n q acc + (C (c : ZMod q) * Hpoly ^ off +
            ∑ j ∈ Finset.range rest.length, C ((lane (blk >>> 64) j : Nat) : ZMod q) * Hpoly ^ ((off + 1) + j))) =
            decode n q (acc + c * h) - (decode n q acc + C (c : ZMod q) * Hpoly ^ off) := by
          rw [← add_assoc, add_sub_add_right_eq_sub]
        rw [this]; exact hstep
      exact dvd_sub_trans hih.2 hstep2)

private noncomputable def evalBlocksGo_sound_cert : PLift (∀ {n q : Nat},
    2 ≤ n → n ≤ 399 → 2 ≤ q → q < 20000 →
    ∀ (Hpoly : (ZMod q)[X]) (op : FrobOp), ValidFrobOp n q Hpoly op →
    ∀ (g idx acc r : Nat) (P : (ZMod q)[X]),
    Valid n q g → Valid n q acc → decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc - P) →
    evalBlocksGo (mkCtx n q) op.baby op.hm g idx acc = some r →
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q r -
      (P * Hpoly ^ (24 * idx) +
       ∑ k ∈ Finset.range (24 * idx), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k))) := chain linCombList_sound_cert (by
  intro n q hn hn399 hq hq16 Hpoly op hop g idx acc r P hg hacc hP hev
  set ctx := mkCtx n q
  have hqq := qq_le hq16
  induction idx generalizing acc r P with
  | zero =>
    simp only [evalBlocksGo, Option.some.injEq] at hev
    subst hev
    simp only [mul_zero, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero, hacc, hP, and_self]
  | succ idx ih =>
    simp only [evalBlocksGo, force_eq] at hev
    set blk := Nat.land (g >>> (1536 * idx)) mask1536
    have hblk_lane : ∀ j < 24, lane blk j = lane g (24 * idx + j) := by
      intro j hj
      have hblk_eq : blk = (g / B ^ (24 * idx)) % B ^ 24 := by
        dsimp only [blk]; unfold mask1536
        rw [land_eq_and, and_B_pow_sub_one, Nat.shiftRight_eq_div_pow]
        have h1 : 2 ^ (1536 * idx) = B ^ (24 * idx) := by rw [B_eq_pow, ← pow_mul]; congr 1; omega
        rw [h1]
      rw [hblk_eq, lane, lane, pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv : ((g / B ^ (24 * idx)) % B ^ 24) / B ^ j =
          ((g / B ^ (24 * idx)) / B ^ j) % B ^ (24 - j) := by
        have hpow : B ^ 24 = B ^ j * B ^ (24 - j) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
        rw [hpow, Nat.mod_mul_right_div_self]
      rw [hdiv]
      exact Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))
    have hbaby_len : op.baby.length = 24 := hop.2.2.1
    have h0_valid : Valid n 1 0 := ⟨Nat.pow_pos B_pos, fun i => by rw [lane_zero]; omega⟩
    have h24qq : 24 * q * q = 24 * (q * q) := by ac_rfl
    have hlo := linCombList_sound_cert.down hq16 Hpoly op.baby 0
      (fun j hj => by simp only [zero_add]; exact hop.2.2.2.1 j hj)
      blk 0 1
      (fun j hj => by rw [hblk_lane j (hbaby_len ▸ hj)]; exact hg.2 _)
      h0_valid (by rw [hbaby_len, h24qq]; dsimp only [B]; omega)
    set lo := linCombList op.baby blk 0
    have hlo_poly : decode (n + 1) q ctx.F ∣ (decode n q lo -
        ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
      have h := hlo.2
      rw [decode_zero, zero_add, hbaby_len] at h
      have hsum : ∑ j ∈ Finset.range 24, C ((lane blk j : Nat) : ZMod q) * Hpoly ^ (0 + j) =
          ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j := by
        apply Finset.sum_congr rfl; intro j hj
        rw [zero_add, hblk_lane j (Finset.mem_range.mp hj)]
      rwa [hsum] at h
    set P' := P * Hpoly ^ 24 +
        ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j
    have hcombine :
        P' * Hpoly ^ (24 * idx) +
          ∑ k ∈ Finset.range (24 * idx), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k =
        P * Hpoly ^ (24 * (idx + 1)) +
          ∑ k ∈ Finset.range (24 * (idx + 1)), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k := by
      dsimp only [P']
      rw [add_mul, mul_assoc, ← pow_add, show 24 + 24 * idx = 24 * (idx + 1) by omega]
      rw [show 24 * (idx + 1) = 24 * idx + 24 by omega, Finset.sum_range_add, Finset.sum_mul]
      have hsum_eq :
          ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j * Hpoly ^ (24 * idx) =
          ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ (24 * idx + j) := by
        apply Finset.sum_congr rfl; intro j _
        rw [mul_assoc, ← pow_add, add_comm j]
      rw [hsum_eq]; ac_rfl
    by_cases hacc0 : acc = 0
    · simp only [hacc0, beq_self_eq_true, ite_true] at hev
      have hP0 : decode (n + 1) q ctx.F ∣ P := by
        rw [hacc0, decode_zero, zero_sub, dvd_neg] at hP; exact hP
      by_cases hlo0 : lo = 0
      · simp only [hlo0, beq_self_eq_true, ite_true] at hev
        have hP'_dvd : decode (n + 1) q ctx.F ∣ (decode n q 0 - P') := by
          rw [decode_zero]
          have h1 : decode (n + 1) q ctx.F ∣ (0 - ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
            rw [hlo0, decode_zero] at hlo_poly; exact hlo_poly
          have h2 : decode (n + 1) q ctx.F ∣ (0 - P * Hpoly ^ 24) := by
            rw [zero_sub, dvd_neg]; exact dvd_mul_of_dvd_left hP0 _
          have : 0 - P' = (0 - P * Hpoly ^ 24) +
              (0 - ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
            dsimp only [P']; rw [zero_sub, zero_sub, zero_sub, neg_add]
          rw [this]; exact dvd_add h2 h1
        have h0q : Valid n q 0 := ⟨Nat.pow_pos B_pos, fun i => by rw [lane_zero]; omega⟩
        have hres := ih 0 r P' h0q hP'_dvd hev
        rwa [hcombine] at hres
      · have hblone : (lo == 0) = false := beq_false_of_ne hlo0
        simp only [hblone, Bool.false_eq_true, ite_false] at hev
        have hlo_H : 1 + 24 * q * q ≤ H := by rw [h24qq]; dsimp only [H]; omega
        have hlo_1300 : 1 + op.baby.length * q * q ≤ 1300 * q * q + 1 := by
          rw [hbaby_len, h24qq, show 1300 * q * q = 1300 * (q * q) by ac_rfl]; omega
        have hswar := swarModExact_sound hq (by dsimp only [H]; omega)
          (valid_mono hlo.1 (by rw [hbaby_len]; exact hlo_H))
          (fun i => lane_mul_mu_lt_B hq (hlo.1.2 i) hlo_1300 hq16)
        set acc' := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN lo
        have hacc'_mod : ∀ i, lane acc' i = lane lo i % q := hswar.2
        have hacc'_d : decode (n + 1) q ctx.F ∣ (decode n q acc' - P') := by
          rw [decode_mod_eq (fun i _ => hacc'_mod i)]
          have : decode n q lo - P' =
              (decode n q lo - ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) -
              P * Hpoly ^ 24 := by dsimp only [P']; rw [add_comm (P * Hpoly ^ 24), sub_add_eq_sub_sub]
          rw [this]
          exact dvd_sub hlo_poly (dvd_mul_of_dvd_left hP0 _)
        have hres := ih acc' r P' hswar.1 hacc'_d hev
        rwa [hcombine] at hres
    · have hbaccne : (acc == 0) = false := beq_false_of_ne hacc0
      simp only [hbaccne, Bool.false_eq_true, ite_false] at hev
      cases hpm : mulMod ctx acc op.hm with
      | none => simp only [hpm, reduceCtorEq] at hev
      | some prod =>
        simp only [hpm] at hev
        obtain ⟨hprod_v, hprod_d⟩ := mulMod_sound hn hn399 hq hq16 hacc hop.2.2.2.2.1 hpm
        have hlo_v' : Valid n (1 + 24 * q * q) lo := by have h := hlo.1; rwa [hbaby_len] at h
        have hadd_H : (1 + 24 * q * q) + q ≤ H := by rw [h24qq]; dsimp only [H]; omega
        have hadd_1300 : (1 + 24 * q * q) + q ≤ 1300 * q * q + 1 := by
          have : q ≤ q * q := Nat.le_mul_self q
          rw [h24qq, show 1300 * q * q = 1300 * (q * q) by ac_rfl]; omega
        have hsum := lane_add_of_valid hlo_v' hprod_v (le_trans hadd_H (by decide))
        have hswar := swarModExact_sound hq (by dsimp only [H]; omega)
          (valid_mono hsum.1 hadd_H)
          (fun i => lane_mul_mu_lt_B hq (hsum.1.2 i) hadd_1300 hq16)
        set acc' := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN (lo + prod)
        have hacc'_mod : ∀ i, lane acc' i = lane (lo + prod) i % q := hswar.2
        have hacc'_d : decode (n + 1) q ctx.F ∣ (decode n q acc' - P') := by
          rw [decode_mod_eq (fun i _ => hacc'_mod i), decode_add (fun i _ => hsum.2 i)]
          have hprod_P : decode (n + 1) q ctx.F ∣ (decode n q prod - P * Hpoly ^ 24) := by
            have h1 : decode (n + 1) q ctx.F ∣ (decode n q prod - decode n q acc * decode n q op.hm) := by
              have := dvd_neg.mpr hprod_d; rwa [neg_sub] at this
            exact dvd_sub_trans h1 (dvd_sub_mul hP hop.2.2.2.2.2)
          have : decode n q lo + decode n q prod - P' =
              (decode n q prod - P * Hpoly ^ 24) +
              (decode n q lo - ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
            dsimp only [P']; rw [add_comm (decode n q lo), add_sub_add_comm]
          rw [this]; exact dvd_add hprod_P hlo_poly
        have hres := ih acc' r P' hswar.1 hacc'_d hev
        rwa [hcombine] at hres)

private lemma decode_pow_char_pow {n q : Nat} [Fact q.Prime] (g s : Nat) :
    (decode n q g) ^ (q ^ s) =
      ∑ k ∈ Finset.range n, C ((lane g k : Nat) : ZMod q) * (X ^ (q ^ s)) ^ k := by
  have hiter : (decode n q g) ^ (q ^ s) = iterateFrobenius (ZMod q)[X] q s (decode n q g) :=
    (iterateFrobenius_def q s (decode n q g)).symm
  rw [hiter, decode, map_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ZMod.pow_card_pow,
      ← pow_mul, mul_comm k, pow_mul]

private lemma evalFrob_sound {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn399 : n ≤ 399) (hq : 2 ≤ q) (hq16 : q < 20000)
    (s : Nat) (op : FrobOp) (hop : ValidFrobOp n q (X ^ (q ^ s)) op)
    (g r : Nat) (hg : Valid n q g)
    (hev : evalFrob (mkCtx n q) op g = some r) :
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q r - (decode n q g) ^ (q ^ s)) := by
  have h0_valid : Valid n q 0 := ⟨Nat.pow_pos B_pos, fun i => by rw [lane_zero]; omega⟩
  have hres := evalBlocksGo_sound_cert.down hn hn399 hq hq16 (X ^ (q ^ s)) op hop g (mkCtx n q).nBlocks 0 r 0 hg h0_valid
    (by rw [decode_zero, sub_self]; exact dvd_zero _) hev
  simp only [zero_mul, zero_add] at hres
  refine ⟨hres.1, ?_⟩
  have hge : n ≤ 24 * (mkCtx n q).nBlocks := by
    change n ≤ 24 * ((n + 23) / 24); omega
  have hsum : ∑ k ∈ Finset.range (24 * (mkCtx n q).nBlocks), C ((lane g k : Nat) : ZMod q) * (X ^ (q ^ s)) ^ k =
      ∑ k ∈ Finset.range n, C ((lane g k : Nat) : ZMod q) * (X ^ (q ^ s)) ^ k := by
    symm
    apply Finset.sum_subset (Finset.range_mono hge)
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [lane_eq_zero_of_lt hg.1 hk, Nat.cast_zero, map_zero, zero_mul]
  rw [decode_pow_char_pow, ← hsum]
  exact hres.2

def ValidFrobTab (n q : Nat) : Nat → List FrobOp → Prop
  | _, [] => True
  | s, op :: rest => ValidFrobOp n q (X ^ (q ^ s)) op ∧ ValidFrobTab n q (2 * s) rest

private noncomputable def frobTableGo_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 399 → 2 ≤ q → q < 20000 →
    ∀ (k s cur : Nat) (ftab : List FrobOp),
    Valid n q cur →
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q cur - X ^ (q ^ s)) →
    frobTableGo (mkCtx n q) k cur = some ftab →
    ftab.length = k ∧ ValidFrobTab n q s ftab) := chain evalBlocksGo_sound_cert (by
  intro n q _ hn hn399 hq hq16 k s cur ftab hcur_v hcur_d hft
  induction k generalizing s cur ftab with
  | zero =>
    simp only [frobTableGo, Option.some.injEq] at hft
    subst hft; exact ⟨rfl, trivial⟩
  | succ k ih =>
    simp only [frobTableGo] at hft
    cases hop_m : mkFrobOp (mkCtx n q) cur with
    | none => simp only [hop_m, reduceCtorEq] at hft
    | some op =>
      simp only [hop_m] at hft
      have hop := mkFrobOp_sound hn hn399 hq hq16 cur (X ^ (q ^ s)) op hcur_v hcur_d hop_m
      by_cases hk0 : k = 0
      · subst hk0
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hft
        subst hft
        exact ⟨rfl, hop, trivial⟩
      · have hkne : (k == 0) = false := beq_false_of_ne hk0
        simp only [hkne, Bool.false_eq_true, ite_false] at hft
        cases hev : evalFrob (mkCtx n q) op cur with
        | none => simp only [hev, reduceCtorEq] at hft
        | some nxt =>
          simp only [hev] at hft
          cases hrest_m : frobTableGo (mkCtx n q) k nxt with
          | none => simp only [hrest_m, reduceCtorEq] at hft
          | some rest =>
            simp only [hrest_m, Option.some.injEq] at hft
            subst hft
            obtain ⟨hnxt_v, hnxt_d⟩ := evalFrob_sound hn hn399 hq hq16 s op hop cur nxt hcur_v hev
            have hnxt_pow : decode (n + 1) q (mkCtx n q).F ∣ (decode n q nxt - X ^ (q ^ (2 * s))) := by
              have h1 : decode (n + 1) q (mkCtx n q).F ∣ ((decode n q cur) ^ (q ^ s) - (X ^ (q ^ s)) ^ (q ^ s)) :=
                dvd_sub_pow hcur_d (q ^ s)
              have h2 : (X ^ (q ^ s) : (ZMod q)[X]) ^ (q ^ s) = X ^ (q ^ (2 * s)) := by
                rw [← pow_mul, ← pow_add, two_mul]
              rw [h2] at h1
              exact dvd_sub_trans hnxt_d h1
            obtain ⟨hlen, htab⟩ := ih (2 * s) nxt rest hnxt_v hnxt_pow hrest_m
            exact ⟨by simp only [List.length_cons]; omega, hop, htab⟩)

private lemma frobTableGo_sound {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn399 : n ≤ 399) (hq : 2 ≤ q) (hq16 : q < 20000)
    (k s cur : Nat) (ftab : List FrobOp)
    (hcur_v : Valid n q cur)
    (hcur_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q cur - X ^ (q ^ s)))
    (hft : frobTableGo (mkCtx n q) k cur = some ftab) :
    ftab.length = k ∧ ValidFrobTab n q s ftab :=
  frobTableGo_sound_cert.down hn hn399 hq hq16 k s cur ftab hcur_v hcur_d hft

private noncomputable def applyFrob_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 399 → 2 ≤ q → q < 20000 →
    ∀ (ftab : List FrobOp) (s e acc r : Nat),
    ValidFrobTab n q s ftab → e < 2 ^ ftab.length → Valid n q acc →
    applyFrob (mkCtx n q) ftab e acc = some r →
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q r - (decode n q acc) ^ (q ^ (s * e)))) := chain frobTableGo_sound_cert (by
  intro n q _ hn hn399 hq hq16 ftab s e acc r htab he hacc happ
  induction ftab generalizing s e acc r with
  | nil =>
    have he0 : e = 0 := by simp only [List.length_nil, pow_zero] at he; omega
    subst he0
    simp only [applyFrob, Option.some.injEq] at happ
    subst happ
    simp only [mul_zero, pow_zero, pow_one, sub_self, dvd_zero, hacc, and_self]
  | cons op rest ih =>
    simp only [applyFrob] at happ
    by_cases he0 : e = 0
    · subst he0
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at happ
      subst happ
      simp only [mul_zero, pow_zero, pow_one, sub_self, dvd_zero, hacc, and_self]
    · have hne : (e == 0) = false := beq_false_of_ne he0
      simp only [hne, Bool.false_eq_true, ite_false] at happ
      obtain ⟨hop, hrest⟩ := htab
      cases hna : (if e % 2 == 1 then (if acc == B then some op.poly else evalFrob (mkCtx n q) op acc) else some acc) with
      | none => simp only [hna, reduceCtorEq] at happ
      | some acc' =>
        simp only [hna] at happ
        have hacc' : Valid n q acc' ∧
            decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc' - (decode n q acc) ^ (q ^ (s * (e % 2)))) := by
          by_cases hodd : e % 2 = 1
          · simp only [hodd, beq_self_eq_true, ite_true] at hna
            rw [hodd, mul_one]
            by_cases hB : acc = B
            · subst hB
              simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hna
              subst hna
              rw [decode_B hn]
              exact ⟨hop.1, hop.2.1⟩
            · have hBne : (acc == B) = false := beq_false_of_ne hB
              simp only [hBne, Bool.false_eq_true, ite_false] at hna
              exact evalFrob_sound hn hn399 hq hq16 s op hop acc acc' hacc hna
          · have heven : e % 2 = 0 := by omega
            simp only [heven, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true,
              ite_false, Option.some.injEq] at hna
            subst hna
            simp only [heven, mul_zero, pow_zero, pow_one, sub_self, dvd_zero, hacc, and_self]
        have he'_lt : e / 2 < 2 ^ rest.length := by simp only [List.length_cons, pow_succ'] at he; omega
        obtain ⟨hres_v, hres_d⟩ := ih (2 * s) (e / 2) acc' r hrest he'_lt hacc'.1 happ
        refine ⟨hres_v, ?_⟩
        have hstep : decode (n + 1) q (mkCtx n q).F ∣
            ((decode n q acc') ^ (q ^ (2 * s * (e / 2))) - (decode n q acc) ^ (q ^ (s * e))) := by
          have h1 := dvd_sub_pow hacc'.2 (q ^ (2 * s * (e / 2)))
          have hexp : ((decode n q acc) ^ (q ^ (s * (e % 2)))) ^ (q ^ (2 * s * (e / 2))) =
              (decode n q acc) ^ (q ^ (s * e)) := by
            rw [← pow_mul, ← pow_add]
            congr 2
            have : e = e % 2 + 2 * (e / 2) := by omega
            conv_rhs => rw [this]
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm s 2]
          rwa [hexp] at h1
        exact dvd_sub_trans hres_d hstep)

private lemma pd_q1B {n q : Nat} [Fact q.Prime] (hn : 2 ≤ n) (hq : 2 ≤ q) (hq16 : q < 20000) :
    Valid n q ((q - 1) * B) ∧ decode n q ((q - 1) * B) = -X := by
  have hB_valid := valid_B hn hq
  have hq1B_mul := lane_mul_scalar (c := q - 1) hB_valid (fun i => by
    rw [lane_B]; split_ifs <;> (dsimp only [B]; omega))
  have hq1B_v : Valid n q ((q - 1) * B) :=
    ⟨hq1B_mul.1, fun i => by rw [hq1B_mul.2, lane_B]; split_ifs <;> omega⟩
  have hq1B_dec : decode n q ((q - 1) * B) = -X := by
    rw [decode_mul_scalar (fun i _ => hq1B_mul.2 i), decode_B hn]
    have hcast : ((q - 1 : Nat) : ZMod q) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hcast, map_neg, map_one, neg_one_mul]
  exact ⟨hq1B_v, hq1B_dec⟩

private lemma pd_diff {n q e hr : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hq16 : q < 20000)
    (hr_v : Valid n q hr)
    (hr_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q hr - X ^ (q ^ e))) :
    let ctx := mkCtx n q
    let diff := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN (hr + (q - 1) * B)
    Valid n q diff ∧ decode (n + 1) q ctx.F ∣ (decode n q diff - (X ^ (q ^ e) - X)) := by
  intro ctx diff
  obtain ⟨hq1B_v, hq1B_dec⟩ := pd_q1B hn hq hq16
  have hadd := lane_add_of_valid hr_v hq1B_v (by dsimp only [B]; omega)
  have h2q_1300 : q + q ≤ 1300 * q * q + 1 := by
    have : q ≤ q * q := Nat.le_mul_self q
    have : 1300 * q * q = 1300 * (q * q) := by ac_rfl
    omega
  have hswar := swarModExact_sound hq (by dsimp only [H]; omega)
    (valid_mono hadd.1 (by dsimp only [H]; omega))
    (fun i => lane_mul_mu_lt_B hq (hadd.1.2 i) h2q_1300 hq16)
  have hdiff_mod : ∀ i, lane diff i = lane (hr + (q - 1) * B) i % q := hswar.2
  refine ⟨hswar.1, ?_⟩
  rw [decode_mod_eq (fun i _ => hdiff_mod i), decode_add (fun i _ => hadd.2 i), hq1B_dec]
  have : decode n q hr + -X - (X ^ (q ^ e) - X) = decode n q hr - X ^ (q ^ e) := by
    rw [← sub_eq_add_neg, sub_sub_sub_cancel_right]
  rw [this]; exact hr_d

private lemma pd_dvd_diff {n q e diff : Nat} [Fact q.Prime]
    (g : (ZMod q)[X]) (hgf : g ∣ decode (n + 1) q (mkCtx n q).F)
    (hdiff_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q diff - (X ^ (q ^ e) - X)))
    (hgx : g ∣ X ^ (q ^ e) - X) : g ∣ decode n q diff := by
  have h1 : g ∣ decode n q diff - (X ^ (q ^ e) - X) := dvd_trans hgf hdiff_d
  rw [← sub_add_cancel (decode n q diff) (X ^ (q ^ e) - X)]
  exact dvd_add h1 hgx

private lemma pd_mul_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn399 : n ≤ 399) (hq : 2 ≤ q) (hq16 : q < 20000)
    (g : (ZMod q)[X]) (hgf : g ∣ decode (n + 1) q (mkCtx n q).F)
    (acc diff acc' : Nat) (hacc : Valid n q acc) (hdiff_v : Valid n q diff)
    (hmul : mulMod (mkCtx n q) acc diff = some acc') :
    Valid n q acc' ∧
    ((g ∣ decode n q acc ∨ g ∣ decode n q diff) → g ∣ decode n q acc') := by
  obtain ⟨hm_v, hm_d⟩ := mulMod_sound hn hn399 hq hq16 hacc hdiff_v hmul
  refine ⟨hm_v, fun hor => ?_⟩
  have hgm : g ∣ decode n q acc * decode n q diff - decode n q acc' := dvd_trans hgf hm_d
  have hprod : g ∣ decode n q acc * decode n q diff := by
    rcases hor with hgacc | hgd
    · exact dvd_mul_of_dvd_left hgacc _
    · exact dvd_mul_of_dvd_right hgd _
  rw [← sub_sub_cancel (decode n q acc * decode n q diff) (decode n q acc')]
  exact dvd_sub hprod hgm

private lemma pd_acc_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn399 : n ≤ 399) (hq : 2 ≤ q) (hq16 : q < 20000)
    (g : (ZMod q)[X]) (hgf : g ∣ decode (n + 1) q (mkCtx n q).F)
    (acc diff acc' : Nat) (hacc : Valid n q acc) (hdiff_v : Valid n q diff)
    (hna : (if acc == 1 then some diff else mulMod (mkCtx n q) acc diff) = some acc') :
    Valid n q acc' ∧
    ((g ∣ decode n q acc ∨ g ∣ decode n q diff) → g ∣ decode n q acc') := by
  by_cases h1 : acc = 1
  · simp only [h1, beq_self_eq_true, ite_true, Option.some.injEq] at hna
    subst hna
    refine ⟨hdiff_v, fun hor => ?_⟩
    rcases hor with hgacc | hgd
    · rw [h1, decode_one (by omega)] at hgacc
      exact dvd_trans hgacc (one_dvd _)
    · exact hgd
  · have hne : (acc == 1) = false := beq_false_of_ne h1
    simp only [hne, Bool.false_eq_true, ite_false] at hna
    exact pd_mul_step hn hn399 hq hq16 g hgf acc diff acc' hacc hdiff_v hna

private lemma prodDiffs_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn399 : n ≤ 399) (hq : 2 ≤ q) (hq16 : q < 20000)
    (g : (ZMod q)[X]) (hgf : g ∣ decode (n + 1) q (mkCtx n q).F)
    (e hr acc acc' : Nat)
    (hr_v : Valid n q hr) (hr_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q hr - X ^ (q ^ e)))
    (hacc : Valid n q acc)
    (hna : let ctx := mkCtx n q
      let diff := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN (hr + (ctx.q - 1) * B)
      (if acc == 1 then some diff else mulMod ctx acc diff) = some acc') :
    Valid n q acc' ∧
    ((g ∣ decode n q acc ∨ g ∣ X ^ (q ^ e) - X) → g ∣ decode n q acc') := by
  obtain ⟨hdiff_v, hdiff_d⟩ := pd_diff (e := e) hn hq hq16 hr_v hr_d
  obtain ⟨hv, hd⟩ := pd_acc_step hn hn399 hq hq16 g hgf acc _ acc' hacc hdiff_v hna
  exact ⟨hv, fun hor => hd (hor.imp_right (pd_dvd_diff g hgf hdiff_d))⟩

private noncomputable def prodDiffs_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 399 → 2 ≤ q → q < 20000 →
    ∀ (ftab : List FrobOp), ValidFrobTab n q 1 ftab → n < 2 ^ ftab.length →
    ∀ (g : (ZMod q)[X]), g ∣ decode (n + 1) q (mkCtx n q).F →
    ∀ (pfs : List Nat) (acc res : Nat), Valid n q acc →
    prodDiffs (mkCtx n q) ftab pfs acc = some res →
    Valid n q res ∧
    ((g ∣ decode n q acc ∨ ∃ r ∈ pfs, g ∣ X ^ (q ^ (n / r)) - X) →
      g ∣ decode n q res)) := chain applyFrob_sound_cert (by
  intro n q _ hn hn399 hq hq16 ftab htab hflen g hgf pfs acc res hacc hpd
  have hB_valid := valid_B hn hq
  induction pfs generalizing acc res with
  | nil =>
    simp only [prodDiffs, Option.some.injEq] at hpd
    subst hpd
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    exact ⟨hacc, id⟩
  | cons r rest ih =>
    simp only [prodDiffs] at hpd
    cases hhr : applyFrob (mkCtx n q) ftab ((mkCtx n q).n / r) B with
    | none => simp only [hhr, reduceCtorEq] at hpd
    | some hr =>
      simp only [hhr, force_eq] at hpd
      have hnr_lt : n / r < 2 ^ ftab.length := lt_of_le_of_lt (Nat.div_le_self n r) hflen
      obtain ⟨hr_v, hr_d⟩ := applyFrob_sound_cert.down hn hn399 hq hq16 ftab 1 (n / r) B hr htab hnr_lt hB_valid hhr
      rw [one_mul, decode_B hn] at hr_d
      cases hna : (if acc == 1 then some (swarModExact (mkCtx n q).q (mkCtx n q).mu (mkCtx n q).mask25N (mkCtx n q).onesN (mkCtx n q).hqOnesN (hr + ((mkCtx n q).q - 1) * B)) else mulMod (mkCtx n q) acc (swarModExact (mkCtx n q).q (mkCtx n q).mu (mkCtx n q).mask25N (mkCtx n q).onesN (mkCtx n q).hqOnesN (hr + ((mkCtx n q).q - 1) * B))) with
      | none => simp only [hna, reduceCtorEq] at hpd
      | some acc' =>
        simp only [hna] at hpd
        obtain ⟨hacc'_v, hacc'_dvd⟩ := prodDiffs_step hn hn399 hq hq16 g hgf (n / r) hr acc acc' hr_v hr_d hacc hna
        obtain ⟨hres_v, hres_d⟩ := ih acc' res hacc'_v hpd
        refine ⟨hres_v, fun h => hres_d ?_⟩
        rcases h with hgacc | ⟨r', hr', hgr'⟩
        · exact Or.inl (hacc'_dvd (Or.inl hgacc))
        · simp only [List.mem_cons] at hr'
          rcases hr' with rfl | hmem
          · exact Or.inl (hacc'_dvd (Or.inr hgr'))
          · exact Or.inr ⟨r', hmem, hgr'⟩)

-- ============================================================
-- log2Ceil bound and main irreducibility theorem
-- ============================================================

private lemma log2CeilGo_spec (fuel n k pw : Nat) (hpw : pw = 2 ^ k) (hbound : n ≤ 2 ^ (k + fuel)) :
    n ≤ 2 ^ (log2CeilGo fuel n k pw) := by
  induction fuel generalizing k pw with
  | zero => simp only [log2CeilGo, add_zero] at hbound ⊢; omega
  | succ fuel ih =>
    simp only [log2CeilGo]
    split_ifs with h
    · omega
    · exact ih (k + 1) (pw * 2) (by rw [hpw, pow_succ]) (by rwa [show k + 1 + fuel = k + (fuel + 1) by omega])

private lemma log2Ceil_spec {n : Nat} (hn : n ≤ 400) : n < 2 ^ log2Ceil (n + 1) :=
  log2CeilGo_spec 12 (n + 1) 0 1 rfl (by omega)

private lemma bezout_contra {n q bw uPack bigG : Nat} [Fact q.Prime]
    (hn2 : 2 ≤ n) (hn399 : n ≤ 399) (hq2 : 2 ≤ q) (hq16 : q < 20000)
    (g : (ZMod q)[X]) (hg : Irreducible g) (hd : g ∣ decode (n + 1) q (mkCtx n q).F)
    (hbigG_v : Valid n q bigG) (hgbigG : g ∣ decode n q bigG)
    (hbez : let ctx := mkCtx n q
      let u := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
        (Nat.land (unpackPoly bw 10 n uPack) (32767 * ctx.onesN))
      mulMod ctx bigG u = some 1) : False := by
  set ctx := mkCtx n q
  set u := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
    (Nat.land (unpackPoly bw 10 n uPack) (32767 * ctx.onesN))
  have hu0 : Valid n 32768 (Nat.land (unpackPoly bw 10 n uPack) (32767 * ctx.onesN)) := land_mask15_valid
  have hu_v : Valid n q u :=
    (swarModExact_sound hq2 (by dsimp only [H]; omega)
      (valid_mono hu0 (by dsimp only [H]; omega))
      (fun i => by
        have h1 := hu0.2 i
        have h2 : H / q ≤ H := Nat.div_le_self H q
        have h3 : 32768 * H < B := by decide
        calc lane _ i * (H / q) ≤ 32768 * H := Nat.mul_le_mul (le_of_lt h1) h2
          _ < B := h3)).1
  have hbez_d := (mulMod_sound hn2 hn399 hq2 hq16 hbigG_v hu_v hbez).2
  rw [decode_one (by omega)] at hbez_d
  have hg1 : g ∣ 1 := by
    have hgm : g ∣ decode n q bigG * decode n q u - 1 := dvd_trans hd hbez_d
    have hprod : g ∣ decode n q bigG * decode n q u := dvd_mul_of_dvd_left hgbigG _
    rw [← sub_sub_cancel (decode n q bigG * decode n q u) 1]
    exact dvd_sub hprod hgm
  exact hg.not_isUnit (isUnit_of_dvd_one hg1)


private noncomputable def irred_of_check_cert : PLift (∀ {n q bw uPack : Nat} {pfs : List Nat},
    checkMeta n q pfs = true → checkIrred n q bw uPack pfs = true →
    q.Prime ∧ q ≤ 2 * (n + 1) ^ 2 - (n + 1) + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly (n + 1) q)) := chain prodDiffs_sound_cert (by
  intro n q bw uPack pfs hmeta hirred
  simp only [checkMeta, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨hn100, hn399⟩, hq_prime_b⟩, hq16⟩, hq_bound⟩, hpfs_all⟩, hstrip⟩ := hmeta
  have hq_prime : q.Prime := isPrimeBool_sound hq_prime_b
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hn2 : 2 ≤ n := by omega
  refine ⟨hq_prime, hq_bound, ?_⟩
  set ctx := mkCtx n q
  obtain ⟨_, _, hF_eq⟩ := mkCtx_FG_valid (by omega) hn399 hq2 hq16
  rw [← hF_eq]
  dsimp only [checkIrred] at hirred
  change
    (match powMod ctx B q with
     | none => false
     | some xq =>
       match frobTableGo ctx (log2Ceil (n + 1)) xq with
       | none => false
       | some ftab =>
         match applyFrob ctx ftab n B with
         | none => false
         | some xqn =>
           if xqn != B then false
           else
             match prodDiffs ctx ftab pfs 1 with
             | none => false
             | some bigG =>
               force (swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
                 (Nat.land (unpackPoly bw 10 n uPack) (32767 * ctx.onesN))) fun u =>
               match mulMod ctx bigG u with
               | some 1 => true
               | _ => false) = true at hirred
  cases hxq_m : powMod ctx B q with
  | none => simp only [hxq_m, Bool.false_eq_true] at hirred
  | some xq =>
    simp only [hxq_m] at hirred
    cases hft_m : frobTableGo ctx (log2Ceil (n + 1)) xq with
    | none => simp only [hft_m, Bool.false_eq_true] at hirred
    | some ftab =>
      simp only [hft_m] at hirred
      cases hxqn_m : applyFrob ctx ftab n B with
      | none => simp only [hxqn_m, Bool.false_eq_true] at hirred
      | some xqn =>
        simp only [hxqn_m] at hirred
        have hxqn : xqn = B := by
          by_contra hne
          have hbn : (xqn != B) = true := bne_iff_ne.mpr hne
          simp only [hbn, ite_true, Bool.false_eq_true] at hirred
        have hbn_false : (xqn != B) = false := by rw [hxqn, bne_self_eq_false]
        simp only [hbn_false, Bool.false_eq_true, ite_false] at hirred
        cases hpd_m : prodDiffs ctx ftab pfs 1 with
        | none => simp only [hpd_m, Bool.false_eq_true] at hirred
        | some bigG =>
          simp only [hpd_m, force_eq] at hirred
          set u := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
            (Nat.land (unpackPoly bw 10 n uPack) (32767 * ctx.onesN))
          have hbez : mulMod ctx bigG u = some 1 := by
            cases hm : mulMod ctx bigG u with
            | none => simp only [hm, Bool.false_eq_true] at hirred
            | some v =>
              rw [hm] at hirred
              cases v with
              | zero => simp only [Bool.false_eq_true] at hirred
              | succ v' =>
                cases v' with
                | zero => rfl
                | succ _ => simp only [Bool.false_eq_true] at hirred
          have hB_valid := valid_B hn2 hq2
          have h1_valid := valid_one (n := n) (q := q) (by omega) hq2
          obtain ⟨hxq_v, hxq_d⟩ := powModGo_sound hn2 hn399 hq2 hq16 18 B q 1 xq (by omega) hB_valid h1_valid hxq_m
          rw [decode_one (by omega), one_mul, decode_B hn2] at hxq_d
          have hxq_d' : decode (n + 1) q ctx.F ∣ (decode n q xq - X ^ q) := by
            have := dvd_neg.mpr hxq_d; rwa [neg_sub] at this
          obtain ⟨hflen, hftab⟩ := frobTableGo_sound hn2 hn399 hq2 hq16 (log2Ceil (n + 1)) 1 xq ftab hxq_v (by rw [pow_one]; exact hxq_d') hft_m
          have hn_lt : n < 2 ^ ftab.length := by rw [hflen]; exact log2Ceil_spec (by omega)
          have hxn_dvd : decode (n + 1) q ctx.F ∣ (X ^ (q ^ n) - X) := by
            have h := (applyFrob_sound_cert.down hn2 hn399 hq2 hq16 ftab 1 n B xqn hftab hn_lt hB_valid hxqn_m).2
            rw [one_mul, decode_B hn2, hxqn, decode_B hn2] at h
            have := dvd_neg.mpr h; rwa [neg_sub] at this
          have hdeg : (decode (n + 1) q ctx.F).natDegree = n := by
            rw [hF_eq]; exact sigmaPoly_natDegree (by omega)
          have hf_ne : decode (n + 1) q ctx.F ≠ 0 := by intro e; rw [e, natDegree_zero] at hdeg; omega
          obtain ⟨g, hg, hd⟩ := exists_irreducible_of_natDegree_pos (show 0 < (decode (n + 1) q ctx.F).natDegree by omega)
          have hgn : g.natDegree ∣ n := by
            apply hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
            rw [Nat.card_zmod]
            exact dvd_trans hd hxn_dvd
          have hge : n ≤ g.natDegree := by
            by_contra hlt
            have hlt' : g.natDegree < n := Nat.lt_of_not_ge hlt
            have hdiv_gt : 1 < n / g.natDegree := by
              have hmul : g.natDegree * (n / g.natDegree) = n := Nat.mul_div_cancel' hgn
              by_contra hle
              have hle1 : n / g.natDegree ≤ 1 := by omega
              have : n ≤ g.natDegree := by rw [← hmul]; exact le_trans (Nat.mul_le_mul_left _ hle1) (by omega)
              omega
            obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n / g.natDegree ≠ 1)
            have hr_n : r ∣ n := dvd_trans hr_dvd (Nat.div_dvd_of_dvd hgn)
            have hr_mem : r ∈ pfs :=
              mem_pfs_of_stripAll (fun x hx => isPrimeBool_sound (hpfs_all x hx).1) hstrip hr_prime hr_n
            have hgdvd_nr : g.natDegree ∣ n / r := by
              obtain ⟨k, hk⟩ := hr_dvd
              have hmul : g.natDegree * (r * k) = n := by rw [← hk]; exact Nat.mul_div_cancel' hgn
              refine ⟨k, ?_⟩
              apply Nat.div_eq_of_eq_mul_left hr_prime.pos
              rw [← hmul]; ac_rfl
            have hgx : g ∣ X ^ (q ^ (n / r)) - X := by
              have := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hgdvd_nr
              rwa [Nat.card_zmod] at this
            obtain ⟨hbigG_v, hbigG_d⟩ := prodDiffs_sound_cert.down hn2 hn399 hq2 hq16 ftab hftab hn_lt g hd pfs 1 bigG h1_valid hpd_m
            have hgbigG : g ∣ decode n q bigG := hbigG_d (Or.inr ⟨r, hr_mem, hgx⟩)
            exact bezout_contra hn2 hn399 hq2 hq16 g hg hd hbigG_v hgbigG hbez
          exact (associated_of_dvd_of_natDegree_le hd hf_ne (by rwa [hdeg])).irreducible_iff.mp hg)

theorem irred_of_check {n q bw uPack : Nat} {pfs : List Nat}
    (hmeta : checkMeta n q pfs = true)
    (hirred : checkIrred n q bw uPack pfs = true) :
    q.Prime ∧ q ≤ 2 * (n + 1) ^ 2 - (n + 1) + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly (n + 1) q) :=
  irred_of_check_cert.down hmeta hirred


private noncomputable def block_0 : PLift (∀ n : Nat, 101 ≤ n → n ≤ 110 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain irred_of_check_cert (by
  intro n hlo hhi
  have hcases : n = 101 ∨ n = 102 ∨ n = 103 ∨ n = 104 ∨ n = 105 ∨ n = 106 ∨ n = 107 ∨ n = 108 ∨ n = 109 ∨ n = 110 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨53, irred_of_check (by decide +kernel) cert_101.down⟩
  · exact ⟨11, irred_of_check (by decide +kernel) cert_102.down⟩
  · exact ⟨5, irred_of_check (by decide +kernel) cert_103.down⟩
  · exact ⟨17, irred_of_check (by decide +kernel) cert_104.down⟩
  · exact ⟨1439, irred_of_check (by decide +kernel) cert_105.down⟩
  · exact ⟨631, irred_of_check (by decide +kernel) cert_106.down⟩
  · exact ⟨239, irred_of_check (by decide +kernel) cert_107.down⟩
  · exact ⟨37, irred_of_check (by decide +kernel) cert_108.down⟩
  · exact ⟨331, irred_of_check (by decide +kernel) cert_109.down⟩
  · exact ⟨709, irred_of_check (by decide +kernel) cert_110.down⟩
)

private noncomputable def block_1 : PLift (∀ n : Nat, 111 ≤ n → n ≤ 120 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_0 (by
  intro n hlo hhi
  have hcases : n = 111 ∨ n = 112 ∨ n = 113 ∨ n = 114 ∨ n = 115 ∨ n = 116 ∨ n = 117 ∨ n = 118 ∨ n = 119 ∨ n = 120 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨619, irred_of_check (by decide +kernel) cert_111.down⟩
  · exact ⟨1697, irred_of_check (by decide +kernel) cert_112.down⟩
  · exact ⟨1259, irred_of_check (by decide +kernel) cert_113.down⟩
  · exact ⟨1069, irred_of_check (by decide +kernel) cert_114.down⟩
  · exact ⟨461, irred_of_check (by decide +kernel) cert_115.down⟩
  · exact ⟨211, irred_of_check (by decide +kernel) cert_116.down⟩
  · exact ⟨1063, irred_of_check (by decide +kernel) cert_117.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_118.down⟩
  · exact ⟨307, irred_of_check (by decide +kernel) cert_119.down⟩
  · exact ⟨661, irred_of_check (by decide +kernel) cert_120.down⟩
)

private noncomputable def block_2 : PLift (∀ n : Nat, 121 ≤ n → n ≤ 130 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_1 (by
  intro n hlo hhi
  have hcases : n = 121 ∨ n = 122 ∨ n = 123 ∨ n = 124 ∨ n = 125 ∨ n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 130 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨199, irred_of_check (by decide +kernel) cert_121.down⟩
  · exact ⟨137, irred_of_check (by decide +kernel) cert_122.down⟩
  · exact ⟨1361, irred_of_check (by decide +kernel) cert_123.down⟩
  · exact ⟨197, irred_of_check (by decide +kernel) cert_124.down⟩
  · exact ⟨811, irred_of_check (by decide +kernel) cert_125.down⟩
  · exact ⟨439, irred_of_check (by decide +kernel) cert_126.down⟩
  · exact ⟨43, irred_of_check (by decide +kernel) cert_127.down⟩
  · exact ⟨977, irred_of_check (by decide +kernel) cert_128.down⟩
  · exact ⟨53, irred_of_check (by decide +kernel) cert_129.down⟩
  · exact ⟨541, irred_of_check (by decide +kernel) cert_130.down⟩
)

private noncomputable def block_3 : PLift (∀ n : Nat, 131 ≤ n → n ≤ 140 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_2 (by
  intro n hlo hhi
  have hcases : n = 131 ∨ n = 132 ∨ n = 133 ∨ n = 134 ∨ n = 135 ∨ n = 136 ∨ n = 137 ∨ n = 138 ∨ n = 139 ∨ n = 140 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨163, irred_of_check (by decide +kernel) cert_131.down⟩
  · exact ⟨37, irred_of_check (by decide +kernel) cert_132.down⟩
  · exact ⟨281, irred_of_check (by decide +kernel) cert_133.down⟩
  · exact ⟨1601, irred_of_check (by decide +kernel) cert_134.down⟩
  · exact ⟨1193, irred_of_check (by decide +kernel) cert_135.down⟩
  · exact ⟨647, irred_of_check (by decide +kernel) cert_136.down⟩
  · exact ⟨349, irred_of_check (by decide +kernel) cert_137.down⟩
  · exact ⟨109, irred_of_check (by decide +kernel) cert_138.down⟩
  · exact ⟨257, irred_of_check (by decide +kernel) cert_139.down⟩
  · exact ⟨103, irred_of_check (by decide +kernel) cert_140.down⟩
)

private noncomputable def block_4 : PLift (∀ n : Nat, 141 ≤ n → n ≤ 150 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_3 (by
  intro n hlo hhi
  have hcases : n = 141 ∨ n = 142 ∨ n = 143 ∨ n = 144 ∨ n = 145 ∨ n = 146 ∨ n = 147 ∨ n = 148 ∨ n = 149 ∨ n = 150 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨619, irred_of_check (by decide +kernel) cert_141.down⟩
  · exact ⟨421, irred_of_check (by decide +kernel) cert_142.down⟩
  · exact ⟨1733, irred_of_check (by decide +kernel) cert_143.down⟩
  · exact ⟨2969, irred_of_check (by decide +kernel) cert_144.down⟩
  · exact ⟨131, irred_of_check (by decide +kernel) cert_145.down⟩
  · exact ⟨89, irred_of_check (by decide +kernel) cert_146.down⟩
  · exact ⟨499, irred_of_check (by decide +kernel) cert_147.down⟩
  · exact ⟨1987, irred_of_check (by decide +kernel) cert_148.down⟩
  · exact ⟨2789, irred_of_check (by decide +kernel) cert_149.down⟩
  · exact ⟨179, irred_of_check (by decide +kernel) cert_150.down⟩
)

private noncomputable def block_5 : PLift (∀ n : Nat, 151 ≤ n → n ≤ 160 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_4 (by
  intro n hlo hhi
  have hcases : n = 151 ∨ n = 152 ∨ n = 153 ∨ n = 154 ∨ n = 155 ∨ n = 156 ∨ n = 157 ∨ n = 158 ∨ n = 159 ∨ n = 160 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨479, irred_of_check (by decide +kernel) cert_151.down⟩
  · exact ⟨743, irred_of_check (by decide +kernel) cert_152.down⟩
  · exact ⟨2309, irred_of_check (by decide +kernel) cert_153.down⟩
  · exact ⟨431, irred_of_check (by decide +kernel) cert_154.down⟩
  · exact ⟨277, irred_of_check (by decide +kernel) cert_155.down⟩
  · exact ⟨73, irred_of_check (by decide +kernel) cert_156.down⟩
  · exact ⟨347, irred_of_check (by decide +kernel) cert_157.down⟩
  · exact ⟨269, irred_of_check (by decide +kernel) cert_158.down⟩
  · exact ⟨131, irred_of_check (by decide +kernel) cert_159.down⟩
  · exact ⟨13, irred_of_check (by decide +kernel) cert_160.down⟩
)

private noncomputable def block_6 : PLift (∀ n : Nat, 161 ≤ n → n ≤ 170 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_5 (by
  intro n hlo hhi
  have hcases : n = 161 ∨ n = 162 ∨ n = 163 ∨ n = 164 ∨ n = 165 ∨ n = 166 ∨ n = 167 ∨ n = 168 ∨ n = 169 ∨ n = 170 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨157, irred_of_check (by decide +kernel) cert_161.down⟩
  · exact ⟨1873, irred_of_check (by decide +kernel) cert_162.down⟩
  · exact ⟨5233, irred_of_check (by decide +kernel) cert_163.down⟩
  · exact ⟨131, irred_of_check (by decide +kernel) cert_164.down⟩
  · exact ⟨613, irred_of_check (by decide +kernel) cert_165.down⟩
  · exact ⟨3943, irred_of_check (by decide +kernel) cert_166.down⟩
  · exact ⟨751, irred_of_check (by decide +kernel) cert_167.down⟩
  · exact ⟨2411, irred_of_check (by decide +kernel) cert_168.down⟩
  · exact ⟨1987, irred_of_check (by decide +kernel) cert_169.down⟩
  · exact ⟨1481, irred_of_check (by decide +kernel) cert_170.down⟩
)

private noncomputable def block_7 : PLift (∀ n : Nat, 171 ≤ n → n ≤ 180 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_6 (by
  intro n hlo hhi
  have hcases : n = 171 ∨ n = 172 ∨ n = 173 ∨ n = 174 ∨ n = 175 ∨ n = 176 ∨ n = 177 ∨ n = 178 ∨ n = 179 ∨ n = 180 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1117, irred_of_check (by decide +kernel) cert_171.down⟩
  · exact ⟨3331, irred_of_check (by decide +kernel) cert_172.down⟩
  · exact ⟨89, irred_of_check (by decide +kernel) cert_173.down⟩
  · exact ⟨719, irred_of_check (by decide +kernel) cert_174.down⟩
  · exact ⟨263, irred_of_check (by decide +kernel) cert_175.down⟩
  · exact ⟨127, irred_of_check (by decide +kernel) cert_176.down⟩
  · exact ⟨4483, irred_of_check (by decide +kernel) cert_177.down⟩
  · exact ⟨199, irred_of_check (by decide +kernel) cert_178.down⟩
  · exact ⟨1307, irred_of_check (by decide +kernel) cert_179.down⟩
  · exact ⟨61, irred_of_check (by decide +kernel) cert_180.down⟩
)

private noncomputable def block_8 : PLift (∀ n : Nat, 181 ≤ n → n ≤ 190 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_7 (by
  intro n hlo hhi
  have hcases : n = 181 ∨ n = 182 ∨ n = 183 ∨ n = 184 ∨ n = 185 ∨ n = 186 ∨ n = 187 ∨ n = 188 ∨ n = 189 ∨ n = 190 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5939, irred_of_check (by decide +kernel) cert_181.down⟩
  · exact ⟨163, irred_of_check (by decide +kernel) cert_182.down⟩
  · exact ⟨797, irred_of_check (by decide +kernel) cert_183.down⟩
  · exact ⟨1973, irred_of_check (by decide +kernel) cert_184.down⟩
  · exact ⟨751, irred_of_check (by decide +kernel) cert_185.down⟩
  · exact ⟨3217, irred_of_check (by decide +kernel) cert_186.down⟩
  · exact ⟨71, irred_of_check (by decide +kernel) cert_187.down⟩
  · exact ⟨191, irred_of_check (by decide +kernel) cert_188.down⟩
  · exact ⟨2309, irred_of_check (by decide +kernel) cert_189.down⟩
  · exact ⟨1439, irred_of_check (by decide +kernel) cert_190.down⟩
)

private noncomputable def block_9 : PLift (∀ n : Nat, 191 ≤ n → n ≤ 200 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_8 (by
  intro n hlo hhi
  have hcases : n = 191 ∨ n = 192 ∨ n = 193 ∨ n = 194 ∨ n = 195 ∨ n = 196 ∨ n = 197 ∨ n = 198 ∨ n = 199 ∨ n = 200 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨311, irred_of_check (by decide +kernel) cert_191.down⟩
  · exact ⟨1429, irred_of_check (by decide +kernel) cert_192.down⟩
  · exact ⟨2347, irred_of_check (by decide +kernel) cert_193.down⟩
  · exact ⟨1663, irred_of_check (by decide +kernel) cert_194.down⟩
  · exact ⟨59, irred_of_check (by decide +kernel) cert_195.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_196.down⟩
  · exact ⟨89, irred_of_check (by decide +kernel) cert_197.down⟩
  · exact ⟨181, irred_of_check (by decide +kernel) cert_198.down⟩
  · exact ⟨3011, irred_of_check (by decide +kernel) cert_199.down⟩
  · exact ⟨1783, irred_of_check (by decide +kernel) cert_200.down⟩
)

private noncomputable def block_10 : PLift (∀ n : Nat, 201 ≤ n → n ≤ 210 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_9 (by
  intro n hlo hhi
  have hcases : n = 201 ∨ n = 202 ∨ n = 203 ∨ n = 204 ∨ n = 205 ∨ n = 206 ∨ n = 207 ∨ n = 208 ∨ n = 209 ∨ n = 210 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨179, irred_of_check (by decide +kernel) cert_201.down⟩
  · exact ⟨8753, irred_of_check (by decide +kernel) cert_202.down⟩
  · exact ⟨71, irred_of_check (by decide +kernel) cert_203.down⟩
  · exact ⟨4217, irred_of_check (by decide +kernel) cert_204.down⟩
  · exact ⟨2657, irred_of_check (by decide +kernel) cert_205.down⟩
  · exact ⟨907, irred_of_check (by decide +kernel) cert_206.down⟩
  · exact ⟨293, irred_of_check (by decide +kernel) cert_207.down⟩
  · exact ⟨19, irred_of_check (by decide +kernel) cert_208.down⟩
  · exact ⟨1093, irred_of_check (by decide +kernel) cert_209.down⟩
  · exact ⟨2113, irred_of_check (by decide +kernel) cert_210.down⟩
)

private noncomputable def block_11 : PLift (∀ n : Nat, 211 ≤ n → n ≤ 220 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_10 (by
  intro n hlo hhi
  have hcases : n = 211 ∨ n = 212 ∨ n = 213 ∨ n = 214 ∨ n = 215 ∨ n = 216 ∨ n = 217 ∨ n = 218 ∨ n = 219 ∨ n = 220 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨977, irred_of_check (by decide +kernel) cert_211.down⟩
  · exact ⟨11, irred_of_check (by decide +kernel) cert_212.down⟩
  · exact ⟨1103, irred_of_check (by decide +kernel) cert_213.down⟩
  · exact ⟨641, irred_of_check (by decide +kernel) cert_214.down⟩
  · exact ⟨173, irred_of_check (by decide +kernel) cert_215.down⟩
  · exact ⟨4663, irred_of_check (by decide +kernel) cert_216.down⟩
  · exact ⟨311, irred_of_check (by decide +kernel) cert_217.down⟩
  · exact ⟨827, irred_of_check (by decide +kernel) cert_218.down⟩
  · exact ⟨1601, irred_of_check (by decide +kernel) cert_219.down⟩
  · exact ⟨439, irred_of_check (by decide +kernel) cert_220.down⟩
)

private noncomputable def block_12 : PLift (∀ n : Nat, 221 ≤ n → n ≤ 230 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_11 (by
  intro n hlo hhi
  have hcases : n = 221 ∨ n = 222 ∨ n = 223 ∨ n = 224 ∨ n = 225 ∨ n = 226 ∨ n = 227 ∨ n = 228 ∨ n = 229 ∨ n = 230 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1523, irred_of_check (by decide +kernel) cert_221.down⟩
  · exact ⟨113, irred_of_check (by decide +kernel) cert_222.down⟩
  · exact ⟨103, irred_of_check (by decide +kernel) cert_223.down⟩
  · exact ⟨2143, irred_of_check (by decide +kernel) cert_224.down⟩
  · exact ⟨1699, irred_of_check (by decide +kernel) cert_225.down⟩
  · exact ⟨1459, irred_of_check (by decide +kernel) cert_226.down⟩
  · exact ⟨1361, irred_of_check (by decide +kernel) cert_227.down⟩
  · exact ⟨9161, irred_of_check (by decide +kernel) cert_228.down⟩
  · exact ⟨463, irred_of_check (by decide +kernel) cert_229.down⟩
  · exact ⟨79, irred_of_check (by decide +kernel) cert_230.down⟩
)

private noncomputable def block_13 : PLift (∀ n : Nat, 231 ≤ n → n ≤ 240 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_12 (by
  intro n hlo hhi
  have hcases : n = 231 ∨ n = 232 ∨ n = 233 ∨ n = 234 ∨ n = 235 ∨ n = 236 ∨ n = 237 ∨ n = 238 ∨ n = 239 ∨ n = 240 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2543, irred_of_check (by decide +kernel) cert_231.down⟩
  · exact ⟨1997, irred_of_check (by decide +kernel) cert_232.down⟩
  · exact ⟨1033, irred_of_check (by decide +kernel) cert_233.down⟩
  · exact ⟨2647, irred_of_check (by decide +kernel) cert_234.down⟩
  · exact ⟨359, irred_of_check (by decide +kernel) cert_235.down⟩
  · exact ⟨163, irred_of_check (by decide +kernel) cert_236.down⟩
  · exact ⟨5701, irred_of_check (by decide +kernel) cert_237.down⟩
  · exact ⟨421, irred_of_check (by decide +kernel) cert_238.down⟩
  · exact ⟨379, irred_of_check (by decide +kernel) cert_239.down⟩
  · exact ⟨1439, irred_of_check (by decide +kernel) cert_240.down⟩
)

private noncomputable def block_14 : PLift (∀ n : Nat, 241 ≤ n → n ≤ 250 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_13 (by
  intro n hlo hhi
  have hcases : n = 241 ∨ n = 242 ∨ n = 243 ∨ n = 244 ∨ n = 245 ∨ n = 246 ∨ n = 247 ∨ n = 248 ∨ n = 249 ∨ n = 250 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨13, irred_of_check (by decide +kernel) cert_241.down⟩
  · exact ⟨1693, irred_of_check (by decide +kernel) cert_242.down⟩
  · exact ⟨941, irred_of_check (by decide +kernel) cert_243.down⟩
  · exact ⟨113, irred_of_check (by decide +kernel) cert_244.down⟩
  · exact ⟨4723, irred_of_check (by decide +kernel) cert_245.down⟩
  · exact ⟨1999, irred_of_check (by decide +kernel) cert_246.down⟩
  · exact ⟨1459, irred_of_check (by decide +kernel) cert_247.down⟩
  · exact ⟨809, irred_of_check (by decide +kernel) cert_248.down⟩
  · exact ⟨2309, irred_of_check (by decide +kernel) cert_249.down⟩
  · exact ⟨251, irred_of_check (by decide +kernel) cert_250.down⟩
)

private noncomputable def block_15 : PLift (∀ n : Nat, 251 ≤ n → n ≤ 260 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_14 (by
  intro n hlo hhi
  have hcases : n = 251 ∨ n = 252 ∨ n = 253 ∨ n = 254 ∨ n = 255 ∨ n = 256 ∨ n = 257 ∨ n = 258 ∨ n = 259 ∨ n = 260 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨10733, irred_of_check (by decide +kernel) cert_251.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_252.down⟩
  · exact ⟨1747, irred_of_check (by decide +kernel) cert_253.down⟩
  · exact ⟨2399, irred_of_check (by decide +kernel) cert_254.down⟩
  · exact ⟨127, irred_of_check (by decide +kernel) cert_255.down⟩
  · exact ⟨2557, irred_of_check (by decide +kernel) cert_256.down⟩
  · exact ⟨5237, irred_of_check (by decide +kernel) cert_257.down⟩
  · exact ⟨2801, irred_of_check (by decide +kernel) cert_258.down⟩
  · exact ⟨67, irred_of_check (by decide +kernel) cert_259.down⟩
  · exact ⟨3067, irred_of_check (by decide +kernel) cert_260.down⟩
)

private noncomputable def block_16 : PLift (∀ n : Nat, 261 ≤ n → n ≤ 270 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_15 (by
  intro n hlo hhi
  have hcases : n = 261 ∨ n = 262 ∨ n = 263 ∨ n = 264 ∨ n = 265 ∨ n = 266 ∨ n = 267 ∨ n = 268 ∨ n = 269 ∨ n = 270 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2311, irred_of_check (by decide +kernel) cert_261.down⟩
  · exact ⟨2371, irred_of_check (by decide +kernel) cert_262.down⟩
  · exact ⟨827, irred_of_check (by decide +kernel) cert_263.down⟩
  · exact ⟨347, irred_of_check (by decide +kernel) cert_264.down⟩
  · exact ⟨5107, irred_of_check (by decide +kernel) cert_265.down⟩
  · exact ⟨2719, irred_of_check (by decide +kernel) cert_266.down⟩
  · exact ⟨1451, irred_of_check (by decide +kernel) cert_267.down⟩
  · exact ⟨349, irred_of_check (by decide +kernel) cert_268.down⟩
  · exact ⟨5779, irred_of_check (by decide +kernel) cert_269.down⟩
  · exact ⟨1069, irred_of_check (by decide +kernel) cert_270.down⟩
)

private noncomputable def block_17 : PLift (∀ n : Nat, 271 ≤ n → n ≤ 280 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_16 (by
  intro n hlo hhi
  have hcases : n = 271 ∨ n = 272 ∨ n = 273 ∨ n = 274 ∨ n = 275 ∨ n = 276 ∨ n = 277 ∨ n = 278 ∨ n = 279 ∨ n = 280 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2971, irred_of_check (by decide +kernel) cert_271.down⟩
  · exact ⟨347, irred_of_check (by decide +kernel) cert_272.down⟩
  · exact ⟨1423, irred_of_check (by decide +kernel) cert_273.down⟩
  · exact ⟨5477, irred_of_check (by decide +kernel) cert_274.down⟩
  · exact ⟨4153, irred_of_check (by decide +kernel) cert_275.down⟩
  · exact ⟨2111, irred_of_check (by decide +kernel) cert_276.down⟩
  · exact ⟨2693, irred_of_check (by decide +kernel) cert_277.down⟩
  · exact ⟨73, irred_of_check (by decide +kernel) cert_278.down⟩
  · exact ⟨1747, irred_of_check (by decide +kernel) cert_279.down⟩
  · exact ⟨439, irred_of_check (by decide +kernel) cert_280.down⟩
)

private noncomputable def block_18 : PLift (∀ n : Nat, 281 ≤ n → n ≤ 290 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_17 (by
  intro n hlo hhi
  have hcases : n = 281 ∨ n = 282 ∨ n = 283 ∨ n = 284 ∨ n = 285 ∨ n = 286 ∨ n = 287 ∨ n = 288 ∨ n = 289 ∨ n = 290 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2039, irred_of_check (by decide +kernel) cert_281.down⟩
  · exact ⟨449, irred_of_check (by decide +kernel) cert_282.down⟩
  · exact ⟨2269, irred_of_check (by decide +kernel) cert_283.down⟩
  · exact ⟨2677, irred_of_check (by decide +kernel) cert_284.down⟩
  · exact ⟨2903, irred_of_check (by decide +kernel) cert_285.down⟩
  · exact ⟨2683, irred_of_check (by decide +kernel) cert_286.down⟩
  · exact ⟨137, irred_of_check (by decide +kernel) cert_287.down⟩
  · exact ⟨37, irred_of_check (by decide +kernel) cert_288.down⟩
  · exact ⟨6983, irred_of_check (by decide +kernel) cert_289.down⟩
  · exact ⟨5273, irred_of_check (by decide +kernel) cert_290.down⟩
)

private noncomputable def block_19 : PLift (∀ n : Nat, 291 ≤ n → n ≤ 300 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_18 (by
  intro n hlo hhi
  have hcases : n = 291 ∨ n = 292 ∨ n = 293 ∨ n = 294 ∨ n = 295 ∨ n = 296 ∨ n = 297 ∨ n = 298 ∨ n = 299 ∨ n = 300 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2203, irred_of_check (by decide +kernel) cert_291.down⟩
  · exact ⟨137, irred_of_check (by decide +kernel) cert_292.down⟩
  · exact ⟨1201, irred_of_check (by decide +kernel) cert_293.down⟩
  · exact ⟨251, irred_of_check (by decide +kernel) cert_294.down⟩
  · exact ⟨947, irred_of_check (by decide +kernel) cert_295.down⟩
  · exact ⟨991, irred_of_check (by decide +kernel) cert_296.down⟩
  · exact ⟨491, irred_of_check (by decide +kernel) cert_297.down⟩
  · exact ⟨967, irred_of_check (by decide +kernel) cert_298.down⟩
  · exact ⟨953, irred_of_check (by decide +kernel) cert_299.down⟩
  · exact ⟨2027, irred_of_check (by decide +kernel) cert_300.down⟩
)

private noncomputable def block_20 : PLift (∀ n : Nat, 301 ≤ n → n ≤ 310 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_19 (by
  intro n hlo hhi
  have hcases : n = 301 ∨ n = 302 ∨ n = 303 ∨ n = 304 ∨ n = 305 ∨ n = 306 ∨ n = 307 ∨ n = 308 ∨ n = 309 ∨ n = 310 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, irred_of_check (by decide +kernel) cert_301.down⟩
  · exact ⟨18191, irred_of_check (by decide +kernel) cert_302.down⟩
  · exact ⟨1493, irred_of_check (by decide +kernel) cert_303.down⟩
  · exact ⟨10193, irred_of_check (by decide +kernel) cert_304.down⟩
  · exact ⟨293, irred_of_check (by decide +kernel) cert_305.down⟩
  · exact ⟨181, irred_of_check (by decide +kernel) cert_306.down⟩
  · exact ⟨367, irred_of_check (by decide +kernel) cert_307.down⟩
  · exact ⟨6689, irred_of_check (by decide +kernel) cert_308.down⟩
  · exact ⟨1171, irred_of_check (by decide +kernel) cert_309.down⟩
  · exact ⟨359, irred_of_check (by decide +kernel) cert_310.down⟩
)

private noncomputable def block_21 : PLift (∀ n : Nat, 311 ≤ n → n ≤ 320 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_20 (by
  intro n hlo hhi
  have hcases : n = 311 ∨ n = 312 ∨ n = 313 ∨ n = 314 ∨ n = 315 ∨ n = 316 ∨ n = 317 ∨ n = 318 ∨ n = 319 ∨ n = 320 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1553, irred_of_check (by decide +kernel) cert_311.down⟩
  · exact ⟨173, irred_of_check (by decide +kernel) cert_312.down⟩
  · exact ⟨1117, irred_of_check (by decide +kernel) cert_313.down⟩
  · exact ⟨2689, irred_of_check (by decide +kernel) cert_314.down⟩
  · exact ⟨1447, irred_of_check (by decide +kernel) cert_315.down⟩
  · exact ⟨2551, irred_of_check (by decide +kernel) cert_316.down⟩
  · exact ⟨1087, irred_of_check (by decide +kernel) cert_317.down⟩
  · exact ⟨727, irred_of_check (by decide +kernel) cert_318.down⟩
  · exact ⟨557, irred_of_check (by decide +kernel) cert_319.down⟩
  · exact ⟨919, irred_of_check (by decide +kernel) cert_320.down⟩
)

private noncomputable def block_22 : PLift (∀ n : Nat, 321 ≤ n → n ≤ 330 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_21 (by
  intro n hlo hhi
  have hcases : n = 321 ∨ n = 322 ∨ n = 323 ∨ n = 324 ∨ n = 325 ∨ n = 326 ∨ n = 327 ∨ n = 328 ∨ n = 329 ∨ n = 330 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3643, irred_of_check (by decide +kernel) cert_321.down⟩
  · exact ⟨4099, irred_of_check (by decide +kernel) cert_322.down⟩
  · exact ⟨2939, irred_of_check (by decide +kernel) cert_323.down⟩
  · exact ⟨9161, irred_of_check (by decide +kernel) cert_324.down⟩
  · exact ⟨911, irred_of_check (by decide +kernel) cert_325.down⟩
  · exact ⟨1249, irred_of_check (by decide +kernel) cert_326.down⟩
  · exact ⟨4421, irred_of_check (by decide +kernel) cert_327.down⟩
  · exact ⟨1613, irred_of_check (by decide +kernel) cert_328.down⟩
  · exact ⟨1613, irred_of_check (by decide +kernel) cert_329.down⟩
  · exact ⟨523, irred_of_check (by decide +kernel) cert_330.down⟩
)

private noncomputable def block_23 : PLift (∀ n : Nat, 331 ≤ n → n ≤ 340 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_22 (by
  intro n hlo hhi
  have hcases : n = 331 ∨ n = 332 ∨ n = 333 ∨ n = 334 ∨ n = 335 ∨ n = 336 ∨ n = 337 ∨ n = 338 ∨ n = 339 ∨ n = 340 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2027, irred_of_check (by decide +kernel) cert_331.down⟩
  · exact ⟨167, irred_of_check (by decide +kernel) cert_332.down⟩
  · exact ⟨887, irred_of_check (by decide +kernel) cert_333.down⟩
  · exact ⟨3229, irred_of_check (by decide +kernel) cert_334.down⟩
  · exact ⟨503, irred_of_check (by decide +kernel) cert_335.down⟩
  · exact ⟨757, irred_of_check (by decide +kernel) cert_336.down⟩
  · exact ⟨4639, irred_of_check (by decide +kernel) cert_337.down⟩
  · exact ⟨971, irred_of_check (by decide +kernel) cert_338.down⟩
  · exact ⟨331, irred_of_check (by decide +kernel) cert_339.down⟩
  · exact ⟨199, irred_of_check (by decide +kernel) cert_340.down⟩
)

private noncomputable def block_24 : PLift (∀ n : Nat, 341 ≤ n → n ≤ 350 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_23 (by
  intro n hlo hhi
  have hcases : n = 341 ∨ n = 342 ∨ n = 343 ∨ n = 344 ∨ n = 345 ∨ n = 346 ∨ n = 347 ∨ n = 348 ∨ n = 349 ∨ n = 350 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1213, irred_of_check (by decide +kernel) cert_341.down⟩
  · exact ⟨631, irred_of_check (by decide +kernel) cert_342.down⟩
  · exact ⟨293, irred_of_check (by decide +kernel) cert_343.down⟩
  · exact ⟨8423, irred_of_check (by decide +kernel) cert_344.down⟩
  · exact ⟨2633, irred_of_check (by decide +kernel) cert_345.down⟩
  · exact ⟨2441, irred_of_check (by decide +kernel) cert_346.down⟩
  · exact ⟨13537, irred_of_check (by decide +kernel) cert_347.down⟩
  · exact ⟨9781, irred_of_check (by decide +kernel) cert_348.down⟩
  · exact ⟨3323, irred_of_check (by decide +kernel) cert_349.down⟩
  · exact ⟨499, irred_of_check (by decide +kernel) cert_350.down⟩
)

private noncomputable def block_25 : PLift (∀ n : Nat, 351 ≤ n → n ≤ 360 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_24 (by
  intro n hlo hhi
  have hcases : n = 351 ∨ n = 352 ∨ n = 353 ∨ n = 354 ∨ n = 355 ∨ n = 356 ∨ n = 357 ∨ n = 358 ∨ n = 359 ∨ n = 360 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨89, irred_of_check (by decide +kernel) cert_351.down⟩
  · exact ⟨1559, irred_of_check (by decide +kernel) cert_352.down⟩
  · exact ⟨433, irred_of_check (by decide +kernel) cert_353.down⟩
  · exact ⟨8623, irred_of_check (by decide +kernel) cert_354.down⟩
  · exact ⟨10729, irred_of_check (by decide +kernel) cert_355.down⟩
  · exact ⟨607, irred_of_check (by decide +kernel) cert_356.down⟩
  · exact ⟨2437, irred_of_check (by decide +kernel) cert_357.down⟩
  · exact ⟨1229, irred_of_check (by decide +kernel) cert_358.down⟩
  · exact ⟨2477, irred_of_check (by decide +kernel) cert_359.down⟩
  · exact ⟨563, irred_of_check (by decide +kernel) cert_360.down⟩
)

private noncomputable def block_26 : PLift (∀ n : Nat, 361 ≤ n → n ≤ 370 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_25 (by
  intro n hlo hhi
  have hcases : n = 361 ∨ n = 362 ∨ n = 363 ∨ n = 364 ∨ n = 365 ∨ n = 366 ∨ n = 367 ∨ n = 368 ∨ n = 369 ∨ n = 370 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨10343, irred_of_check (by decide +kernel) cert_361.down⟩
  · exact ⟨7451, irred_of_check (by decide +kernel) cert_362.down⟩
  · exact ⟨5167, irred_of_check (by decide +kernel) cert_363.down⟩
  · exact ⟨311, irred_of_check (by decide +kernel) cert_364.down⟩
  · exact ⟨8447, irred_of_check (by decide +kernel) cert_365.down⟩
  · exact ⟨443, irred_of_check (by decide +kernel) cert_366.down⟩
  · exact ⟨1289, irred_of_check (by decide +kernel) cert_367.down⟩
  · exact ⟨409, irred_of_check (by decide +kernel) cert_368.down⟩
  · exact ⟨2399, irred_of_check (by decide +kernel) cert_369.down⟩
  · exact ⟨4243, irred_of_check (by decide +kernel) cert_370.down⟩
)

private noncomputable def block_27 : PLift (∀ n : Nat, 371 ≤ n → n ≤ 380 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_26 (by
  intro n hlo hhi
  have hcases : n = 371 ∨ n = 372 ∨ n = 373 ∨ n = 374 ∨ n = 375 ∨ n = 376 ∨ n = 377 ∨ n = 378 ∨ n = 379 ∨ n = 380 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨191, irred_of_check (by decide +kernel) cert_371.down⟩
  · exact ⟨1217, irred_of_check (by decide +kernel) cert_372.down⟩
  · exact ⟨1237, irred_of_check (by decide +kernel) cert_373.down⟩
  · exact ⟨1181, irred_of_check (by decide +kernel) cert_374.down⟩
  · exact ⟨8539, irred_of_check (by decide +kernel) cert_375.down⟩
  · exact ⟨2819, irred_of_check (by decide +kernel) cert_376.down⟩
  · exact ⟨1879, irred_of_check (by decide +kernel) cert_377.down⟩
  · exact ⟨2089, irred_of_check (by decide +kernel) cert_378.down⟩
  · exact ⟨2749, irred_of_check (by decide +kernel) cert_379.down⟩
  · exact ⟨2399, irred_of_check (by decide +kernel) cert_380.down⟩
)

private noncomputable def block_28 : PLift (∀ n : Nat, 381 ≤ n → n ≤ 390 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_27 (by
  intro n hlo hhi
  have hcases : n = 381 ∨ n = 382 ∨ n = 383 ∨ n = 384 ∨ n = 385 ∨ n = 386 ∨ n = 387 ∨ n = 388 ∨ n = 389 ∨ n = 390 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2687, irred_of_check (by decide +kernel) cert_381.down⟩
  · exact ⟨3413, irred_of_check (by decide +kernel) cert_382.down⟩
  · exact ⟨3739, irred_of_check (by decide +kernel) cert_383.down⟩
  · exact ⟨1093, irred_of_check (by decide +kernel) cert_384.down⟩
  · exact ⟨1103, irred_of_check (by decide +kernel) cert_385.down⟩
  · exact ⟨4603, irred_of_check (by decide +kernel) cert_386.down⟩
  · exact ⟨2161, irred_of_check (by decide +kernel) cert_387.down⟩
  · exact ⟨10909, irred_of_check (by decide +kernel) cert_388.down⟩
  · exact ⟨1747, irred_of_check (by decide +kernel) cert_389.down⟩
  · exact ⟨17981, irred_of_check (by decide +kernel) cert_390.down⟩
)

private noncomputable def block_29 : PLift (∀ n : Nat, 391 ≤ n → n ≤ 400 →
    ∃ p : Nat, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (OMA.S_oeis_a385676.sigmaPoly n p)) := chain block_28 (by
  intro n hlo hhi
  have hcases : n = 391 ∨ n = 392 ∨ n = 393 ∨ n = 394 ∨ n = 395 ∨ n = 396 ∨ n = 397 ∨ n = 398 ∨ n = 399 ∨ n = 400 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨83, irred_of_check (by decide +kernel) cert_391.down⟩
  · exact ⟨11821, irred_of_check (by decide +kernel) cert_392.down⟩
  · exact ⟨1733, irred_of_check (by decide +kernel) cert_393.down⟩
  · exact ⟨4549, irred_of_check (by decide +kernel) cert_394.down⟩
  · exact ⟨397, irred_of_check (by decide +kernel) cert_395.down⟩
  · exact ⟨2887, irred_of_check (by decide +kernel) cert_396.down⟩
  · exact ⟨6113, irred_of_check (by decide +kernel) cert_397.down⟩
  · exact ⟨859, irred_of_check (by decide +kernel) cert_398.down⟩
  · exact ⟨2357, irred_of_check (by decide +kernel) cert_399.down⟩
  · exact ⟨491, irred_of_check (by decide +kernel) cert_400.down⟩
)

end A385676Cert

theorem OMA.solution : OMA.R_oeis_a385676_R1_H2_R1.H1 := by
  intro n hn1 hn2
  by_cases h_250 : n ≤ 250
  ·
    by_cases h_180 : n ≤ 180
    ·
      by_cases h_140 : n ≤ 140
      ·
        by_cases h_120 : n ≤ 120
        ·
          by_cases h_110 : n ≤ 110
          ·
            exact A385676Cert.block_0.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_1.down n (by omega) (by omega)
        ·
          by_cases h_130 : n ≤ 130
          ·
            exact A385676Cert.block_2.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_3.down n (by omega) (by omega)
      ·
        by_cases h_160 : n ≤ 160
        ·
          by_cases h_150 : n ≤ 150
          ·
            exact A385676Cert.block_4.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_5.down n (by omega) (by omega)
        ·
          by_cases h_170 : n ≤ 170
          ·
            exact A385676Cert.block_6.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_7.down n (by omega) (by omega)
    ·
      by_cases h_220 : n ≤ 220
      ·
        by_cases h_200 : n ≤ 200
        ·
          by_cases h_190 : n ≤ 190
          ·
            exact A385676Cert.block_8.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_9.down n (by omega) (by omega)
        ·
          by_cases h_210 : n ≤ 210
          ·
            exact A385676Cert.block_10.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_11.down n (by omega) (by omega)
      ·
        by_cases h_240 : n ≤ 240
        ·
          by_cases h_230 : n ≤ 230
          ·
            exact A385676Cert.block_12.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_13.down n (by omega) (by omega)
        ·
          exact A385676Cert.block_14.down n (by omega) (by omega)
  ·
    by_cases h_330 : n ≤ 330
    ·
      by_cases h_290 : n ≤ 290
      ·
        by_cases h_270 : n ≤ 270
        ·
          by_cases h_260 : n ≤ 260
          ·
            exact A385676Cert.block_15.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_16.down n (by omega) (by omega)
        ·
          by_cases h_280 : n ≤ 280
          ·
            exact A385676Cert.block_17.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_18.down n (by omega) (by omega)
      ·
        by_cases h_310 : n ≤ 310
        ·
          by_cases h_300 : n ≤ 300
          ·
            exact A385676Cert.block_19.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_20.down n (by omega) (by omega)
        ·
          by_cases h_320 : n ≤ 320
          ·
            exact A385676Cert.block_21.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_22.down n (by omega) (by omega)
    ·
      by_cases h_370 : n ≤ 370
      ·
        by_cases h_350 : n ≤ 350
        ·
          by_cases h_340 : n ≤ 340
          ·
            exact A385676Cert.block_23.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_24.down n (by omega) (by omega)
        ·
          by_cases h_360 : n ≤ 360
          ·
            exact A385676Cert.block_25.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_26.down n (by omega) (by omega)
      ·
        by_cases h_390 : n ≤ 390
        ·
          by_cases h_380 : n ≤ 380
          ·
            exact A385676Cert.block_27.down n (by omega) (by omega)
          ·
            exact A385676Cert.block_28.down n (by omega) (by omega)
        ·
          exact A385676Cert.block_29.down n (by omega) (by omega)
