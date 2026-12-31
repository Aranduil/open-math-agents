import OMAReductions.R_oeis_a224480_R2_H2_R1

-- Step oeis-a224480.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a224480.R2.H2.R1
-- Source: proofs/oeis-a224480.R1.H2.R1.H1.lean (PR #370502 by @justinehler) and proofs/oeis-a224480.R1.H1.lean (PR #213835 by @Qwer2077)
-- Credit: @huurou, @justinehler, @Qwer2077

open Polynomial

namespace A224480Cert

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

def primes400 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]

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

def buildF (n q : Nat) : Nat := buildFOuter q 25 n primes400 1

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
  let G := swarModExact q mu mask25N1 onesN1 hqOnesN1 (Nat.land (buildG n q mu F) (16383 * onesN1))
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
              (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN))) fun u =>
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

def checkMeta (n q : Nat) (pfs : List Nat) : Bool :=
  (2 ≤ n) && (n ≤ 400) && isPrimeBool q && (q < 16384) && (q ≤ (n + 4) * (n + 5) + 1) &&
  pfs.all (fun r => isPrimeBool r && n % r == 0) && (stripAll pfs n == 1)

def noPrimeGapGo : Nat → Nat → Nat → Bool
  | 0, cur, hi => cur >= hi
  | fuel + 1, cur, hi =>
    if cur >= hi then true
    else if isPrimeBool cur then false
    else noPrimeGapGo fuel (cur + 1) hi

def checkPrimesInner : Nat → Nat → List Nat → (Bool × Nat × List Nat)
  | 0, cur, ps => (true, cur, ps)
  | _ + 1, cur, [] => (false, cur, [])
  | k + 1, cur, p :: ps =>
    if p < cur || p >= 3000 || !isPrimeBool p || !noPrimeGapGo 40 cur p then (false, cur, ps)
    else checkPrimesInner k (p + 1) ps

def checkPrimesOuter : Nat → Nat → List Nat → Bool
  | 0, _, ps => ps.isEmpty
  | k + 1, cur, ps =>
    match checkPrimesInner 20 cur ps with
    | (false, _, _) => false
    | (true, cur', ps') => checkPrimesOuter k cur' ps'

private noncomputable def primes400_check : PLift (checkPrimesOuter 20 0 primes400 = true) := ⟨by decide +kernel⟩
private noncomputable def cert_3 : PLift (checkIrred 3 2 1 0x3 [3] = true) := chain primes400_check (by decide +kernel)
private noncomputable def cert_5 : PLift (checkIrred 5 2 1 0xd [5] = true) := chain cert_3 (by decide +kernel)
private noncomputable def cert_7 : PLift (checkIrred 7 2 1 0x35 [7] = true) := chain cert_5 (by decide +kernel)
private noncomputable def cert_9 : PLift (checkIrred 9 13 4 0xc2c863038 [3] = true) := chain cert_7 (by decide +kernel)
private noncomputable def cert_11 : PLift (checkIrred 11 5 3 0xc86c349b [11] = true) := chain cert_9 (by decide +kernel)
private noncomputable def cert_13 : PLift (checkIrred 13 2 1 0xd55 [13] = true) := chain cert_11 (by decide +kernel)
private noncomputable def cert_15 : PLift (checkIrred 15 2 1 0xd64 [3, 5] = true) := chain cert_13 (by decide +kernel)
private noncomputable def cert_17 : PLift (checkIrred 17 43 6 0x361f8d284874328a7d635c862 [17] = true) := chain cert_15 (by decide +kernel)
private noncomputable def cert_19 : PLift (checkIrred 19 17 5 0x1032012d12dc6834c480210 [19] = true) := chain cert_17 (by decide +kernel)
private noncomputable def cert_21 : PLift (checkIrred 21 131 8 0x360b15215527046f203f4f79054b29140e0e334306 [3, 7] = true) := chain cert_19 (by decide +kernel)
private noncomputable def cert_23 : PLift (checkIrred 23 2 1 0x355555 [23] = true) := chain cert_21 (by decide +kernel)
private noncomputable def cert_25 : PLift (checkIrred 25 137 8 0x1f6b435c263280221e4605263e6a2c0b46066e5868425c3d27 [5] = true) := chain cert_23 (by decide +kernel)
private noncomputable def cert_27 : PLift (checkIrred 27 13 4 0x817b322739389844522a4924a5b [3] = true) := chain cert_25 (by decide +kernel)
private noncomputable def cert_29 : PLift (checkIrred 29 509 9 0x1b14d62c137c7a29dbd2220475cce005b6fe4062f0a0c49dd6ab52a547e21c5ff9 [29] = true) := chain cert_27 (by decide +kernel)
private noncomputable def cert_31 : PLift (checkIrred 31 137 8 0x1b1d0559155d64637f5c6d6d3235827667601f557e4e2e1c066a2516452a27 [31] = true) := chain cert_29 (by decide +kernel)
private noncomputable def cert_33 : PLift (checkIrred 33 877 10 0x2172b1eeb31b5345dec983d48c3b464b7636ff8ae848aa8f42721556121bb528b3190395833e5528c1d [3, 11] = true) := chain cert_31 (by decide +kernel)
private noncomputable def cert_35 : PLift (checkIrred 35 13 4 0xa7699cc36c14881ca51319a1112355b00a [5, 7] = true) := chain cert_33 (by decide +kernel)
private noncomputable def cert_37 : PLift (checkIrred 37 2 1 0xd55555555 [37] = true) := chain cert_35 (by decide +kernel)
private noncomputable def cert_39 : PLift (checkIrred 39 389 9 0x20295525b1b24e40b50e440986d259a6c3961e4ba134fb1df40e1bd99bf747b96abc76881fa4671a41bd6017 [3, 13] = true) := chain cert_37 (by decide +kernel)
private noncomputable def cert_41 : PLift (checkIrred 41 277 9 0xa5590a0bab71a9f90c8f1e3fdb0b288bd8d01d23abe04540b1f12c6764b757a54322b1fe3e563a426362a93d32d1 [41] = true) := chain cert_39 (by decide +kernel)
private noncomputable def cert_43 : PLift (checkIrred 43 433 9 0x128588f14c01359339cc25ca28793547320d27b469d4746eb812c3b88692661620428151c2dda8f7007c320190db09f9b [43] = true) := chain cert_41 (by decide +kernel)
private noncomputable def cert_45 : PLift (checkIrred 45 107 7 0x481b96032ac55be06425621cd4f29d2657442b1a439ad1546503cf3280c2d4280d33a71f62c0f41 [3, 5] = true) := chain cert_43 (by decide +kernel)
private noncomputable def cert_47 : PLift (checkIrred 47 2 1 0x355555555555 [47] = true) := chain cert_45 (by decide +kernel)
private noncomputable def cert_49 : PLift (checkIrred 49 79 7 0x429b2c04790940c35ea1f9c7730ac224246267c8ce15041c22d50b8e1004757371e30a885ebceb67c204ce [7] = true) := chain cert_47 (by decide +kernel)
private noncomputable def cert_51 : PLift (checkIrred 51 571 10 0x95451a79a2e7a5d232c918cd718e4296c58431e09239c5256187958c2882b2d62843db12a21665cb763192831c94f95c421384aa253dc742e0052510f6b80a [3, 17] = true) := chain cert_49 (by decide +kernel)
private noncomputable def cert_53 : PLift (checkIrred 53 463 9 0x1a1a46d101a42f9ad2aef9bbc521bb153685460e55db7bb277b545f959ebe7639abdaf3506938910c11ae61465d3e5be06193a123361b4379edf2338 [53] = true) := chain cert_51 (by decide +kernel)
private noncomputable def cert_55 : PLift (checkIrred 55 53 6 0x29492362858184ae7827951b4fb57ab129100eb7254f81f77195e24ec18a1a41069f39d11e9f362660f [5, 11] = true) := chain cert_53 (by decide +kernel)
private noncomputable def cert_57 : PLift (checkIrred 57 547 10 0x17f0d4db4994f720a940847708bb2e1d9309010b13a4353a0f5c1760f11f8f44fc575456821422241d101079358947c181141f14de17654fb209735890538411534a963a200943c [3, 19] = true) := chain cert_55 (by decide +kernel)
private noncomputable def cert_59 : PLift (checkIrred 59 97 7 0xb633ca2c60a69c526413e1949f804419d6ea10c2355e8bd624de9706a61dd365c284308d98daf60d511706d5f355c55492767b6 [59] = true) := chain cert_57 (by decide +kernel)
private noncomputable def cert_61 : PLift (checkIrred 61 97 7 0x3da67ccc4489efa1796601a8666917107eec0769461107344d764a63bc404a34130ad0442b00db929311047f1d7971f5c21b4f500af [61] = true) := chain cert_59 (by decide +kernel)
private noncomputable def cert_63 : PLift (checkIrred 63 2 1 0x2cdbc5ce0d8e18 [3, 7] = true) := chain cert_61 (by decide +kernel)
private noncomputable def cert_65 : PLift (checkIrred 65 983 10 0x308622ca8ef3a02236d4c25076173badb043cac65aaea57d7d135d199cee22a07cf68c9be33d02bcd9ad88e5d0dfdc51d4ca72e6a2a041845eb84c9cf4499434a5dc6a5460e2fb9a8ed1bf4ac97b32530a4 [5, 13] = true) := chain cert_63 (by decide +kernel)
private noncomputable def cert_67 : PLift (checkIrred 67 157 8 0x91483489906d82988a648975341a098f2e693073463d271c52475b73828e9a737e352915169b7b2f87159a463b66321c0e720e264e51523498763d35334775008f107f [67] = true) := chain cert_65 (by decide +kernel)
private noncomputable def cert_69 : PLift (checkIrred 69 103 7 0xfcd7b22d96b575f8af8f13c092a22503ed58416b092307ec245d09aaa443625c3490ce6b29438eac4265e40da6daa358655022165b60a88c82e79a9d [3, 23] = true) := chain cert_67 (by decide +kernel)
private noncomputable def cert_71 : PLift (checkIrred 71 293 9 0x4407cac791c150c01e94a329306235601d6113dd4ed0208454ad300885c796c2889c3819a042ca27ca3cbe2e9024de69515a413ebc293b1aa4a39a1d350f0c114660b47834bcf2149cdcb15854914122 [71] = true) := chain cert_69 (by decide +kernel)
private noncomputable def cert_73 : PLift (checkIrred 73 547 10 0x158320e3e5f181195388cc045c75e15c7182c121310e85f43cb0085a5818367f05e03c801f8bf1d6096c4436b13127c138059e52ddf06df92089d315515399c359310fde9548e94799b7bdb06245d61d795cdfd23ce2449743558b [73] = true) := chain cert_71 (by decide +kernel)
private noncomputable def cert_75 : PLift (checkIrred 75 3 2 0x26aa5051914486488a05a8aa65929546aa6992 [3, 5] = true) := chain cert_73 (by decide +kernel)
private noncomputable def cert_77 : PLift (checkIrred 77 137 8 0x560406f3913575a15433a50122e65661d236f00033f616f47584e2a3e7f0d7b817a0c305878120b63245e025a0b12161d274b24615a102a5300127c15106d6a60411b401988357213531a6334 [7, 11] = true) := chain cert_75 (by decide +kernel)
private noncomputable def cert_79 : PLift (checkIrred 79 211 8 0x95a2096a83b3a259557fbc06ceb8a16227bd8f62998a4a9d882dbf6bac5ac6186323515fb67063468a26990935bf552055b677a774c41c9c4ca4ab50a1592e321b2982cb838f2236482cbc8a839105 [79] = true) := chain cert_77 (by decide +kernel)
private noncomputable def cert_81 : PLift (checkIrred 81 773 10 0x1ceae892b581f7eebd126aaa8a544cd42a349e6d1109547e5cc62a79ec2a24e6a4b69c56460432b3c4f4140e559e6bb8d0762958c477bac744213f27c933c26e984984ee5135ac96641f6c2f346842318880c9f2458687eee003adeb0e43abaf26381587eee [3] = true) := chain cert_79 (by decide +kernel)
private noncomputable def cert_83 : PLift (checkIrred 83 457 9 0x3ae70e4198184db0063834404a7ecd2773d5267223e1c6c1bba14adcae399a6a01b3bd3db2b3cde1bcf5221406d7af14a306513b3dbec9e0f3271df2aa317d31ebd8da0900677606084ccb8c436b7d6b4c01080b3c94b887436eea4461a [83] = true) := chain cert_81 (by decide +kernel)
private noncomputable def cert_85 : PLift (checkIrred 85 2 1 0x1c6357c7beb557e52b0d1a [5, 17] = true) := chain cert_83 (by decide +kernel)
private noncomputable def cert_87 : PLift (checkIrred 87 691 10 0x96715ee9199d9e82d028222feab4c9dc8915212cbc6cd76ac8775e0732e93b899b761e9a7ad3f67db278d570ace1a044d7626b3d0b5959fd87e80534e841589aa981141be4199b1d09437a471342533a0022dc080a86631cf26c810c530a94c18ddfe21840524186e106961a5 [3, 29] = true) := chain cert_85 (by decide +kernel)
private noncomputable def cert_89 : PLift (checkIrred 89 1361 11 0x3948d6b05959740ac1c0f0c893fea864a2c941a03d6db2858c5aca6bba21a108b33cd0409ac978de850e04339bd7873263b8731c81a269b241d4d84b242318f0c949309a7073df51352743c8b395c33721d4cbe31b08c91b49635abd11f3d976caa10d939695045fcd1e1b683c14896346d76a38b910e72530901 [89] = true) := chain cert_87 (by decide +kernel)
private noncomputable def cert_91 : PLift (checkIrred 91 1787 11 0x12fbb8fdd9806a9dcd9ef9769f17d3560a5be8fca40320c663baae6bdda05fda36f59821076d4cc2d41d23e348863a0a98f7a8f6868cfa10a78236177ada98f9a4d291646dca537e009e216bfa1e472ad82404b039df42a8c753d1f7fb2985e0be6fd1296da31b47089a1cb8d6d42756af9a4574112e3fc69beb29b84 [7, 13] = true) := chain cert_89 (by decide +kernel)
private noncomputable def cert_93 : PLift (checkIrred 93 3433 12 0x9f18ce983109b0b79a1c8cd99fba52351b69ac6cda8888135c7cd8bbdd4f7d08a30d8b1554ac441441878120434ff4ebaab04a64b3afc7f8f24c183dae74072160a09790b68b5b270d328cb6b94cc37a4f39485481795e2c94f8b307d748450716aa1dc46b804f0c5c792203bdcbf41127a966d2590b4be2a2a7411db78a0804cd25d0e1238289bdeabc823 [3, 31] = true) := chain cert_91 (by decide +kernel)
private noncomputable def cert_95 : PLift (checkIrred 95 383 9 0x42854714dc3654df9183800608c1997b5411461484897b6a46a12b014421179b2a389e79c9218a5269181a8d87cace55dae97a16355e43597127f926151d62b50aae110a3060cd76454003a3484a7f6b7b5b2aea04c1f1231e309aef13258b926a9f77d0ac60b76894be27 [5, 19] = true) := chain cert_93 (by decide +kernel)
private noncomputable def cert_97 : PLift (checkIrred 97 43 6 0xe8943585909d41e009f10a5d09854c618955231c8d921c84a1686474911226d940965178088f4a00580dd1e63264962c18953c79db8164c81a035b34d2571453269c64dc14f0867c4 [97] = true) := chain cert_95 (by decide +kernel)
private noncomputable def cert_99 : PLift (checkIrred 99 2111 12 0x1065d44073f07164ef5287bd61d20d5bf57f74c25213b59f3421cc7fe11c19a1842226a92a03fe10332d7bc3311e319d1e162d3c40975ec7c383e6b11755d517609b6380ed65d18a7de7a26e30b97f747f42e40f17c6a923d6e57fb30469979b35a33455d0ef3931555571813781dc6ab0097f31ce39b47a5ca0e16ad61134918e6ee7de4693c281e1c145742f47274f2090d25ae [3, 11] = true) := chain cert_97 (by decide +kernel)
private noncomputable def cert_101 : PLift (checkIrred 101 23 5 0xaa5d3b41c73b8e61390338e830d9f61306f5c23419ce6a8545a483348549615f24a64ea8287620832ca4929a0a0c0c563dcba85756a12d1ad231da6295190 [101] = true) := chain cert_99 (by decide +kernel)
private noncomputable def cert_103 : PLift (checkIrred 103 107 7 0x73320080f3bcce0c41e1cf061ac880329cf6691684ece927ecdb146f3d3c0d17acb2093e99670cdb1d953e72b567d601bf246a05ca1b87c54efe080ed0b4aa915be8856a485c25ccc8ed58c5d2f158f3b55ad915788668044a3c [103] = true) := chain cert_101 (by decide +kernel)
private noncomputable def cert_105 : PLift (checkIrred 105 139 8 0x82740d626f571925504431555c523482085d0632003b71613f810e4c0b150e42702a816c7e6f6054056324160d3b65355788354054266466226b7827193a206f3a52625d231d3b8712612e001a028a22633109233e5e6f5f5b7a4869461230331c5c5e05345e632822 [3, 5, 7] = true) := chain cert_103 (by decide +kernel)
private noncomputable def cert_107 : PLift (checkIrred 107 1747 11 0x8aae6bfb990a4031936662f3f50c0956f3e32b3771e61b67dc989a027dac8ddd60059880b15b23ff3b6c2d0694cb91ed53cec2ec68ca3ab2e129aebe097cdf67abb4ed1099c718430d03456ba2f206603a2da03d155b553acd1f32da6e82147ed2ea0e4062f92e3bd801bfe7e06b5bb628d789323f0d0b371b945dce89c70bd18424053579a27e6bbbc26f465fc8fa6d465c6c [107] = true) := chain cert_105 (by decide +kernel)
private noncomputable def cert_109 : PLift (checkIrred 109 97 7 0xdbc8ac89ac52e9304298308f4590aaf524838b512177d4e1082714a4188287ad9c2c69a4651694986263590555d1b494940804d6aa1f112398154f163d662454c5888d2c825456f66aafaa2ebb19a44bc37e0ecb451727a3595d7a5ba1e007 [109] = true) := chain cert_107 (by decide +kernel)
private noncomputable def cert_111 : PLift (checkIrred 111 1901 11 0x871793c84713d9bc7d9658701daa01d64943b65639e805e038835a5bd39e67921695a3a94516c8f5a0cb6b1050138f309843733287b9efa16f5578ac6f625b19b8866eaf4c3408d9155d5b4fa6f767dab6a4b41bd27ac24322c5b3f77e6c7a1435ce8c2f79be51989db9456e792d6fa4896a14e8e4d9ffaef4ac1d3854c4689fdaa9444a81f73d8d2f63c984ef9f06e5ee68969cf8149051 [3, 37] = true) := chain cert_109 (by decide +kernel)
private noncomputable def cert_113 : PLift (checkIrred 113 23 5 0x1048a071a9ae6d54c4a280908617b49182d6270480910e553087034d38212b4b8556d64f20e2e840b10b6954a04bad5ac7a52059988752033c1622a5d68045084dcb91e1185152 [113] = true) := chain cert_111 (by decide +kernel)
private noncomputable def cert_115 : PLift (checkIrred 115 7 3 0x15105918a4d53249aa4960665918846b164c68dc63d2c434405ceecf039b00c424ca528870d26dcd9449aa5 [5, 23] = true) := chain cert_113 (by decide +kernel)
private noncomputable def cert_117 : PLift (checkIrred 117 6691 13 0x19ac71e4adf6c1ea47e103e61946e7df9a9d596d4a72ee820c1c248427e21a3902eb33465c01604f09b81dca9840b3b6aabc8304def6c96424bdcfa88b6d4eedd8abda00bbfe0b88866eb4374e263c6c4a483486400b0d9b071350564be6c53ab6b62cb9a51d00b44ad6905e9a3da2844a0cf9e48b04757d93b29946755299d973d6694649393dd8c05f71282d08b1a052ee0c91095566ccadfd2e8e9b358191f8eb0908193ad36f70d2ba87c63ef424b8ac00b209b77d602a3dd1767782 [3, 13] = true) := chain cert_115 (by decide +kernel)
private noncomputable def cert_119 : PLift (checkIrred 119 29 5 0x6e023628d3b999502a7d9177403040ddcd8debb96d2a80319d489c5e99c22b6cc2a09a9a48c72eb4cc540948ab275788275b32774c897666d9d344554a930d04320ce66c02b43e89c4b38 [7, 17] = true) := chain cert_117 (by decide +kernel)
private noncomputable def cert_121 : PLift (checkIrred 121 197 8 0x58bb4a1d04991e3a652a844450ad34926c4331152a5b4d338308a0872a8f7a2a677c921d6e18551f69b260699e9e8b0632807461587650029fb9746fb447b10c543c1a6fbd4e355c658261551156968dbc034c6e375539b6838030b3ac125d0b961f6f709a45a5711f527b0eb98d266b536e0e4f8d9b099187 [11] = true) := chain cert_119 (by decide +kernel)
private noncomputable def cert_123 : PLift (checkIrred 123 5641 13 0x236a7a62602c707c5f835f14f6c69c05148e3e91521de0f974784b181da7843aab7e4530027160479d4ce977972a99d1149144059345ae15a9345bccc7440488480481aeceb85bdd50489e4051dba0a451ceb35a93e511351882999f89a849bf1f41bf6a8882535718c5c8663a0339ff02826d27be9eb1122620070c4b40420a0662a36aba4dcfa97a9c1f10e5a9870ffc21ca949eca864ed1526a7e28a48563876b590448f03867bc85e491f1595cf9bac174fb9706422c1511d6397a25270534567155225eed77 [3, 41] = true) := chain cert_121 (by decide +kernel)
private noncomputable def cert_125 : PLift (checkIrred 125 2789 12 0x32508e8c758a8a36bf4534879170b867967682b80895a29d9806e60140e48f71d4605a5e76c7238097e073e5bc0bf5b42d792e6bca202c82eb9454f12ae4c098d35aa7c5bf2557b657018c7907a543c7d09948a53820806de8489d738c2712b0a083167460fc98b62e2694578d39ea0704c43436bd0d511e86b9321a601b8751a415fa3c5b89c92de0dc48e4dd943ab65a23135d138a3593003a47a639b7097946c561257d23225e92c4635287e921a6d02e268223b52e90990494b [5] = true) := chain cert_123 (by decide +kernel)
private noncomputable def cert_127 : PLift (checkIrred 127 2 1 0x35555555555555555555555555555555 [127] = true) := chain cert_125 (by decide +kernel)
private noncomputable def cert_129 : PLift (checkIrred 129 2843 12 0x3d168da97ae586337743c66f3494fc2763a489c57d9c15e88d5ae98806070e69f294ba0c94d75d0af9c14e810f82f15266205d45c4c54794207ce94555aa2946a47c7dca278918ea05f35db182cc5d87105c3520607a0c3265b49edb111f3043626a4d06709252d1b260907b9a543a83213e15930939e9503029cd22a19084c7772ca9f72eca4663f4690033474471d40a54af9199bb1567252a019d37657c0803e03e1a3d9d11a5b056840d68df51f68d4f63e80fd54381c41d7ff1128454de29d [3, 43] = true) := chain cert_127 (by decide +kernel)
private noncomputable def cert_131 : PLift (checkIrred 131 1103 11 0x77d213822e4249c3c4e32c2e4fab6f5b270c2a1a93c025802bd0180b497e25f0964ec42aa65963004424404c5752a88505a42090a066a00544f04f1410981fb1726676889c1224b10c7107413083601c142080305b4163a4770d426e6865c0e017c11ef6dba9972c8ac21016a20e0d8771817a693c3b38b830a214ab51466c9cc4bbd644a74478eb39cbd0bc15459d05d35bab84a294e79b24923b5231cd77d010659e91a0c7d15a8f05433c88414166268c9418 [131] = true) := chain cert_129 (by decide +kernel)
private noncomputable def cert_133 : PLift (checkIrred 133 691 10 0x23149e73785367a458c5f5810b3555940059f129eb8ea174aa48506595a91a02a1271540a705d92cde9a53ca21005d872a567a4f6116e6a970de2344b63308087e868f8c03d22fa04110da03701aa8a24597cb30fa7c36aa90c0984000057a52551619f68b1b940085c60369d30d0d45de41bde3a91dc4715eaaa8c579ca030230643177214606107c27384e2b45c077b59f24e25209406a168678f3139f8385b72119e56e53 [7, 19] = true) := chain cert_131 (by decide +kernel)
private noncomputable def cert_135 : PLift (checkIrred 135 1381 11 0xca48048f064300540ae1b6f482eca50f84952c15e6f68954ed389ae03a0a9cf4229e00626c43f276792059b23a97b1de6cefbcce91112cf620335508ad19b54670613fd560f087d2ae8f45e492bf50248568c5b2020ee33270e2a81c16842460af19e81b232a9d08b12594c6432cf986624821c1b27f02285260551b1a8d4f783f1649891e083c823f256c871496381f16c00a70c871bebe87cc0edb73cd08f4705a30008c285df18186e91d6b8598beb355fa6b1fcb128c042 [3, 5] = true) := chain cert_133 (by decide +kernel)
private noncomputable def cert_137 : PLift (checkIrred 137 7 3 0x34ab2a0426a381349d120d6e05021914642d6f12e8d987924f628559a308d8429289135d20316aa517ad733b9281d0f68c14ed [137] = true) := chain cert_135 (by decide +kernel)
private noncomputable def cert_139 : PLift (checkIrred 139 647 10 0x120b19b1300133e5470d9c87ce67ad93892809bc1343d252213419d1f3d5f36b12708d70436171d83a9c1957f28233e850e014a0d89144d1419bc2714a0b805274235f9fd95a853e23f4393c6202c891cc6b5ed1e19d6dcf30ddcc8f4227a0eb7380397c401ca7c2362f898599da2878dfd96e4b4f471681a467c287450c40a266e556789076085747c761b9c3200af48a1933043434a15dc5d84c86158237d62b251ee0e158549f558e46554cf [139] = true) := chain cert_137 (by decide +kernel)
private noncomputable def cert_141 : PLift (checkIrred 141 113 7 0x3968b171f3d483493c704d0377a95096a6ec5d62449f436440b366f735e1a23b40a798bd2efca82de760c1ad8a13f08e8115c17b1a9b60712c2eac85bc2928a167662574ed12b71e16527243f5ba6a68967902db5e65932af6334cef218ae199c2b48e83b519b452cfec702cd3b221e8d166612e5214df70b55036f [3, 47] = true) := chain cert_139 (by decide +kernel)
private noncomputable def cert_143 : PLift (checkIrred 143 409 9 0x1050754b11b116d8af9ae575f3665b1379ad3681ef24159708b808e1ddc4546d068f10711f2c9212a36c94afc31246694831e010022ad62c9944560dc4417e5c07700b9e28def48dcb0308a30657005e6c32070cda4e08d18c36a96de07aed1662efb754036cb5eb945542bc4543b2d611bdb8f64565a9a2c0b442eaa6a1abc8d45ab0353783779f042106143a660f4d002938eb8b55f01d8019e9351a60412e5e [11, 13] = true) := chain cert_141 (by decide +kernel)
private noncomputable def cert_145 : PLift (checkIrred 145 367 9 0x8f9d012ce6a50ab610fc373d98e5550d11b8b8699a67a3776250b0638211edaef72a0a28d86444266618aba10f684995028c628abc46e34d2e4a14710834006773b3200859e494c43d47564af5c60a1c1d406ca211f085d4d610fb952a2d6138b075eaa3664a9f521972cabb36a9b28ee7096119f21a3dc9c287c1814d80f08e38a56e221cec6caa8a09ec68e37a8dd2020daf668c70dbb64aa68ea9ebc931c8e24706 [5, 29] = true) := chain cert_143 (by decide +kernel)
private noncomputable def cert_147 : PLift (checkIrred 147 509 9 0x431a6809b9c1638ff477cc1c8e0498f8f90c94be182b739eb6bbd3db48b4ad87481a27981be1f8b6e1807557e002db5311ffd9cd508e74f4988d93b138528490388e37024caa547dd2db33d3711190b65b1980b957674213548f0cb4499874cdbf43364df5bfcc228f16112563dfbc71d8f5e52085c06313044ccaa07e303acdddd21b9d02e9f213c0936be5a6580b932fbcab8cc0ab2d85825dbcfb52f22dc2d8c49049fdd [3, 7] = true) := chain cert_145 (by decide +kernel)
private noncomputable def cert_149 : PLift (checkIrred 149 1303 11 0x25a9aef30c385e250148a03e984859d5228c272f0c782c070c2b60c43516490cd04bd43c601c041937b2dd6133a81688669cb378d1ee3547c5ec1b13645979abf03035f32b44cf6b0c175051170148932d22fbcb1f4891a2a8aa2820431ce2572d3ddead2950b1d3ba156011325504326ab24551103660ad0f1b0538a59dda4d19eec8b08de8ef14c860e3286a55290ff09c705e45109ef0bcea9770866410618d22cd0084bdb36082d70b9755d22411149230305bcbba4460316bade90edf23d1595aa44e473db7831285f38c [149] = true) := chain cert_147 (by decide +kernel)
private noncomputable def cert_151 : PLift (checkIrred 151 1741 11 0x3de6ebf64a64fa31c2e56b508788491c3039ccde855038a77e25a0e1de023ba80992912375a980359450608ad98c5d7b2e691748d8d806238006cc9008ea361097ad5f657055d6c7fc3a6ac282beb3ea5017905b3e23065a5610f9230cc26f2f3d90b83c43f82f67544184b666aba60f84bfc01a652f6886263fdef4e2bfa10e7a27bc930e80acad2d18800db580f9209415c49a07d0282dd79d4c2ec2b93a49c86606509940018335728444c11d6d7d0d2caa44ba638ef656e336ba257861bec3c83f37aaa84af16ce48678627daa6 [151] = true) := chain cert_149 (by decide +kernel)
private noncomputable def cert_153 : PLift (checkIrred 153 367 9 0x6c285b858196403a44e10f8526254ab458ee325a1e01b3a88b9e10df16d3070de9a3fc80fb5cbce2c89122e142d896d18a267520edb4df5dcdac555318252e5702c795b45391dc8ef76233536a9553e836ca43325775941d88711b6a9e2baf7982e0fd4070b55c64f2b4569c3a24d31be1e1732d0222804ee483525031b92e2f84611505caa186f153b70ac1925b8d3219a1152053265321370ca637dc05453ad2a0b53f334b367469954f0a [3, 17] = true) := chain cert_151 (by decide +kernel)
private noncomputable def cert_155 : PLift (checkIrred 155 523 10 0x1144c4b3024fa814d5720985d8760d8fc06933600c1778b52d1046a1841c9434a1693455e7a94619dff720c31cc210bd5b53549261b86719f61daf7d4855495f5a109184a0769df54cf63f50c3f9723a992320cc0a54d350de2cdd3365e1354e12dd86731476611e40ce80610f540d61949c5b80b2b15632ca7688c33ad5565803339333315e105ed204d80818a2f5fa1bdec045975c0d60d4cd4a89b80d022f1bd709320548108586229e96ec262a5eb0d975731472798d6b1c50587010cb33e897 [5, 31] = true) := chain cert_153 (by decide +kernel)
private noncomputable def cert_157 : PLift (checkIrred 157 857 10 0x22f1c5ad4fc566fe47b25ae94cf3411ed4fdee791ff2c91c6dede4a5fa4f5b546a427d9e42f47088604bce568442a50297178a62482d57aebc78d10382f89069a083c0b6c11969b15aa94b62aae1ec756897b69b75933856d1c45dc403457d62304686d62b0c081a878caa1e513804d179ed5b4be979e77507b89621844ee7f00a9722271de17101619c87599495e02ec5c8a6411916a898aaab1b829c56771baf74014d3061cb462d9305a68af9d54ce586f68211d394aac6d84aab4744a7a6fced02627 [157] = true) := chain cert_155 (by decide +kernel)
private noncomputable def cert_159 : PLift (checkIrred 159 647 10 0x14f2ea802ece0975fa130ee6ee1a34ca0219b95d5673b0838d85c9548e78c75750f266a5870852658148bcbc9057f41a629bde919dc05c4c6a18e275d228451aa10119da0b0ec7770c8673888258d2401a460c991c0dc0b4b3305c43a26298da154d0735a6c0cd655f93e949620d5cc784758e4e85e6641c021219bd23cd2548b63ad7754d84520ea9ba675a4f95a44823e2d9592e2cc334109a8ac887c20039d2d71d6e7b0f9030f90e2474445d3c1c97f66587cce01e2a22cd51e97a4f5b48f50942ce558969 [3, 53] = true) := chain cert_157 (by decide +kernel)
private noncomputable def cert_161 : PLift (checkIrred 161 127 7 0x652f4bc164f843129b09e20c14a3bf7b902f3036e26d6874668f85ad869c7fb544c21d50bdd37f529b90728af46a2cc2206443b327de6ec4c6736b0fbad4a1e0aa35a2657289211ee535de92c4400ee4401e79ae29f768ff7e9faa995596fbd58c8d7b6483394f598431b892a65b2343317e81cf813f66826bf26d57818435cf73c262e27db72e23f11bfe71d7 [7, 23] = true) := chain cert_159 (by decide +kernel)
private noncomputable def cert_163 : PLift (checkIrred 163 1867 11 0x1cce8d59d5886b6b517d3ee26741ea8262159b0c70ae4d421cce1250929da2130c7afb4f6ed3a94e4ea4f9d6569aa31ad0e39254201ab970d20d39dcac3a17e000a9d990f24a3c38ca5cd0b7c2c1c0c8a0e7e4c06b9baadfa494049c466f1dc916f2ce8f62e35460f1754cd1341e046aada3c9d370f80a23b686df42088a8a4939e324d5c46c9f3245d89650d0bf9d4e7e8061c817cdb43b467fb0009ae382d44734a57a22c3f7051b48ac8cee3dbf539c5c9ade6c0dad440488daebe9d40823607a676ca8a1b1b14447022d3834984c56e6c67fddad379ccd7201278d9c6466c [163] = true) := chain cert_161 (by decide +kernel)
private noncomputable def cert_165 : PLift (checkIrred 165 8233 14 0x1c8651a9a8f662dfe71fcd30d5f25e5525b50d35cb0db515b0bfb0be838c36ad9561528a7c5fdcb70071d8dd216815774f95303cccb107d2950175843bf08781e76d85dee521950a500c0a01c51d18455daa34f8495f4401cf84a312ce2d1586b05e48277b506fc208161c5b901393d64c4a667901a3be93a667cc4435de8d177f30b4813480ab60cd6632f0d73f49794f85c8077410000d91ce9565141d56a16d02b571c45a104fd06b072589b49f597302383df12d1bf5138c49428c58d36d35b584069fd72198e1f7f419081f791ff729482a503171a73b1325805140278c42a967dd6ef3c308850f19b830ee0be7065c80b465c8e201b4e1b5c3d43d33098a37ea973f44c83b508c46bf13dd6ed54115e517403bb41a9d7a6e29a0f4ae9cba [3, 5, 11] = true) := chain cert_163 (by decide +kernel)
private noncomputable def cert_167 : PLift (checkIrred 167 1201 11 0x87017be137685187ad985abd99223b0def25a2ba8896c84ad3214f4575029b7540b8137c18465255e1320522e346a9862a2f710ea0d57444249284704d2925b7c2182f18a82248084d9fb111f6f7877cad59223c0bad72ce9354eb932888d89394d746d5ce5a255c60ccb92d810b288e0caa1eaf745c9d86beced6e35b0accd18d4158990d1e21e64b0b5d98b080820c612045230789f6a3595047d9c2ba8cd2ae0b1bd89cc14f3a530f2e407cb150ce6f59c12977eed6540941c4ac07fbec4384ec210e174c6d10f9ca74b184153c254e3446410114618a042c2170ff64ca11610ad5c8c97 [167] = true) := chain cert_165 (by decide +kernel)
private noncomputable def cert_169 : PLift (checkIrred 169 1423 11 0x3d01cd71a1839972036af0d898c4bab20fa18cb85ae4fa91e68032ccf0b6a3ab31ae79a8b1c592e896a06718785924ccf9d259430fd4a06c8d0112018f118b3b57f97cab3132ac0a4534a052811d2e8f9198cea68f499c8b3e1b35323ebed39a8dcbea5276222c3f0057a24ed5c14e504341920dd2e6c29919a99203ce80b04b1247e7a9bb47c238e89767f8c744017b582988cd2549814607f5035308e8611dd46e38a75c855735de47be22ac781291473c64a94a27e98ab7627b98994874129fb3352c88e2e69acbc27cb7e6fc0f4be2a9a1a4815cd6076d58abeaca5501212193c2ca1c87405b [13] = true) := chain cert_167 (by decide +kernel)
private noncomputable def cert_171 : PLift (checkIrred 171 6101 13 0x154a7a42b0bd0d0a9caf1049903db886557316022742c6667773185ab2ec3280a842439f29e88f5dd0ca6d24a543b64b431fc2663a88880db55430c367088ff1d9c474e089e3513361dc367b64c2a9ba46658e571a42959ae5e5e617e55374d9bbf43dadf01fd5ad1379f52c09ba61050358c440f6aa56ce747630020bc38b6d34038be502b71368c23e80f97586fbb11ddd0b328de90f0394713aa80ba8a00c5941e95a26f64dba0508b5e983e6a8b9456f0c88b336a3be6db3fe503c8402800489a1c01ad1664140d261aef11409719bda49eeccac39586efa27f13fcedcdf4f664a98aad66697f4625a6098b5e037d4585fc64e639f4fe951f3fe6daacdc5c26be577466a7e36fd7f551fd9ff71d34bc70acfd39f [3, 19] = true) := chain cert_169 (by decide +kernel)
private noncomputable def cert_173 : PLift (checkIrred 173 181 8 0xa790100c4506a02a7220211f6a065b9160368b839b05884caa77142d29519f5f3d207a74550f770f7a9d2f7d54328f7f5a5a0d2716ad25727d4a7042634b8f1b115e867b68246d198dab9932679c95b401730531873e318441683e9596419716a088513217a29136b485313843534d1324496f1d52315444055d61933322186caf39388c74b1528320790a39a74a840549af5291192e58af1674602501829c3f506e43060a762f2649a9528bb4 [173] = true) := chain cert_171 (by decide +kernel)
private noncomputable def cert_175 : PLift (checkIrred 175 1091 11 0xf30e5b6028e178ce0ad0bc745cb41d3b6a31d31224e20086a1874ecab0a51ce7a29798c34e7570c163a562dacfcdb3fe27c420a5a1f74450a15baf116c6dda02017acdc690ac218019438a17aa99e1382e2120714fb555d2155169fb24e1c0e127f0a69b47d1353b4d2de889631eb69a50ba1fa899d1ba21d23661f2843365ed1224c068b2df4911698754e2a7536859c6c1502fc88ca48f17ea0e40fad4884030e01570fce183890d2780e94295a4640c11ca575961342b23f7bcd49e3129010410c6c174844151929921afd0030e03a8c48cb9f65f680e1c2a40c8d05b0267176921fb0b56802e8d805636cee085860 [5, 7] = true) := chain cert_173 (by decide +kernel)
private noncomputable def cert_177 : PLift (checkIrred 177 131 8 0xb216f80414f735a2b421330424f2e607e67674551013e026d55236d617b3f7056551f2946393c072b041f432a19382d3d492182474a491946330416666d27632d785812080b4709157473022c251b67272a69660f38552b6a4c7b181d263f3b3d2a3e3d24231e0a6c0e7538336d26283414320803544f524005447c6c59112e0f116e7c4a8206260d777c06411a184c73227917211b56700272508229246b685e4d6c4b1c306a3d70364c55353e227e38 [3, 59] = true) := chain cert_175 (by decide +kernel)
private noncomputable def cert_179 : PLift (checkIrred 179 5051 13 0x413c29c0396d88f8586f35d56d3ad0d030c752103c04e0b6103f183d5de2d38b51f5010465070b33811241717c5c8ea2340e98498029f0082782416809943e87f8aad0bdead4113072c09ea2a89f2c3c7950841af9319d545592652d3a4c8f90367491dcec3d33b916ca2592178a221010c894e65121be3ee7138a94100c863e67d317b0154f3e7b381388ee9e9499b33e612ff08a3a00a61a09a6c2cc10d7c74238409247e4a7a5788ffcedae3f32fc24e0484df96a08d9be90e33bcb9cd42b1349391cd0afa27431b89b461cf4e96b03c1a66f4c5284538f3b0678e30cc534a0d9640ca5cbf4b42834014a2f50be8e92d68268077117cd38a5a90d6ccc4e179c0a415ab501f0c2ba6e503ae49ed5152100d9bfa1748afc734c251a27eeb314ffe2e7 [179] = true) := chain cert_177 (by decide +kernel)
private noncomputable def cert_181 : PLift (checkIrred 181 1013 10 0xa2f542743ccdf6e104266bd0047cb8e5c648c8298e20553f144caa827e875871c938c36e338a59590a05f528d0af8ed9a4b62a341eb4957cc5db8e38f088d33a0854f451ca11ec004771e0a1147867c31554bf4e70c89a9ea08a48a5c744eb07e6c264f55c1c62de5691c60542fccf4be8c36d53912bf139e2bbb2014b8a3caa433e1e5e11e969fb4818609adb871e77af2fa8cc9202f328fc04e32a5e50461e7fa1ab74635923caa59aa89b0201918f569b6cb5c9507006d1c24b44cbfa8810fd3d6818a76599dd04e35c64399b26c3d3b21247acc3b682d7da80b7cd25b53b917e [181] = true) := chain cert_179 (by decide +kernel)
private noncomputable def cert_183 : PLift (checkIrred 183 2 1 0x6553d522b095c4cf7c3c8443f7efe339b36dcbc136bb9b [3, 61] = true) := chain cert_181 (by decide +kernel)
private noncomputable def cert_185 : PLift (checkIrred 185 127 7 0x1e17f68ce525c4bb2505bf65c7ce37cfa28974ba6b1a31071434208753cf543d5d24ef098044cc352fbb8da574927ebb2892e2a908680ace93bc509f4a87669e143a5659cab220d009ac44d399bb53d30926a2644da95eeda1d74e69acf7bc417326116c8489a5992419f9ce788ca68ed554c98a26171fbe30b20aff7ef87dfb70124f7b6c2ae108ad082b545cc46838b14a87b44d885c46d38a3ca4b5df98b9490c [5, 37] = true) := chain cert_183 (by decide +kernel)
private noncomputable def cert_187 : PLift (checkIrred 187 263 9 0x17894c35f341de22078701c606e88daad84a82026ac41be56a1f3fa70bcc9640d8b837660e5d4ee1f98d08433e8c142b506bb1844e138bd22353785154f51502d8ebd25209104c32939106a3bacdecd20416d564157135da1d11b0c70cc092c51c352688ce62b721310e55502ccc2c7493fd98ee4fac600751b95c74180f31c18e4329f9a61f3c048c01a1c368e22b7734c56e6408b0d4131a0b826d16d30d5683561a5da2122320cac64c844cc867ea1c4659402a5289718a98661e67921e85e2e34d3aa257bbd5ca72f99d92f47eb6d5c29 [11, 17] = true) := chain cert_185 (by decide +kernel)
private noncomputable def cert_189 : PLift (checkIrred 189 1063 11 0x2df3fe8197aaec5728e401bbc480f300133e73c9ec8035d3c8ee5ec862788e782d9a0486a198aa10552981e92da636a1d6d3c94a6c2c5496641e588cc28474acada4a7d7988cc60bed02441dfe1fb0f2f38830c8148f351e40d7a2145b48f325a826131c955e6d0c097900ae2e001040268ed2600325283cf6ad03770419c39408442003a1f44ea1db70854c08bcc82a82dc6a12b3bb7fecb595b14224ffd2706a67c248191db11e469daa1f078d0c7311670678cd6a066a302937953392e341fbad1fcab141b221224aca9851299095740ad200da8a9a3081641140146243011c72dc10e6c5ce06513ef64113da82cd6df3054274fadb93534e65b99fa783163a0aa005 [3, 7] = true) := chain cert_187 (by decide +kernel)
private noncomputable def cert_191 : PLift (checkIrred 191 3499 12 0xb6624b2c603cc237dbc098ea9dc7d0ad5b10c5fb7798c1b821e61f7821eb27f7fac01922200425364cf1afd20cb86a392d2b8c2ab4480820f5a3ba358f1d38c5a51fa5b841d8f1ca4a3a5344939a3142883c6d8378d0c180b99fc5fa8179f736da5a68c372f9c06098b3800fb78b2e526d19d80bd7346cfd859bfda9c7790d42981d9d6407d6ef1d188c06b09f132c6b992ae74454623de4e925c43fc502ff38d4bb81f50ba8ab91422c732c8b6d152914cc369273006f5f495d2e4c62a3b0600bf461026c42006547551a0dbd458d6c80c8c39c86bb18ac909ba89fd37e283008a20a9c1a1c723fd642860b70ce135e8a18e83c8cfd7ad31c51424059515a58b54fd4537da8cb8d4cd9b70f5a1d5b2b63095016c079c65354c075c26020e [191] = true) := chain cert_189 (by decide +kernel)
private noncomputable def cert_193 : PLift (checkIrred 193 577 10 0xfa3d03f67c5308a376fc577dc8a12c7c3911557cef139c63a9cb2ad067c4596a9c07b5bd56a153544119c0c6b4732dd5d4e4a9415f06a1ac448b5311dc1f1e511cb5571a78e47a459aa81206749c27c61b8e17c81da421da3331bc0198f5be0a83d62235cf68216669368f0b37083b3ec9c42932731e5204050dc2b775512919f2d992650a08a4ab37c0c59da4348e02a5086c0080ec575e1515253d17dbe648832d9827be264c8d8339030b09a6d18e46dcf49491648a1891d06f1640ec0925dac5cd723015340d4a5ccca3c978610ea5acba431ee1b5312c52e4a85a3a16b2107b2e4f97b6185798b01df74fc5b17216 [193] = true) := chain cert_191 (by decide +kernel)
private noncomputable def cert_195 : PLift (checkIrred 195 83 7 0x592a470361bf92e1c256548f229280d2e271d59b4f4000d0921da13e587ab17057ab4e204bd465008e673cb202cece4f58ec43f8635ba06a0cda728e8292013c752210ccab584c9ca3884c002aa26d088c4b19929261506cc69a98045421138996924521f46d11ae8100d8d547c2a26ec800a12527bb78953b0a2d681f984510926952108b3cccf90800a15f06099603c6b5383c2232a765953e1d30d4cba7163e786234b200b99d292c6 [3, 5, 13] = true) := chain cert_193 (by decide +kernel)
private noncomputable def cert_197 : PLift (checkIrred 197 53 6 0x4c632a9598c9f6e419786eb26a0fac8ac3bc0cc2b1523034544d9426d43d4243505ce521b6239111b3bb141a1c24dbc8396a7d72c611faed591a627145e60b192fc9d1eb8a8c4e95d84234311d96d42eb8b0c079831078801c3c00c9a05cc879535b043a5eb6800f2f07c680b9717c755c2e682aaab164aaf4d8d2b1196023236144da3832801ee7861dacd416d43208f525356 [197] = true) := chain cert_195 (by decide +kernel)
private noncomputable def cert_199 : PLift (checkIrred 199 101 7 0x15672b835ecaf08265107b0a8440784b3c28517ae7772a22b20d12315190dd4d1ad2cb67943f141a7bb6f124186cb0a8bb2fc04f3eea6534f3cd5e2c3efaaa12815d5f6695230a499616b58c31eaa4120d396dd22bd5950150058964621242c07a1868ce20c0300d19ec27e2a48cc3b09062e333705583d0ab3e84eae8e1a06ad092556ada18ed9a172092bb9297181201f9002f6c3cacbdba37468e9e2cf80de428de89066dfde1efdad30d48c86 [199] = true) := chain cert_197 (by decide +kernel)
private noncomputable def cert_201 : PLift (checkIrred 201 367 9 0xc9792deda9c2939116b7a503d1356b33945f6b27115eccf2fb7aa26f87b0632c1224ee3721614b0aad9a448a8f1f691a5106714ce0f4b3580cc5e3d5d090b68337315bcc87ba7ce24150a416c546db0581362dd568a19ad3c6d0580b51808181415e929d8f9558c597347c1ed826dba925ab21b540c315bb0214252c768b3fb63de3d3ead4d5b692ad8be291e0a46ea63905c797af98343ceaf4651d0ecbc623fc282e470ba533a394a0af6bb01d9d6c08586d9f18924ac076799aa1a052100c841656c2a1ceff402c01ae601be1c10329c64468082c04f60c24858f83754086be57 [3, 67] = true) := chain cert_199 (by decide +kernel)
private noncomputable def cert_203 : PLift (checkIrred 203 2531 12 0x6c98f85c20968746467909627041eb1b043519843b88194652727f9bd11d45564b4c131b7457491335e93b13349783744cb51161a82575492c8d25af29e2602611921843f272c0bf03d9ad23519968259b9a28426e43429df30c29c29a0f667b8015516231698116a13ad95b08039b7995ea54d5f26539555d952f0019c858226539c65f56533888b1915e90329a250b1ef11415879c36c3d060d8111b841b90140a63589200a96b78b73e56f34454f08f4fe8755fb66028f19d1135318201062cd1d430f44291224473f8c03f051844963b1495e74a61cf09b9085e56ef39f8cb63a22297f8a415f4dc7ff3212372b91c97e03fe25b8cf93699d1267d79a314160c5424483720683aa2ba3ac12221e8840a31973422b844450533b9ab8cf0200df4df28f8c48734608ab2790b12947f5 [7, 29] = true) := chain cert_201 (by decide +kernel)
private noncomputable def cert_205 : PLift (checkIrred 205 47 6 0x9a5021e60caa88943cb4208e154251f50e15a85c39e4cf6de3a552214d14aa0186c28d1887d73ac69c946a11a8c7ec6c77404d822c0ae2036cd5c57ea29a1662c57e895e2d690850ca586d0a58b5c917ad856c51c75569339e2112247ed5a50296c688e2146ad4114cd36b45f48301c54672b509ba445205475c14a25508ca886d31690dc8ad665a92a2352414c65a8ab6a0615a48392550b02 [5, 41] = true) := chain cert_203 (by decide +kernel)
private noncomputable def cert_207 : PLift (checkIrred 207 6869 13 0x5e5d6514512b4e7b9c1088c516899222a148b29471a51a9f676813ff4dafb601f441ed9443335813f8067155bd5252a48f8e4cd0c5256f0970aad670700d65d77ca79233d85f87d486d9cb5b329ca882580b0c20d8c71ef2dc890d6928c2b84bc5ac82972b8ee06de9c28917eb531a6583fc9e08495411b7555e7ffb3a1a6d0893368dcab186dbbfca26f08861a9cbb7f32f88e2a4f1c52685114c9de87264423c73de40da20924392a6f07a2e6ac1f3a310de1ee6602fae375112c881d129dec77813617504e0ce1a4a97436e6e500d55c80883a0850369f55529b287ea5a94d10973b1bbd89d28c4360cf6a9939254d16b27404a2064c7d44b0c5358661025864f85a8150b3d5a5d7001686b5d983b3dde459efa2e8898d1e63ec98394e99daf445b8662a024f520ed3e8c66c123853ff1f2a5d4ac51e8a965408852547c460be6a2b07549f08baf909dd57e8447540 [3, 23] = true) := chain cert_205 (by decide +kernel)
private noncomputable def cert_209 : PLift (checkIrred 209 41 6 0x2876894139a0d118550a35b06479756585e00c1654899e490c78665818e895460052a1c7c74e8a2261c0151021211c9367a1d31599e9d32d36dd2270d141e3a54c57196193584931578969e464369a60e60379755e4245c16d45224939562d78236a53dc1052131232a096658c3979a61e272154841515e7250d95dd36340929f81f38941161125225b0cb6019e18457db80b89698a70d62541b8de662 [11, 19] = true) := chain cert_207 (by decide +kernel)
private noncomputable def cert_211 : PLift (checkIrred 211 4073 12 0xf82eec44ea69a1bb16329352bdd8ee9702041c02e3c975949bf2b7bed95a9d04e36f8f0662701aef293cf7fadb5d1575d6281d86bbd13394e55ef164dfda287b8d5be02cc76866134e58f775a337c71a702781eba8bc387f87cc9408b10d87946487c01a695e4a8af39126b637236ddf293a1554e122bd52834d90b7397888b3b1707e5f61ea4b0eedda5678dbd49ed6e30f590f6c6dba76c69f108365bf5efe0885117046a9da0485068b30119ea61a33555e7f317ab1cf2c766f153afe3e684e7bfbaa525438602596407e838e0575df8be6aacef2b6d19109623454e361e9dd20a3407ed6665780694dce458a287ca55489da47a7df553c7a615a9346545eae77b657622160e8154fd37f8dcc36d107966af4216c071a7f9f1d59ddedb5b2b46080675e0d4e846eccf3e528d119883b6a0c62f4db0ec8468894a16 [211] = true) := chain cert_209 (by decide +kernel)
private noncomputable def cert_213 : PLift (checkIrred 213 197 8 0x45ae123e61525f8645aab05e0c1bbb244ebbaf50048ac155582f849733a025058f803e62a41c414aa2712700444c1e865baf13359d1f5c529e0964182336689e5e0150375e2a0a2d753b23a3ae265aa1204561c36e5a8f68098546af6b1f3f78bb3d679c651e661145b224b9068f0c732208630921ba0775464759280558077c168b623c28ab4765bf45843ea4b557a34023154076059755ba1f972f511a69b26580b673442b52802bc30c7a16631a70447271a95f76b32bab81012dba501d3b5a61b7397299241e002140146815ab9727bd5ea436 [3, 71] = true) := chain cert_211 (by decide +kernel)
private noncomputable def cert_215 : PLift (checkIrred 215 31 5 0x69f051ea8a667151c1823a72548d955d2944579931965f423ad595dcd9cd8220a71f02b03c1e565d49bc585f2edbdb1112c63b689ea1054fa4f3609c4dc3b4a0b53c63856ce7be5b7d76ff0115d857606c2ee8e56ef64573e6df38d8235179e0e21341cd031b5f75099f974379b4986e95d06732ce979d6cc4ba9ab7bf0588328432da587196a [5, 43] = true) := chain cert_213 (by decide +kernel)
private noncomputable def cert_217 : PLift (checkIrred 217 31 5 0x1e9f743123753dd6393126d4ceb8cc144b9af9a61748df5c40f28ee3dbe5b972f04dbe53beb88de8059504e9e315df3a2779080758b182ad8124c74d186552ae48fb2cf2dd92ea56aba4d3c887293874a77abbc291a7848fc4bf5840f38eb60bb3bccb779525e7b74f355d321b68343b0aae3da2a673baaa1122108529cfbb9da530379257a3a92c [7, 31] = true) := chain cert_215 (by decide +kernel)
private noncomputable def cert_219 : PLift (checkIrred 219 2719 12 0x56e7522cca3b574a83a439e827064aa3232b6110fb4c196753e207949a598247332ef173a486b730f3a359a1534405b945c8240ee14d08f11f5562e861d34a1041f720609d3b874d97468a8490947ee52d7143731483c792b19a5e94eb39a55943066594f98c4e282b0d540381a2f867315d84a5a46639b32039c120a661a3a2195526189b77831f49bd6485877816d20ab5701f0965553a8c63d318a918e1a143443f255b90d5a083d0633c7a9887e8473a06f47a19767c61808e87d66c37536706d98704a58eb0ee2f25e20311b3a9c2c04064e273d46917e9197693ef4e347aa123c584f1a86c3335a103ad8631499921c491c9b976e66496182830243f68f79f42028418924e1ea9c767867f3bf76875908369f41e0ff54881d45c3755fd2e12055cc3e860a3439bf5f91b08c12021b97720e61502b64bd0a64cf5984613d398a5b68b9529a60 [3, 73] = true) := chain cert_217 (by decide +kernel)
private noncomputable def cert_221 : PLift (checkIrred 221 4231 13 0xbe12a128ed5968f101580ddcd2ffb52a1900b1ada10450ae601887c605a9c5e3895a196a41a0c885c36202b0c82bff75bad889b8d2b0fe40ade967b9442b7b8d8233278b0700eb23a94dcae41320a61329067d1746ab6fea5dc240e207409e150e4c0c20c38183226ac73314acb7edf252c2100c3462282522d844cc8c3c880d08c0fee3b8a06015c83b770a5d5596766599129484c56b788aee99d08535b2077a0d679d5a5045572c9a4674b31d758c855743a9dcf2d7c6ce21b94343bf42ea548b5ede23098a398ab02a28337a16fce4b73e1b18c2a3ad33b979d7541363d20aa875c5403db9ec928286e5c01238812037719b131f466551c2040d5846cb2b2267998a4254130af878a5ce22b824560ec4a3859550824d857bcbc7d3803f80f02dd51db0274a998e872e1c04fc1b1886304b47cbbcd7d6cc213015bc23e5f06b3a9a45584920eeb6595a2b4073c4065d281ef569371d66048363d08984f02a732f86ec5ea2ef [13, 17] = true) := chain cert_219 (by decide +kernel)
private noncomputable def cert_223 : PLift (checkIrred 223 367 9 0xdd4c1d1b1b4d3411453077199d37d362b00b6d1b2965b95a9028ca74e47e4ccfab9414056848240d9ac5232b62e5d2e290316863473940eb2043ac94d310733c14694f35dbb5e6a320c0b6850d596d65d98a455e7f4e9164323ceda33f8681dcc0b888c558e77240a0a76935ae7956a8d6c800896a410320125aecd38549a4ad6086d367c05433c8e1394b111a95833d850f484cb4526c23b1c566672188197536285cfd568ea60e4c80535e276d38370963c9ca1ec7129b84026910917d0b1ead20880f83914626cc31c9810ac2ec9e2663381316f1634caa42904e8fce66492a4cf054894a4bd378dc0ad6070b2542455b21e0fabe56020f020 [223] = true) := chain cert_221 (by decide +kernel)
private noncomputable def cert_225 : PLift (checkIrred 225 13 4 0xc61cc6b30551a7905311c87c20b9337544655c245220500382c5b92c50363a80b2aba3223cb900904a8a6abb39c5aa08bb68c42cbcbc6221a5aa71569bc05ab80c770c8b46542193a32737228818a486878204035b12a7315090970a284c83273aa15361c48690899a43a63566a551851 [3, 5] = true) := chain cert_223 (by decide +kernel)
private noncomputable def cert_227 : PLift (checkIrred 227 293 9 0x2a95e201f3892c3684845deec09296149878094e0b41e0085ead1a90a1e8a30c7412ac62a75b0a16cb68b10318bee0a212ea14401d53a19eab26cb70dcb751a39824355b880307501b4825e1e3243b0317159b80c473e482282548cbcf0570b856ab3d8e12501010143acc84851984a6401c6ea8278b564883bb445e2e242bc02f77b3e5b08d2d850a30c3c851bcfb73c25883368964b4982c42d7ef9889700ccf04038c471291e93e536f22e04a61b410f4d20498405058235e3a3d6f45c945f6f8fc369f872d15c0356948da353da7592525ea54fe3945a6de11c2a10da8fd48b31760412bd0700c11121143a5b2742ad81e261ce1546a04b80f649e57cd3 [227] = true) := chain cert_225 (by decide +kernel)
private noncomputable def cert_229 : PLift (checkIrred 229 67 7 0x352069b312809c320078f1432e59164e242858305d350abc6922ee549c5028db10a01f337c3c6975865dbe3ee598212408bc541169e7ad1c2330314c012999884c5c20a5a684b4587022f767dfbe1224708005d4115cdd31f8458c9d5408abd02701033e7603708fdf1b26e0bab20ad9075889722570518f4091bb968a100c0e0d6b06204c0c0645234529813076b5c1c1a9d40784044886a08c0b5250d050e951a53ee53146850b8e142ceb9146571f56bd0b97ec572122746ae14a45a46475c1468a841284d04bf [229] = true) := chain cert_227 (by decide +kernel)
private noncomputable def cert_231 : PLift (checkIrred 231 631 10 0x5e2a5bd8901f08c2f5f2731a02e67da17fe61510a7480759787e25d682c59c481418a60d2f876981ef3e87676ca475d5f7b8da3ce0e7724355ca208495044127164e35d7621c9d018a41c8cb9d188781373612f97de9764cb9960a28c2b0d423531808f216645f85c04f239167613f9997b5712991d6352a48330b41ae2301c7f830805f45d1ad83339282b5ed384672a18e8f23b7345c1e26d4c2105ec284d9b7960f2158ae66dd43dc8e334f79495e7b0bc286664064b4bc3d5f9fe07811365095d89e116643a8f924e71529b2388ed990a3660b7534e07b07f1a4cf7f9e05f0c63b86e668e27c5c083cfe784828a07c5324d6489e17945668414495c201705fd1b2a1b2479928616f64825300058d08c8900a8b16807cfa958189c49825a69 [3, 7, 11] = true) := chain cert_229 (by decide +kernel)
private noncomputable def cert_233 : PLift (checkIrred 233 3833 12 0x401a8dc49ef398325eb40e5014082a89887e9304d09bb7afbf7736badca73f8411a8a81eb25e9f96189bcf01b31345b89362116769f315a54e194abf941c54821c7acd724fca771ee95b01da2b3d3543e054735391b75abfa8278be99856151e24e8c4341a92dc0ba4b08459ab95ac797930ce2790a5d069b71cdfb04749469b42b1a61f74529049511f6a70e4018acbe3cc622b3d8ae19bfe62fdedd805be3ec24ac90a320d0c4b6aac21eda55d92e02e0e306db33ac38402b8b2f5a28a414389a1862b68cedb8c03d75d35db306587c6d66bdd6ec2b2b172bc906022222c94742671049e4a0b6bca085fbcf95a124f4ab6129de73199e7f2ae4d3c2ff6f3d7d8056eb9d18b970897f0ef6aad20b70d30ccf8556a5468c7a30ea34cf1503b160d72538e8296776dead0cacb01bec01369177edc4c2fe476d3e2736399292eec57d800dc1e15d50e155fe706b4cd9ebfaedb8ea357660d85d6eafc06880 [233] = true) := chain cert_231 (by decide +kernel)
private noncomputable def cert_235 : PLift (checkIrred 235 2711 12 0x24976e23aa3d4a68fd647279521a853d04f60a44240d28075192d38170ca0ff7375e54ae9573c710777749b1a15bf3577ed1839aa25346e36d61773f33a81808e10201291b40e8933ba1a90073f48a8a683198c439f32513e8bc842a8b2984785f82e594e4574ad79b7a774d5c872901d12c40742f6b91246514714561782c74151712c1a41430953a26a95576427a2e6784c59fb22d7230542da9f526590240454f32ca4d6734d83348194a29490526c24fb5d102f78374c82a5324f720ea758aa4328755099281f219490f7739fa879a0a49e1443a15b32e0307194a875093f07fa4dc2338015309f47f840f1119da88e9554629421bd0eda3817452867740208686d9e29a678d3bf7784f84489a33f57f61e80926d8a464fa9d88891e590e0b85588403dd0ec50b4795af9b12cd4bb7e327592592081768f8ada419b20d626800f27d31f78e0151a27f00f161f23390600ea7d7893b7522a094751bb87e607 [5, 47] = true) := chain cert_233 (by decide +kernel)
private noncomputable def cert_237 : PLift (checkIrred 237 1223 11 0x9850a5f658a4329c604d10f0648d589d8bc08ad163aa958c488df800b1c049dda3227ca286018d41201a97f3dc6c227df83d81eabc9ca0fa1d8ee07632176e640c39f249aa10273673bea905d0471886f44897d0e0ec6228304da8f53eb05144a64f81ea3480294104a42e470a8aec2c2fb5812b01e89265da3b046a019c9750fe959e828c3dea2de0c0d7901415c0898cab19344938e8a910fbe33306e9be1650c6ae93c1f142ce41d2a516b25adadafd24c0023c3890981d9a4808052d39069e27d0ea561b7067ef9639ca22b2169bdb4d61c69e12c4d0d8ab11f9d389a82977c8d96b209868d46dca98b68510e667c57a9a44a0a6053c63f87e0310304cc11038255418c89d7bfc76cff87f1c041a5bdf2bb36fea29578a18582f6094555c8a3de2af52d8268a3ba266cd2c9e44c1f85e1540c898c835bbc554cea3d519ae1583216d9d4 [3, 79] = true) := chain cert_235 (by decide +kernel)
private noncomputable def cert_239 : PLift (checkIrred 239 3 2 0x2a825a98195012852696406965a82a609610548069080689698065628a606564180a90560960960969a10482a426065960656289a2a484a98245041a [239] = true) := chain cert_237 (by decide +kernel)
private noncomputable def cert_241 : PLift (checkIrred 241 1709 11 0x29b5406047767f64b42a2f4988923a486db10f0654a93c81c10091ce8a1a4381d9c864288645d8bb3a826c0560e2f0b882ae6f36e1f5c24f375b23ab507fa2ae354d142584961210174293c8aca2a5486b40b81d1ccceeb96484f1531c0bcd77985925e0c71ea9078b488261d8e732540a6e02fb840e2e21d236dbc064e6bc6f1f422199e0086c1b65bac70f75d5280287fd291f3dfab6b810c42621e756ede8b27cb9220044c9deeab2722e8186884ddc26d9a4d7c10512b8c52a055b46f79222a7c54bc8aa20b51e4e845186ca8d31d6562bf28b1384fc1ead51060393c8c6ed1e8d9646e0f19f17e616e88e2ea6c25e1a3c1837764e858c86e5040db0638cb5c8daa9cb7542982de2f81bf2d175d07727008a81522588de24cd59e8475a82d37534fa6c77d1c6bcc2d54ee360a2b06955e84668378e24de40984265867b642959606d196d626802a314e [241] = true) := chain cert_239 (by decide +kernel)
private noncomputable def cert_243 : PLift (checkIrred 243 127 7 0x16e7243a8b8df7ee7f074b12611219d3fc744ba580842d50639b222ace1206b98fb271a0bb3f6134aa8d161bd7e71823bc3067f590ddcb9ad8f3a5876cdb259dd7fe92ec495b03a1c554cee19ae5c4e95e3807e4a76e13fc84e66a14330fa32674e8cb43e65bcde784e6d152e4f79e18e66f785fc8e75c8153a90008b8ecc4af6b67a71fb9a6d4e7c2b75938c8aa6453fba62ec109ebe88ab3d5d31a13b3f5c1d709e6f7f8f8caba5ee6b697f747394aa3fe23f6e50a5039852765c3dfccfbd448b1e89b1391359cf34e80b3d27af3e8791ab8fa74 [3] = true) := chain cert_241 (by decide +kernel)
private noncomputable def cert_245 : PLift (checkIrred 245 1223 11 0x3cb506c1c14266438658ec0d45a64e454348684f28efa5b2943e6252677faca452a378d21607e24a8b8711aa1d05b645d8213497c8790a0b33b0db9e52f932c860db0d16f0e1402abb5c42854032946259083b2a3acc21564863b11b020ba402a120514be6d4e1999c9285688dfc93432a0b02fac98201c1108456961a879b8631a5996da0f3c8ee8e63dc7a7000e191f53e3e05802b81b28e2d499210fba019435fd0025e27b4d8c10ed90e2471da12bd5624cbdc9afe338ad53db6b2e8871f633e75257d6582279a5cd10c09446e69bf9520c68dd858e00e8fcc3d0198e0e0de023027a96e0a09f00e5a095968806655b01a4002b665f9361eed34f13054f0b1a50114474dae2d8b077af861f0697bcf5c3749f63b1f9788f45323923ac8f4623a2593ed4fe1d08286197ae6cec814876179231415ce34cf24a066cdf5b3b1d42287c58b2110a9a82ea473a40fdc2c6e [5, 7] = true) := chain cert_243 (by decide +kernel)
private noncomputable def cert_247 : PLift (checkIrred 247 1103 11 0xd58d60015e4ae9768be41c3912bb0e38862c9d8ed07ce8e21b5537e04441b73110bfd2daf5598c00503002dc951af98c2843d4730151cc7451fc2f81ee2e0dafa7323ecc22815b49b9bf3a857e0a8bf3318108a9960556360185585870aa042c94f3e026d861fd084664f6a3f28e8587b15108630207a4c05ab453d241561072088d522af9cd2ae5578165e802a0f4290ac3bc0a8b5c2d14600a34a2541a7f21552d0f16c9026138b17ca1adb4ab46ae1359eb7e4deb2591c490fad49c40f23d64dc1cae10cd0994387b6fafcc369f60546ad7043262e780de28321a7a5c03111a475cdaa47399080bbbcb7f8e2074acb1aca118e0b17bcd6413bfd586144f93ea7a6c2c392ea8749312a97d2ac54d65a3b67e01555a2044eb9042bc93de4ddf6a488264988f8c01a6afcb082b4a61f52d17283c51c9f2a3156234749044225791d21a646d189fac43864694c29a79a76c2aa1f [13, 19] = true) := chain cert_245 (by decide +kernel)
private noncomputable def cert_249 : PLift (checkIrred 249 1427 11 0x49222512d681bf202c9de5d6e15841e7c485afe6758f16bac0b74190a65af4d1a4ba90050999f2aa84a6e9a9b76030d76bc3a51d53ae219b18d754a82962257214dcb5870046806478a63578b7424a56bf9fd8a2416fba4c3606b50e984d4a440c9dd32f5ad81b62355735e2643323831e5f502c00456d91a413130356a644775a505c78417a163bd404813e26c83948d3469a58c8c627527a9f8d735e9201f28b9071c8e716b752d1e8eb19ad9532b082586a91a180851f2a850b1c524b21a172833834e4739d77beec9d89f2874a4457b5351f46277cf4794b9c28bcf70307558c1926c62c8034239cf785dc985b4be24c88837822cd8cca236d5cc7377154b1413d8b8b916699aa754930837c9c3ea18a6f18522ca0453c7c2dc766c80547568de38bbe322bbe04bc95c892015d464d5429ec45d16e146780585ca3e25e2be8c2ec9852fbaeeb254c8362ed4e0fcd6ca3ca618cc07 [3, 83] = true) := chain cert_247 (by decide +kernel)
private noncomputable def cert_251 : PLift (checkIrred 251 443 9 0x4facc5b611deda6acd1775f6b53801f48b6e21db3371b8d69e72466bc859659804ba8a46066bf95291b856544257660d07019a59501fb5d9546d43d07b5a5295b73473e36e499a6f03881096c35ed54b7b1fcf3207892d2929ad8de5e76aa84e5b1e5f8bae49e25af964889db5d702f94986e8d2431421acf9ba676aab203159f7f3da360b85ce82e619e3b1359d8b9fbc2b2a78c90dbca0481d024033a622e68f9e27e6ca9b86444686c48eb3d189dd0ead7880b4840bd27601badf8f30f50f20598851185f52a00b00e6094b2c4820c2633d0d25decb9296982117292078663e3de3d35bb17662ad6c8d457052c6211cf593d3a05a8092115c6cd4caa2b1541eb36eed4bc67703e476c5fc233d39add3c973b43d99544a8e47f [251] = true) := chain cert_249 (by decide +kernel)
private noncomputable def cert_253 : PLift (checkIrred 253 59 6 0x91b6de6ddb926b724f417565b5b7eb39988328f525900d0395dae2a853377d39d95e1dd9620d146f6666e0b905a89d924e89131baa8b00cc7815a8b0d6a6f8c7848c765667b4961cc4ad60337ba8953431604130af05ed213b0b111bb02c78c9dd2ceab6940d76c7279e161dd2919c632144a0d3c97c865be06d346b92d2637a9bae2ce25d01299320f5c80214113129d69ca2952d8867280fbad05992dc89b96dc672e4d99db29a89deaa1c101796c5ee0d8c1fca1026b5e0dbd39bb5 [11, 23] = true) := chain cert_251 (by decide +kernel)
private noncomputable def cert_255 : PLift (checkIrred 255 3541 12 0x9f9d5e3552f761e98fdb57678e9bab57212f003dd26f338917c3b1bc487900a09f2ad852551776932128c3d665d712fcaff21411212b9a66f9b4527cafb6dc7c202818139d19c9a845578f536447d57d5cc7d4159a7aa263f199bbeb8dd358b89b3cf1bc5b8daf64bec9f55ebefd7769354bc2c342140a955be1a7c5ca6546a860af55fdb0aa288601517f6301136a8405b474ae2959ab9cad8a51eca0c8865ac583920af4217ba192a02ea3c7a0aced7ec290e2b2938446d4163335ba2d49997049195f196219a0f579d90b5766575cac3651b1270e51851b037e77f2282f6d022dc904a410a176d4445ccca3a100383501294013c817cafc3b193ed7a80618900b0de03b59779fd6024b23f5b99b0b68b8f864a8240ec42292b9bc191d500ed92d9c3468ae1007d87378f014083ab2fceab433c65bea9393d11f9bc61628ba7791510f9cdb42d5369b5b30749d79fc5276e5587cbf680555c56d14b322a8071d5646160c64f7419ec6ea98b021bc64a42d273c2c06db3bfd735303ecc8a [3, 5, 17] = true) := chain cert_253 (by decide +kernel)
private noncomputable def cert_257 : PLift (checkIrred 257 1607 11 0x39274a88c20229b4eb760205a48a3c864d1f7c2f71c6b4324323c30d4cb82f0a59bbbc2461f07524c855a5503f726420452803bd83640d8a038a95d3a636440a2055abf82ef152ae2bc79345fb2f30ba894da4167848f5141324114f2eec4185059255202167126805a8268301eaabaac82e6738f75957e2370b78a504421c9da7765e5c067c2ea34e6cb9388f5ed1c8512697dc1a746e837c168463006e8ae3570c81fcbb1209da662eb4ed2d04384d9f6068fe26da346f49c1300a5444d88db304a8737cc251c666bb402a4795d39da34484230a54c000190246c03cb4bb6e845a5ab05791378d00d89c64ea311b2766b14860da9a313c0999b86ceb4fd7ccc70ba9ee97696c0db4fc3b5bdbb93e3852defac97bb82aa9ec52096cfad3135844fea14c97bb0afcbea6f05e059c456c48370032d7e4b2f2e1adcc9124e4b5cc60c4806f14d274f005f9632098b5c3489b56cc15fee15516e1a303e7b2a27920872 [257] = true) := chain cert_255 (by decide +kernel)
private noncomputable def cert_259 : PLift (checkIrred 259 5303 13 0x1bb580f313270c2180fabc769a2ad071c033918a735834f3930b852183022b7e5a1787ff1910bc90b11907dd7388e29cf070e9c7ad41eb12af11dbf461234056c844cc7ab12c6c8a2099d29e9622a978fd281b81797b5f6e91394a219e2632bf42806c8143227a18c36c74e7bc518c0cdb5cedc3d88ac181d15f97098a84af29e386ad5c71ce508da2f34ad05cf6688d01a0ac2b01683f9e7a48b725d1727b02c68a737880beb0b44f43821aa83d925939decef371d52331c4024401acd1ca4efd740ea011f269432c610f52500a926f8ea4790b0255e3f90f70ffa06f1f727b10af31f1f519341dc5bb3c968072227d69710cdcc9803cb89c15ca5c86231cc5d66d78d8a45186c7ea71437f90327450828968e7e80a032cca4b9ceec5a2389107af7e75b0a0c9c2b77284987085a4113c4986e48131575b480d9ac6eb47f304c66c85b323b3b1650f1d0a1b4b55404678e4d1dc4ec46269dbdad1b020984e312c1408ffa35872d99a364534870e60f1d135931294d12e184ea1fdc26043623cc954e478a88586c1730a932f490c1d532f40d38f727781b096cbaa539ed5422c455a2d644d [7, 37] = true) := chain cert_257 (by decide +kernel)
private noncomputable def cert_261 : PLift (checkIrred 261 6911 13 0x15296988f270539b1d2657a511af10566983d28b67f117c5056ec2e7867874c0ee63ac5c13228402361608cc686e6111e83cbee5a0426b42a692aa9d3ccb5f4a70a4957c29c9634949c83261848f2b5755dc33d2cc0613cf3a19f082378c401b8c88ff22ce50289382801f62a4af52dac04cc6aa640598d2547d8a5871f169eb9c6ca5de8f8b2f8b38c84919a466e8addf63e94330b859caf6d5654982b636c2f3a9461277dfce870b50a6642c52c4fc9d7d3b84aa55f572bd73043200a8bc0b02deb5321e8c8a63d64cf1e3b2a088b0a654ccc886f4e14eb5e541ea856bdb817c9c1906d5f6fde8c0344fa58a90e659525ac4b6a60cc53584a1e3bf1eb807f53700d90be8fd46fc796f14f0a3ca00fcf6c666a34254b5e4edb98fc716af02f180006da2262355b0cf431026e0486d431e72b67aa3ad2c886e7a7808405a4b582844abc4c476f2273aba0a2056e7eb4dc1e714cb589d72c2ed10ed60d5f941a6316d9105e5eee0749159a32e543a6dbd6ee1b19f2b3836b4128fb3b7ec3b18d8c4868b3b5d74027210a268b5cb14d632249a0bcdfb50d21d0858292d6f29a2cb8ff5a3fd1f2030e5f [3, 29] = true) := chain cert_259 (by decide +kernel)
private noncomputable def cert_263 : PLift (checkIrred 263 2081 12 0x31e5974a43002212264c52215335e17690ad2b85cd5d842d5db1d63ed3b42dc77319162479e54c59905f4871e31973f044a34d1f303c2861de4263d335671553c78780547b5ff58213f0e24e67761317c713e0d543a32b7410bb76d81b5986f369105824878b7c303f1321d915142e4f11d831b0f10467883ce4e86b30dc49d29763545852600014875a3176cd73f05116c7a41c531e4567ba7e66f63d445e0764ce15c02310166a05577d74f1a37e839922310f00a74921765102535c28e0907b445d6c62236763585910fd7265be6456e85c53a54c548e4780836e23e95cc4b603a0524056455960ca42a33c10677819502111e5ec2910876201785e21890da10016a6bf3dc35c39c43328064039152d65570538e6a438c35235625d14020848c2ee3f50274cf37f1ec53a75c6a833521b3532043482e06852390a03f056546428d7b77e451a06c7d943c41f33371f0e51604574744035e20243217810bc6ea2be05d07e5a50311c80892146a04d849e3f57b809929637945759d24926c0ec0fe31536c3647204e12d9 [263] = true) := chain cert_261 (by decide +kernel)
private noncomputable def cert_265 : PLift (checkIrred 265 1741 11 0x302c500e1b0057922cf449447ca9a3f083516ee6c84c546a1a8db1b2470acb570c6a28ceb39acd39828c69126bda9182911ba1709922ca525359a4a6c0ddcc97c1501b3c5c89a6048b598829769191824f224ca11aa244aacead9916a3acdf83a9ce3bb2018a9061ed129f571f519331cb421dc40fa837c516a29c0857db996c1521a5fe3c85c29d878900588f2cb5e47b712cd6a889d1e7a1bf2fcad59356c4bc30a368cd68a6455e0d710f2a0d2d66b121a648b4c91712e5ec61636b37426a3aee76b09df48cb67e4413f3f0861849cc49b008f2c0ddf3bd2e3e4bb309f61712de2bd8d794895ae646f1651ded1a4d003266bc1c96af7b5dd5afa101bbb5d9ab08043cade93ec8b7997339d5dda51d03d6e3a143a19a1c9458ba08feccad8a841ae2d9622c2b9cef20588f66c1ae4d939a7a06545a6f7680e9be22ee130bd88d7475484b1e038545a66472910df17c09467606f9db480af7431582666fa28bbfb1cd2d91800f5a953d092f1 [5, 53] = true) := chain cert_263 (by decide +kernel)
private noncomputable def cert_267 : PLift (checkIrred 267 101 7 0x82ce071697ad94f18418ccd32b90491057e0a4b11cd9c202932e9f890ae890efef8db6eb19c2e4d4ce161c713a824f1a09917148eba803a6183afb08b25ca2b8129c969acf132c792bf8c503068862bc2a558cbb127296d90594927c5a8ae80d0caaf160d98a63441721c630e2aed7a00e15831854e3570ea1bad4573dc8ca7940a419d3745655f06b13221e79909305d55e6cb0a0b958c6df0486ac05646f3c5e810b19aa43d55255ee0873805dc55ceab1f2633fc684d3428125baa23861c907405054e68bfb146c5b87341e0956c2c380bc53e0eceb08ba5c2192f8a1220b3efc4b62ac9b9ad9b57 [3, 89] = true) := chain cert_265 (by decide +kernel)
private noncomputable def cert_269 : PLift (checkIrred 269 463 9 0xbc26a943f23b55224728396a96af4050306f25c611eff233638956595aeb06b3ad44a6e90831aa6ad80c841357c6c239b7b435ab68b24729ee30d54bbef219791daf197adcbde450c9aa8d9310e4b8983b006f5896675b003987988b5b376e75728b4e470d60090c61dd675f4d0badce642cfe10e19cce340f946cf6cca782ae2121c1385ec52464d3714aa5500cede13b7b406e50314864922a0925b4a3322a6325bf490a5fd7d005662998c22c029822b66e6677588957db58bce2e75b5161b4202b5c610da19a228711897c23478296c9a270f6cd072c168f2b9e9433bc4867211f32c28a3cf989d8ae3fb583129490d2ce9eca282ca9971ac6e67e6d1ee28917e11cf747b15c8cda9b2526c03a653481e5027c2e02d2d6b0aad32a3bf65c350bb254caf0065db4bb815ae64e8 [269] = true) := chain cert_267 (by decide +kernel)
private noncomputable def cert_271 : PLift (checkIrred 271 2731 12 0x9c822c7a3a863929252be1d19cc4cd5811141cd23caa85251417bb11512e07e8d84fb9342a899b38812289f86957b1441e66e859258988b6ce5256dc2df83da4d5061d57d361e3510363c79bf1ba5c07854606f70ad04420b2668f01a00fe72b6194ce11363a7ca87d2667e08866c79b83fc7e88af2053ce8df88ba6d3631465ed7e065e5869833af1b90dd1238614032020c661c61b8939542062687e1a7e5543021c750b05298b64b0732c74ea5c20c822315e9912a2354a424581946f845b7cf8bc0b42f428454d07c4307ae94890898a3783aa1760684a86c901b9ab5345075a154d2a13bf4de4de91732b7649f67c522d6ed4340068855cb69010b861a27a0399e9919b464761c8d26d306d3ed9e37d074f768a7f8f48f2492958a898e745e4d301978912955f4df72f30241058327e7ca23a6002f518f86e4ec1a02041920400934e18e69352ce0eb2909082e05461c86cd30da3994c2d128079f6980255b541e385a910cb3f5a0b56574627699b5c36cb8289619a3a0463023f1c817a9982531615277744bc9fe22f78c26375e3d857da5101c [271] = true) := chain cert_269 (by decide +kernel)
private noncomputable def cert_273 : PLift (checkIrred 273 3863 12 0x5a6d1f286b911aa2c705f34f9bab3bafcb714ef64ac1c79b2de00c753c3bc815b70e9799dbb074029e49c105e910877a317e0477454ee55b0d27bb6d21a3f48f7169c19f069e521ab0da82a00d888d0b1d617365c8680a655232848009e7dad4d88ac47c3ee9912d6fc22330b43cdf849472866440b8f78763b115199af9a06b4c399a5c5a9e8f1a727e439c1ed689de1da8b68d797ac372ef271bb5c4ebdbb6472087805ad7ea9404573274ed833bca60e2434fed58b33f0c1318506975d6006fe79e5da9a7c1364c1af9b3d3f9109c05aa4490a5afe8879aa4a7b47a5e6ee39a84f52b8d79c64d0ba898e49668a556b5903cc7aee239e359a983980dad2a0ccd6833c44d0a8c816d03bd1405f9115f1209619c0091bc3c86ae4978f3708c38a4e009734db767966970f4762a79dca80d0d17a77279d5e6a26d8e556579c518416fc4080e41cf13ac056a4cbfd5e20419787f39e378a7124a064772a119a4dc13bc55625422521b3003171a0b1512342b92b17a508dc072fc834346e047ae4826c5df7d779a65e72e8860fae1ddf6c46dc95b422fddcd38e12 [3, 7, 13] = true) := chain cert_271 (by decide +kernel)
private noncomputable def cert_275 : PLift (checkIrred 275 773 10 0x4f266b43111d40cf05b94195d4db52dd54c3c5dcc2938272ca2f4b142ba8711c6100c5a70985f2b19ca18dc7e58ba4c7b1dd6c72de3af5db9f037aec5f57266489fe455fc371569aaac5b1a7816ea0b89a4c9920e95a2c9d62c0df584301020f4e8bc2f4c38f232179b6041cc0c8da1d1ba29ca478e199fe8a242b459e049a5d93a702a694307828ba2c15a80b5e27947ab05b69e5cdc3480603305e08d0485d6f8160207265990431a9004ba1549ec2bf8c95faaf45a34b44fb7d8de50c946fae366e599b81b6c88e81c520714c4a6e038491b75f826c248861249ab396dc892e454645d6d0476849c9e89118cb67ec41a304a721ba49ce56bcbf441bfb55fe9a6765fa008848a93a2496d1095e042ae354b6fb3fd0258efe3627c23a4ec091091d0125cb951895af41424529041dc65d0363cb54302c9c9b6958e737cf530a822c99c5e4cc51241af2a0082ed064c9754a33ceef2b912 [5, 11] = true) := chain cert_273 (by decide +kernel)
private noncomputable def cert_277 : PLift (checkIrred 277 139 8 0x450d553d59734f7b69857c485382715c5e67720a350e051477585d5e4e1c34760d004f6c280b7b46633f613935817463003423146f8760892927584057781f4f7c081e395b6843412e55305e5a01620458283b5c091c181a126c8369852763267c891b0c877461596900697e3f000d034d08023c606e5d820d7f13750c3c8a5d1a0a810a0561328a7b417b0604084541701e410f3c056d7a4d6f820c748a581186860a38205a2d606c392b276509214e2010253c2d4d4f4c88804f0184733b202327353e473a361e077d0b0e6702490372003b333e266d7f207b6758371a684c635b6a604b306c02597116651d772a7d3f2a535576132d12871d3c2b584a7c381c1e79583b250e407f2a6752152f1e4b7d06771c53 [277] = true) := chain cert_275 (by decide +kernel)
private noncomputable def cert_279 : PLift (checkIrred 279 2441 12 0x8a379f0e867836509584c76b1fe45f8207b48614810d05182351223622f50930f18f978d35b42070594a4869424958090ce2d86968136cc4b03781f86386155535166256c02976b31233a931f2866427ac1294c96325af6f115f50b46294f2083b897e77c61409a80114e07d7f113579834e8097c90323b36551d50b44c10783413de82a73e87b9681610563104b64ba74232c8160420c52d72bc42b2a98fc9261419182c26b03444ac1ca5817e83e33d68566ec9718b68ee0413bb8df70b40b29078e5c76033ac0d57f70db8838016cf54d7a561c3104761c18ea81b4082998ec43f65f65f1150678606a82d601a24292c4a89158e53f57421c04cc1835ad6514b36ac40f8da5752b236352914d79e00230802215f58714d0ea3f38c925681264925b28570e51d81929c2d552754b4ce7aa08726d78a35e7601ff0d94b555a1d46643565894d02a120a1382a994831d34f1ea1e81b97f05fd1fe4a22bf2583922cb35480d2e14591257ac13816b42d67071d5b106338f9480441db0b58347975b645c9766c623840a36184f49d0334b815918b77a8df28d1483f00bf4951837b381c [3, 31] = true) := chain cert_277 (by decide +kernel)
private noncomputable def cert_281 : PLift (checkIrred 281 4229 13 0x5e6fb3035400a5f676af8d349070521925d04cd6a55d905852e8b7175b2c91a85324e813d0426ddc29b2399320ba6347276d1c2c4e54a1921ac08a650ba954d5e53a585bffdb6e79f55833f9ce2f3c80bafbc6429cd2f30c38c5c3a548cb2d58bc128240127d734380335ae9c0bc41a1452bf1d5cd1b6c219a01225742efba21a56aa14d2a4d9c4a00c46d339da98e4d6d13221078e657c434f07d213d476321589cd112080e3c0509bc6b93f7966c79a485014d664c0b10a2fb1d50a1b7433c1904ae813b7982c124c7142f231048aab624486b52326911e73de1a1469452514fdd4061b6604085c56f9e073224df8631269a9d78584f396ca2b987baf0d6e5a6792980c020ca6cda1e4792cd37a9330190696948e09ae372451a2c0c62957f21b6a08c5722e8377c50aed724896c8ff21523d13b605fca2760d07bc3902503f10ea113c1ba789b68517ec4b296ad816d08f75770d6c57ede62010a4c390b7980485d1110ffe4423194b8a6b01b38c08baca0a6fc3954c1cc6851297c48d4d9d15327d0314d9912899c598aadb7680be1a7ecc05d816246b678c09e2854970bc64dd1828ddc77a42ba26191d00d63ab8f5f04ace413105d720ca26e93f301564680ac253c34870a [281] = true) := chain cert_279 (by decide +kernel)
private noncomputable def cert_283 : PLift (checkIrred 283 1559 11 0x1026608e942057221cb639f021451927f4364d90147136991030459771dceca22c8a36e638f7f25a4c71484155c92d50800e6e0194af30ca24ca3fe446c21a5bcfb906dec1b063e618036a784de4b5deb4a5427e54303268248ce11e808160abb5b7b486d6d93380ad7a82ed3aa9ebc1e6bcab589830a0eb064f9d8988c39859085bf590923cefa808b92b6a3a7f258929c928c3fc834eead8029620abd255b5198dd071206eab0021588c0ae2cb1f004cdc9baf0098174ae5f033452898cce1f2acd4e6111de174e68c19a7206ff1177e2afabb5627b1242289c04925b8c38ab58a7d6c7ae16c680d27588290e09bb183c08ba90d05359abe0a1890a12b7a2c4530d2c2dd89946be015451495264e089bcaa53009cdda231146c3f9c2587081bcca5b302b6f2938914c992c0b6a4e01a9a428c1b1481597b4e52e543990a1e7d6631257923705ac5f62d3f9bd3cbac86356f1df5367bdb94af65e59e245b97d2bb0f48488bb1ea0c82ebd80eef394c8f310cd91f85d63b1c20d55c048944d173dc964c73d2 [283] = true) := chain cert_281 (by decide +kernel)
private noncomputable def cert_285 : PLift (checkIrred 285 1429 11 0x51337845e9b1952a550cf148a07468dde5608cecf2c42c25bc3d561b6e938edab44e59f890d82c047323793d1d6366f51df91044e0483ea6b626408fcbd26273498cc2b1fd19d855467b4ae8733b2774b5c1554196ab7c8809e500e7c3e9f43f66d06a1a65e8ef4fc2a12ead2cbec9e02a5ee6c2ea8d05a9328b539c1dca54966b47000e86c457635d63e2050fb5109ed51e2e1aeb641769a942bb3786845d34eaa74a7c86a40724a8ac62848f44d60620f56e1903dbd2a6a532ba0b23be281c8ac79c20c9fa0d026e03ac92a49e55723b80f11abd520ae00743b0e5b0c378dd5dbb9b8ae6b28b9e936c619f4ac423421df9c0c79ef2d261bf0a649253572389604098426e0b058f3857360c1508b0ad239a0c580856922424de5b7194b50ecab13cdb68a83371159a2fb95aaea1b4a4b0707c3a2446381247ac3485ae0051c8712725e21b6a5309e80434e1ec9564bc7722ee2d9f8de524018bb58b3fcfde19cda7d42208586b84e1d6191482490fe02cba6805d1ba15074b551d332e9a012525a8a2d6bee30530 [3, 5, 19] = true) := chain cert_283 (by decide +kernel)
private noncomputable def cert_287 : PLift (checkIrred 287 733 10 0x24f8484391d61ae43e0b6be3c1116a6636a0676587b620b25d06c2b923948924348ea0e02435ad6ea05615609deb8b2474a8d9603c6680c7248129a31ac1d43a2c6643b1349649cac6314d08817033939675609223d002acdc7463420a8f820ad0c4ae1b28a2ba0e6d60136247af94f53e952d8af6e1041d69c7747a2b5799aacf6b1d42721c0b249445939290daf2b26b21e6fac3778514a6c20c06a9be181bc9f6e538b407c07a5d91d3e285b97e2888d18a8dd41165bf93c5a55a9e3c63f2c48f56238348d53f9250960d1adbc046a14f6295bdcead47b0b6796689553e6d01a57b50a57fa05a3d3e9ba512d6567fa501f92d6e87e89c191568d9b0ed885b8b04881ded42341a909cdb56165225d7551a2451a61c0c6b00252ebab00ed5ec3b5d8c26e6551c62c8840b95d7b2780f8a2555e0a586a559c94a22d507ae4c6862d3ed7ba35a623c792d24d62944b48c52c9128b9ef0e2d66819f180ac755ba7f5dd0acaa0ce8f [7, 41] = true) := chain cert_285 (by decide +kernel)
private noncomputable def cert_289 : PLift (checkIrred 289 163 8 0xc29627e1750a26c7f68542590263a9746644e2967891c0a4c1519902c423d95030802632d5c405e892825a11987929f7e1029510495326208585786339e959e6e473149045957045a88548724924f6732059c131564306a873b641a5f37455d0b0c049905688b9d5f3690714b9653956d4676776439816d8222980706249810986d5383255c2f198983877042822e813b271d38440e167d52377d4b3a3164746e8719045560211da0132c2e4e66120c34891e621a178d2c5900930e76a112672a250e924a2d1d1164057c3196241f3e40909e589d896b8e6d097b2c1c7842657a9872148218515a66728790952296280a160e914870111b9d6b98378c1c15173c0d5d3623237c343d0a7541812c79927a3730399e8b1338234d047650434d412d [17] = true) := chain cert_287 (by decide +kernel)
private noncomputable def cert_291 : PLift (checkIrred 291 463 9 0x1f0ed97797f29125a534f9c1d84ccb450cde81ab9768b0d622b45b2b7c8d2120ad79b020bdb0f543882fac886ef2432b45dc18124c9dc2e2f0c353a1939e72caf7186c6892e33aa3eda357c30995ac1122a09ad52c5220f47dd0ed63ad38c289cd5a38ddf6a4a4441e398a8542ee580161c3ef637e00262f736ef08672e4d5f4541136b4ccd891c510a05f5bd2cbb0fa0c4d49bc4a0e8d436336f2fdca8ecc7010062ee748b04997277413e67d2e7f3e6ef59402f4d54b0c5d4185ae4715faa632daabc6b2991ed12c6bf27654272a4d3e44cd405f79a8862ab59791df5a46ca3050ef7d124a1ef544f4bebfc7060862212b3360ff1b3901637b882510b8e014b6848b0b30e2e67c8bb9aa2395883060fe8738526e1e1eee3d5b97f056040d12f42a16d01b10a1ee3d953f42bb8f9c71ea488ed92a2bc30ddacc13c2195a7cc1a4e2ad99f5fc33 [3, 97] = true) := chain cert_289 (by decide +kernel)
private noncomputable def cert_293 : PLift (checkIrred 293 1361 11 0x49d52c3c0ab1641de81dc153743a5516e25f23c8267e26d5c8a014785615a4589881a7608c9c992666d2946794423880dba0c8746d540333a8643ecc74ee0f61fe5649b089119f50ef9583f5692eb3c48cc42433820a04b7b6919e491ceced7fc1b5ee3c965810df403c956d1055af5634741832123ac7f063b0431f169ef3d28ced0d7f163260b5da286800a2a1c71320a124505bd47df2411bd0d8885e22084f750e8ded3d85ccf618a50d1ecf68b31f1636f6a124b1662dc4b60b39688bccc1b84eae38ba06c1706040da0411145865d2f66504c9e1c93965be17a66840b1435caa95e9ba80bf0526cb64780a0ac74c5ccde1a89bc4e411204b09284298081ba5e2fc4ca70dda1e393c291a10181050660336e25ca15631f28b2d915cc686122682f058a6945d6b3371f4c3886b4985d52ce122418681ea53c84587dc29b9d56ea61e596e87116a23b483a23004e3d2742b6c380f141a6086a87066ef4c5284b2fe8dcab94e1aa0801d0cc530bd266a2c4e47715dd1e382b98bf4f3758208cfadf0bcead0cbaf8ec6c9b52af3ff5228fc27 [293] = true) := chain cert_291 (by decide +kernel)
private noncomputable def cert_295 : PLift (checkIrred 295 251 8 0x78345910e3e462598673af032f92f3cdda71669b9a5a33538f39cd6df684cb8c9c6c08077cb888ac7a535100a1f53ef8004e41cafd7d576bd743855499aa2e64e990f8ce79640f62cde69a7a8250d545d31942cd8669da2dc24a8439cdc6c3a906f26927f785bdc9d583738b87d28574a3ea044bdf7c69e6dc86bab0069f6ba05f59a57f87864b3ad54c64d58736331cda180aae6a31c1fdc16589f15418b106c1d4712509fc0a7d4ee4a952889a3d5a1b91ed5dcaff4ef1d3e4e67b56aadd444e07cf2df8d5e7c1e4a332a782efa473f062d3106dd0fb04e8ea350b5ec6b34b270ca1ad61c8612dbd0bd85cd42992d6ec719d7b480af18645dae6cb6bd1977a7a572b340e49a3f4d2178c631571d3d5bc9e4537ad6ed227efa205f748b6fa1f176686627ec5e [5, 59] = true) := chain cert_293 (by decide +kernel)
private noncomputable def cert_297 : PLift (checkIrred 297 2687 12 0x81a5bc52c0f92c78ed607626a2a36d7da8987b739d0a865649c5520689a42383911504fb46d2099676604bb9638670c85dd15038f10b6ff9c6a1b4502560587b34451fc2b05ec16e7648939089fa53821da7615280578d2eea650f19e06e17431f37038784b38ee19f53562d6267aa1c450d6fd7554c94ea1b83247122839bf9a570e7404d67cc1ca10972f9f99e52cd1d80d03c04c822110403a4299747f84a765914b19b0e918e66e12c47531873d8e01cb64c32a77c338013a385652417d03fa00a40b9540364d102177d4601574cf7948f85147507168f8a715fe0545f14e250345570b8da42e15073d3cb43419443106ea566669410bc5a511692a9a725d9836c40e385e657895a023bb81486e47933d2db4db3ef3204f462b4b949501a68678896184ca150f31b61c88ae8a79851d485b2a646f96f846a7a0105b88ab3b30c487a5861507136734b299954c2686a12654324449fb7ff95202c3c6216685a498b48397329c50800883fc48190320e858203241a1e8294ad4cf5cd6a86f35d863e14129e38d7c517c77932972d7806e74175e44e30c806245d02843343f6fe94a5a551577288603a61742b23780f7d979355b8d87e390279e4428e1 [3, 11] = true) := chain cert_295 (by decide +kernel)
private noncomputable def cert_299 : PLift (checkIrred 299 73 7 0x10140d0639a886858f3268b1a456e154c554ecf068e45f8e011ce900d146c308c804444e523b4ef42018ccdd120e085b31891e3d26f858342cd2866d01e3b5309ab13615f310ee403042648042cc914032f98188e3903044e1b82151d73730be04466d218734644973a3d7b80238199726d6110c04a33509903e388511b0664c0c8c3850d8278cac409dc251cf9ca870613a4441624856d9b3730be33902a4cbf324808e28e82ac904d6295e1ce912d053b000b859442016be8ef04816314992332009108f80444d05846089e3ab28dd6323e560855ab43a70498da8431052926cd8bf0cf111706e109532a8e4414d0bbc6651f48651631b423cfc02e1449c10ce20b586a341 [13, 23] = true) := chain cert_297 (by decide +kernel)
private noncomputable def cert_301 : PLift (checkIrred 301 1879 11 0x1a5e195604cd8f089884ba5fbe3e6da7ee3d28f21c701070f94d5cebeda7fc0d6470c06e551fb0c8abf1301ba3ccc795dee3eeb874943c4d09f9227080f70af039b6d1480ae3b6b1077d7590d70c4c4010e905942aa9baa0ee555b9ac5b59253a4ba457025dab1081be92ac152886525382c265d2c8034e9f46c3e4a261ff6e0139962113029fc19220501e7880d3e16c25627c4e6676ff855daac4732812e9cfea60dd3475dad78a7ac8cf2d3e8de0b1c1806f15909a6b7a312669ff8c2bb4af4ec84758a7b1f0c26670faa5a281bbdb2d22cc06424f39576a919af3f011bb8268e157867789667971607da2e4b5cc3561a4241a647b330f93900061b38fa0e54d0f5d24e44a18aec7ad3309356b703c9901b3623e7d5242b7caeaaab2cde81445565ea2350cdbc18f2cbbca7e9b23d4dd89113a9dcf6d1f6a33d20f142ab80acbef629f563e77c0b9acf88ff5b1c0adc4c4fab2fc9a6dbc1a7cd362f8a7372c3e355150ba3b47d02707273dc3b38d18cc6c00906e9da9d9996f5c349ca0c919cb68b8ab6f615cd4854faf1dd7594231b36b633d89cec15d243b92098ad [7, 43] = true) := chain cert_299 (by decide +kernel)

-- ============================================================
-- Soundness & Completeness of isPrimeBool and primes400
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

private lemma noPrimeGapGo_sound (fuel cur hi : Nat) (hhi : hi < 3000)
    (h : noPrimeGapGo fuel cur hi = true) : ∀ m, cur ≤ m → m < hi → ¬ m.Prime := by
  induction fuel generalizing cur with
  | zero =>
    simp only [noPrimeGapGo, decide_eq_true_eq] at h
    intro m hm1 hm2; omega
  | succ fuel ih =>
    simp only [noPrimeGapGo] at h
    split_ifs at h with h1 h2
    · intro m hm1 hm2; omega
    · intro m hm1 hm2
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt
      · intro hmp
        have := isPrimeBool_complete hmp (by omega)
        rw [this] at h2; contradiction
      · exact ih (cur + 1) h m (by omega) hm2

def PrimesFrom (cur : Nat) : List Nat → Prop
  | [] => True
  | p :: ps => cur ≤ p ∧ p < 3000 ∧ p.Prime ∧ (∀ m, cur ≤ m → m < p → ¬ m.Prime) ∧ PrimesFrom (p + 1) ps

private lemma checkPrimesInner_sound (k cur : Nat) (ps : List Nat) (cur' : Nat) (ps' : List Nat)
    (h : checkPrimesInner k cur ps = (true, cur', ps')) (hrest : PrimesFrom cur' ps') :
    PrimesFrom cur ps ∧ ps.length = k + ps'.length := by
  induction k generalizing cur ps with
  | zero =>
    simp only [checkPrimesInner, Prod.mk.injEq, true_and] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hrest, by omega⟩
  | succ k ih =>
    cases ps with
    | nil => simp only [checkPrimesInner] at h; exact absurd (Prod.mk.inj h).1 Bool.false_ne_true
    | cons p ps =>
      simp only [checkPrimesInner] at h
      split_ifs at h with hbad
      · exact absurd (Prod.mk.inj h).1 Bool.false_ne_true
      · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_lt, not_le] at hbad
        obtain ⟨⟨⟨hge, hlt⟩, hp_nb⟩, hgap_nb⟩ := hbad
        have hp_b : isPrimeBool p = true := by cases h1 : isPrimeBool p <;> simp_all
        have hgap_b : noPrimeGapGo 40 cur p = true := by cases h1 : noPrimeGapGo 40 cur p <;> simp_all
        obtain ⟨hpf, hlen⟩ := ih (p + 1) ps h
        exact ⟨⟨hge, hlt, isPrimeBool_sound hp_b, noPrimeGapGo_sound 40 cur p hlt hgap_b, hpf⟩,
               by simp only [List.length_cons]; omega⟩

private lemma checkPrimesOuter_sound (k cur : Nat) (ps : List Nat)
    (h : checkPrimesOuter k cur ps = true) : PrimesFrom cur ps ∧ ps.length = 20 * k := by
  induction k generalizing cur ps with
  | zero =>
    simp only [checkPrimesOuter] at h
    cases ps with
    | nil => exact ⟨trivial, rfl⟩
    | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true] at h
  | succ k ih =>
    simp only [checkPrimesOuter] at h
    cases hres : checkPrimesInner 20 cur ps with
    | mk ok rest =>
      cases rest with
      | mk cur' ps' =>
        rw [hres] at h
        cases ok
        · exact absurd h Bool.false_ne_true
        · obtain ⟨hpf', hlen'⟩ := ih cur' ps' h
          obtain ⟨hpf, hlen⟩ := checkPrimesInner_sound 20 cur ps cur' ps' hres hpf'
          exact ⟨hpf, by omega⟩

private lemma count_eq_of_no_prime (a b : Nat) (hab : a ≤ b) (hno : ∀ m, a ≤ m → m < b → ¬ m.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp only [add_zero]
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.count_succ, if_neg (hno (a + d) (by omega) (by omega)), add_zero]
    exact ih (by omega) (fun m hm1 hm2 => hno m hm1 (by omega))

private lemma primesFrom_count (cur : Nat) (ps : List Nat) (h : PrimesFrom cur ps) :
    ∀ j (hj : j < ps.length), Nat.count Nat.Prime (ps[j]'hj) = Nat.count Nat.Prime cur + j ∧ (ps[j]'hj).Prime := by
  induction ps generalizing cur with
  | nil => intro j hj; simp only [List.length_nil] at hj; omega
  | cons p ps ih =>
    obtain ⟨hge, _, hp, hno, htail⟩ := h
    have hcp : Nat.count Nat.Prime p = Nat.count Nat.Prime cur := count_eq_of_no_prime cur p hge hno
    have hcp1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime cur + 1 := by
      rw [Nat.count_succ, if_pos hp, hcp]
    intro j hj
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, add_zero]
      exact ⟨hcp, hp⟩
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hres := ih (p + 1) htail j (by simp only [List.length_cons] at hj; omega)
      rw [hcp1] at hres
      exact ⟨by omega, hres.2⟩

private lemma primes400_length : primes400.length = 400 :=
  (checkPrimesOuter_sound 20 0 primes400 primes400_check.down).2

private lemma primes400_spec (j : Nat) (hj : j < 400) :
    Nat.nth Nat.Prime j = primes400[j]'(by rw [primes400_length]; exact hj) := by
  have hpf : PrimesFrom 0 primes400 := (checkPrimesOuter_sound 20 0 primes400 primes400_check.down).1
  have hcnt := primesFrom_count 0 primes400 hpf j (by rw [primes400_length]; exact hj)
  rw [Nat.count_zero, zero_add] at hcnt
  have hnth := Nat.nth_count hcnt.2
  rw [hcnt.1] at hnth
  exact hnth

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

private lemma qq_le {q : Nat} (hq16 : q < 16384) : q * q ≤ 268435456 :=
  Nat.mul_le_mul (le_of_lt hq16) (le_of_lt hq16)

private lemma nqq_le {n q : Nat} (hn400 : n ≤ 400) (hq16 : q < 16384) :
    n * q * q ≤ 107374182400 :=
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
    Valid m (2 * q) r1 ∧ ∀ i, lane r1 i % q = lane c i % q) := chain cert_301 (by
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
    (hM : M ≤ 1300 * q * q + 1) (hq16 : q < 16384) :
    x * (H / q) < B := by
  have hqmu : q * (H / q) ≤ H := Nat.mul_div_le H q
  have h1 : x * (H / q) * q ≤ M * H := by
    calc x * (H / q) * q = x * (q * (H / q)) := by ac_rfl
      _ ≤ M * H := Nat.mul_le_mul (le_of_lt hx) hqmu
  have hM' : M ≤ (1300 * 16384 + 1) * q := by
    have h1' : 1300 * q * q ≤ 1300 * 16384 * q :=
      Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1300 (le_of_lt hq16))
    have : (1300 * 16384 + 1) * q = 1300 * 16384 * q + q := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hH : (1300 * 16384 + 1) * H < B := by decide
  have h2 : M * H < B * q := by
    calc M * H ≤ ((1300 * 16384 + 1) * q) * H := Nat.mul_le_mul_right H hM'
      _ = ((1300 * 16384 + 1) * H) * q := by ac_rfl
      _ < B * q := Nat.mul_lt_mul_of_pos_right hH (by omega)
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)

private lemma land_mask14_valid {m x : Nat} :
    Valid m 16384 (Nat.land x (16383 * mkOnes m)) := by
  have hones_v : Valid m 2 (mkOnes m) := ⟨mkOnes_lt m, fun i => by rw [lane_mkOnes]; split_ifs <;> omega⟩
  have hmask : 16383 * mkOnes m < B ^ m ∧ ∀ i, lane (16383 * mkOnes m) i = if i < m then 16383 else 0 := by
    have h := lane_mul_scalar (c := 16383) hones_v (fun i => by rw [lane_mkOnes]; split_ifs <;> decide)
    refine ⟨h.1, fun i => ?_⟩
    rw [h.2, lane_mkOnes]; split_ifs <;> simp only [mul_one, mul_zero]
  have hlt : Nat.land x (16383 * mkOnes m) < B ^ m := by
    have hle : Nat.land x (16383 * mkOnes m) ≤ 16383 * mkOnes m := by rw [land_eq_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt hle hmask.1
  refine ⟨hlt, fun i => ?_⟩
  have hlane_eq : lane (Nat.land x (16383 * mkOnes m)) i = Nat.land (lane x i) (lane (16383 * mkOnes m) i) := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj64 : j < 64
    · rw [← testBit_eq_testBit_lane _ i j hj64, land_eq_and, land_eq_and, Nat.testBit_and, Nat.testBit_and,
          testBit_eq_testBit_lane _ i j hj64, testBit_eq_testBit_lane _ i j hj64]
    · have h1 : lane (Nat.land x (16383 * mkOnes m)) i < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      have h2 : Nat.land (lane x i) (lane (16383 * mkOnes m) i) < 2 ^ j := by
        have hle : Nat.land (lane x i) (lane (16383 * mkOnes m) i) ≤ lane (16383 * mkOnes m) i := by
          rw [land_eq_and]; exact Nat.and_le_right
        exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64)))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  rw [hlane_eq, land_eq_and]
  have hle : lane x i &&& lane (16383 * mkOnes m) i ≤ lane (16383 * mkOnes m) i := Nat.and_le_right
  have hm : lane (16383 * mkOnes m) i < 16384 := by rw [hmask.2]; split_ifs <;> omega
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

private lemma buildF_sound {n q : Nat} (hn1 : 1 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384) :
    Valid (n + 1) q (buildF n q) ∧
    decode (n + 1) q (buildF n q) = (OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)) := by
  have h1 := valid_one (n := 1) (q := q) (le_refl 1) hq
  have hout := buildFOuter_sound q 25 hq (by dsimp only [B]; omega) 1 n primes400 1 (by omega)
    (by rw [primes400_length]; exact hn400) h1
  have h1n : 1 + n = n + 1 := by omega
  rw [h1n, decode_one (le_refl 1), one_mul] at hout
  refine ⟨hout.1, ?_⟩
  change decode (n + 1) q (buildFOuter q 25 n primes400 1) = _
  rw [hout.2]
  simp only [OMA.S_oeis_a224480.P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast]
  congr 1
  rw [show Finset.Icc 1 n = Finset.image (· + 1) (Finset.range n) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1k, hkn⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega]
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  have hgd : primes400.getD j 0 = primes400[j]'(by rw [primes400_length]; omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [primes400_length]; omega)]
    rfl
  have hjs : j.succ - 1 = j := Nat.succ_sub_one j
  have hnj : n - 1 - j = n - j.succ := by omega
  rw [hjs, hnj, primes400_spec j (by omega), hgd]

private lemma OMA.S_oeis_a224480.P_map_natDegree {n q : Nat} [Fact q.Prime] (hn : 1 ≤ n) :
    ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q))).natDegree = n := by
  have h1 : (OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)) =
      X ^ n + ∑ k ∈ Finset.Icc 1 n, C ((Nat.nth Nat.Prime (k - 1) : Nat) : ZMod q) * X ^ (n - k) := by
    simp only [OMA.S_oeis_a224480.P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast]
  rw [h1, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow n
  · rw [natDegree_X_pow]
    calc (∑ k ∈ Finset.Icc 1 n, C ((Nat.nth Nat.Prime (k - 1) : Nat) : ZMod q) * X ^ (n - k)).natDegree
        ≤ n - 1 := by
          apply natDegree_sum_le_of_forall_le
          intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
      _ < n := by omega

-- ============================================================
-- General polynomial multiplication & Barrett mulMod soundness
-- ============================================================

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

private lemma mkCtx_FG_valid {n q : Nat} (hn1 : 1 ≤ n) (hn400 : n ≤ 400)
    (hq : 2 ≤ q) (hq16 : q < 16384) :
    let ctx := mkCtx n q
    Valid (n + 1) q ctx.F ∧ Valid (n + 1) q ctx.G ∧
    decode (n + 1) q ctx.F = (OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)) := by
  intro ctx
  have hF := buildF_sound hn1 hn400 hq hq16
  have hG0 : Valid (n + 1) 16384 (Nat.land (buildG n q (H / q) (buildF n q)) (16383 * mkOnes (n + 1))) :=
    land_mask14_valid
  have hG := swarModExact_sound hq (by dsimp only [H]; omega)
    (valid_mono hG0 (by dsimp only [H]; omega))
    (fun i => by
      have h1 : lane (Nat.land (buildG n q (H / q) (buildF n q)) (16383 * mkOnes (n + 1))) i < 16384 := hG0.2 i
      have h2 : H / q ≤ H := Nat.div_le_self H q
      have h3 : 16384 * H < B := by decide
      calc lane _ i * (H / q) ≤ 16384 * H := Nat.mul_le_mul (le_of_lt h1) h2
        _ < B := h3)
  exact ⟨hF.1, hG.1, hF.2⟩

private noncomputable def mulMod_sound_cert : PLift (∀ {n q a b r : Nat},
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    Valid n q a → Valid n q b →
    let ctx := mkCtx n q
    mulMod ctx a b = some r →
    Valid n q r ∧
    decode (n + 1) q ctx.F ∣ (decode n q a * decode n q b - decode n q r)) := chain mul_lanes_decomp_cert (by
  intro n q a b r hn hn400 hq hq16 ha hb ctx hmul
  obtain ⟨hF_v, hG_v, _⟩ := mkCtx_FG_valid (by omega) hn400 hq hq16
  have hnqq := nqq_le hn400 hq16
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
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (ha : Valid n q a) (hb : Valid n q b)
    (hmul : mulMod (mkCtx n q) a b = some r) :
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q a * decode n q b - decode n q r) :=
  mulMod_sound_cert.down hn hn400 hq hq16 ha hb hmul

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
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (fuel b e acc r : Nat), e < 2 ^ fuel →
    Valid n q b → Valid n q acc →
    powModGo (mkCtx n q) fuel b e acc = some r →
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc * (decode n q b) ^ e - decode n q r)) := chain mulMod_sound_cert (by
  intro n q hn hn400 hq hq16 fuel b e acc r he hb hacc hpow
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
            exact mulMod_sound hn hn400 hq hq16 hacc hb hna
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
            obtain ⟨hb'_v, hb'_d⟩ := mulMod_sound hn hn400 hq hq16 hb hb hb'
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
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (fuel b e acc r : Nat) (he : e < 2 ^ fuel)
    (hb : Valid n q b) (hacc : Valid n q acc)
    (hpow : powModGo (mkCtx n q) fuel b e acc = some r) :
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc * (decode n q b) ^ e - decode n q r) :=
  powModGo_sound_cert.down hn hn400 hq hq16 fuel b e acc r he hb hacc hpow

private noncomputable def mkBabyGo_sound_cert : PLift (∀ {n q : Nat},
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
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
  intro n q hn hn400 hq hq16 h Hpoly hh_v hh_d k cur rev start res hcur_v hcur_d hrev_len hrev hmk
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
      obtain ⟨hnxt_v, hnxt_d⟩ := mulMod_sound hn hn400 hq hq16 hcur_v hh_v hnxt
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
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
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
    have hbaby := mkBabyGo_sound_cert.down hn hn400 hq hq16 h Hpoly hh_v hh_d 23 h [] 1 res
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

private noncomputable def linCombList_sound_cert : PLift (∀ {n q : Nat}, q < 16384 →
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
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (Hpoly : (ZMod q)[X]) (op : FrobOp), ValidFrobOp n q Hpoly op →
    ∀ (g idx acc r : Nat) (P : (ZMod q)[X]),
    Valid n q g → Valid n q acc → decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc - P) →
    evalBlocksGo (mkCtx n q) op.baby op.hm g idx acc = some r →
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q r -
      (P * Hpoly ^ (24 * idx) +
       ∑ k ∈ Finset.range (24 * idx), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k))) := chain linCombList_sound_cert (by
  intro n q hn hn400 hq hq16 Hpoly op hop g idx acc r P hg hacc hP hev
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
        obtain ⟨hprod_v, hprod_d⟩ := mulMod_sound hn hn400 hq hq16 hacc hop.2.2.2.2.1 hpm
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
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (s : Nat) (op : FrobOp) (hop : ValidFrobOp n q (X ^ (q ^ s)) op)
    (g r : Nat) (hg : Valid n q g)
    (hev : evalFrob (mkCtx n q) op g = some r) :
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q r - (decode n q g) ^ (q ^ s)) := by
  have h0_valid : Valid n q 0 := ⟨Nat.pow_pos B_pos, fun i => by rw [lane_zero]; omega⟩
  have hres := evalBlocksGo_sound_cert.down hn hn400 hq hq16 (X ^ (q ^ s)) op hop g (mkCtx n q).nBlocks 0 r 0 hg h0_valid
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
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (k s cur : Nat) (ftab : List FrobOp),
    Valid n q cur →
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q cur - X ^ (q ^ s)) →
    frobTableGo (mkCtx n q) k cur = some ftab →
    ftab.length = k ∧ ValidFrobTab n q s ftab) := chain evalBlocksGo_sound_cert (by
  intro n q _ hn hn400 hq hq16 k s cur ftab hcur_v hcur_d hft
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
      have hop := mkFrobOp_sound hn hn400 hq hq16 cur (X ^ (q ^ s)) op hcur_v hcur_d hop_m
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
            obtain ⟨hnxt_v, hnxt_d⟩ := evalFrob_sound hn hn400 hq hq16 s op hop cur nxt hcur_v hev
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
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (k s cur : Nat) (ftab : List FrobOp)
    (hcur_v : Valid n q cur)
    (hcur_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q cur - X ^ (q ^ s)))
    (hft : frobTableGo (mkCtx n q) k cur = some ftab) :
    ftab.length = k ∧ ValidFrobTab n q s ftab :=
  frobTableGo_sound_cert.down hn hn400 hq hq16 k s cur ftab hcur_v hcur_d hft

private noncomputable def applyFrob_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (ftab : List FrobOp) (s e acc r : Nat),
    ValidFrobTab n q s ftab → e < 2 ^ ftab.length → Valid n q acc →
    applyFrob (mkCtx n q) ftab e acc = some r →
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q r - (decode n q acc) ^ (q ^ (s * e)))) := chain frobTableGo_sound_cert (by
  intro n q _ hn hn400 hq hq16 ftab s e acc r htab he hacc happ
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
              exact evalFrob_sound hn hn400 hq hq16 s op hop acc acc' hacc hna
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

private lemma pd_q1B {n q : Nat} [Fact q.Prime] (hn : 2 ≤ n) (hq : 2 ≤ q) (hq16 : q < 16384) :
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
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hq16 : q < 16384)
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
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (g : (ZMod q)[X]) (hgf : g ∣ decode (n + 1) q (mkCtx n q).F)
    (acc diff acc' : Nat) (hacc : Valid n q acc) (hdiff_v : Valid n q diff)
    (hmul : mulMod (mkCtx n q) acc diff = some acc') :
    Valid n q acc' ∧
    ((g ∣ decode n q acc ∨ g ∣ decode n q diff) → g ∣ decode n q acc') := by
  obtain ⟨hm_v, hm_d⟩ := mulMod_sound hn hn400 hq hq16 hacc hdiff_v hmul
  refine ⟨hm_v, fun hor => ?_⟩
  have hgm : g ∣ decode n q acc * decode n q diff - decode n q acc' := dvd_trans hgf hm_d
  have hprod : g ∣ decode n q acc * decode n q diff := by
    rcases hor with hgacc | hgd
    · exact dvd_mul_of_dvd_left hgacc _
    · exact dvd_mul_of_dvd_right hgd _
  rw [← sub_sub_cancel (decode n q acc * decode n q diff) (decode n q acc')]
  exact dvd_sub hprod hgm

private lemma pd_acc_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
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
    exact pd_mul_step hn hn400 hq hq16 g hgf acc diff acc' hacc hdiff_v hna

private lemma prodDiffs_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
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
  obtain ⟨hv, hd⟩ := pd_acc_step hn hn400 hq hq16 g hgf acc _ acc' hacc hdiff_v hna
  exact ⟨hv, fun hor => hd (hor.imp_right (pd_dvd_diff g hgf hdiff_d))⟩

private noncomputable def prodDiffs_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (ftab : List FrobOp), ValidFrobTab n q 1 ftab → n < 2 ^ ftab.length →
    ∀ (g : (ZMod q)[X]), g ∣ decode (n + 1) q (mkCtx n q).F →
    ∀ (pfs : List Nat) (acc res : Nat), Valid n q acc →
    prodDiffs (mkCtx n q) ftab pfs acc = some res →
    Valid n q res ∧
    ((g ∣ decode n q acc ∨ ∃ r ∈ pfs, g ∣ X ^ (q ^ (n / r)) - X) →
      g ∣ decode n q res)) := chain applyFrob_sound_cert (by
  intro n q _ hn hn400 hq hq16 ftab htab hflen g hgf pfs acc res hacc hpd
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
      obtain ⟨hr_v, hr_d⟩ := applyFrob_sound_cert.down hn hn400 hq hq16 ftab 1 (n / r) B hr htab hnr_lt hB_valid hhr
      rw [one_mul, decode_B hn] at hr_d
      cases hna : (if acc == 1 then some (swarModExact (mkCtx n q).q (mkCtx n q).mu (mkCtx n q).mask25N (mkCtx n q).onesN (mkCtx n q).hqOnesN (hr + ((mkCtx n q).q - 1) * B)) else mulMod (mkCtx n q) acc (swarModExact (mkCtx n q).q (mkCtx n q).mu (mkCtx n q).mask25N (mkCtx n q).onesN (mkCtx n q).hqOnesN (hr + ((mkCtx n q).q - 1) * B))) with
      | none => simp only [hna, reduceCtorEq] at hpd
      | some acc' =>
        simp only [hna] at hpd
        obtain ⟨hacc'_v, hacc'_dvd⟩ := prodDiffs_step hn hn400 hq hq16 g hgf (n / r) hr acc acc' hr_v hr_d hacc hna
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
    (hn2 : 2 ≤ n) (hn400 : n ≤ 400) (hq2 : 2 ≤ q) (hq16 : q < 16384)
    (g : (ZMod q)[X]) (hg : Irreducible g) (hd : g ∣ decode (n + 1) q (mkCtx n q).F)
    (hbigG_v : Valid n q bigG) (hgbigG : g ∣ decode n q bigG)
    (hbez : let ctx := mkCtx n q
      let u := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
        (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN))
      mulMod ctx bigG u = some 1) : False := by
  set ctx := mkCtx n q
  set u := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
    (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN))
  have hu0 : Valid n 16384 (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN)) := land_mask14_valid
  have hu_v : Valid n q u :=
    (swarModExact_sound hq2 (by dsimp only [H]; omega)
      (valid_mono hu0 (by dsimp only [H]; omega))
      (fun i => by
        have h1 := hu0.2 i
        have h2 : H / q ≤ H := Nat.div_le_self H q
        have h3 : 16384 * H < B := by decide
        calc lane _ i * (H / q) ≤ 16384 * H := Nat.mul_le_mul (le_of_lt h1) h2
          _ < B := h3)).1
  have hbez_d := (mulMod_sound hn2 hn400 hq2 hq16 hbigG_v hu_v hbez).2
  rw [decode_one (by omega)] at hbez_d
  have hg1 : g ∣ 1 := by
    have hgm : g ∣ decode n q bigG * decode n q u - 1 := dvd_trans hd hbez_d
    have hprod : g ∣ decode n q bigG * decode n q u := dvd_mul_of_dvd_left hgbigG _
    rw [← sub_sub_cancel (decode n q bigG * decode n q u) 1]
    exact dvd_sub hprod hgm
  exact hg.not_isUnit (isUnit_of_dvd_one hg1)

private noncomputable def irred_of_check_cert : PLift (∀ {n q bw uPack : Nat} {pfs : List Nat},
    checkMeta n q pfs = true → checkIrred n q bw uPack pfs = true →
    q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain prodDiffs_sound_cert (by
  intro n q bw uPack pfs hmeta hirred
  simp only [checkMeta, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨hn100, hn400⟩, hq_prime_b⟩, hq16⟩, hq_bound⟩, hpfs_all⟩, hstrip⟩ := hmeta
  have hq_prime : q.Prime := isPrimeBool_sound hq_prime_b
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hn2 : 2 ≤ n := by omega
  refine ⟨hq_prime, hq_bound, ?_⟩
  set ctx := mkCtx n q
  obtain ⟨_, _, hF_eq⟩ := mkCtx_FG_valid (by omega) hn400 hq2 hq16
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
                 (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN))) fun u =>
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
            (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN))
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
          obtain ⟨hxq_v, hxq_d⟩ := powModGo_sound hn2 hn400 hq2 hq16 18 B q 1 xq (by omega) hB_valid h1_valid hxq_m
          rw [decode_one (by omega), one_mul, decode_B hn2] at hxq_d
          have hxq_d' : decode (n + 1) q ctx.F ∣ (decode n q xq - X ^ q) := by
            have := dvd_neg.mpr hxq_d; rwa [neg_sub] at this
          obtain ⟨hflen, hftab⟩ := frobTableGo_sound hn2 hn400 hq2 hq16 (log2Ceil (n + 1)) 1 xq ftab hxq_v (by rw [pow_one]; exact hxq_d') hft_m
          have hn_lt : n < 2 ^ ftab.length := by rw [hflen]; exact log2Ceil_spec hn400
          have hxn_dvd : decode (n + 1) q ctx.F ∣ (X ^ (q ^ n) - X) := by
            have h := (applyFrob_sound_cert.down hn2 hn400 hq2 hq16 ftab 1 n B xqn hftab hn_lt hB_valid hxqn_m).2
            rw [one_mul, decode_B hn2, hxqn, decode_B hn2] at h
            have := dvd_neg.mpr h; rwa [neg_sub] at this
          have hdeg : (decode (n + 1) q ctx.F).natDegree = n := by
            rw [hF_eq]; exact OMA.S_oeis_a224480.P_map_natDegree (by omega)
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
            obtain ⟨hbigG_v, hbigG_d⟩ := prodDiffs_sound_cert.down hn2 hn400 hq2 hq16 ftab hftab hn_lt g hd pfs 1 bigG h1_valid hpd_m
            have hgbigG : g ∣ decode n q bigG := hbigG_d (Or.inr ⟨r, hr_mem, hgx⟩)
            exact bezout_contra hn2 hn400 hq2 hq16 g hg hd hbigG_v hgbigG hbez
          exact (associated_of_dvd_of_natDegree_le hd hf_ne (by rwa [hdeg])).irreducible_iff.mp hg)

theorem irred_of_check {n q bw uPack : Nat} {pfs : List Nat}
    (hmeta : checkMeta n q pfs = true)
    (hirred : checkIrred n q bw uPack pfs = true) :
    q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q))) :=
  irred_of_check_cert.down hmeta hirred


private lemma irred_n1 :
    ∃ q : Nat, q.Prime ∧ q ≤ (1 + 4) * (1 + 5) + 1 ∧
      Irreducible ((OMA.S_oeis_a224480.P 1).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, Nat.prime_two, by decide, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set f := (OMA.S_oeis_a224480.P 1).map (Int.castRingHom (ZMod 2))
  have hdeg : f.natDegree = 1 := OMA.S_oeis_a224480.P_map_natDegree (by omega)
  have hf_ne : f ≠ 0 := by intro e; rw [e, natDegree_zero] at hdeg; omega
  obtain ⟨g, hg, hd⟩ := exists_irreducible_of_natDegree_pos (show 0 < f.natDegree by omega)
  have hgd_pos : 0 < g.natDegree := hg.natDegree_pos
  exact (associated_of_dvd_of_natDegree_le hd hf_ne (by omega)).irreducible_iff.mp hg

private noncomputable def block_0 : PLift (∀ n : Nat, 3 ≤ n → n ≤ 21 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain irred_of_check_cert (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, irred_of_check (by decide +kernel) cert_3.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_5.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_7.down⟩
  · exact ⟨13, irred_of_check (by decide +kernel) cert_9.down⟩
  · exact ⟨5, irred_of_check (by decide +kernel) cert_11.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_13.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_15.down⟩
  · exact ⟨43, irred_of_check (by decide +kernel) cert_17.down⟩
  · exact ⟨17, irred_of_check (by decide +kernel) cert_19.down⟩
  · exact ⟨131, irred_of_check (by decide +kernel) cert_21.down⟩
)

private noncomputable def block_1 : PLift (∀ n : Nat, 23 ≤ n → n ≤ 41 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_0 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 ∨ n = 33 ∨ n = 35 ∨ n = 37 ∨ n = 39 ∨ n = 41 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, irred_of_check (by decide +kernel) cert_23.down⟩
  · exact ⟨137, irred_of_check (by decide +kernel) cert_25.down⟩
  · exact ⟨13, irred_of_check (by decide +kernel) cert_27.down⟩
  · exact ⟨509, irred_of_check (by decide +kernel) cert_29.down⟩
  · exact ⟨137, irred_of_check (by decide +kernel) cert_31.down⟩
  · exact ⟨877, irred_of_check (by decide +kernel) cert_33.down⟩
  · exact ⟨13, irred_of_check (by decide +kernel) cert_35.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_37.down⟩
  · exact ⟨389, irred_of_check (by decide +kernel) cert_39.down⟩
  · exact ⟨277, irred_of_check (by decide +kernel) cert_41.down⟩
)

private noncomputable def block_2 : PLift (∀ n : Nat, 43 ≤ n → n ≤ 61 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_1 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 43 ∨ n = 45 ∨ n = 47 ∨ n = 49 ∨ n = 51 ∨ n = 53 ∨ n = 55 ∨ n = 57 ∨ n = 59 ∨ n = 61 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨433, irred_of_check (by decide +kernel) cert_43.down⟩
  · exact ⟨107, irred_of_check (by decide +kernel) cert_45.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_47.down⟩
  · exact ⟨79, irred_of_check (by decide +kernel) cert_49.down⟩
  · exact ⟨571, irred_of_check (by decide +kernel) cert_51.down⟩
  · exact ⟨463, irred_of_check (by decide +kernel) cert_53.down⟩
  · exact ⟨53, irred_of_check (by decide +kernel) cert_55.down⟩
  · exact ⟨547, irred_of_check (by decide +kernel) cert_57.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_59.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_61.down⟩
)

private noncomputable def block_3 : PLift (∀ n : Nat, 63 ≤ n → n ≤ 81 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_2 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 63 ∨ n = 65 ∨ n = 67 ∨ n = 69 ∨ n = 71 ∨ n = 73 ∨ n = 75 ∨ n = 77 ∨ n = 79 ∨ n = 81 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, irred_of_check (by decide +kernel) cert_63.down⟩
  · exact ⟨983, irred_of_check (by decide +kernel) cert_65.down⟩
  · exact ⟨157, irred_of_check (by decide +kernel) cert_67.down⟩
  · exact ⟨103, irred_of_check (by decide +kernel) cert_69.down⟩
  · exact ⟨293, irred_of_check (by decide +kernel) cert_71.down⟩
  · exact ⟨547, irred_of_check (by decide +kernel) cert_73.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_75.down⟩
  · exact ⟨137, irred_of_check (by decide +kernel) cert_77.down⟩
  · exact ⟨211, irred_of_check (by decide +kernel) cert_79.down⟩
  · exact ⟨773, irred_of_check (by decide +kernel) cert_81.down⟩
)

private noncomputable def block_4 : PLift (∀ n : Nat, 83 ≤ n → n ≤ 101 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_3 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 83 ∨ n = 85 ∨ n = 87 ∨ n = 89 ∨ n = 91 ∨ n = 93 ∨ n = 95 ∨ n = 97 ∨ n = 99 ∨ n = 101 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨457, irred_of_check (by decide +kernel) cert_83.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_85.down⟩
  · exact ⟨691, irred_of_check (by decide +kernel) cert_87.down⟩
  · exact ⟨1361, irred_of_check (by decide +kernel) cert_89.down⟩
  · exact ⟨1787, irred_of_check (by decide +kernel) cert_91.down⟩
  · exact ⟨3433, irred_of_check (by decide +kernel) cert_93.down⟩
  · exact ⟨383, irred_of_check (by decide +kernel) cert_95.down⟩
  · exact ⟨43, irred_of_check (by decide +kernel) cert_97.down⟩
  · exact ⟨2111, irred_of_check (by decide +kernel) cert_99.down⟩
  · exact ⟨23, irred_of_check (by decide +kernel) cert_101.down⟩
)

private noncomputable def block_5 : PLift (∀ n : Nat, 103 ≤ n → n ≤ 121 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_4 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 103 ∨ n = 105 ∨ n = 107 ∨ n = 109 ∨ n = 111 ∨ n = 113 ∨ n = 115 ∨ n = 117 ∨ n = 119 ∨ n = 121 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨107, irred_of_check (by decide +kernel) cert_103.down⟩
  · exact ⟨139, irred_of_check (by decide +kernel) cert_105.down⟩
  · exact ⟨1747, irred_of_check (by decide +kernel) cert_107.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_109.down⟩
  · exact ⟨1901, irred_of_check (by decide +kernel) cert_111.down⟩
  · exact ⟨23, irred_of_check (by decide +kernel) cert_113.down⟩
  · exact ⟨7, irred_of_check (by decide +kernel) cert_115.down⟩
  · exact ⟨6691, irred_of_check (by decide +kernel) cert_117.down⟩
  · exact ⟨29, irred_of_check (by decide +kernel) cert_119.down⟩
  · exact ⟨197, irred_of_check (by decide +kernel) cert_121.down⟩
)

private noncomputable def block_6 : PLift (∀ n : Nat, 123 ≤ n → n ≤ 141 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_5 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 123 ∨ n = 125 ∨ n = 127 ∨ n = 129 ∨ n = 131 ∨ n = 133 ∨ n = 135 ∨ n = 137 ∨ n = 139 ∨ n = 141 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5641, irred_of_check (by decide +kernel) cert_123.down⟩
  · exact ⟨2789, irred_of_check (by decide +kernel) cert_125.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_127.down⟩
  · exact ⟨2843, irred_of_check (by decide +kernel) cert_129.down⟩
  · exact ⟨1103, irred_of_check (by decide +kernel) cert_131.down⟩
  · exact ⟨691, irred_of_check (by decide +kernel) cert_133.down⟩
  · exact ⟨1381, irred_of_check (by decide +kernel) cert_135.down⟩
  · exact ⟨7, irred_of_check (by decide +kernel) cert_137.down⟩
  · exact ⟨647, irred_of_check (by decide +kernel) cert_139.down⟩
  · exact ⟨113, irred_of_check (by decide +kernel) cert_141.down⟩
)

private noncomputable def block_7 : PLift (∀ n : Nat, 143 ≤ n → n ≤ 161 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_6 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 143 ∨ n = 145 ∨ n = 147 ∨ n = 149 ∨ n = 151 ∨ n = 153 ∨ n = 155 ∨ n = 157 ∨ n = 159 ∨ n = 161 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨409, irred_of_check (by decide +kernel) cert_143.down⟩
  · exact ⟨367, irred_of_check (by decide +kernel) cert_145.down⟩
  · exact ⟨509, irred_of_check (by decide +kernel) cert_147.down⟩
  · exact ⟨1303, irred_of_check (by decide +kernel) cert_149.down⟩
  · exact ⟨1741, irred_of_check (by decide +kernel) cert_151.down⟩
  · exact ⟨367, irred_of_check (by decide +kernel) cert_153.down⟩
  · exact ⟨523, irred_of_check (by decide +kernel) cert_155.down⟩
  · exact ⟨857, irred_of_check (by decide +kernel) cert_157.down⟩
  · exact ⟨647, irred_of_check (by decide +kernel) cert_159.down⟩
  · exact ⟨127, irred_of_check (by decide +kernel) cert_161.down⟩
)

private noncomputable def block_8 : PLift (∀ n : Nat, 163 ≤ n → n ≤ 181 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_7 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 163 ∨ n = 165 ∨ n = 167 ∨ n = 169 ∨ n = 171 ∨ n = 173 ∨ n = 175 ∨ n = 177 ∨ n = 179 ∨ n = 181 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1867, irred_of_check (by decide +kernel) cert_163.down⟩
  · exact ⟨8233, irred_of_check (by decide +kernel) cert_165.down⟩
  · exact ⟨1201, irred_of_check (by decide +kernel) cert_167.down⟩
  · exact ⟨1423, irred_of_check (by decide +kernel) cert_169.down⟩
  · exact ⟨6101, irred_of_check (by decide +kernel) cert_171.down⟩
  · exact ⟨181, irred_of_check (by decide +kernel) cert_173.down⟩
  · exact ⟨1091, irred_of_check (by decide +kernel) cert_175.down⟩
  · exact ⟨131, irred_of_check (by decide +kernel) cert_177.down⟩
  · exact ⟨5051, irred_of_check (by decide +kernel) cert_179.down⟩
  · exact ⟨1013, irred_of_check (by decide +kernel) cert_181.down⟩
)

private noncomputable def block_9 : PLift (∀ n : Nat, 183 ≤ n → n ≤ 201 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_8 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 183 ∨ n = 185 ∨ n = 187 ∨ n = 189 ∨ n = 191 ∨ n = 193 ∨ n = 195 ∨ n = 197 ∨ n = 199 ∨ n = 201 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, irred_of_check (by decide +kernel) cert_183.down⟩
  · exact ⟨127, irred_of_check (by decide +kernel) cert_185.down⟩
  · exact ⟨263, irred_of_check (by decide +kernel) cert_187.down⟩
  · exact ⟨1063, irred_of_check (by decide +kernel) cert_189.down⟩
  · exact ⟨3499, irred_of_check (by decide +kernel) cert_191.down⟩
  · exact ⟨577, irred_of_check (by decide +kernel) cert_193.down⟩
  · exact ⟨83, irred_of_check (by decide +kernel) cert_195.down⟩
  · exact ⟨53, irred_of_check (by decide +kernel) cert_197.down⟩
  · exact ⟨101, irred_of_check (by decide +kernel) cert_199.down⟩
  · exact ⟨367, irred_of_check (by decide +kernel) cert_201.down⟩
)

private noncomputable def block_10 : PLift (∀ n : Nat, 203 ≤ n → n ≤ 221 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_9 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 203 ∨ n = 205 ∨ n = 207 ∨ n = 209 ∨ n = 211 ∨ n = 213 ∨ n = 215 ∨ n = 217 ∨ n = 219 ∨ n = 221 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2531, irred_of_check (by decide +kernel) cert_203.down⟩
  · exact ⟨47, irred_of_check (by decide +kernel) cert_205.down⟩
  · exact ⟨6869, irred_of_check (by decide +kernel) cert_207.down⟩
  · exact ⟨41, irred_of_check (by decide +kernel) cert_209.down⟩
  · exact ⟨4073, irred_of_check (by decide +kernel) cert_211.down⟩
  · exact ⟨197, irred_of_check (by decide +kernel) cert_213.down⟩
  · exact ⟨31, irred_of_check (by decide +kernel) cert_215.down⟩
  · exact ⟨31, irred_of_check (by decide +kernel) cert_217.down⟩
  · exact ⟨2719, irred_of_check (by decide +kernel) cert_219.down⟩
  · exact ⟨4231, irred_of_check (by decide +kernel) cert_221.down⟩
)

private noncomputable def block_11 : PLift (∀ n : Nat, 223 ≤ n → n ≤ 241 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_10 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 223 ∨ n = 225 ∨ n = 227 ∨ n = 229 ∨ n = 231 ∨ n = 233 ∨ n = 235 ∨ n = 237 ∨ n = 239 ∨ n = 241 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨367, irred_of_check (by decide +kernel) cert_223.down⟩
  · exact ⟨13, irred_of_check (by decide +kernel) cert_225.down⟩
  · exact ⟨293, irred_of_check (by decide +kernel) cert_227.down⟩
  · exact ⟨67, irred_of_check (by decide +kernel) cert_229.down⟩
  · exact ⟨631, irred_of_check (by decide +kernel) cert_231.down⟩
  · exact ⟨3833, irred_of_check (by decide +kernel) cert_233.down⟩
  · exact ⟨2711, irred_of_check (by decide +kernel) cert_235.down⟩
  · exact ⟨1223, irred_of_check (by decide +kernel) cert_237.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_239.down⟩
  · exact ⟨1709, irred_of_check (by decide +kernel) cert_241.down⟩
)

private noncomputable def block_12 : PLift (∀ n : Nat, 243 ≤ n → n ≤ 261 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_11 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 243 ∨ n = 245 ∨ n = 247 ∨ n = 249 ∨ n = 251 ∨ n = 253 ∨ n = 255 ∨ n = 257 ∨ n = 259 ∨ n = 261 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨127, irred_of_check (by decide +kernel) cert_243.down⟩
  · exact ⟨1223, irred_of_check (by decide +kernel) cert_245.down⟩
  · exact ⟨1103, irred_of_check (by decide +kernel) cert_247.down⟩
  · exact ⟨1427, irred_of_check (by decide +kernel) cert_249.down⟩
  · exact ⟨443, irred_of_check (by decide +kernel) cert_251.down⟩
  · exact ⟨59, irred_of_check (by decide +kernel) cert_253.down⟩
  · exact ⟨3541, irred_of_check (by decide +kernel) cert_255.down⟩
  · exact ⟨1607, irred_of_check (by decide +kernel) cert_257.down⟩
  · exact ⟨5303, irred_of_check (by decide +kernel) cert_259.down⟩
  · exact ⟨6911, irred_of_check (by decide +kernel) cert_261.down⟩
)

private noncomputable def block_13 : PLift (∀ n : Nat, 263 ≤ n → n ≤ 281 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_12 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 263 ∨ n = 265 ∨ n = 267 ∨ n = 269 ∨ n = 271 ∨ n = 273 ∨ n = 275 ∨ n = 277 ∨ n = 279 ∨ n = 281 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2081, irred_of_check (by decide +kernel) cert_263.down⟩
  · exact ⟨1741, irred_of_check (by decide +kernel) cert_265.down⟩
  · exact ⟨101, irred_of_check (by decide +kernel) cert_267.down⟩
  · exact ⟨463, irred_of_check (by decide +kernel) cert_269.down⟩
  · exact ⟨2731, irred_of_check (by decide +kernel) cert_271.down⟩
  · exact ⟨3863, irred_of_check (by decide +kernel) cert_273.down⟩
  · exact ⟨773, irred_of_check (by decide +kernel) cert_275.down⟩
  · exact ⟨139, irred_of_check (by decide +kernel) cert_277.down⟩
  · exact ⟨2441, irred_of_check (by decide +kernel) cert_279.down⟩
  · exact ⟨4229, irred_of_check (by decide +kernel) cert_281.down⟩
)

private noncomputable def block_14 : PLift (∀ n : Nat, 283 ≤ n → n ≤ 301 → Odd n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_13 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 283 ∨ n = 285 ∨ n = 287 ∨ n = 289 ∨ n = 291 ∨ n = 293 ∨ n = 295 ∨ n = 297 ∨ n = 299 ∨ n = 301 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1559, irred_of_check (by decide +kernel) cert_283.down⟩
  · exact ⟨1429, irred_of_check (by decide +kernel) cert_285.down⟩
  · exact ⟨733, irred_of_check (by decide +kernel) cert_287.down⟩
  · exact ⟨163, irred_of_check (by decide +kernel) cert_289.down⟩
  · exact ⟨463, irred_of_check (by decide +kernel) cert_291.down⟩
  · exact ⟨1361, irred_of_check (by decide +kernel) cert_293.down⟩
  · exact ⟨251, irred_of_check (by decide +kernel) cert_295.down⟩
  · exact ⟨2687, irred_of_check (by decide +kernel) cert_297.down⟩
  · exact ⟨73, irred_of_check (by decide +kernel) cert_299.down⟩
  · exact ⟨1879, irred_of_check (by decide +kernel) cert_301.down⟩
)

end A224480Cert

theorem OMA.solution : OMA.R_oeis_a224480_R2_H2_R1.H1 := by
  intro n hn1 hn301 hodd
  have ⟨k, hk⟩ := hodd
  by_cases h_1 : n = 1
  · subst h_1
    exact A224480Cert.irred_n1
  ·
    by_cases h_161 : n ≤ 161
    ·
      by_cases h_81 : n ≤ 81
      ·
        by_cases h_41 : n ≤ 41
        ·
          by_cases h_21 : n ≤ 21
          ·
            exact A224480Cert.block_0.down n (by omega) (by omega) hodd
          ·
            exact A224480Cert.block_1.down n (by omega) (by omega) hodd
        ·
          by_cases h_61 : n ≤ 61
          ·
            exact A224480Cert.block_2.down n (by omega) (by omega) hodd
          ·
            exact A224480Cert.block_3.down n (by omega) (by omega) hodd
      ·
        by_cases h_121 : n ≤ 121
        ·
          by_cases h_101 : n ≤ 101
          ·
            exact A224480Cert.block_4.down n (by omega) (by omega) hodd
          ·
            exact A224480Cert.block_5.down n (by omega) (by omega) hodd
        ·
          by_cases h_141 : n ≤ 141
          ·
            exact A224480Cert.block_6.down n (by omega) (by omega) hodd
          ·
            exact A224480Cert.block_7.down n (by omega) (by omega) hodd
    ·
      by_cases h_241 : n ≤ 241
      ·
        by_cases h_201 : n ≤ 201
        ·
          by_cases h_181 : n ≤ 181
          ·
            exact A224480Cert.block_8.down n (by omega) (by omega) hodd
          ·
            exact A224480Cert.block_9.down n (by omega) (by omega) hodd
        ·
          by_cases h_221 : n ≤ 221
          ·
            exact A224480Cert.block_10.down n (by omega) (by omega) hodd
          ·
            exact A224480Cert.block_11.down n (by omega) (by omega) hodd
      ·
        by_cases h_281 : n ≤ 281
        ·
          by_cases h_261 : n ≤ 261
          ·
            exact A224480Cert.block_12.down n (by omega) (by omega) hodd
          ·
            exact A224480Cert.block_13.down n (by omega) (by omega) hodd
        ·
          exact A224480Cert.block_14.down n (by omega) (by omega) hodd
