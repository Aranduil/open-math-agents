import OMAReductions.R_oeis_a224480_R2_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370502 (proofs/oeis-a224480.R1.H2.R1.H1.lean)
-- Credit: @justinehler
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/213835 (proofs/oeis-a224480.R1.H1.lean, prime witnesses q for even 2 ≤ n ≤ 100)
-- Credit: @Qwer2077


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
private noncomputable def cert_2 : PLift (checkIrred 2 5 3 0x24 [2] = true) := chain primes400_check (by decide +kernel)
private noncomputable def cert_4 : PLift (checkIrred 4 5 3 0x611 [2] = true) := chain cert_2 (by decide +kernel)
private noncomputable def cert_6 : PLift (checkIrred 6 59 6 0x9c5a9021 [2, 3] = true) := chain cert_4 (by decide +kernel)
private noncomputable def cert_8 : PLift (checkIrred 8 43 6 0x5cf6567d9413 [2] = true) := chain cert_6 (by decide +kernel)
private noncomputable def cert_10 : PLift (checkIrred 10 3 2 0x98012 [2, 5] = true) := chain cert_8 (by decide +kernel)
private noncomputable def cert_12 : PLift (checkIrred 12 67 7 0x2488b1778cc3c018ec0ba [2, 3] = true) := chain cert_10 (by decide +kernel)
private noncomputable def cert_14 : PLift (checkIrred 14 5 3 0xa499501692 [2, 7] = true) := chain cert_12 (by decide +kernel)
private noncomputable def cert_16 : PLift (checkIrred 16 109 7 0x6d89f19326e76664ad1deb36a098 [2] = true) := chain cert_14 (by decide +kernel)
private noncomputable def cert_18 : PLift (checkIrred 18 157 8 0x969478202761308461572b2d544d81064f39 [2, 3] = true) := chain cert_16 (by decide +kernel)
private noncomputable def cert_20 : PLift (checkIrred 20 3 2 0x6046829859 [2, 5] = true) := chain cert_18 (by decide +kernel)
private noncomputable def cert_22 : PLift (checkIrred 22 71 7 0x171d54c63076e5121b721e298644ca2722604b0 [2, 11] = true) := chain cert_20 (by decide +kernel)
private noncomputable def cert_24 : PLift (checkIrred 24 5 3 0x2923096db6580d4603 [2, 3] = true) := chain cert_22 (by decide +kernel)
private noncomputable def cert_26 : PLift (checkIrred 26 293 9 0x5420829ba34355ba91c057881c526d9699fd101a0a9957c8d263585a54 [2, 13] = true) := chain cert_24 (by decide +kernel)
private noncomputable def cert_28 : PLift (checkIrred 28 47 6 0x419ae366330372e74850c76c0c48114e09867a0b27 [2, 7] = true) := chain cert_26 (by decide +kernel)
private noncomputable def cert_30 : PLift (checkIrred 30 97 7 0x20386b7c9d17e0ae2890588b40abd90764c520c84096d831051c9 [2, 3, 5] = true) := chain cert_28 (by decide +kernel)
private noncomputable def cert_32 : PLift (checkIrred 32 79 7 0x7100f458a30c458c10f208cd5e23250c1c79cf9d29452d9337a081b0 [2] = true) := chain cert_30 (by decide +kernel)
private noncomputable def cert_34 : PLift (checkIrred 34 313 9 0xea0b181cc20a6589317649872a8f6b31f39cac3061951052e6aac2063e14a396e224f1b03a5f [2, 17] = true) := chain cert_32 (by decide +kernel)
private noncomputable def cert_36 : PLift (checkIrred 36 41 6 0x14b9517ce35185a4605c985511654f2632864d955a5cf121456889 [2, 3] = true) := chain cert_34 (by decide +kernel)
private noncomputable def cert_38 : PLift (checkIrred 38 151 8 0xf3d027d24872a911b51795e40211b2e2b2e0776792748677e2c6d2b6b5203611a1c8a0e7f31 [2, 19] = true) := chain cert_36 (by decide +kernel)
private noncomputable def cert_40 : PLift (checkIrred 40 397 9 0x8c89826d3b456258f83b351372125c304c869c975e8056c99ea6d56928de15886d809009bcdfdfa6c14d04650c [2, 5] = true) := chain cert_38 (by decide +kernel)
private noncomputable def cert_42 : PLift (checkIrred 42 7 3 0x1835e4c1c88c0a50c22e74b2dbad974a [2, 3, 7] = true) := chain cert_40 (by decide +kernel)
private noncomputable def cert_44 : PLift (checkIrred 44 83 7 0x12e11523ec5fbe08d5fc5227d80c64aa1991ec83a944f06b894a609c4ebc39b9c656b17b0023c [2, 11] = true) := chain cert_42 (by decide +kernel)
private noncomputable def cert_46 : PLift (checkIrred 46 179 8 0x842e933b889953182d6ca04d222c7e84b199a7244f1236a60c2a420384745b300a92a6b2220f6d73262c505b3a27 [2, 23] = true) := chain cert_44 (by decide +kernel)
private noncomputable def cert_48 : PLift (checkIrred 48 283 9 0x258009eb548b3c329e622bd12321882d085e04898342564215882611171ec7b66c2c52fd4e3a0846f7dbd0908957929f28c3e1f9667b [2, 3] = true) := chain cert_46 (by decide +kernel)
private noncomputable def cert_50 : PLift (checkIrred 50 67 7 0xd8b4a9c48446a12872ca5c0218283be160cb29721a1303261a824eacc0b66b901040243b8105c4940e30d14 [2, 5] = true) := chain cert_48 (by decide +kernel)
private noncomputable def cert_52 : PLift (checkIrred 52 11 4 0x2598099131076687a92857543181157188a700a4196218891500 [2, 13] = true) := chain cert_50 (by decide +kernel)
private noncomputable def cert_54 : PLift (checkIrred 54 43 6 0x5d83a72188c27852166690c11db8689675450db4de52478459ba153cd2d93863232218d5705963050 [2, 3] = true) := chain cert_52 (by decide +kernel)
private noncomputable def cert_56 : PLift (checkIrred 56 557 10 0x540fa73c940bc51072054b081044112a57e6e846735af035665e4731ac4e365db21164641cf0a4987c8e30f61d4f0c55c843269d060d496655d48d022f93c200af8a00210c19 [2, 7] = true) := chain cert_54 (by decide +kernel)
private noncomputable def cert_58 : PLift (checkIrred 58 73 7 0x43132c981b1d142031c459924a5d74818e600d0020abb671c68e7b15e9a3ce44b60a3dc8b570561332245a742e442c90ddf48 [2, 29] = true) := chain cert_56 (by decide +kernel)
private noncomputable def cert_60 : PLift (checkIrred 60 127 7 0x705b1a7bcb9a529062106098954f77a0d1383d7de9ac09b24fc58996e8603b27e2929a0dda1bb93cdfa89071dd7ef618e98cc2d62 [2, 3, 5] = true) := chain cert_58 (by decide +kernel)
private noncomputable def cert_62 : PLift (checkIrred 62 61 6 0x200819f47a866c864a62e011afd8ee993d716582b60646646ab77024b17de78afb8e6e354cb998556dba3442aca8 [2, 31] = true) := chain cert_60 (by decide +kernel)
private noncomputable def cert_64 : PLift (checkIrred 64 43 6 0xa85460aa27274ea11c1de72859ea81a9f36045a95f0a17d741e5df4d45c5a1030356144594a59828b1e400ba59408228 [2] = true) := chain cert_62 (by decide +kernel)
private noncomputable def cert_66 : PLift (checkIrred 66 1783 11 0x2636e30733a07b33e8d07202eb6fc4d4e18136f842d066e0002a15e8b99a61ae5e2af3999c24b044e30a38b525e2459e24072d996198c8cd3067c761aed43e03daf2ee2e53161b627e2fa4150097aac54b9a4e63317b89084c5245 [2, 3, 11] = true) := chain cert_64 (by decide +kernel)
private noncomputable def cert_68 : PLift (checkIrred 68 23 5 0xb1e292b60639d08b0daf645022529204cc8332422ca331a82f2c990b25ad8518d5862a84a0581195ab605 [2, 17] = true) := chain cert_66 (by decide +kernel)
private noncomputable def cert_70 : PLift (checkIrred 70 83 7 0x3c93eb1fbfa4798b7834154b7208b26227d19f5b4244f244ddce3e15d1c3b125a382666a69b0c80a84a4b26772e04c6e5c1ae1882017011938998321cd [2, 5, 7] = true) := chain cert_68 (by decide +kernel)
private noncomputable def cert_72 : PLift (checkIrred 72 103 7 0x129e6d44c7d0068d3a2c5c57f28c58c662b85748419a4440d76e6108c38485e2aa8abf02d0ba3c26d5a44e644450b6d4df90d17b2c8857b036dced5c0a9034 [2, 3] = true) := chain cert_70 (by decide +kernel)
private noncomputable def cert_74 : PLift (checkIrred 74 19 5 0x24389895c20751ce2730b00ba21245c1781450a8a9594d07adf2011f0139a65902b8b8601c8ac909823a96d00106 [2, 37] = true) := chain cert_72 (by decide +kernel)
private noncomputable def cert_76 : PLift (checkIrred 76 23 5 0x50e290868c528d07b8aa000f56d1c58502f8380468d21a28e86a56c7a9800c85231ad555acd98ec89c2285948e03e0c [2, 19] = true) := chain cert_74 (by decide +kernel)
private noncomputable def cert_78 : PLift (checkIrred 78 3 2 0x84209149960855625a04a4950161896964a6890 [2, 3, 13] = true) := chain cert_76 (by decide +kernel)
private noncomputable def cert_80 : PLift (checkIrred 80 1567 11 0xaea7ea8caf9802fecee9896363f9b83720374fe540f3658014bab4d8a108caec194b06b2c53663527628957a469331eb9c552f38de2ac910e590b23731236d2ed31c45360cdf4837891944915a2ff51e6fc7ea3e8e0b68bd8ff61caf489a9093ea6c557832f89a602b8cd81e8bae [2, 5] = true) := chain cert_78 (by decide +kernel)
private noncomputable def cert_82 : PLift (checkIrred 82 67 7 0x15b73c10c866e20f911c4a09e386d8b744d121e1618e133e54eaa266481b1c1589352291b16084ebc10f962710890423e6182852a019185001413ae10aa49060ba75061061268a1e [2, 41] = true) := chain cert_80 (by decide +kernel)
private noncomputable def cert_84 : PLift (checkIrred 84 229 8 0x34a622683e2092797f19de8c36275679903e877f69aa0d88714316b57a8dcac57375dc41d502a483b6909e4b6d775f48353e35b7b82bd382620b472c330f61d5805bc7453a43b174ac26251cbe5ba6c74f807303 [2, 3, 7] = true) := chain cert_82 (by decide +kernel)
private noncomputable def cert_86 : PLift (checkIrred 86 457 9 0xfcdc9857038c9b6451d6a22a908ec7a98d999d2cab95a587e5b865695daf22256b5d9b8348414cdde7a8c54adf7768689102564b9590c8821ca816fbd3cbd11498991d69d3115072a4068ece36d664eeb65737265f8bc12b23e6931b550bdfdbd [2, 43] = true) := chain cert_84 (by decide +kernel)
private noncomputable def cert_88 : PLift (checkIrred 88 2087 12 0x6913096581e214518244c1f72a44a55b63634076e741020e6bd22c04c1bc3858091a658061b2e468f2ab3fa0e242214055f24164970412b2562ca7d73741231d43322e02440ce2566bc06476a5570c13180285c66587433767d33590e278b76770381b2742922765bb6331c938c35c4ec0583612e12627735291095ad02f1d81002941a9 [2, 11] = true) := chain cert_86 (by decide +kernel)
private noncomputable def cert_90 : PLift (checkIrred 90 337 9 0xafc08831cf14973a470b002ab4ca9900c24e72026405dd50134b8cab83a1762cde3ea817c6134c5dc6e737a206eae92451e33c08010764c1eca8732f6e165160b4d4ea52ca008660840421f478047e53db8a8039959e931e325069650c7292279389000e4 [2, 3, 5] = true) := chain cert_88 (by decide +kernel)
private noncomputable def cert_92 : PLift (checkIrred 92 521 10 0x709c743507349c97b1cd1a9e22707649d4f80c69051e90f2054c419044215310f2f546335dc3f9ef3f5d1675ce76cb369d0126c71205d3579d16413b7610a095a735d24734206c80575df53b817270f01ae031ac8a6754c80dfa188731e19016cc6091687055d6cdf229d0c4211f6e96d694d7 [2, 23] = true) := chain cert_90 (by decide +kernel)
private noncomputable def cert_94 : PLift (checkIrred 94 419 9 0x1b42760c41f376ab67ac0670789e7591b862c890165110e4ad44654b58735215a485455658e170b5c6135f4316a6d07a00cdc6fd7e4f1b07a5387b2c5f3c4655c6a698a51c4ba2d60431288db4476078285e665a328d582f09144bd229a881f6d9b84828a3d6c6007d75 [2, 47] = true) := chain cert_92 (by decide +kernel)
private noncomputable def cert_96 : PLift (checkIrred 96 2579 12 0x2086bb17f6b06d90847e77a973642d4d49331e58c75731296c59543044d499038f2063793d46cba116111fb32f15731c4c71070f54a707c79092358519671c23338f9851cb2c64ae1229e60a09e21266c852465b7f456694c03c26d8888919f53fd1b90a89d96345d44d62cb4d972e7189966d167a35925c5703df4874a34929982f166f60a2656045449278ba3a4705 [2, 3] = true) := chain cert_94 (by decide +kernel)
private noncomputable def cert_98 : PLift (checkIrred 98 97 7 0x1499a25052625113fbb16b8a7f09b260e5612e30a5b848ce9f354cb140bb2392ae0946ec1308de8a96b9a6098f619f3428e0104ff024808523a7758523070622862524ca287e71f8c8c0476aeaf03313c80c3c90703 [2, 7] = true) := chain cert_96 (by decide +kernel)
private noncomputable def cert_100 : PLift (checkIrred 100 263 9 0x4a251683e242b4c4e3761dd8673453d866a1341f1c24d69a19c8ff32b8186c93d18824f314820aac06b1b4dcb1773e0986e3b085f6b519bcc72d83f26c72597ba3810d370948fafb32ab0d0fe0a2183aba7cba99a843f02d664939a3d726b4707cc0e8273c5ece460aa84a894209e067f [2, 5] = true) := chain cert_98 (by decide +kernel)
private noncomputable def cert_102 : PLift (checkIrred 102 683 10 0x6ed9b28a046049d4a1c4804408d98c1a5ba9796e69d807e66b160c360a206e46d8c18e139131b60e4da4ba4d378414b9d8560907786c977f4ff6d5ba4e583230eb5361507c5e8b5a76ecc4932a5509330a196065f03292b8043c5221a14c6c0116a5f4363b4355b1d74b44b6ccf05899ea346f0ce5d53e483565b7ad7e6066e [2, 3, 17] = true) := chain cert_100 (by decide +kernel)
private noncomputable def cert_104 : PLift (checkIrred 104 197 8 0xc6baa5cb4c242b73fad563ab75cbda7582981a293503fbe8658950f2a38981e7a6758589c6243b4a4bfa28399aa8daf05a45265012139193e6854973a53b7458330a19961b6997f54819b80519792635e806a9e338c1496898628786e2b803b585f3f1a64ac7661 [2, 13] = true) := chain cert_102 (by decide +kernel)
private noncomputable def cert_106 : PLift (checkIrred 106 271 9 0x526c7302606aa1fa05facb661b1b237760d8f4fe09a5c7c667da113e1e62208ba5a6a31134e5568ec00652215d26a42d3ad861550b21c0ae3e0045e1478c3974cb359c606c94c00d225845a35a41e46b84b300441fc089c230015a6b478640e425d128c2661aa3082ef5bb08d0be2405924e9763c4028f [2, 53] = true) := chain cert_104 (by decide +kernel)
private noncomputable def cert_108 : PLift (checkIrred 108 79 7 0x3e1c1ae508411558bc09386fa1918c45d35645ce9920b43af11211c65316510160d73f609e2475cf8d363a78289650651b9a84f04662612f60f223514cdb8d4eb1f294eec94963196874225abb28085c37efc40242100a30a39b43826044e [2, 3] = true) := chain cert_106 (by decide +kernel)
private noncomputable def cert_110 : PLift (checkIrred 110 331 9 0x1a4196406c02130b23509066b2e540ee1c93054181d021850f832cd98e162442328e113ac0908878fc5c324182d573f78285500c5e3053aa7771a9e52c8a87052ea7fae1fc8c01a2e94196f41e12af26a4c6416198c51529330c642f78d9b144c568981d60575284ee787d985564f1b9f1620a764e8b886611642019 [2, 5, 11] = true) := chain cert_108 (by decide +kernel)
private noncomputable def cert_112 : PLift (checkIrred 112 677 10 0x27c76048767d90610252049e6019333f4f498906300e584e8b0c8425f6395fa282c438469d3a00a54ad610b5137018c2d5537986b176320c6950dc3a8ce75424a26b93d8561b98dbb6410a80881a597e8ce9d3a508435fc2898c134ef6c29d0edc587cab331317b1893908f5e1ca0989269ca84906571c7c102332d25c6d69404c6d59a04434a20e8195ccae [2, 7] = true) := chain cert_110 (by decide +kernel)
private noncomputable def cert_114 : PLift (checkIrred 114 149 8 0x7d77794e28127b2e2f6e3367146f39165729532c8f0a838d0b8c0008108e534414452d20774f042b4925351677527559931484903a7a89243b053c7c2908752c8693200a07840a685e5e8b48527f2d65343508575a3a4e927210941f212f6e228a506a4f760847120c90107b5e246a35355d [2, 3, 19] = true) := chain cert_112 (by decide +kernel)
private noncomputable def cert_116 : PLift (checkIrred 116 97 7 0x4f754baae2a22069769c1af5055938cd18ab289eae167971f6c5d300a270e004c5a3c030447af1d1e6cf8b554995e2a33a2b720a0745114555281168308e0b597e3d4b06124cacf24869d3df344c68a0b99009ce6d791605d2acb65ead1bf2638a357b584c3 [2, 29] = true) := chain cert_114 (by decide +kernel)
private noncomputable def cert_118 : PLift (checkIrred 118 67 7 0xea53ad9ea430bdf8280f4ca81cdda9122541c27660a3758b0e400e693a23209c8882fcc381cbcfbf80ede8b7cf8ba146416c20050e066014a424ed4c80549d82924b5ea75a200142c995186245a9480b851e30a113f1cc13c05a9559d4ad46866ea61212c7603d [2, 59] = true) := chain cert_116 (by decide +kernel)
private noncomputable def cert_120 : PLift (checkIrred 120 619 10 0x6b6292c023404ca8602b0f95d07dd7005f3345af7ac6445cad0fce3180e41b8869886a1d0350661f290125ea2e49096429f5218dd1c5e959cb581c86660400c9053c2347ecbe1e09e65536140bd300f04564e0f13263da913db53a0645f5a428c366aa579898f3d8401dc3f70a66475de61648239d91e59646407889dc1106a4980b35048280f28c50e2a95a938fb7445743c2d7a878 [2, 3, 5] = true) := chain cert_118 (by decide +kernel)
private noncomputable def cert_122 : PLift (checkIrred 122 151 8 0x3251531b661d87275e8f942c961d03021f1c6d090658095a3b3482620a806f4989738456195c0f02606f61400f49161845210f240b506b0f0d904133633a825318741d87812575537d8a3c398285738d931b4e5b140b45844c2716037b268f8e39245284866a1a0602823f9081187c1b422107531d0106587d18 [2, 61] = true) := chain cert_120 (by decide +kernel)
private noncomputable def cert_124 : PLift (checkIrred 124 1657 11 0x1070c70dd493871d2024f99b04496f58c6ce341f44a2674d40cdd2f66725acf8730a8e05b90012ad0741e52929b0a24c65450d89e9e17a5ea0620e85a7502dc71ca32cb75ad9a752ccc9ea7c94784bed184db6dcb96d4d363fe0d2362bb516516fd3fb58d664bbdee5a2e5216a8856430841bec84051ea194236388c3fc977ecf6925b2f5ae0b48851382cc64c9c74766fb5b1bef88e9661451ba941cc6ccf84f41f0de865abd1a513d3c [2, 31] = true) := chain cert_122 (by decide +kernel)
private noncomputable def cert_126 : PLift (checkIrred 126 211 8 0xa35cab4c74c8acaf532e9a34056d7023c47f311eaa6764106691bb0d0c5e10cd6d98c991ad475277096b8f83800b9051b65fa94701ae0d189b71081273cd4b164ea52da34f6c1555844d0140b48d738b9a50053bbb752a2a74112104b3c91a71ac4905878e5d3334354b5c6c5c8daf9a45446b66c67506a95f2603bb7c8e [2, 3, 7] = true) := chain cert_124 (by decide +kernel)
private noncomputable def cert_128 : PLift (checkIrred 128 19 5 0x415527b8d10c04f6a5680a922644af33e401304431ca1698717908243c510251028208406093110c7bcac3bc2383049604058322c5bc09696281394664511345d15c0d15a586694a5608e66110430822 [2] = true) := chain cert_126 (by decide +kernel)
private noncomputable def cert_130 : PLift (checkIrred 130 967 10 0x24570c7ec807bad6ae41d196943b27c1ee24e4588eb6757dbdeeb830f327c3c353764213f75c49ef734df36389d3f652716dddd2b4e824e34f461a55cebc4be71bbd169e0f7e913820eb59e263a7089840de8bff7c7ff9935a7b057b5d1859bc79d7e30ead72c58e1c9e38e5d9249e3a46d09007bb9593b857b3e7e27c3e422b61d9a771c3cab9568d0db0984546627e733d6fb81f485522e5f80e02314242473e269 [2, 5, 13] = true) := chain cert_128 (by decide +kernel)
private noncomputable def cert_132 : PLift (checkIrred 132 5861 13 0x1da052c63c9a5485807cfdc2fba028588c7e4577fd1386d9c8f502496159483646fd2a191ce41c63037ddfbeb9aaead802ba8e2238eb7b6a64174159337a74ce14b16a0c095a649647589138b4619d60b0d998a3f87aa65cd7ab5d6c24e90616ac0577801159686c78bab1e94c76fac49e65820d747efcf9dc3168f5074ec8cc2eea3c700f1a202841ef2002a18e9638bd18ec9068e6241699ff2587b66c1dd39922c85c8650abeba9aafc1a599c2024924d2d5a2a2f60d0af631e5e2844adee7c278e507466c63cd67ab2b66ebf92dd8ff2c9906b625 [2, 3, 11] = true) := chain cert_130 (by decide +kernel)
private noncomputable def cert_134 : PLift (checkIrred 134 211 8 0x6c5d3344637d990b9351c159450caf929a1a408862c87b5241c73b39bb306c8a98b6b1bb9b48a445cf851e513f163b6115b9957eabc01949981f194870a1668519281f87d225bcca614fc79e90264eb345c29f9f5bb6b69c6b2f90a23b5ea93ba6c1592b1212717d5a1e2bbd6e87235e3d031e91b9c51570ae1445ca71678cb536c19b243747 [2, 67] = true) := chain cert_132 (by decide +kernel)
private noncomputable def cert_136 : PLift (checkIrred 136 151 8 0x52653e6c3a124f2d5f730c92080a202f01281794181b728e796b2e37541a5f372b6a653978591a247114089471495187162431444b275b932e6e2b823c33421c617243075d7616547a5a14806861424f2743948e0287607a3e72850271327e5f96073f4c44748d4553625d2d81136621325a3c3632137e588f49452c4c5a5e4c70317c2c335a9646 [2, 17] = true) := chain cert_134 (by decide +kernel)
private noncomputable def cert_138 : PLift (checkIrred 138 853 10 0xb0ea7011697bd2041e5155cb88a445931d247abd8bafa050cf2521d836088f169372f5be86b30ac13a93e950676d65b5fefe6fc55ac6dbc3716795dbc10a33c4e506570c8e65cc53e5ff26bf2d6bb9635cdacad3546d836ce0661c52226a67c71ef94aed7433992133341a087c62bb81c208684de92634b3122d414e65ad92a819f101c9f5a0851859ec70773556938e8201ca0c615f41451202fb5e5ce55608625e85aa4286024d044354236 [2, 3, 23] = true) := chain cert_136 (by decide +kernel)
private noncomputable def cert_140 : PLift (checkIrred 140 223 8 0x8e050823bec039505174cf40b08fa86f0b28dbca31d16d1f3f3d42c9324f2321044e9ec35b0a53141555032e1097c74887100136b9a2d309a8927159915f3312364c615e0921a0951a3b106ca49902a961737aaa5c02947ca94dd35d76c48fb0c1cc4dc2c7b76c3338383b3b1351c71b98cb654e3b331cbe70402a8b6c70ced75f6307b7be863f21a7b066ca [2, 5, 7] = true) := chain cert_138 (by decide +kernel)
private noncomputable def cert_142 : PLift (checkIrred 142 2339 12 0x64d0a18b55b577373e3731c206428514529a90750f3b14022077547b82f085d63c4e214d40101623e0f33d30364e33f17bc0214298183dd5717017686ad91a55b72061a16813456356605b3d05c958a23a19234967406826a5098186529042545015e80dd3e879a56e0045b134e4f18c037005a3ca4d579744d8d06c67d38b65eb6cc8f77814c90cb4e339319e16955569025f4f43ce1f806039791809387800b1fe5261f772c06b74083432666741b5813c01a32901b41aa7c559d0b78477421857c120b0ca71122d01b3d360c03d40373177321a [2, 71] = true) := chain cert_140 (by decide +kernel)
private noncomputable def cert_144 : PLift (checkIrred 144 1109 11 0x79e0b08639865e54c0829f026d79fea8878d0e858abd5fc1503d1157680449a8ee06e421693698a6ac470c3765c2b5ed8ca6c05f18b12f6fb1147dbec2188600e9647daec1e5ac82ff134e006633a758f428c0d69f579aa61def813a2450a26f46d41707ec4d8d37173c6a43e2584e25f49409d6431314d00d3040599e1110740c5d59530c44f0d84485747a1183b018e9e98fb234d8b7920083486a348aad08a28a5b095385cf3d420415624b91d16080ad69c0814418001210d26e4890ae95e0ae925e01a2 [2, 3] = true) := chain cert_142 (by decide +kernel)
private noncomputable def cert_146 : PLift (checkIrred 146 3 2 0x5561a191aa52118546022148109a54a5095021408204299929402586a951061959826a586 [2, 73] = true) := chain cert_144 (by decide +kernel)
private noncomputable def cert_148 : PLift (checkIrred 148 2903 12 0x5e32752266bd4ff4088cb77b3520ec3f0536256588760abb69533f05b9ec0113f5583b090d28de9064e822d03a05e5f410478a7da5325072ec9c712aaff51dae3a2c3832d78168d17a64d58b138712325c7e77418b59892ceaea5ee4cd2745a30290826102c26663ebb3d4ee01d3ec7277ca33816c85c56695dac50fc38a9a97303152a13759935225790103bf3347580a6881a6292910b25b86f94f7b9475a404e2667831a4a50f92c8c922663f603283a3c86557e3d07a294816b97959c37c8291d24d6771a2bb395b104c7fb9d76d276ba9b00c0a329c8be3338c3803 [2, 37] = true) := chain cert_146 (by decide +kernel)
private noncomputable def cert_150 : PLift (checkIrred 150 241 8 0xe51ac0ce8298913b7e40eea8d7478d24bea9de34e16cef4a8f262bdf0d7c6596bf8e1dd1535805c6bd5dbee49063656a9f4f0305b967eb008fbe57ea4e9b53a9da06985f78d8637c2e7cc9584f9aa48f986c2648a5268a586d40da41088514a5260e421813887fdf737b64cf9460a7ac4e9d0de5b3adb66b15a0c80c944148c7118f57902f1cb95d199b09385d101aede4385d8a0fa5 [2, 3, 5] = true) := chain cert_148 (by decide +kernel)
private noncomputable def cert_152 : PLift (checkIrred 152 227 8 0x1b0be1619087ab6e658e3a0c523cc436bfa798a63f543dc34e901044b482a35c1348384861b9c5a617629ac8a4b99babc95f15454d3f86503f147a838ecf9dcc7301995bcac799c933aa6e0f1d529e858cc099d1c925b1d7a000439b3891ae92a021798d4b28ab93292763d42a26206ac9158d6c799212c421581f83d2cd5ebfba7a467ad3c8c9618204e08d5ad9593a6126222a7ec1054c [2, 19] = true) := chain cert_150 (by decide +kernel)
private noncomputable def cert_154 : PLift (checkIrred 154 857 10 0xd630c6e16733a3ec648d36dc10c9ff900bd230df0692b051534c6381489f8324c52c3742001b4c047697acf8c96c41e844b1458954896dbc2184e24870ef63015ab69fccf23a0c580cc4eb665f88031b8fe3744f09bcc537843256aa0ce1274faecb1122d2749b18ce8dda799c5e38965b04057fa3c580b8986289ef0246106a924b67b467d4dd73aeb764745a5807c28c4c8136a6578d14d5f50c761c24dc1c155ac8f5c857f4e040b4c659007c6b190583f840616d2360fdc7e0016143a0854 [2, 7, 11] = true) := chain cert_152 (by decide +kernel)
private noncomputable def cert_156 : PLift (checkIrred 156 1429 11 0x1641fa68cf22ecc1c9e1274ad52134aa658f539a622d1f490c1b12a2a4b0eba83fa3e516644df29cc24061bf2733e5778f58b2d51a62d7a37149978617ce81945a2d22a4cc30c4815c1f2681277e45b252865218bc23cd6c61898e4cbb989600887b3403c9ba793c080a70e12d7d35ebec6c5946f68442393ca7c5f15e2fa1c6d0947588730b55f0ad503b008b20955a34b2839249f283a00d566a45386c9a390938dc321e76247102ce6a6ab3d5c86836605c1dc8366c74a3b0ab812f7c202c3af2c89898d570e67a3f87a2acd5155820698439f83fc [2, 3, 13] = true) := chain cert_154 (by decide +kernel)
private noncomputable def cert_158 : PLift (checkIrred 158 1453 11 0x1934ee4587de6ec6e6596aec6506315689f5bcc69469c8a8ba5e46dc05936b16ff67db52499468e0a14b10f2e0f3009673dec70923952b59f0482e166c91b9d87487cb03d14f893a5640c9d2ac980ca449299ced0ba9bf1fda60fb2ec5c9f219a61b20e8148963ee141fa3733d1704f4521731fd9f3e940efc4e79fd4cea5510c4b6d56a221a8570675c120096147ece4ae7a5cddd89cad540894d0394977074f70dd7f06411ab5917c52aba219a46882168a12ae66e7856e5496aabe552552c10690f70a2919d587ea66045f14168906763888b692fe8a9034 [2, 79] = true) := chain cert_156 (by decide +kernel)
private noncomputable def cert_160 : PLift (checkIrred 160 727 10 0x81cdfab1806dd491fd2baed305f46f8683918225118c955909241d05c92e5b44e28c1e7f541689d263e7530076ae58548663a6d20acd1899dd511d3b415657e9401e5038f5d7b19e54f0e76dc0882e2b525166e94420ca87c91763a5d9388d0a9d91709a3b5473fab455573470b641284a72b7b583c670668728eb40fd2e6405f823b2904640d98c96ea420280082a05e60ac941f548052d36887749e9327c87361a4385542e0dc39520234c97e46b344a2361227ea8c65487112a23550a13ccd47a0c6250866563 [2, 5] = true) := chain cert_158 (by decide +kernel)
private noncomputable def cert_162 : PLift (checkIrred 162 1867 11 0x740d70d76c55273297276d8840fb1b990edc5a60360afb9e39d016f41dd52ed2aa6414939672b7f0ad764d17228b743492afca4a926266c1ebc82a834caae222b93c83bcc5ee664f8951697c2902477d4e5c03893f18477f81aaec9e08c970f0131c62d049cde67c2a669dc2f98e411427154a16963f894c09321350c51f56c15946532b8f8443c4fdda83daa32708ecc29be070b082dfc3cbf72ae7cacbb364ceb3d8a4fae325aca6590c3e59c2bab38cb875ff0680066d130b3dee6ad10d0f9c0d8a86a324062ab4988c69bb2753fb50ae67cc5960caf8af05d03cc59b5 [2, 3] = true) := chain cert_160 (by decide +kernel)
private noncomputable def cert_164 : PLift (checkIrred 164 1493 11 0xa2039eda59c4b6751b0cab9c48cc90be86081aac01ac7656027f141a7a1b1900e76026500ace3448f04b9b97142cda1c9b9a0caa030d203fc0ddc61e56df0a6c8a085fd66a169e106a7564891695ced4a04373fc489c630d4d115c581b29d50d8dac519a20993a29200af7901ad60fedea00a5b322a811c94e63f3115eb85a542b9a79411832ec268083315b683321264e6cbe2f93dd2c69c34c1c81f18788ca008092824338d05c2ca6d9f0ee5435a366ece841bbd9924d1e50bc9ef131af59c266f20575672a910904aca8d165c84b7105b3b1a2c6b8046fa91a45a70fb403879 [2, 41] = true) := chain cert_162 (by decide +kernel)
private noncomputable def cert_166 : PLift (checkIrred 166 719 10 0x952b78f5249b5ce67cfe0dd693a025868dc52e6b4d58a53d1f1d93e93489a440481d2d4e953350a2b28b9b19cf070e69795868948952cc78ac9b2e079755a69d578756390a85a3103244946790bafdaaab6417187103c06a6c8388d41902547fda9704ad5b6035245f845b787c91054eb9b5aa051ad4522b7b269384e7710b14feac318999855133db74f686aa07111a1d676b378e1683d39274e34a14d3b239b21613214b0f01d30c435161e99ecc1ac516fcd9af1683d57422e395546a7fc5a70150a915da7d053948447a118c116 [2, 83] = true) := chain cert_164 (by decide +kernel)
private noncomputable def cert_168 : PLift (checkIrred 168 1423 11 0x4a2daca9acc10cda65048c6f44e43e0431c31c53f18e2033b244976044c68b4b2225e270ca33a540bbc3f07f7b31fc69c7c8f33d2912149d743e620ae81f0b8cc37873d3e1a53cc214a3201c2f0073a976b4273691515ca740636e19d25489606c11031602e274b5d73f5ad7f29770f2d019b219ad379c3a93adb5a501c980961f17fb786a923479a526366f5fa1749d119e62c2a698bac301536b8149a3027560e9eb5b889435069a38d06e30c5a99a438bd0f11aa7909d9ce23f5115fcce431af520e749449bf120a116b97743c1135c86e55d9ad192903c860d53572658aba3d6dd0e0a814d [2, 3, 7] = true) := chain cert_166 (by decide +kernel)
private noncomputable def cert_170 : PLift (checkIrred 170 127 7 0x34d41116d46ea88828b2b54248e3fe6ed8c6fcdfc537efb1794aebbc724191157e38ee49bfcd4e1bbb3923c54bc60beaaeab99826f0c19622bfca17bf24a530cba4938034916579779623364636b8b6fbbf71aad9995dd6cefdcaaf8c341daeedbe77f637a1b2c4fc5dfb0466ee30190137ed0355ef88d6b7eca749e9764a107c96f7ae7a0ccc214214d5d9428dec7db3c19ce7aaa [2, 5, 17] = true) := chain cert_168 (by decide +kernel)
private noncomputable def cert_172 : PLift (checkIrred 172 691 10 0x3320f4b2572b0706b17b0ce276e08d97d542b24278ea267c0a6910a95176378c07d47b268ea1562a26a3d0ad82538f672c6a7b64b9a1ec771093f99150262810c8902ac4f91d11d5c5cd7b67db2581918d8c76ad5a2e5f328a2e30a2f2d9331495858e9258a0b45a8a1e802950599607748594045d374490700f5310c3705f970a982bcee59aaf610d0242a70bc7621494108ff8165b0a4056708a2d1c07b184400c601de971932515d15d095a69ec5108f59c2209125a34512564668cae72da604e5b480665b5ad9b01d220829e84b6d87d136a904d1d [2, 43] = true) := chain cert_170 (by decide +kernel)
private noncomputable def cert_174 : PLift (checkIrred 174 1019 10 0xe627bdf1b573ad3e38d322f9a57edef5e2a2e81d201ed6949a34a1d7ce4923cef722d574b590fe4b5bc0d028c3f308285226802112244abbdf8bdfce1e3cf8adc5a6a0c0115d3c2a634065760027824b7a303b2dda438f1ac16baaf6e54421f7bdd238807531de3803f2136ac32f26ec84137a1dec2e13e0a008d9c600cc44495b9ec897ae0237b5bb4553c8d402262964c7d944c8c78b6f36a3006b2508ca4392e1d16fd31b8fec6dea982a5abba35fafa93211a3bd665f5a262eb8484b2774dae9f7ccc061c61be47c5970fdc780d77e86f0ac803020c3b36 [2, 3, 29] = true) := chain cert_172 (by decide +kernel)
private noncomputable def cert_176 : PLift (checkIrred 176 421 9 0x705302d5a834be773f46525d7075e0da3cf1a549888f2163c44182c8410c5279f29eb01eb2d766a9bc9ae1d15b1f2de093635d1402cdc0a5ddade5ccf7103a1b4ddc16e08abdc32e32c72b109644042d31a1a1cfe5007c0d2b7a3c140ce954ad84b2b4110a58951b749ab2d82f365920c4b89268f78c9211f745bdcf2cde03c7698f12596940aa810aae33d3708cea4b2b4ca46fe5d20a8f5b51c8966036a271913d83c7510679b590b7236147d672abe1d2776cc79bd65341e335c2818214d16b0299bee384 [2, 11] = true) := chain cert_174 (by decide +kernel)
private noncomputable def cert_178 : PLift (checkIrred 178 1051 11 0x6596a5825587684a1fe34508aeb0d43f5461ca484a78ff01b3d48fd828147869f5950dc736d4607bb40700056995e292458bf06c3b0ce1a30df0d4ab8a13bd696688f48470aa95cc824e574528d3a9f63466091243150f4a00a817941618faf331c0e1be2ba428b59d830d14c98c9faed2c21452db0954451df79e8218048c50fd41c5a551a341ecf6176b083fee81b33a838a9304187f0fc5a2001c053af9cafa9c578b651699e11a448108a623a849d2c0704e9e12b2c23507a5029c61ba5687721a65a8c4a582b2c22815f03d268e4c1f801746d04728e871cc64e70775ea41d40290346b48c50eb7b08c43ea7d018d0c32228 [2, 89] = true) := chain cert_176 (by decide +kernel)
private noncomputable def cert_180 : PLift (checkIrred 180 359 9 0x718c4283c709dd3049ae24a8e2c81b947e4b4da964ea51c90265404f19e693da010239495c939c2e55d29d9c95b145e18d84339e8d4aaa4e91668379a0e6c9a6bf8f1495d976c0e385b8d9a1e7e3cddf225cac0d0ba591447aa736270c449881057f189a0b4c2128ec7de30425a4daeef1fb6968a549bd5475d9b54abc6a7f542c8130702070765c9b11d2a1558d066a020aa7cca3b96a289919ca8f3168f3da67138d2646e1b058c86e6d9b3ed985d46099132359c758b0f23d510355912864ac39dd716b5a69c5110de [2, 3, 5] = true) := chain cert_178 (by decide +kernel)
private noncomputable def cert_182 : PLift (checkIrred 182 277 9 0x12294039aa0062130b4040b7787dd44a6e2dc86ee89921bede643f5141718ac48f0f3534088f736350c2d67f9b9500a7bb820047339208ce6640595afe823848238863ddb229560c91e5d32c485b0276149d8d34030164357bb99de26750bc208c022fcf86f0f1c9e0a35e09d04025ca35a90573374b2db550e918718494068340e3d5fae38709e26d7581a57ea63cc44049c2fb90a43f06a05767e443c046ca4fbfc6406113fe28a416254701f29364f4e8233bc50f27840c742d44271b802830715ef82d915789516069b855 [2, 7, 13] = true) := chain cert_180 (by decide +kernel)
private noncomputable def cert_184 : PLift (checkIrred 184 1123 11 0x20ac7207b9572cab2282a67a666dad8e382ed9c803b82acf3580bde48cec0ba9047ea625a48076820153e3578b2075fd3f44f2f4a1c1ba0a2f291d3117b47108f9ea17c735e189e248205e59904c0871c68496bab589d94c1ec45570a676a307969064128b0576346234d053f9ff52821c9b91205250016b12602d2d3f42f772f4988af2284f81211c68223d4c58be1c09e1c64557eabbdda82452ebec6db196e20a0cab4f886c6d5835f668f34fa2d87867995a8e3286049caaf420250a28ac249c3e9ce99f3fa98cae13a008b29bb98353044018b27554354a7af71e4e5df937a20e12cd919460a5381b2e22f083401171124f3deb07e7dcbb1e8b8f [2, 23] = true) := chain cert_182 (by decide +kernel)
private noncomputable def cert_186 : PLift (checkIrred 186 919 10 0x205167bb9505d280cef579c585bae7b386165f68c81f429edf2b8e746a111b07b8c3880e04fd9f156c372d3a15621227262fcdb0e056844761f11415645ee2bb6453e514ec4533e1ca2f315eaf8c305e24db189d9d6dc2f804439edcf2a32ee434d56f400416fa0a45626ca744cda48b88138091dcb9c5a24849e9e01a61c5863b508335a57db22af4381789b6d586fd79ae5a552d3a118f2df8f39104947e4fc801fd26c15e37c14222ab428bdf4040ed93dc171176a446b37a9f695a3f82602e38ee87f3c64c2065790623696d6d7cb05968dff7e589a0b33e02c87b88132f523f1f672ed197f25 [2, 3, 31] = true) := chain cert_184 (by decide +kernel)
private noncomputable def cert_188 : PLift (checkIrred 188 2063 12 0x6c508f4db5621814831aa0271742847fd04a3d54b37fe0097d47a041b5276db5142436a339701d3f54f046145c65a11d0e03530625077f74b727122f05c6114332514416ee7b86d96ca45e1c27ac6e36727543677731a73651c95a958b3215eb14c4252a16616c16a74a51f66e15e43f108c34a1704b770542a08f52a5f75b16354611fe03835054380332b5b13261b80dc2601f36767185fe49541703736a0444ad7037cc5a926f76805310f18804d40a3286db63360154c48955273d7861ae8015cf56a6622196d15fe29302270c0be6f72957cf67a7063cc0a32905f144360e6056e74414d25fa7c15080180bf26f60106c6d04dd68a19822c64c17f64968e1bf0687ee19e36d6dd5303e01c302e31813d24355723b67720b [2, 47] = true) := chain cert_186 (by decide +kernel)
private noncomputable def cert_190 : PLift (checkIrred 190 2393 12 0x37f6ad05361d82750b42b49f7682c839807f4096d393335d0668860eb0b358371315d08c6941b95594026cf8ff7be3ee5a33e902d6bb3592be6de22a4631968a766293513a31d1683ec55611e0a208d86594c6e44e46ed0dd5cf6bf0386050d43593d226249b7e989020e4de10425b25549d1895591b84314ca1bf6ae42b5c14523a958045c5f68425b853711d4f57358863bd13670586060f3336305213163875a018046d6ff45c4f187371069f1907024fc11b0386285265510755c96268a883934828774086d15d3ce3481b43ce68f4771eb5306db69a5317b984a5bd6ed4fe2838ee26a56e1683dd54b5212e04f93be76147a90b49a92b7621c82bc20639c35887912e86e3d85ae5934cf9532213e35af7b943735b3378f27c054e [2, 5, 19] = true) := chain cert_188 (by decide +kernel)
private noncomputable def cert_192 : PLift (checkIrred 192 2797 12 0x13596b13dae413d6555df7ed2326f692189ea7f9b64360eb6093f3142571aec1b91a64738664e7a4747061d97ea0471b9192b67c782a78c667150a59596a5372f9d23bb96336f46d1e85964538d55346ed88e13c3df8fa55d550513a931af3c991258b7b20b148d3853e808aa039d561b9419b06772111e717b9260d8081367a875e04c416cade9038807734327876407cd7ac31e9a681fa1483801998d11018a30d2bc88927e47094904f17380a220aae44c6b06ff5cb20838d82f22d8d09f103778437196527365c1f23f83e17cd9940cf5f350831f0bd79fa077da0e89f40006145984d8a0b08e91e1031240aea21051061271181a6a079a8624b08258640f98f76a1f1a089388f928913130d4a91b28669cd46825b69ea025cc22e87585e [2, 3] = true) := chain cert_190 (by decide +kernel)
private noncomputable def cert_194 : PLift (checkIrred 194 3 2 0x620602924542229a461149a00aa919626424420825a8526a566840926989a99562a6204500982805959202a4209625a84 [2, 97] = true) := chain cert_192 (by decide +kernel)
private noncomputable def cert_196 : PLift (checkIrred 196 1667 11 0xa6d40e15e40251595a6c220b77258c527b76b80c18359e962e640305beb40825d98b2ae08f1557c4b86b8394a196dd590bb9957331c1be809816829be879936a68a18e2f8e559fc4d460475b6d68e9615a89d486830483e7205294d909e679036fd3489e67c4a49a766e150b6115c94adce6a2d9583ac6ac0f5b95e911bea6b7a05c6dbb3a832c46a9843600a52db70546433f52e86c1ca9ac1b18f22cdf35a9d4e6c83425272f78deb19be6bd28a43737298061aad0fe99307062516960f863d41669ecfb463936a0c0377a6e93a089f9c391d8911bec728da2ed846481418fc8c840a4ebfdc252ab2712076d045bd003a49b0361eb969be4c2059611c749415ab0e02c814835b43f79b9c28ce [2, 7] = true) := chain cert_194 (by decide +kernel)
private noncomputable def cert_198 : PLift (checkIrred 198 1123 11 0x7704076cc59283bf06a018ec2905f10b05aa9d6fa2114390a634e9e159533d27d4cb86f662898d905c464330fbc5952d0d03103c714421f00572688a169be100c2040a0193f0d5caf3894e4ca0973a5695140b7873660c280eac6794cd571add0d605e2d1fa678544f2a653b6cc148a498bab2c6832e2b2f69cd35206ca9c749ec50889dc80d3548a850d34a1470706c816598624b541e8aa18cbd45b4f69aa17c33110d74ce059398841c998042817e08091800a5a2b1bf5b27bdcfa663fa44d5535644c915900553620aa18bd786ea3deb43e4e63960abc461cf48df9101aabae15b4f54e70cf7a2e23a16a0604a53e5f93d2301be50a139ab77a7fdc49487ac9c9143127babcd0a1267429558a145 [2, 3, 11] = true) := chain cert_196 (by decide +kernel)
private noncomputable def cert_200 : PLift (checkIrred 200 619 10 0x4649c0e945911c85b0b68cd171f99f3f99156a110885a9294654e467cc9c064a12c8ba22d755646272d3c8c1517bd1550d050f8dc1648f0b1a5105396d93c7509a718192661b938d14d967965c21f4f51c9ea129648e1d021a386ec42351483dce78d8433b4ee8f65d5b068105111e1625e5ae4403d041a5419ee6a5c93ecd3098ed8d0735d4dd38c272ba6a2fa3955e5e3fc2b0810e809b168856354c709c1c250909020b45545021b32744b938bb19d44161531190a8ae1974c6668d177165d8e1a8819c4730a85c16084a3a380aa41c03484f84982b46ddb57e08311da384b12bdaa2e02e198b34f9e3651d9024d3659e037816994d497261 [2, 5] = true) := chain cert_198 (by decide +kernel)
private noncomputable def cert_202 : PLift (checkIrred 202 3343 12 0x30f73b73265150c0087a73c974ebd8911043a408ea4c67f232268d33b9f644b4eb1ebbc251412200e96a4281370762cdac504004f2a8a4eba71c7558b53ac94290913202d8b0f5c444295e044c4a295ae727ea07bf524d3756273c22e2bf64ed51c2f948ea4cae4aa61b3a757db538b1b4139ad96513bc551d676f7a3847b21beecde35f63382a18eb290a9ce87dd7a2adb76c0e807c0c33ac8403435860ec9875b752f8bfba139635a6b419821417368837e1675f362b18904228d28185229902553d6d98be23fcdd57b8345cd9aca42487aafcdb994b34982677ab21522c73aa40c429a665db1335a6ab3354b515e4174b033e1ce4cdb679ccd5a02976981ff51b99f8cbbf170ab267e7050bc360e48e35e69d5de5a37b5a3d9efc7c0c92a8601a5a374ba497021c8aec291024ab [2, 101] = true) := chain cert_200 (by decide +kernel)
private noncomputable def cert_204 : PLift (checkIrred 204 487 9 0x41e1b467c988d7575687a3462eede89ab6aa9470cb5387eceb354530ae519c0be0578332a958552c3c140ba7b0aa151a72e72d4c91074d4ea9579c00066f45b06fc6a544f648d281e503ce09236f78c052e64402c81cf4c7c147ef0c47e701a649a36d7d3d3597088ee4ea1c13f7c07c6abe9706a3f25f086ddb5c5506f5a80e4fcaf7eeb62acc2690cb4f46fd86c9645a4dd8c30a8385cf94a2c2561e17e30670907e57a6e6d170131b3324df9976a09c0a19bd7dd63833a79ddc1266c4a4e78576ef6046bb5b6f1f38d64417b803de6a0acf40c543584c934d9a436a1e692297007272530 [2, 3, 17] = true) := chain cert_202 (by decide +kernel)
private noncomputable def cert_206 : PLift (checkIrred 206 19 5 0x295480d8b0244c2436486141caa24631598e51a56b329e053da24090742ce80056c3350d2b468630a63204f18108248414942c944f13104711e23020f142dce59d05841817aa2f021401c9cf0982d70dc41ad2a62d2753e0e530e89214c51125619253a544581e84c0872216c609c15aca66844603cc150d2d5c0f1698f163567 [2, 103] = true) := chain cert_204 (by decide +kernel)
private noncomputable def cert_208 : PLift (checkIrred 208 4451 13 0x222b07088edaa4feabe9a4c1a9811a4882de48536e3ff04beb9032f9089c7a2e38b090ec9c513547109cd75622e487325dc38be90a9c331c4a0386c23a649eada663cbea09a462c3d797f47b2fef08fa3fd452a4e4600b783c0b3f0b592cce288e66711289b384e8144b8a60960535391278258ead69b2d9a1cc1d841e2468bc0dad6db323db0c89e4542f756dc9f46a2ba394183060f7a1ad5402df0bcc4156e0ec24fbbc2da4869f48fa5142a62291d8a0e01f021d5a92cde0b8103090805dc2c9bf865bb4cf7cbab5e5918137e0cd3991b7923647b1463e21f670452392b68b2c0c27ca3ba61d0a4a83c0c0c9b47312c6b6e11f087a76b17f177a3928450059a72ea335603152c22f829c0eac9902f1677be14c210463f606fd65b05e5d639686f6bb6485c40a06908285080193424ed3c4052e16a99c3ff8e40576bc868aa8c5598f130ad226c792fac4d786985160f6 [2, 13] = true) := chain cert_206 (by decide +kernel)
private noncomputable def cert_210 : PLift (checkIrred 210 601 10 0x157861d52124fb34cd1125cf661e61919f4d85a6210d79c5245525509b43548140610801f51a237011cc81170570038fcdb7d9847d0d306a4428d4440dba41c2577c1c151093f8d0661254091f66c306742179e0201d35608730243135c073c64e6be4f776088adf447e4e6093f576457a6340fce02646a1148a65e2f3cd877be4b4dc12944287e112144242bdd9479735d208539db7d12939c500463d495e52ca0d3f5d961417804e060d8941c2779c336d54f0ed3911da4811a1295af60e4e508ec5299c39857928954a4ed194c0405776547449c5a3c834570435d4714a5ab105c57ec2f15a458dddf4614e88ddd22c2a42a215c21474e3e0c6364c90f6804e39c408305f [2, 3, 5, 7] = true) := chain cert_208 (by decide +kernel)
private noncomputable def cert_212 : PLift (checkIrred 212 1427 11 0x74ad79bb14c7507f9ab8753e4d60fd9a3acd4101d493aed12e9e56e78ca4e40b133f0eba5eba14304a0ccbbb3f621966a61268810fa9fc90aa929fb8854e62ccd1d61a06d0bc0cea674d63cd4304810241c57314018a044e16ed16beb1387647a1c89f266c38c48261ea9e432ba154f48620a3f95c4f8dc31b7f11caa8b7b340b1cb74d50bc93d8700940665a81024a924567809e0cead1c9411322aed8996f59cbfa6d0218645ace84424743298a83d5f40f4d297b2435e170b107e0538d282b6acbea4241da2e7455ccaf9d55495eb3d9bc3e9e056c332411acaa2008ee8bcbf53ece84f211f76f0a2c737f5c48bd50a5295818e33c6a834a22af301316990a49f867f3e0fdd30841258224c7536d8e300e75cb5e87ac8c64e2346110907931d83204 [2, 53] = true) := chain cert_210 (by decide +kernel)
private noncomputable def cert_214 : PLift (checkIrred 214 53 6 0x8a6650299b9a88b961699232d0b4420260a24888afc060b4133be46d8607400988c9976c9f14c2a4445b70a7986d42327a918438d628480ba0099ce5b9f0db71dc2078dae11ca762c95d0c34cb2a99a48d0cf4f1cf0adbad7183c263b426c75b8816b46a232694f3a20406f06c88574e21d90126dc85e7693df6524060d564f1a75ad8a10683437ddb8374699078fa61a6c5c538d123803af45503543b02cc600 [2, 107] = true) := chain cert_212 (by decide +kernel)
private noncomputable def cert_216 : PLift (checkIrred 216 251 8 0x136d8048eb064f00a043845e5d26224f02426643c0f7dac0249cb80af3c8dd37ce24d5112b1e739b22f67bc665816a53402ee695e0b6311c534a74dbdf8193d33bbb5095bfee5d7d99adf0e460d7a7e7e920dfb2e3123a22cfc28242b4bfd270e9bcb0dede83ea3ee966c757d08a8b85daebd360562766a79cd5b135c9fa4a737097c06e3aa2f1c094f0c65e439e12951f8158054a30cd17a0dc91e97701a2f52cf464e78bd25f771bacce67ec69ddc47210071e69324a975f92c94323d43576a0d4557be3e66a57b6c5f1ee270d51c78b3f9d696f261d94 [2, 3] = true) := chain cert_214 (by decide +kernel)
private noncomputable def cert_218 : PLift (checkIrred 218 811 10 0x370f3ad94d8387e7870927ab008dbd272442e055a04b7ac63b68a2207462006c69448b0055e0ca01991e32fce7c471797d6cabc6a9c5c4c59a285692496823edd74f8302c6bdc7c89911995462906d97c655b31728aaa41c393d811ff559faa29aa31e789e6df5ad4b928ee318691a4ad4714a2023e249683a9b47a289714706927c6b0cdb7ca82496e5486c1ed3571aea23d5774a2a6653b140bfbe1d702160665ab459096a6585427a4c627379338f9c651e9bc1e5201526851730e5b7022fd72d3e68ad3926f9ae1804d90754df6ab998a8292755a53e5e083d252d6984e613584f5985cfc8df7be990c88131c93d062a6372993ddbd3723739586122864a4513c4542ea85aa101c75dbbb62540076 [2, 109] = true) := chain cert_216 (by decide +kernel)
private noncomputable def cert_220 : PLift (checkIrred 220 263 9 0x451a6042d2194ddc971784024d1792a908507b2b2086365818cae207b8c687256901408c4b221ca4a4cc058e01478d48cac5a1089ef65b93c000b3b8354a4c12034eade3b81d3ab80db0518a2333a03ef104101269171a94428f178908a8552b3410ff083dde28d7c1b16a864c01cfcbc1eb78d09968174768a641f110fc72a2c3e74541c996a519b0c9aca7d334a842212320ac76ba49eefc3d0706a9e5da6d3068822b562ab67881c8fb56b74fe4c5d071e80d41a8cfe6726114047f4811c06cb699387e4520b6d486d4f291dea97422828a114a48806c6f86d10433a3a1e25871b9e00fa7f35cb4b60d0b50e8c652c5bad9261709d01 [2, 5, 11] = true) := chain cert_218 (by decide +kernel)
private noncomputable def cert_222 : PLift (checkIrred 222 1249 11 0x23a8986a43f5ac21a1fe3100347714efe8ff35a6d840a6e2258868e85034d3585a88e9d187e1f132ba8804c3a4e2533301da5d42353e9587c3512d603dd6afb038140e7c2183e270e7af66b2c2dabc91164cc4a881f0d86f97210b6eae7112951816004531a53f2fd9df018936121c40188ab008d64d500c21d43ba18788ed3a25613a7720fa8622d14d191d37b8d4cfc3100281bdc58f481437a0bc72990780338c544af0c109480eb0a41a29468acac7f9865d83b0768cd92f2f14e17982e089bb8a794494c66b474470be6c3d88744142f166040789781a23ba2e03f3eb214921a4c4560a7b00e0895250ece4cce527081444de5628066385b774ed9d43a439c80d85a051d71a0484454c278dd22803e481cc819b0aae65a19ad4eeaa1bfbcc8eeca0d64aa0048c8f4ac91b276e5f413 [2, 3, 37] = true) := chain cert_220 (by decide +kernel)
private noncomputable def cert_224 : PLift (checkIrred 224 661 10 0x7da195f2621c8d0520cf15594778a04dd728524f5c89a42503650c05dc96611db5b8d92210b701418265e8ccc7a15709a637885fe7642415dc9599b22e536550fe00e5343e7b96493004d540a383b0a53c607230a6018943bc227fd336887e1448b9d8cd9dcc547da65989f60cc4398ab0a1f986887510548a4d454d97841c92a63307578035625518aa4d3792c3357c005d0851f5471ce5395a36a44bb4820c87486525cc8364731cc52981c02808665e06d6187a9a9a182408dca4787186a5f351f23688b1c42e135b65a105a441e8640b7adb79f23d72d3836a51249bc09d248e859001605114d9fc6188df709d1a36640921203b90e1152a910922fc9b3952613a12130754801b479315de908c442651616b571194d5 [2, 7] = true) := chain cert_222 (by decide +kernel)
private noncomputable def cert_226 : PLift (checkIrred 226 727 10 0xa92be000b2b1c04650e4662606eaab911841bd7baf0022900a2117e396072e9df1141516c519090c8814c9b4349950daf5de829f93bcb29cdee03e09a859f74606a753332dfc011dc9dd1a972d1b062378a0aa2516154729f18484c013f1a976ed23b11f15a680ce58b080033dd65a16127ea82e5483e9655a58766ab7064335c16c96cb8a99d06b975791e74c2872ea515e51f17a6f6653358452311924f26d8989441e2c9b96e0d09e3ca82a104cae81813c5818005a7aa596c6d67dc077e893c9d198ddab00de59c456ec8e8c2c85fa935e24b9499a8044a62df09565e504c753d79590aa1cc934d8373d06d37107ac4194f0343b54032ed1778b428cc90ddf7abea67106046c127984f610f799d921e5004fab72f0c10907e [2, 113] = true) := chain cert_224 (by decide +kernel)
private noncomputable def cert_228 : PLift (checkIrred 228 1109 11 0x36509220b1b672518efa11638104252c8748ca4260b64d85c444aeb4351093ab6a074749789c3552c501080e2fcde93c201726d8ccaaee662dd97688c7d4a0d9095f2021acb52d45d695c5326555ca35fa2b429c4a49b3787b89b4fe89118f0d5d4a3441a01c931fd74c8c08daec12a8bd742992944a84106b59a5f075142028ef96fbb281652624a15802b7d7c3282a69604d0041365b5cc40a860cb4060b812c9f43e391534ec85945333c250e5b3328a189b691c612ff8d890b06abd91599e79e50504bdc64ea447ebcf3bc690589aa2ae5a11c06d15e0d1af2c381e1f8a342f19ec1c7b00c2961e9794307e0f415411f486c88e31de872160d2a0408641cc281f4bc9c1a212a650f00edb6b07109179b17104fe8ffbe6102515232b50f4d80c7b1b1a4f15ccaa528e460a8bfe20a4b4223847443319fa85 [2, 3, 19] = true) := chain cert_226 (by decide +kernel)
private noncomputable def cert_230 : PLift (checkIrred 230 461 9 0x24227981251591a05cda77d43b6adb97cda5358a2a3f1cf88a13b1db0f3b6d2a8052ae434eb9a0e8161b39cd294f820b9921eb711aad5618216fa4f363ce6ed5911c4a60340c05738221b052f6c9a2edbc75238f3b3831e37e037a036002efaf9dd018d84cbbd9a5598a3324d283bd67036165724748b917e3107a93522ee549b26ae7e8224a95eb36dce5754c4056d8ba4b00270cccba1463828605a4f37c6b0829fc5ae4bae028f782e23e713cd1b45561f42d192979bdf90e46cf0a397473f25188879806bce6c6b769aa6932a9ac9d608c71261344b52a5c9a33739be408b32e6ddd27a5fa30b864aeeb5738d2b4056444be5666b392467bbe8c0208e30738a57 [2, 5, 23] = true) := chain cert_228 (by decide +kernel)
private noncomputable def cert_232 : PLift (checkIrred 232 101 7 0x3a0eac96afa68ac956f8d74d07cc635148e405573e92f1c3419246be740ded33b48cb7bf6aa36185eb184b531d1436f12d456d4c152713880418dda88da1a172cdc96219041bac2aa321ca6515aaa8e07696a350b7913df50d08c4155eb5d860a6a6254c9163b8d9c79052416994dcdfc6b249ab50042caef1ba7171269130a23a0a209f36407e4143a16e53869c43b02b64c8be42c4e62442dc54a4c13baa0194c2d181d06e45092415bd3ab6a12316d4ed984668163b755dabb381339ee312b7ef40367aa12d89a4e1a8 [2, 29] = true) := chain cert_230 (by decide +kernel)
private noncomputable def cert_234 : PLift (checkIrred 234 2087 12 0x2d30c601d28305963362828d7030bc2c90d976265966558938829b64964c6df18e57746626f1723d849b08a7174b94cb05954311b0ed7bd7a30543ab4a52f38154e268a7b44e906a75b3484df1036a84a441b3a46e263562d7280cb3294a124442c5f025963b4ab28a0b30cb8004e051f5a52261231b65563b10b361c4054b02ba0eb6b358718a4196cf1e928a47c01a7d564173d2402a24f02a762a6bc63d6c13997834235e331b3520f22fa3403220ff3197b61f55fa3dc4872c233c64576a24f7e908c00a7582091f74fd3330ff4b926122b11169536834781635124e4e463e7bf3e226648c2bf2f717359034370b3b42d06b257707128736f32c0da24164f4c35538041fb81875f57c03b5682856b96984f158232a0043fb34410e6952752070314871725185f225682155d10c2c57234af7812763df0385cf6b93e238e3ae2532f64a151d03c09d7ba5601146396216f85523d381c6fc78956153d290 [2, 3, 13] = true) := chain cert_232 (by decide +kernel)
private noncomputable def cert_236 : PLift (checkIrred 236 53 6 0x630842b8450e90a70a2a4d0796a6e980c82fa23d10cf19022da5f2986d0dab30e9089a9f90789408710d3a4827ad77f4adad1c2604c140429fa615cd9b0b580e244b773bec1831f25aa1240690087b4510a4b6eac61382ad84cc3d38de113b1c52b382a4db5d8b4b415a7ce51c6a73b6712dc8c1e85c8320c22813700c113452a26d60992266e469576a1e64953e9c00508c2d84f6c645479e1a4d252524a580f356890caca8876cac1b44770232ab03db [2, 59] = true) := chain cert_234 (by decide +kernel)
private noncomputable def cert_238 : PLift (checkIrred 238 23 5 0x216989f491c61990a29540aaa9431013383005ab0146b04d8bcb640d8f4d5e6534b0332839b560a556732a479088d1a4e08a966402a31d696939d554249348b48c1c31310163de939e6a03e868b5802b51348a8fa51e65848b53d47302286c4f1595ec755e25d4851526a34d8603666625049cde454e00755514d44894a691a0e57394e3bda9abcc58d6b31d66e61e455b406044a3 [2, 7, 17] = true) := chain cert_236 (by decide +kernel)
private noncomputable def cert_240 : PLift (checkIrred 240 1301 11 0x6c7346604d67913b55b8ec23e0b57f4092885ecd8b7c292a45862cf81e441ae50441e2d5844586167e00ca6c38c12a6f87b1631d85cbfb4073a0fb99d58e48cf9cc8790238cc51404633dda9bf7e33248e277285120c598d530b41143ec7489aa689ea9fe220339536e4fc08139d5ca13d172882e4f30bb3d3535180fcbf46961006d41e14829c90b8d21a1500d4e65c85c908a5b792120cb2cd1a11f58e30c2347b8c4af24b6af0af2b18ca4998a93b03464da58f4360aa444acf16727413bd0410fcd7c4349b2e61c18843e62852d4038ac27a6084318b14d6c0b04211025d93c9de825153d15f93ec5bbd17b67493516a49b1b061c565b4e258744c59cf5c208385dcef8efc7b6fe2e97f83c47b201bfb9d38e570c7c3f92c55096a761f0b3c62b4c8381d59a8f85e232a702dc8dc3dc8a3303e5059979dc5e28f48eaf34f608a00be310c481cd226 [2, 3, 5] = true) := chain cert_238 (by decide +kernel)
private noncomputable def cert_242 : PLift (checkIrred 242 7573 13 0x32a4f3f9f3139c3679f16fc72e86753301519cad481070271178ec40359d5b6ec32216cfd0a4c4659264b48df3ba23e9f02eb547b0c193f1ba8a789a255e2af4439e292b85fd36c70c0090de2dce4ddc17a689dfae5826ce0dfd44e7e459cdf82e5da93c9a86be000d5dd4e541166ae402f14f0db0177dc41353845566f26e9330d2b0e3796d5dea5fa7c6825906d8d8f450d0d451d74b29792def0ac0d602531959eaa406788baab9416e0db1291ac8aa125ee02432678d683d84652430bb9c14957eb08962025dc7ea74776d8f92b640d6d418521622f739fb450c885732f3f886a7b7452abc1153021e6f78587bb16cc2edfadc384f4fa06e4138c75ac48238d85bd633e479e7983335740f73939ac80d4c80355bb8fd34cec4c08ee1ddfb3bf9ff3e1ed65c7b052525c50041f4f62473032eea9bd75d34032feb1ef199a975d3a5f72388c05539b3175b3f7cc01ad8556f8d86b0c15e48a984e5e949145cb204c40bd5d8ddac6b9aabbce9534f43e5e190ff05ab735cb4764651430bd49500ad644c0040178117c [2, 11] = true) := chain cert_240 (by decide +kernel)
private noncomputable def cert_244 : PLift (checkIrred 244 179 8 0x986f0e72499c710e9b189867b139261e271f2572947a0679b246a97a3362a0711a99576b819930117644832960023e49423b4a0d02022aad4b1f862008044d1f7c8473364105a2a7ab0d10a4639d1a4aaf51260b345ba0088e417b613757797c6501391e646517854792720528248f242e8f7e921b9b6d8a61719c0f3cb1816d312a7234375d630e95830d380b3e77510eab5d2e8a5f71181a3b5f0f240facaa0d5886975c08494a58703c2b7c8b68778f1d6a49220d78505b20336a865026533285a66d9d93733d302d5753b03e613f9e7fb266977e1b6a7974afb01a958dae89498d6c5f34470b5b5e2a6c26735e6b609b38a1 [2, 61] = true) := chain cert_242 (by decide +kernel)
private noncomputable def cert_246 : PLift (checkIrred 246 6323 13 0xdd0d9250223cdda62d16d54d5d88b3173f9816ded84337bb049944f7dc13cb4d586d1b37e3c72704e8e04f1e23433351d4cec84230c470c0eb55a7a43535670112b4547c467601e40cb55a00d4da322c86ab9d92a5eabc03bdd5e61328bd9b51ee629e11010ea79aebc35264c3a48f02a6b2a70d4aebc36f7a051b61da113705d6048dd6e5461b970e50cac77acedc6e9821376e29c9cc43840fb1c05d37e19b441012233fa836b4dceb479493dbf981835460dc46d511987483407cef906b23c788fde8c413100d0c60dd6303213cca6f4f240460fe48576e603794b02320af7529ae42ec8052f3bb501061ac9f81300ea1567c143b3dfa001406b4865d724731812426f193ba55d48250bd4e605e0b343ab86b4c59aa49474129bb4b15fb2ae585ab122b586829b40b31676b828a2c234586e5323cb9ee4240691ff9a8d2962c255ea4fc070886602cae13e14419e00a0ae462985093c69e0618d4c34c1470522a38e5a12a514af9bcb63b016dbb139a9c86fa9dc7cfce6192e2d67ada2006653ee363c3fe6aecd23a1087df74828 [2, 3, 41] = true) := chain cert_244 (by decide +kernel)
private noncomputable def cert_248 : PLift (checkIrred 248 3659 12 0x7231ea39529e598022902aa3c05c49a0058b0cfc45ad7894bbeca7cf519d6f55ce72ee01b2d7ac03fa5317b00488605ce2197a3f97382c1937d0663473e051b1f86b9d09885aa598536885bc90882d1b6e0381260f7722d2e110a7356bd9c71c89421a5ca8349d964a106e218a97972af3fbd8cdf79097732ee33c85d9f97958fc239c682cb6363e2b0ebb583a38a1685098fb09954c839317df1cd399dd5e728e477a6444c68d6b383d6626bbfd4fa16b970442558b14d5460544e31c4c872699a2e2300897dd333e74aae162744da84b6b9a243f20e24fb99bf34fdc490b3e0ac535e82c90bcaf55ea708b4cde9d59d4e2453d7dca72d5991ceca8df9ad7b0a2761c486929b8aa0f4e2804e507610b6062ea1360b1b8c93ad49a97a9d2dc87e3ad35c35b8c0c03e03fcbd85bf0426986c4a51a1119d48d1ef7d512079e8ef0172f84dfb7980b144225496c81321e4061ad1247010ed7fa239692bfd9d66f4ac9e5695e10ad67c190ce07dcab5b9df9f678c449 [2, 31] = true) := chain cert_246 (by decide +kernel)
private noncomputable def cert_250 : PLift (checkIrred 250 1453 11 0x371c611d0e4c13e76b947dbf58c3106600ec8f8ba7fdb9c362f4ea4b5ade960e0e099cb8f0f2822a4b8933854d45e4384387ba127fa77a981b08e53e83a2c32e672ccf8e253b1148835730a91d9ed8c53d085bc585944a8e2bb004942a66c467433375a12f46948e9af93fa84c18fd484552a22bc1aa28b462a5848b287e43f27f51cab8710fa459676d1ced3e713a0994e190e8e608779ac1b09dc843101f4409b6a88354424592c21964e566a9e839ed2f6b226bcae0473c81cd3fb38215172d0b84af46511198e9612542b1b4ac72c12cc2f5dd15ccc25842c100a3bdaae2dfd32c3a5908fdc454d8b14199a15c708d865b0d82b86691f28768e699f194c16f5e1c3ab59ce6b16ec347eca689d9ed9835002119942cea1ac2427a60d1fb9774412c29d52f616ff1591a3924199d409f1940a50f85588c251c64c16af694c396b80623d784a859aeb83fda364f511cb56f76abe93aaec [2, 5] = true) := chain cert_248 (by decide +kernel)
private noncomputable def cert_252 : PLift (checkIrred 252 1619 11 0x42c714bfd04b1a7265cccf5e12613accdc211a67a1175b4b755bbb67935d1a7c449e15f94e5c510a72cf5de987ae421d020a9f3e1d2470c2cf683b64e7c6afd4bcd494e6acc10789572c20937b7217863fd0046b5f8c15b10faddd7fd105fb10e1f031772292ab0aaa9713869e4c9eea70d9abaa94d62b6008c171902dd97038f7dbf2116ff41316be88634c1a9d2d284a6aa126bb313a21092a92d1cc1963d6acae6b7480b552114c0d195adeb1059f77b73008a7b448006f84cb91ce5925d049bc68d6f23b896e068e4ff882a4ad72c6a343569f4927fb80b1b0bc3b3364130920e6a42f7832052522f350a5e1600a74aeaf368ca82e7ba8fc401c2320c036b21b5b5a56ca6cb642d1c8c1ae1b56bed1524d6e52349aa949f4afec78854c17767b3b776a4c6c9de18a8491a8bcf5b669d8e9afc86225d2193b88ef9185be92771c2284766553a2718c4387989f1df3f6e95625bf5e064a9a0f8 [2, 3, 7] = true) := chain cert_250 (by decide +kernel)
private noncomputable def cert_254 : PLift (checkIrred 254 281 9 0xf46c1cbd9c64e2e3c99c441029e0e6776368e8fc79b4cd09c199194e22831d9000e8507104dd51075b0a213a113ccf4db84b66485a2d9c81591ac6a17408202e6912154b8d936aecb2d213b21f2df16ae1060e57414123d21240e6cf21bedd2236216de0ef2218c9c2b3342886f186bb1d437368204e025d0edd6195c3b52cbf1894888f04b0f4264b43b2da2f05a320d50070aacb88f622bcb28553305125c083a0aea67d1359cee5039c7cd700394de525d01d650668bcc74c958869f2d73e1dcd8d30b971c3161b97422e9498fdaa831c3651eee8c3b05c1c3e96c50290e268f094250c9b6df58a0508d21715228c9462b8c4470b418e60d20a9184d70526956d60bbc1529609ba48cab1d44cccbb3c450f4422498c211077380f102 [2, 127] = true) := chain cert_252 (by decide +kernel)
private noncomputable def cert_256 : PLift (checkIrred 256 23 5 0x8d404908894acb06a00f3448c134f631dd25aa40944d013074202009bcae62cf238914ab5b191dc702d01aa9311c91585696491d4711ec538f08d96c444819142a3b0ae8213505ac51b40b7c4ca491cb5b536134401b8ed89aca2b42793e062ce460a62a1586b219b5accb4386908896371e6f254af19507954b17aa254cd0f798eeb49f6b3acda1e3605909805e601e143cab00244905872489b56d20523884 [2] = true) := chain cert_254 (by decide +kernel)
private noncomputable def cert_258 : PLift (checkIrred 258 953 10 0x5ddde3cd84946c2a432856421a104dcca80d0b423ee9b012e09534ddb477c242808b848b83695dc5545f5ef99c471b3f5facc155a08b8d4623cff00d3b08b1fb25146c4d9f69826407ec8daed86a2e2b28b9086ae46015362eb81db2b5ea390028914b2a9191de327b304629c78af9c332cb3151c4a9dfc746e76f459ac821acd07c1b0e300d59db2e4967a84b9e2c0249935d33aee899184911b8a74a656ac9fecbe80c4a57826d025230430c237d6d87ab3a801664868de0689cd9e1f65c38a9da57b2c839b671049832457c9faf3be7a07de74dae5bb9d0656b3b50aba20c4908f634474dd057c8af3018bab5ee03057b868bc7879e52b033312b115925e1f577d73270c977abe08e1cb69c41186996317946d1c82a41525edb27e0570da619741d87b640846601a1c3e87ab29c8d24e2ee1144340166abc293f463a82c328104 [2, 3, 43] = true) := chain cert_256 (by decide +kernel)
private noncomputable def cert_260 : PLift (checkIrred 260 3079 12 0x920a855708d389a0c397a53e0543d944329ba2f79e2a10a74d42570287bc55a10cb6bb2e1e000568e4129074e685964e71046412450f576a5d6db11215399dbb82f225886e35a32d6a850fb6f99d2364f7a6640455ba8130a5ab07308a5289bc7d45c71d98105bfa4d6a3a290d26e16511f0baf7d541d6ac9028c510e4a92377e32754edbb0083048b278e826811d88073d7e53ff4647b14f6ad483e26368e34d8a412c4fba496672e580a4b06777684c146c3a5b1937c4017430db1f777169986d6cd6e41db1c21ad378babab28a99539d896895b1d325236498134ab351f51852417d72a13cb6023875cb22c1aeb350ac2ef4a317680e29606a8973f777a25738253ba5ea421e4581aeb48a08d4e99e4bb83876623dc26d6ad3528ca6aa59304c69bb4b88636e0394e24e03c77373b9a5c54abe028f2f90b19021d903e0329fb1810fd5ed9d48b83e570e7ab9ca437023bd43d5b461727f15076af3849fd856344ae75611b0252a604fbb3e834a2b10b6c826c6fe7205faa8b16368645473b87c58650d6c2 [2, 5, 13] = true) := chain cert_258 (by decide +kernel)
private noncomputable def cert_262 : PLift (checkIrred 262 349 9 0x1bb30694e0e21c6329600e27527464fba5486b0692d05dae6a853dce8e16803aa062354b0348c4518c415b1b28e00a12723dea332e4e06e834355dded67699e5cc901ced4aa2630dc284878b396d272a5107703031f81cac8123992583892522a768b10cb273327e7b09731c23861473ed96a303d210a56713adc32f82261c7231ba75372b3d1042f3b7116d24ae0c81523071c8a8792c20b661c298ba6452ae745340636a023c82cf1d96e3910368ed742213840da32a7c09d4369c0bc9d4c122899ebd6814548eb5a3003c9a8a9e84806762651b4470ae6ac30349ea0a0f5b88cc273785322b4c93cdc42ab930358f243b4bc44e62ac2d545ba0c487cc5391d13c2a9f1950e7b55968ee548135194f31e00e90cc978368efa0f21e392d6323666f91628dee33 [2, 131] = true) := chain cert_260 (by decide +kernel)
private noncomputable def cert_264 : PLift (checkIrred 264 2179 12 0x64981e64c0a21200d821346026a0ac10b1d51c882811a0811d83ac1db5712774b365b6a27f98360a02f20c90077263a05f355c4f75f93db6a22650492b64123dc5e414363d7810230c535d73f4594197f53d92b773e7004804dd10776471304b1980ef7a72d22255fd50f86f4334a51e57327d60e081b4732bf8491927717fb5cf1444421594516894931182117846214277da74b0e53c46796660307830803c90092321826797e12710ae35439528c7e618919f0792d940b33343741d55e62217a4af4c11ca6d928e2ae68b1b323d4247442046458081ac86c5d847958d53400303a02574544b0a844a0b810a1172b086e32e7c67b377465a49c87a07e09a6194404ae1d663e1d23993a970a75904e7642007b82eb5a01d754b83f6ce3bb56368d09420819856a8525c80737577d34ca61a34313a1e21dc80a8716ef28076000c5d42121796795a21144e675128005674277156a4f617329a27f25b64e0f868e03a4063a21c35c10b57de8754636d05883074135cb6716096f325e4434126c38715756a96bf42a3731015c8 [2, 3, 11] = true) := chain cert_262 (by decide +kernel)
private noncomputable def cert_266 : PLift (checkIrred 266 223 8 0x88d8dd885db07489d7ddc492a9c5b39572a2770458c38d702e130474b91a587da7a469bd90459acc5e8ba9b83435346d6722071b1c6d0aa95a254d0b6e7bcf7d17ad211bcc0f2b61a9481c755fc6b5be93445b7a53012cbf204179298e8a3a6c56012283763f539c03da92bebda36c7748432c501350c7b820a99dc86b34cb19a53677969bb4670d4a9421a20287a31f0d2601c18a7e074fa1684a3f171ed42ea5047d30666cd325ca95cd1b638a83414aacbb49819e30c03a432d8444c85e234222b6410ca7616f09b21cd75abf199a45d7410cbdd6b42710b9bd2c7914bd0f1c9d326f92a4014aad13d536a4b7275b8fc941d685111d2ebd53dea96f336dd7a13e9b9c99c6cc945d98 [2, 7, 19] = true) := chain cert_264 (by decide +kernel)
private noncomputable def cert_268 : PLift (checkIrred 268 373 9 0x8ab25636a21ba2bc03171aa11685aa30eb13ab2a25cc17fd1ed126501f6d690a38ae165a815b1f521b42f9b100b146522e4b1af4ea3fb3a7160c350cc4ea8657add0d660726e2c0d19241650474a18b24d1c8f258677f2615afb242bd38167815c1e6c3f15ecb33629b2da42a253216414dcf07aee3e8c47a319eaadee4a3411edab9a9b42722f46952b4ad179f42a32588a6d2aa3d4e160a416a410628ad0e47b60b0b29aec54a51da01c1851e5e4d3657a4020532f5c82aa43a56cc411085cd6578311f70e2ac59ec70385b464af91539d5710a44d9c330fb6620ce91a648774ae818a62bb1bb9a0e0aa1d0c00db5802c070b3c16964a70ccce848b6d75a54cb3316961d04dbdcf134709426d89aa7c0d143dcb0f85e651526ed07f1e4386dabbb1c4677713220b106dca02aa [2, 67] = true) := chain cert_266 (by decide +kernel)
private noncomputable def cert_270 : PLift (checkIrred 270 193 8 0x639a7983889a68c085a38817178419211e1e1b979a9f5385b411993d44bf0d113d7e107a7032121f9612659e7b9f3909ba2c206f70620e41bb86a9073d18588d20882703914735064f5d4e646f4087163facba25349f286d91b89caa43423b0f080e1f113b2795544e025c18258f620b5940b1b52e6f528f5c212b581b04be5f1f4461988e2f03929d7ca4635d4c0d0428427b5100045549028844a574aa6a5358188925024416906b12508cbe18603e24ac1f2c089b404b7e5ba353b62fb01b7f9335859d6556742825076f0e85690f27bb3a03a71f9f7d0868aa101a460f167499485d2171797778a23ebd591d4246887793bdbd081f9f37578f58045cac6e84495b629dad9da0b2a5a37a6513 [2, 3, 5] = true) := chain cert_268 (by decide +kernel)
private noncomputable def cert_272 : PLift (checkIrred 272 157 8 0x2924478a28588c874f852907426b4637714b6045262a5a3632900e74679391335a526783147d3d26242096464456548a771114147f88988e018349946d016c937730564b3c395d9a937372534e713a667d0b1241753b5a364f7960353b0b3a2288832f059978951f5a833f223d384d42612c5787951c463788749967376125271a9a623005339624999c249787756e555b36427c9a54888a6c54005724944254655014712a686b568f4d8e546f28471e7b09717d88625e0419742d73566c208c5c16563e37552b14843812511e57285a711a0a434f8262043e8c24566590788a3f625e620a0e426a2f2d381a4503626186841126412051350c1a316d28032d317283451c504727139a33224f56664976 [2, 17] = true) := chain cert_270 (by decide +kernel)
private noncomputable def cert_274 : PLift (checkIrred 274 6199 13 0x27df5de33843a64327e97d43a8802492309a606db7d54071806c701c81992912e168c40e6b8d0c542e8fc420d75ef3b0a9061aa3d8f81e3a98812c20480ca884fd12e097d10b94f2e9f70916cadd1194a9b57f81e0ff63b6a4a8ee9e6369d54138d279ee7c4f326caf40243659b6768d0d960832d1e8e2da5110ce0ce951080dedbc26bc7edaf0a0e62b782418702290dc1dc0a547999fa0cd0aa859c13c70a8be22b8bbaf93339417001f60e13924e6dab2d95810d2cc7f1cd8f3d1561e454c6a45c76aed0bbac2ac66ce48071a0863e6be440920597960878b3d9cc31b6b4d0b55de306a628e862b2ad70ae570273311dcecc391015f96a875f1bf40c25c6824b318c3a11c2b7535ab60a5f3af144b83853aaaf4359a71332f222258cb045c61d9ebc8be05c08d515d735464c988bb590703a2dfaa43021aaa73a9ebc3f14d625ca18b3c0f9e1a2337af1410098355526f8a6408821ab8eebec7a37fd356c5c4305b18d740728d9c75cd378c3297f703c5fed7938421722fdb36ecb9531e52504e784178558bb25e4a32cf5ef976d22cd5f90c50d7d134c44d352186ac0ac4c2de82b910df6a9e14f01c44fa6d748ba632454670655739a26292973c4 [2, 137] = true) := chain cert_272 (by decide +kernel)
private noncomputable def cert_276 : PLift (checkIrred 276 607 10 0x6c069875aa735d37316c165707c57b8e4ea1e8bf3242d1d837519fe32dcb739a18f94d905374fa0d8351b1b9873aa257481a369fb43538360a91bc775d5f01cd37030f71f4d40d10b604ff65829628311ee21065ec1e5831e1f3151ec7320f804c81801a875bd5dc780b892024817a44c43639390fe0561a46ddc3e8ea2cd0f5264a429a713551279623d1e6056287a54637a069547770ca33cd2028e1e230f76b63969d9a575057f58b46ce653846919a2270e07c4cc51e3d12c213312418ce35ac6a5cd0e50dd46c509010d12a4470e94b35e234b5569125e30cb9809cf16a5666826578cc90065965243a62f8a9f90c17333da9690e06ad0d0b2563659f4fc585251a96a074ba2f5f996475291b8bc7dc1b27dbd6f55c76c021edc43e09d716027e9e32b20c88c756514b0388924cf54e0af6ca0d15c7a7320d0f86a0591d7a167135cc661aa148a57bd5e2125d5609a8a4b04745777214 [2, 3, 23] = true) := chain cert_274 (by decide +kernel)
private noncomputable def cert_278 : PLift (checkIrred 278 541 10 0x2a9a51d996761a32d6141409d8506533d0080c070d9523e4f93a96381d3f35cbd141322d5f6779ae3841030df508cd47644f6e48d1a8e852ca2684904d5d564da64e95f3b4ca6999843dd412cb58681c700e72c92a826074c9403784a2a54a7a9b7828a22c09d08153004700542b138eb27d530ae022595b81146344167d8352fa0f0bd49304fd79813501cd01c002d92f5bc7343cf824d32620365bce36d93d4dd8517ce7584a6604423f5b26d449724840a815310c7590e2755c93593f3a09379d556107d3f4ed56113641045c5910298a6597e2dd8e6f4666b5a764cfb0b81e6753423c820209c650010f5243e4098413135db71e1a121dd15816448d6d0a5514d46c5f9be81a104d4c0870d95f159428127a5b8785e440d2b0b8186f08d43dbb1cd9e75d1326c11165b2741470007b3a96a2e15f1b49d33c51240886d591805922d07f868020d93b314165d881180855d006061b283cf56e9be [2, 139] = true) := chain cert_276 (by decide +kernel)
private noncomputable def cert_280 : PLift (checkIrred 280 3079 12 0x5528882af941a3ebeb8d0b341ba79e29049ebba2e49b23688537574e8433ae3693aec39f5ca228a491006a94425d26dc53e2191f684b260b490729c630f93242b0044855c57d44cba382e36e926ebc198903ba2b1e373b87347c222b469098a454133691a7acab9baa4ba6d9275502ac96e48a333331812ea9492f3ca1076ec72d4e0370b9d04a49078259a67f7c34b7a831479480cd44a47f16abc353e1611b36272527e831d63638a11e22695d1bdbd91f71854928ca81213c410beb7377c371b38e6d12690be54564a80d1d4109285be875f87c3b117d9b560b12998509f1ac0a7851070aac5d04ef4dfa98bb69ed3668ac00cb9fbe56d74a100bc06707053b8c1d29878935177a16ce6c56791d00b73b783ca77b0b389bcc0bc4db44623183ba4a3764b6b3fa65b4a7b1283ba310f76608fbaa5d88bd9fdb2d59bb7b8ea4e25705708b10419718161995beb4cba7257200132b12b63aea43514585c01a62759a0631fa5548a99ab0143a7b28aea10b12c1786a41cb4031c72564f34c53b47dc921061b813e652eb8f72a3fcb1a10d257aa1a2c9e700f7cc9a11670b2b40a17a50261 [2, 5, 7] = true) := chain cert_278 (by decide +kernel)
private noncomputable def cert_282 : PLift (checkIrred 282 1213 11 0xfb0f06e480d1935a3952b8821e31fa4d049af848e66892094420f02001cd82440c65a1b7b610dfc29b842210f21c090b2003ab4502e0c495c333e67ecc540a916680d0024482e240f3904cecc1c6841372c19cb3761fe279da9455fc6dcc82be0d23a9de94435d18c634214a8164cc323534d35802eb044f899ba3030c2588b29718ad549ea3861b0391c09c27a3ca5a9ae3ea2ed29c317ca0851d81b52adc9799384eebc59e19953e7ed8a0d0560b95440d06f32c97282f634766109e081a739d2c0930e7958a0cd958039cab9a77e44636446596260f7010734e10292ce2dedf4e6bb392c1fa2635b48ee606a881474f750bc067fac34ed48c476e7c980de80cf62552f95eaff4d1c8b20430c0242a128b29c0937476df1d7c8408b230584067e4e09f93f505ee096d0024e61641830024a4646b9277046e9e18a5350ea0af0274fe9dc7d3161ee010cabc5502afd4e37b2f6a440dc406400215b15f0020452d3321567f9db93c68ca2cd1a4e0be944b2c432630a07b82f242968a78c916e3c4442ed [2, 3, 47] = true) := chain cert_280 (by decide +kernel)
private noncomputable def cert_284 : PLift (checkIrred 284 1901 11 0x6b2e0f96387691ce8cd41786585d1c26faf86e269378d053c5c98736a942f81ea8d255711ca95848bc7a738b8e5ada2d6b7c7098e04f295970e6ad400631cd9e4f4fc669f6db703591d625abdeb16662be92c113862aa44de1dc8661a07dbf10201d3b72330dcd42c33aff133be08fabe9bea9fa9937a8fe77c727a4841ca1507f404225c2d6aced2699041807c3d44518da896ad550dc5280c0ec7a6957a131297afa30e4e44127201fb5677e542eb2b51b5e90afd9bee19f8000334b5b37ea568678f3c1cdbc8565eba693b95a6f45d3b2d5bf4f4e69234751b9e03630d6c10d90b1c1258eaf4bdc8acabce1b02c855010a3e00267e963cfbdca0d5bd822bc660d82ab25e4ded0475545ed3b8b4127b5b5e225f13b14c06c3aae707ed1601d5d62d270a44af61c3e5e55866c5f8d738d74f9335626cd9111fa9cdb59cbe1b6e8004193bafead5ef9c19cf94543e1a59dcefae336447608cfa2a04bd38720d8573b6a32b092928e16a507e7f1280f496c27788d7124292b86b32167417914e5a260f53debb90 [2, 71] = true) := chain cert_282 (by decide +kernel)
private noncomputable def cert_286 : PLift (checkIrred 286 1289 11 0xce09657e245664676633f9423cf09caa06222a9aecd8a2c515908ee129949b30cc882c996ec69bb50218a69ca11e9364db26c04e3d24a8d31c02a4810b12a63386ed86023982f49f1264310bada940b19eb6d1e33588c589b92302a704933a9531b3604b1146d044207ab90e0b14a19ca9252242019f0e4b78a822f074b59ec3ad33ef9cba0b26aa22e22ab528e5103631988c00c9cba6426e2cdf074402a49d3ca823e5e885c6060a8a588c0d4aa44cd497342203514c4424b1a94dc96316ab00a9ec2e8fdc4aac03de6f97112163a6bd0549c55a541859b302ede4e74d41d2a2d8f2586ce469d3a8089c9851dbe66bb1259ac48598e9258bb11727022f99788913918cec902ec2522540203013dad42c827cf2c045f03a11e2f562c8763e22e5ba5c22a06d956a609811208d115fd4fd32c2c0f6a2847e3026fcb9018145af3541eb2793b415154b8247476446ca1d6aa29ecc455e8c938ca2a6a9aa4c70e5e7a047ab24c5945b07ac59cbbfb5ae8d484bc275ea254a0ec03ed19384e86fc3c4f04644fe6aa7737a [2, 11, 13] = true) := chain cert_284 (by decide +kernel)
private noncomputable def cert_288 : PLift (checkIrred 288 1009 10 0xd86690e68d3066f50cc8b1d981e210a7663c5af274a6b84c82022f4530993433e1113e3eb718a9a3a982c431fd26e95f98d8dee72881dd7eb034ce40d2e1ea1e036b34d741a9c30ee61d205b57c28037582c7d482c3bae4e09b8391f51866bdd96f5f0b14d641815769ae64b54f52a37eba4ff709aae61233f3e35dd23f65de6a326951f38bd5e76c95063caf416a6b43081e5aecd8e61ec1b763a11fdd4492747e34a7795799fcaae70839a632e04a7239b6819d60a4710562ffab401cad121e30dba71b84df2e22f7bfb9e45083c5a7c4db70352b97602b2fdfda8e9909a3d45d839bd1a17ae24fcb4dd7761c31478aa06922cb2504182cf53a966e0d3b46da86b7bbb6886eb2102b47ba770a59a494d4c26a8b78c60f3a4989b63173675619a0e79380b00507fa60acaff361fdea159acd1f600edd485c3cc0ece18edef448f9debce4b3a63f7b64e09aea7dfae2dd6b215da4d57263aca7e0126117af9232a95d0245217f33a [2, 3] = true) := chain cert_286 (by decide +kernel)
private noncomputable def cert_290 : PLift (checkIrred 290 487 9 0x2d48e938b8684aa286aefb13e3d73ad9003cba73501f48c8fc6759c7c3a0641fef9dbcf6066748c150f63b81acf6b73ac1b85d264e9a5e446a312560a43eef63335cf66da959f2d11ed942d68e79f47ab9e7b062882c3922336b68e72e002cc888215ade8c159ce7e8dca363b917d5da248ca9407822f417aa688ab5a3d8ec2d163c08165aaca51a3e0aeea8a6a0cf243adb4151d618d10abe081fa9bc254fa71da1d98d49c14521c53d694339bbc31110786e657e76c716aa0bcb9acd5797a4801488b13e821d64be6f1297b139ccb7bab5d3f626033f96ac941ee73a417cb27c0a3798e3a07dd7517e50207eed5614cdd3b2f50dda0d371d5124663c0baec552c770ead5035fb360fb858ad80edc76acaacce0034694b0781db126b3410b673d815519896fc90a4a252a02e21f9da84ccea554ebc88c27c7e980e49f76b9d8d577be0ada41 [2, 5, 29] = true) := chain cert_288 (by decide +kernel)
private noncomputable def cert_292 : PLift (checkIrred 292 1759 11 0xc11c9dfc06db6618c29a105635c3c29117a94da5a4a8134010f14d25a0d0cd812bd33875fa569f26e335420c3ef7ef529d21f6926884283d1772036d50d16245206db6ae05398b1129ca498672ba3f03b1a3bd99441696fa279e29bc00cbb3ee4c2e8718bd90303c2bc82f5f24782af9f5f30cac8feeba49a9720d95fb1f6a173e2d8ff4977cd35aeabb7654b858d5ae219f0a0c29b538578b9bf4699c2c2321eb6c60ebb0f538ea2bd557cdb41a9ecacafcc84033d3b66f029f531387ad76d72be3835f2280694dd333acca0869f7204d5478839d83a176fd1ab50503b562469402b4aa193a498935730e3e0762a428c3e31a3248d2ef516f7630a78ae659ccc5ae6489ce57e83ba20c6dbbcc8c560d40b943c68481e16558c392b13c3ba312e095a5526a22f12dcab05d17b250502cfd645e28051216160569d0275a07305d6669e2992f976b14cd84320c92a624cc65cedf836839760dfc006fd986396148d46ce2fb6174a465a9894d675bc63ead8a0c85c5d05410e958fde4b1e60caa6be90cbbf3a06998d2335e4773e4a04c95bb [2, 73] = true) := chain cert_290 (by decide +kernel)
private noncomputable def cert_294 : PLift (checkIrred 294 2381 12 0x3f560c93253648012b18518702b4fd4857ae0d38895a25de7f12067e013b44629e5c90456f507c3e97e50d84715491da77032b6661572981d854846f24a4ff4f214054f51970e7573a34702366e94065335c15180a49077dc4f212e8592af7b717f07b09163a4ac66590b03542894a93887951856c8061860756c15f019962863774d80554e6f03ff4e16a88786558fd79c3c20f713061a2b33d60d389118c5585fc8cb8b001338b2922e823a43d1923c01d443e7ab2296ad7eb35f8931113c928e86304639b5d885c3846df06b93f8a602909c8d559986400941964b1566621795177f25a55c95b47d176976849f0e130830d4b624179c25c3828a06338386341d679d3bc85e8704d70470960c404c72e14137e0b10c05ed68c5a10656240d88a94595fa8500868a50c67a00b00847e940e53c3854437100892340ba1306c893f2f576d2280a32e87e57c224d6cd4a80ba5896067828e93d38330084121368ba06c6086bc75162971455f24f0a26825c830c7702d894a24908e4454bb64347475848435a18c5fa19578c4943460d93b00c74c73321bd5268378268720a55c620207b60b0385f33a669e7b140032d2455131073314800ef8d7 [2, 3, 7] = true) := chain cert_292 (by decide +kernel)
private noncomputable def cert_296 : PLift (checkIrred 296 467 9 0x436b05a24c120da342060d8f05659e8461361e021a8e15ca28169219b8d9587555e59667268dc4c9905ac756a034aac861392c766a9059d3ece7c0c5c8455e908241ac4c7399ba4353719be97da23488f9e81b78e984de3b8729a3317a2826b35296ce3064d34970846dc92d12f1e294152668630c6cbdd2e42c2e664460c4cf76c397f00d49cfa96f5832e6590e221e65a7181087ea9618550ea2b7b191c112660b3a12c70bd451f58d37a5091c4be98e48850d065aef269622d742426453ead1170f407a268a304e2317e18a642b9788cfd9898c04bda689ac1e16d9a1cb07a1a445169ab7e574217a5694304b5e7216620321ac12217867067bc514baadc811d448817a536ca9eae92f309168083ee5cb337580a3d129e6d44228670303984c9200edb9c9f5b6bf92158a822c0be8f6eb7302cce5e020b282e6175940c353ce0cdcebc250970466a9c2d120 [2, 37] = true) := chain cert_294 (by decide +kernel)
private noncomputable def cert_298 : PLift (checkIrred 298 593 10 0x2a00e815e3158325d833460eb0e62d4f0d43087c40e4665d7600ca78d0f42940e3a9f15992c24a0a32d6a2007a461d3389ea3e63d8384c484c17b9d47092564c894092d6651e6cce86149b075dd6685b8b80404a070b2345edf957484226215ac271ac7d0d21100489781ee1f1a751e1409a256ccb86398b7451b47569828026f83b8381d8948013213411ef504b53c44a3a8d979dd81b5254897e504878dcd8284f91ecef5a0bc3f53f214bb0a19c8ddc514c06924d753c356fd63015e8804605a5b8766203ac1f7458963459845b67b0cc1094a26088379ae1edf0794eb81cdd1c85b1e89d360b2424911b2477de2d49ca378d7d0a8dc67cb76319b38de752c3b1e5f35583a25a076c61b140dd851fe60532611ff8353a0f88752602158183d55916d27219be56c833020a478a77eccc40d788a1aa105223682831d294707d7be1e5f4786041524dc82281d6a58d4ecea7da037e4af3e4216e5fa64c8a0d59f0a4756e40a5d9375b8cb61d125c0ad8a0d216640 [2, 149] = true) := chain cert_296 (by decide +kernel)
private noncomputable def cert_300 : PLift (checkIrred 300 73 7 0x2c498ac6ab1db24c503a58861e8f5ccc5891000bad4a096900311c9a24f859a7d18f020a48998068e22f4c5c51b28d623d6e91a1212fdf2d5efd58a68ee1a9588979b10ea03f3a7cb2c8c5c90a7a1a1a92868c1856b058c4ef4384765878e1cb42487885dc48b0099342f9d1506b210211212ad5e9c2924f18b365829d9b5a34099710c51a64b863f4eb8e04880d3a04a4dd3742ea2160801c2c8e81f47806d905900d6251818a005eb4c347a29dbf16f0dbc34a6026728400f74dcc968cb509080c5734501dd052065cc54ed902e8ecde1c2a4df0a8a10db07a09429081038306b861904811286005b1d2c421a95034e0d3ec5cc27684a31281cbb98309b2052c1c0d84f0e82 [2, 3, 5] = true) := chain cert_298 (by decide +kernel)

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
    Valid m (2 * q) r1 ∧ ∀ i, lane r1 i % q = lane c i % q) := chain cert_300 (by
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
  obtain ⟨⟨⟨⟨⟨⟨hn2, hn400⟩, hq_prime_b⟩, hq16⟩, hq_bound⟩, hpfs_all⟩, hstrip⟩ := hmeta
  have hq_prime : q.Prime := isPrimeBool_sound hq_prime_b
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq2 : 2 ≤ q := hq_prime.two_le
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

private noncomputable def block_0 : PLift (∀ n : Nat, 2 ≤ n → n ≤ 20 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain irred_of_check_cert (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, irred_of_check (by decide +kernel) cert_2.down⟩
  · exact ⟨5, irred_of_check (by decide +kernel) cert_4.down⟩
  · exact ⟨59, irred_of_check (by decide +kernel) cert_6.down⟩
  · exact ⟨43, irred_of_check (by decide +kernel) cert_8.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_10.down⟩
  · exact ⟨67, irred_of_check (by decide +kernel) cert_12.down⟩
  · exact ⟨5, irred_of_check (by decide +kernel) cert_14.down⟩
  · exact ⟨109, irred_of_check (by decide +kernel) cert_16.down⟩
  · exact ⟨157, irred_of_check (by decide +kernel) cert_18.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_20.down⟩
)

private noncomputable def block_1 : PLift (∀ n : Nat, 22 ≤ n → n ≤ 40 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_0 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 22 ∨ n = 24 ∨ n = 26 ∨ n = 28 ∨ n = 30 ∨ n = 32 ∨ n = 34 ∨ n = 36 ∨ n = 38 ∨ n = 40 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨71, irred_of_check (by decide +kernel) cert_22.down⟩
  · exact ⟨5, irred_of_check (by decide +kernel) cert_24.down⟩
  · exact ⟨293, irred_of_check (by decide +kernel) cert_26.down⟩
  · exact ⟨47, irred_of_check (by decide +kernel) cert_28.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_30.down⟩
  · exact ⟨79, irred_of_check (by decide +kernel) cert_32.down⟩
  · exact ⟨313, irred_of_check (by decide +kernel) cert_34.down⟩
  · exact ⟨41, irred_of_check (by decide +kernel) cert_36.down⟩
  · exact ⟨151, irred_of_check (by decide +kernel) cert_38.down⟩
  · exact ⟨397, irred_of_check (by decide +kernel) cert_40.down⟩
)

private noncomputable def block_2 : PLift (∀ n : Nat, 42 ≤ n → n ≤ 60 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_1 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 42 ∨ n = 44 ∨ n = 46 ∨ n = 48 ∨ n = 50 ∨ n = 52 ∨ n = 54 ∨ n = 56 ∨ n = 58 ∨ n = 60 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, irred_of_check (by decide +kernel) cert_42.down⟩
  · exact ⟨83, irred_of_check (by decide +kernel) cert_44.down⟩
  · exact ⟨179, irred_of_check (by decide +kernel) cert_46.down⟩
  · exact ⟨283, irred_of_check (by decide +kernel) cert_48.down⟩
  · exact ⟨67, irred_of_check (by decide +kernel) cert_50.down⟩
  · exact ⟨11, irred_of_check (by decide +kernel) cert_52.down⟩
  · exact ⟨43, irred_of_check (by decide +kernel) cert_54.down⟩
  · exact ⟨557, irred_of_check (by decide +kernel) cert_56.down⟩
  · exact ⟨73, irred_of_check (by decide +kernel) cert_58.down⟩
  · exact ⟨127, irred_of_check (by decide +kernel) cert_60.down⟩
)

private noncomputable def block_3 : PLift (∀ n : Nat, 62 ≤ n → n ≤ 80 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_2 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 62 ∨ n = 64 ∨ n = 66 ∨ n = 68 ∨ n = 70 ∨ n = 72 ∨ n = 74 ∨ n = 76 ∨ n = 78 ∨ n = 80 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨61, irred_of_check (by decide +kernel) cert_62.down⟩
  · exact ⟨43, irred_of_check (by decide +kernel) cert_64.down⟩
  · exact ⟨1783, irred_of_check (by decide +kernel) cert_66.down⟩
  · exact ⟨23, irred_of_check (by decide +kernel) cert_68.down⟩
  · exact ⟨83, irred_of_check (by decide +kernel) cert_70.down⟩
  · exact ⟨103, irred_of_check (by decide +kernel) cert_72.down⟩
  · exact ⟨19, irred_of_check (by decide +kernel) cert_74.down⟩
  · exact ⟨23, irred_of_check (by decide +kernel) cert_76.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_78.down⟩
  · exact ⟨1567, irred_of_check (by decide +kernel) cert_80.down⟩
)

private noncomputable def block_4 : PLift (∀ n : Nat, 82 ≤ n → n ≤ 100 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_3 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 82 ∨ n = 84 ∨ n = 86 ∨ n = 88 ∨ n = 90 ∨ n = 92 ∨ n = 94 ∨ n = 96 ∨ n = 98 ∨ n = 100 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨67, irred_of_check (by decide +kernel) cert_82.down⟩
  · exact ⟨229, irred_of_check (by decide +kernel) cert_84.down⟩
  · exact ⟨457, irred_of_check (by decide +kernel) cert_86.down⟩
  · exact ⟨2087, irred_of_check (by decide +kernel) cert_88.down⟩
  · exact ⟨337, irred_of_check (by decide +kernel) cert_90.down⟩
  · exact ⟨521, irred_of_check (by decide +kernel) cert_92.down⟩
  · exact ⟨419, irred_of_check (by decide +kernel) cert_94.down⟩
  · exact ⟨2579, irred_of_check (by decide +kernel) cert_96.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_98.down⟩
  · exact ⟨263, irred_of_check (by decide +kernel) cert_100.down⟩
)

private noncomputable def block_5 : PLift (∀ n : Nat, 102 ≤ n → n ≤ 120 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_4 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 102 ∨ n = 104 ∨ n = 106 ∨ n = 108 ∨ n = 110 ∨ n = 112 ∨ n = 114 ∨ n = 116 ∨ n = 118 ∨ n = 120 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨683, irred_of_check (by decide +kernel) cert_102.down⟩
  · exact ⟨197, irred_of_check (by decide +kernel) cert_104.down⟩
  · exact ⟨271, irred_of_check (by decide +kernel) cert_106.down⟩
  · exact ⟨79, irred_of_check (by decide +kernel) cert_108.down⟩
  · exact ⟨331, irred_of_check (by decide +kernel) cert_110.down⟩
  · exact ⟨677, irred_of_check (by decide +kernel) cert_112.down⟩
  · exact ⟨149, irred_of_check (by decide +kernel) cert_114.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_116.down⟩
  · exact ⟨67, irred_of_check (by decide +kernel) cert_118.down⟩
  · exact ⟨619, irred_of_check (by decide +kernel) cert_120.down⟩
)

private noncomputable def block_6 : PLift (∀ n : Nat, 122 ≤ n → n ≤ 140 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_5 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 122 ∨ n = 124 ∨ n = 126 ∨ n = 128 ∨ n = 130 ∨ n = 132 ∨ n = 134 ∨ n = 136 ∨ n = 138 ∨ n = 140 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨151, irred_of_check (by decide +kernel) cert_122.down⟩
  · exact ⟨1657, irred_of_check (by decide +kernel) cert_124.down⟩
  · exact ⟨211, irred_of_check (by decide +kernel) cert_126.down⟩
  · exact ⟨19, irred_of_check (by decide +kernel) cert_128.down⟩
  · exact ⟨967, irred_of_check (by decide +kernel) cert_130.down⟩
  · exact ⟨5861, irred_of_check (by decide +kernel) cert_132.down⟩
  · exact ⟨211, irred_of_check (by decide +kernel) cert_134.down⟩
  · exact ⟨151, irred_of_check (by decide +kernel) cert_136.down⟩
  · exact ⟨853, irred_of_check (by decide +kernel) cert_138.down⟩
  · exact ⟨223, irred_of_check (by decide +kernel) cert_140.down⟩
)

private noncomputable def block_7 : PLift (∀ n : Nat, 142 ≤ n → n ≤ 160 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_6 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 142 ∨ n = 144 ∨ n = 146 ∨ n = 148 ∨ n = 150 ∨ n = 152 ∨ n = 154 ∨ n = 156 ∨ n = 158 ∨ n = 160 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2339, irred_of_check (by decide +kernel) cert_142.down⟩
  · exact ⟨1109, irred_of_check (by decide +kernel) cert_144.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_146.down⟩
  · exact ⟨2903, irred_of_check (by decide +kernel) cert_148.down⟩
  · exact ⟨241, irred_of_check (by decide +kernel) cert_150.down⟩
  · exact ⟨227, irred_of_check (by decide +kernel) cert_152.down⟩
  · exact ⟨857, irred_of_check (by decide +kernel) cert_154.down⟩
  · exact ⟨1429, irred_of_check (by decide +kernel) cert_156.down⟩
  · exact ⟨1453, irred_of_check (by decide +kernel) cert_158.down⟩
  · exact ⟨727, irred_of_check (by decide +kernel) cert_160.down⟩
)

private noncomputable def block_8 : PLift (∀ n : Nat, 162 ≤ n → n ≤ 180 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_7 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 162 ∨ n = 164 ∨ n = 166 ∨ n = 168 ∨ n = 170 ∨ n = 172 ∨ n = 174 ∨ n = 176 ∨ n = 178 ∨ n = 180 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1867, irred_of_check (by decide +kernel) cert_162.down⟩
  · exact ⟨1493, irred_of_check (by decide +kernel) cert_164.down⟩
  · exact ⟨719, irred_of_check (by decide +kernel) cert_166.down⟩
  · exact ⟨1423, irred_of_check (by decide +kernel) cert_168.down⟩
  · exact ⟨127, irred_of_check (by decide +kernel) cert_170.down⟩
  · exact ⟨691, irred_of_check (by decide +kernel) cert_172.down⟩
  · exact ⟨1019, irred_of_check (by decide +kernel) cert_174.down⟩
  · exact ⟨421, irred_of_check (by decide +kernel) cert_176.down⟩
  · exact ⟨1051, irred_of_check (by decide +kernel) cert_178.down⟩
  · exact ⟨359, irred_of_check (by decide +kernel) cert_180.down⟩
)

private noncomputable def block_9 : PLift (∀ n : Nat, 182 ≤ n → n ≤ 200 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_8 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 182 ∨ n = 184 ∨ n = 186 ∨ n = 188 ∨ n = 190 ∨ n = 192 ∨ n = 194 ∨ n = 196 ∨ n = 198 ∨ n = 200 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨277, irred_of_check (by decide +kernel) cert_182.down⟩
  · exact ⟨1123, irred_of_check (by decide +kernel) cert_184.down⟩
  · exact ⟨919, irred_of_check (by decide +kernel) cert_186.down⟩
  · exact ⟨2063, irred_of_check (by decide +kernel) cert_188.down⟩
  · exact ⟨2393, irred_of_check (by decide +kernel) cert_190.down⟩
  · exact ⟨2797, irred_of_check (by decide +kernel) cert_192.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_194.down⟩
  · exact ⟨1667, irred_of_check (by decide +kernel) cert_196.down⟩
  · exact ⟨1123, irred_of_check (by decide +kernel) cert_198.down⟩
  · exact ⟨619, irred_of_check (by decide +kernel) cert_200.down⟩
)

private noncomputable def block_10 : PLift (∀ n : Nat, 202 ≤ n → n ≤ 220 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_9 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 202 ∨ n = 204 ∨ n = 206 ∨ n = 208 ∨ n = 210 ∨ n = 212 ∨ n = 214 ∨ n = 216 ∨ n = 218 ∨ n = 220 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3343, irred_of_check (by decide +kernel) cert_202.down⟩
  · exact ⟨487, irred_of_check (by decide +kernel) cert_204.down⟩
  · exact ⟨19, irred_of_check (by decide +kernel) cert_206.down⟩
  · exact ⟨4451, irred_of_check (by decide +kernel) cert_208.down⟩
  · exact ⟨601, irred_of_check (by decide +kernel) cert_210.down⟩
  · exact ⟨1427, irred_of_check (by decide +kernel) cert_212.down⟩
  · exact ⟨53, irred_of_check (by decide +kernel) cert_214.down⟩
  · exact ⟨251, irred_of_check (by decide +kernel) cert_216.down⟩
  · exact ⟨811, irred_of_check (by decide +kernel) cert_218.down⟩
  · exact ⟨263, irred_of_check (by decide +kernel) cert_220.down⟩
)

private noncomputable def block_11 : PLift (∀ n : Nat, 222 ≤ n → n ≤ 240 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_10 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 222 ∨ n = 224 ∨ n = 226 ∨ n = 228 ∨ n = 230 ∨ n = 232 ∨ n = 234 ∨ n = 236 ∨ n = 238 ∨ n = 240 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1249, irred_of_check (by decide +kernel) cert_222.down⟩
  · exact ⟨661, irred_of_check (by decide +kernel) cert_224.down⟩
  · exact ⟨727, irred_of_check (by decide +kernel) cert_226.down⟩
  · exact ⟨1109, irred_of_check (by decide +kernel) cert_228.down⟩
  · exact ⟨461, irred_of_check (by decide +kernel) cert_230.down⟩
  · exact ⟨101, irred_of_check (by decide +kernel) cert_232.down⟩
  · exact ⟨2087, irred_of_check (by decide +kernel) cert_234.down⟩
  · exact ⟨53, irred_of_check (by decide +kernel) cert_236.down⟩
  · exact ⟨23, irred_of_check (by decide +kernel) cert_238.down⟩
  · exact ⟨1301, irred_of_check (by decide +kernel) cert_240.down⟩
)

private noncomputable def block_12 : PLift (∀ n : Nat, 242 ≤ n → n ≤ 260 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_11 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 242 ∨ n = 244 ∨ n = 246 ∨ n = 248 ∨ n = 250 ∨ n = 252 ∨ n = 254 ∨ n = 256 ∨ n = 258 ∨ n = 260 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7573, irred_of_check (by decide +kernel) cert_242.down⟩
  · exact ⟨179, irred_of_check (by decide +kernel) cert_244.down⟩
  · exact ⟨6323, irred_of_check (by decide +kernel) cert_246.down⟩
  · exact ⟨3659, irred_of_check (by decide +kernel) cert_248.down⟩
  · exact ⟨1453, irred_of_check (by decide +kernel) cert_250.down⟩
  · exact ⟨1619, irred_of_check (by decide +kernel) cert_252.down⟩
  · exact ⟨281, irred_of_check (by decide +kernel) cert_254.down⟩
  · exact ⟨23, irred_of_check (by decide +kernel) cert_256.down⟩
  · exact ⟨953, irred_of_check (by decide +kernel) cert_258.down⟩
  · exact ⟨3079, irred_of_check (by decide +kernel) cert_260.down⟩
)

private noncomputable def block_13 : PLift (∀ n : Nat, 262 ≤ n → n ≤ 280 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_12 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 262 ∨ n = 264 ∨ n = 266 ∨ n = 268 ∨ n = 270 ∨ n = 272 ∨ n = 274 ∨ n = 276 ∨ n = 278 ∨ n = 280 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨349, irred_of_check (by decide +kernel) cert_262.down⟩
  · exact ⟨2179, irred_of_check (by decide +kernel) cert_264.down⟩
  · exact ⟨223, irred_of_check (by decide +kernel) cert_266.down⟩
  · exact ⟨373, irred_of_check (by decide +kernel) cert_268.down⟩
  · exact ⟨193, irred_of_check (by decide +kernel) cert_270.down⟩
  · exact ⟨157, irred_of_check (by decide +kernel) cert_272.down⟩
  · exact ⟨6199, irred_of_check (by decide +kernel) cert_274.down⟩
  · exact ⟨607, irred_of_check (by decide +kernel) cert_276.down⟩
  · exact ⟨541, irred_of_check (by decide +kernel) cert_278.down⟩
  · exact ⟨3079, irred_of_check (by decide +kernel) cert_280.down⟩
)

private noncomputable def block_14 : PLift (∀ n : Nat, 282 ≤ n → n ≤ 300 → Even n →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_13 (by
  intro n hlo hhi ⟨k, hk⟩
  have hcases : n = 282 ∨ n = 284 ∨ n = 286 ∨ n = 288 ∨ n = 290 ∨ n = 292 ∨ n = 294 ∨ n = 296 ∨ n = 298 ∨ n = 300 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1213, irred_of_check (by decide +kernel) cert_282.down⟩
  · exact ⟨1901, irred_of_check (by decide +kernel) cert_284.down⟩
  · exact ⟨1289, irred_of_check (by decide +kernel) cert_286.down⟩
  · exact ⟨1009, irred_of_check (by decide +kernel) cert_288.down⟩
  · exact ⟨487, irred_of_check (by decide +kernel) cert_290.down⟩
  · exact ⟨1759, irred_of_check (by decide +kernel) cert_292.down⟩
  · exact ⟨2381, irred_of_check (by decide +kernel) cert_294.down⟩
  · exact ⟨467, irred_of_check (by decide +kernel) cert_296.down⟩
  · exact ⟨593, irred_of_check (by decide +kernel) cert_298.down⟩
  · exact ⟨73, irred_of_check (by decide +kernel) cert_300.down⟩
)

end A224480Cert

theorem OMA.solution : OMA.R_oeis_a224480_R2_H1_R1.H1 := by
  intro n hn1 hn301 heven
  rcases heven with ⟨k, hk⟩
  have heven : Even n := ⟨k, hk⟩
  by_cases h_160 : n ≤ 160
  ·
    by_cases h_80 : n ≤ 80
    ·
      by_cases h_40 : n ≤ 40
      ·
        by_cases h_20 : n ≤ 20
        ·
          exact A224480Cert.block_0.down n (by omega) (by omega) heven
        ·
          exact A224480Cert.block_1.down n (by omega) (by omega) heven
      ·
        by_cases h_60 : n ≤ 60
        ·
          exact A224480Cert.block_2.down n (by omega) (by omega) heven
        ·
          exact A224480Cert.block_3.down n (by omega) (by omega) heven
    ·
      by_cases h_120 : n ≤ 120
      ·
        by_cases h_100 : n ≤ 100
        ·
          exact A224480Cert.block_4.down n (by omega) (by omega) heven
        ·
          exact A224480Cert.block_5.down n (by omega) (by omega) heven
      ·
        by_cases h_140 : n ≤ 140
        ·
          exact A224480Cert.block_6.down n (by omega) (by omega) heven
        ·
          exact A224480Cert.block_7.down n (by omega) (by omega) heven
  ·
    by_cases h_240 : n ≤ 240
    ·
      by_cases h_200 : n ≤ 200
      ·
        by_cases h_180 : n ≤ 180
        ·
          exact A224480Cert.block_8.down n (by omega) (by omega) heven
        ·
          exact A224480Cert.block_9.down n (by omega) (by omega) heven
      ·
        by_cases h_220 : n ≤ 220
        ·
          exact A224480Cert.block_10.down n (by omega) (by omega) heven
        ·
          exact A224480Cert.block_11.down n (by omega) (by omega) heven
    ·
      by_cases h_280 : n ≤ 280
      ·
        by_cases h_260 : n ≤ 260
        ·
          exact A224480Cert.block_12.down n (by omega) (by omega) heven
        ·
          exact A224480Cert.block_13.down n (by omega) (by omega) heven
      ·
        exact A224480Cert.block_14.down n (by omega) (by omega) heven
