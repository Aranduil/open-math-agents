import OMAReductions.R_OeisA217703_conjecture_1_R1_H2_R1_H1_R1

-- Step OeisA217703.conjecture_1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA217703.conjecture_1.R1.H2.R1.H1.R1
-- Source: proofs/oeis-a224480.R1.H2.R1.H1.lean (PR #370502, @justinehler)
-- Source: proofs/OeisA217703.conjecture_1.R1.H1.lean (PR #41029, @Genbox)
-- Credit: @huurou, @justinehler, @Genbox

open Polynomial

namespace A217703Cert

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

def mkOnes (k : Nat) : Nat := ((1 <<< (64 * k)) - 1) / (B - 1)

def swarModLazy (q mu mask25 c : Nat) : Nat :=
  force (Nat.land ((c * mu) >>> 39) mask25) fun quo =>
  c - q * quo

def swarModExact (q mu mask25 ones hqOnes c : Nat) : Nat :=
  force (Nat.land ((c * mu) >>> 39) mask25) fun quo =>
  force (c - q * quo) fun r1 =>
  r1 - q * Nat.land ((r1 + hqOnes) >>> 39) ones

def buildSInner (q mu mask25N1 onesN1 hqOnesN1 : Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat)
  | 0, rem, k, a, b => (rem, k, a, b)
  | cnt + 1, rem, k, a, b =>
    match rem with
    | 0 => (0, k, a, b)
    | rem' + 1 =>
      let m := k + 1
      let c1 := (2 * m * (m + 1)) % q
      let mm := (m * m) % q
      let c2 := (q - (mm * mm) % q) % q
      force ((b <<< 64) + c1 * b + c2 * a) fun raw =>
      force (swarModExact q mu mask25N1 onesN1 hqOnesN1 raw) fun nxt =>
      buildSInner q mu mask25N1 onesN1 hqOnesN1 cnt rem' (k + 1) b nxt

def buildSOuter (q mu mask25N1 onesN1 hqOnesN1 : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, b => b
  | outer + 1, rem, k, a, b =>
    if rem == 0 then b
    else
      match buildSInner q mu mask25N1 onesN1 hqOnesN1 20 rem k a b with
      | (rem', k', a', b') =>
        force a' fun a'' =>
        force b' fun b'' =>
        buildSOuter q mu mask25N1 onesN1 hqOnesN1 outer rem' k' a'' b''

def buildF (n q mu : Nat) : Nat :=
  let onesN1 := mkOnes (n + 1)
  let mask25N1 := (Q25 - 1) * onesN1
  let hqOnesN1 := (H - q) * onesN1
  buildSOuter q mu mask25N1 onesN1 hqOnesN1 20 (n - 1) 0 1 B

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
  let F := buildF n q mu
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
  (100 < n) && (n ≤ 250) && isPrimeBool q && (q < 16384) &&
  pfs.all (fun r => isPrimeBool r && n % r == 0) && (stripAll pfs n == 1)

private noncomputable def cert_101 : PLift (checkIrred 101 2671 12 0xf110198607d02805b349a231789a737454826299585110e9bd9ff3905fd86e49e57e713a1a9e554131101418070057196531b5693881fe2c26ae8ea96c03a1f611e40787b0415965c52059e976c03a89e7b01c43724db7bc4242723b026c916a4298e11391611b99da4c4b36784c653a0874280e07260950384b33fb2e573b69d04039167221d4721560be89c47d31a69327767110e830 [101] = true) := ⟨by decide +kernel⟩
private noncomputable def cert_102 : PLift (checkIrred 102 569 10 0x425a60299136611310512a59a6a61d84de6355210b87b60211365117dc752e41102c5719a2e454ef6f94e77cdc254023595f249c08b9e41e937708f96f8cb4745a790e94fce149c36405431e81c72473125256402519e021b82f1746f48622505e58a9470498d5a5f82912b4a49101d0e3a9c955d024bd8b008ae84031665d8 [2, 3, 17] = true) := chain cert_101 (by decide +kernel)
private noncomputable def cert_103 : PLift (checkIrred 103 1129 11 0x948ae921228dd86f3e466a90e0b9f22489ecef85e141188204495da740d42a06384fd66b4d496822019d656ab05991e20d0bb124c60043124152bd5feb421a13a0c10a13a19743c6cc782b677e3dd332fc3022ba2b20d7e674a1d0a70f827c5d41b37cfe127b84196c395e36261acb48536a40e95c3626e27242901b6d3f2931ed2d767089417bfe824be5b899b [103] = true) := chain cert_102 (by decide +kernel)
private noncomputable def cert_104 : PLift (checkIrred 104 1013 10 0xee57ed179d1cfa3bb922db9751d93085bbbfc5ca7c9c98b32b2a98470615271b85265330145ab70bbd3a9bc86109c8a9f3d9f72f954d49d3cdc845fbc3c980368ee69273eeac09c2c040411a3f31b5f7969e3ac7d498db5a05f4c38626b2995fd4353be22d79c53a84321a4b2e15548013adfa16bb308a9b510b4ac0d910d360f9ee [2, 13] = true) := chain cert_103 (by decide +kernel)
private noncomputable def cert_105 : PLift (checkIrred 105 709 10 0xa9a709e675244e8ae8551ca9c465b4b82c5419ca477469f942036f4bf1694b5e67a1cdd27856c27c0a549f9aec4963c4d762a347e853440c6f0fc99aba6dc1237e0f8f67764dae8bd697220317417a90dc88def95e62a5e87aa9112520c772287414931988a169f95e8833c6f3498f5e9985cd0b0310c11a57534078ed0c558dba21c5 [3, 5, 7] = true) := chain cert_104 (by decide +kernel)
private noncomputable def cert_106 : PLift (checkIrred 106 1013 10 0xefee096a0773a8a68cfab6ec634da6762402efdb7f1077db63985bf74484a75d3f1ee759443d7dfbc204a53857085976880a04e28704a5e5f36596de8592f440b6984efd72160e84a4d3874ea4289af176f73e18b6024faecb533a190bff7643d4f8ecd17831512a51a89e761264bfafef50d7465f63882379fc027e23fbb146307fe0d16 [2, 53] = true) := chain cert_105 (by decide +kernel)
private noncomputable def cert_107 : PLift (checkIrred 107 379 9 0x3c2e3456e9752d28a705d62bc61bb6e68e969583ca787d922ca25457557531710d2c476ec89e8d692cd0d66436b4ea266910b26b192795d4c848d8ec8cb1ac972760f3853d89163386d7eec8e03004ce8d9f0d601494ac3f0b4313e26af4735d0e00b4574c2106d9a9353580cf2ac894b0d86c9443282887e [107] = true) := chain cert_106 (by decide +kernel)
private noncomputable def cert_108 : PLift (checkIrred 108 433 9 0x2eae4fc78092d21520cca947e3e2add7329521e8c1a8b17af4ab88c7e5984d30ddaceb1cb5a79bac31dea18177cc6b49143c2041a006034f93c838db762548942c616e1336730f5db4d82a8b4a8bcda61f1a239fc42368ed9e8837b421c56542d66e9b24044af3628b7b2b92b662cdf97060d4816dd1c158b07 [2, 3] = true) := chain cert_107 (by decide +kernel)
private noncomputable def cert_109 : PLift (checkIrred 109 401 9 0x1563bb7528e0610b83a1b57df62f42b8a18750879dfda53dc430d905c533b90f2c0c1d0734c4b34ca89f27ccd2477c10147a7fa5e0a78882889d5c6f25389fb5015a22fd5d242706c2282b509b896116afe84b7b5900b6c7958bb1397d0e283478634f095c3cbd936db52f154b107c58258166dae40f03413de147 [109] = true) := chain cert_108 (by decide +kernel)
private noncomputable def cert_110 : PLift (checkIrred 110 523 10 0x1388d30dae6bc5b0fd76540be57d99568e22e910609c45983906c0e2c05c4008e3ea021a1034adcf341040a1a91acfa674377f99c219b60e44e2acc2035f1215a00c9bd699e03b11b038f01584b3c4a96d1b16157d279011055a2e5256fd613951766118549ae731fa2cca46c430669b41f4256a579129653d0f27304722d38651eb4119e4a41c281bb [2, 5, 11] = true) := chain cert_109 (by decide +kernel)
private noncomputable def cert_111 : PLift (checkIrred 111 1229 11 0x5b6234b57a8820eacaf0422adb14038667ba06c70992984d14505280e03644c22c8e141bcf31c98c0880c5e8279471d71c8c362233f348c8a1c1989230c9550df6a8a1c9d19a8930c87e2320ac3d50ca9c0bd1998f33c52affa43ae50ca80881b381f8ec8190ad236691291e513b2e5573023e44452e4405c8e8d981ea76322d733ab7c057621bb82302b926c0a8d4d7d3fa2f1431be38b38 [3, 37] = true) := chain cert_110 (by decide +kernel)
private noncomputable def cert_112 : PLift (checkIrred 112 647 10 0x2663612d140008724c62809a229c506de83925450a8927144b8fd447ac0518a182695f22db73e9a4044a54b4698f82208e5a0f5c58b23e122034f049a06837aa1f490a48e64f9e455698ad63d51635993498b1380d85565248b54198f879fc23250885f02086c2a016388362cc825dde91e91883c8c34c951ce4a8f05c86224001690251218636851fe89d2d [2, 7] = true) := chain cert_111 (by decide +kernel)
private noncomputable def cert_113 : PLift (checkIrred 113 191 8 0x903e034f79b4989eaab50f9b7da08d080416643d5d6d9899440f9c50405a4630058dad9d12002b4e562c6eba50a9181d90990717967e71862024390c416f5279407f87b0906b594d761d3c29ad9b541c953b82a75e74556b3b7d5951b34e11938179007436a13829549794952d5f8a0855 [113] = true) := chain cert_112 (by decide +kernel)
private noncomputable def cert_114 : PLift (checkIrred 114 1069 11 0x938763062b0031d1114cb09e8bc17a4d122a7725081993bf4216be16f82c1d45509cbc263c610e327d43061c6d275040ba40a0b211a048203ae559094d90c124a5e4480e666e489f7a1445a3c1fbc114fa350539cd0ac5d8efb5161c339841cf1fb0451540024e7496127977c9c829b2c2ded14949370ce1019825f207020d78da5e8151b60e92a8eac379f358e1907a13706a57d60b1c7f0ee83038b [2, 3, 19] = true) := chain cert_113 (by decide +kernel)
private noncomputable def cert_115 : PLift (checkIrred 115 577 10 0x410e619275280bc82046032157c249bb56428374fe82c4a2a51d01415521a48d64013dc55686c39c1d475585091b825a0902037259b688ef054662e5f1338ef20831040375543b6f58a7d63b54c315d02f739a9561234344a545938e0c058e0054403411fb7cd246348f5215b76dc505c211e22a685bd689db600125ba1c7fc63871de4493f0d4be7c4e518c2e075ae [5, 23] = true) := chain cert_114 (by decide +kernel)
private noncomputable def cert_116 : PLift (checkIrred 116 907 10 0xb5ddc9f85a24781804ebcb50f97c38c2af40fe67b20a7472cc04d9d37ef08036e6332a00dab8940c2043e6b77839cdea920c62e99771b0b041f843309aa9f3bb0f22e1d149cdc8ab284ade4048c1bee4be0e748171a6830b43189bb3251d6e50589ac0dac4167c45752462b2466c2788e1e1cb50d4c5b58d59a0f11f65c5c3c230fe3793162e3bbb6b594e078631360cf2 [2, 29] = true) := chain cert_115 (by decide +kernel)
private noncomputable def cert_117 : PLift (checkIrred 117 787 10 0x4cad2911f223a1e86abc9b6e05d1deb0315575c2df058d5a3a69442096b0d450278469d67a8906d86e3be3dc1d1eaff045023b96d023962148c705eaf2718b748501aff091f88b492c433d36ad9de5f1a47a81c401900ecd639a191740b22cfb5d6be69430a618e945b77654005c858f83c02f0e3f55b7501c1a580890f51bd361dc149a411662584b25f178497141548c10 [3, 13] = true) := chain cert_116 (by decide +kernel)
private noncomputable def cert_118 : PLift (checkIrred 118 1973 11 0x32bb679a4ba05b138b25a5b11efeb0b4d84a5e377b05d1c520d9102ad4ec6e9bbf590aa64a9c2c5d4a8268973812843965990966e4cf6a0b7f1f72e954bda2a7293edcb95e35a634f01852da99553b4276e7b07705979005f5c35b29e0d1ad6b5831e7a1df8e75354b0c82f226eab6bcfa5f25211ba0ce384d4e5c98806d4035df16c783cd12be69cd4195d17a170882812393f020fb863ef0ef32eef7ebc8624fbe2 [2, 59] = true) := chain cert_117 (by decide +kernel)
private noncomputable def cert_119 : PLift (checkIrred 119 1223 11 0xad2019b31c81a9f2ab7878db1193710fc67604331069100514bc95aec4cf0226fa4d12313d128194d10176c0bc4a2a849311597a8691ae7e253a5883b165dc90b2c4c8635cb97030d0460de6a4e588f8a67551e980c8a121088001b61252ed2ab236773006e116690bac274b013c2325faa889a355aa3fc8583749d1b65007f4adbe9508db5aa3982e4b763d3fe8f8938cbb0338c40a339278ae0b5a5aa33102720a968 [7, 17] = true) := chain cert_118 (by decide +kernel)
private noncomputable def cert_120 : PLift (checkIrred 120 919 10 0xbd63f8d9dbad6e139c77c2aba4cb13dc6688df077a33f432e8c64060a730335d4650298505d4132a0b16049dcf8913968335e31a68836b5d8ea62f4191980296147faf2b4ceaa81433eb845e057d470d81f6a2bcaf425fe9092276ef8362c75d819bd0ea7554f5db1b44920176ac3eddab98bb93cc2acaf89fdd0e2c48d88772fd267189e3cd26071a7b89fb379ac79cbea9a588aa0b [2, 3, 5] = true) := chain cert_119 (by decide +kernel)
private noncomputable def cert_121 : PLift (checkIrred 121 263 9 0xf311b1c3e901d851b6ed54bad00841325cfac6361e9b88b791711a7844151364e610f5ba35349688009258ed2a895127c363c1e1b166ca7840d6c914a1687ea91b384e62973840b81b15800eadc41b0c46b929b3c68a546c018ecb1e11d7ac17b915da311a9719e096d8948e6e46a04a2ad073bcd0223e275e00d81b49985179924c85b6c37dd2ef [11] = true) := chain cert_120 (by decide +kernel)
private noncomputable def cert_122 : PLift (checkIrred 122 379 9 0xaaeea72b98ed0338fdf1776c2f50778bb8102acf685d54aec11254e6b737b425ab742dd635416238982cd01c3644e15e4494e48bbab696a5729fe104d96c40476743a0c4ae38b5d9e161ac55978ed22ace123315c14e8114d1b1ae457507acf2726ddc6465493453c438d44ed412b785c70d643b2217311898482f92ad84e76e85bc1fcc54dc944886 [2, 61] = true) := chain cert_121 (by decide +kernel)
private noncomputable def cert_123 : PLift (checkIrred 123 499 9 0x3cdcbe94d1fcb6bfc000b4692aec7d5c705fcd370f511970c6a10fec8ed1a3291b6a06c538ac343bb8e3c6e02bec83da27b27d5c8aee0ecff7f8c27368ddecb9dbe989872df3e01201c66aa559f236f0d39193a015220a54439aa88b5755f1001ebc0e74e97ef8c9422a9ddc94bb8288f64f7f7125a414631ae87ea156f43c2d89f7985ab31c78f815d55 [3, 41] = true) := chain cert_122 (by decide +kernel)
private noncomputable def cert_124 : PLift (checkIrred 124 1439 11 0x9f04a9a641353aa008a4e37286d43fce621359e441cb1ff250254ae2cae9c3d1fa18a3bc5e4c064687dd415f0563a4579532f0951682fe4d316ce4b538b71c6afc2f05ab3a06bf010d2fa8ed370405dc0b9a25d8370e45220fa9f5d2acd070aae692ac446142143096ee899a13478684844ed0e7b8f4c75c381a35852dd402473b28b521a00990c146025ab649951672068e65206000dd1cdbe8818c75cb3c5492d98831d40989aeca193 [2, 31] = true) := chain cert_123 (by decide +kernel)
private noncomputable def cert_125 : PLift (checkIrred 125 571 10 0xe85018d6c94a24d87084a42a9bd0c203639ba5220a7d5ab2adba158a70a47b61d1859997804141040574cd80bd728009b1bdf232a238d49f18ce22ec0a0197f2e8f20dd031f5492e8650f9d777e1e615b516175342363d0121c21427d341f41a24c16078e95b2040099a258a81e86130c6f844ef85d595ac277d05c7a585214cf6d23340dff76d46800ef31cd7731f966d3d2f05f838867052a8d90b [5] = true) := chain cert_124 (by decide +kernel)
private noncomputable def cert_126 : PLift (checkIrred 126 659 10 0x204693f54c8c99a264a51c9c25e10a3b9e7a0d1117c7951da15e1f76342121674768015ee5148635a1d2255156799b2298450e8b5714977bdb992e7e1a41f630af52c4893170678424acbc2a0be309a3232540f8ad900283ba6e4d94f310f9861fa5b129150a74c9d729c0996e2802d43558a1448433e8201ac5f81dca9dd63314eb034531a449925181e526664206881d1dd7408a5d09d5b34a6c09d48 [2, 3, 7] = true) := chain cert_125 (by decide +kernel)
private noncomputable def cert_127 : PLift (checkIrred 127 683 10 0x157fc939257f8d8503116aaaa3e58037330361686576a8a16cb49215338629085e0a5e210b6733821d175da60281109290c5f40b576010b34fd5720880a0127489125107250cbf7a24338c1b392aa3b191269929a5792e4ed7aa629fa1524da04296566de92521d659bb189074a98155db422d22025e2331cc0517e101d3709bc8c45281dbc995334e0be81db6678c45a45616197698a62c5ec3068183e92 [127] = true) := chain cert_126 (by decide +kernel)
private noncomputable def cert_128 : PLift (checkIrred 128 311 9 0x13a61e5310e0a9b8f23820c10ef67080b9363babd74d7100a5c82130bee00686bb059a692686436e9630c43e8e96984aebf5d9b09e49918205aee63322421e43c716a7f1baea521748321702086bdd2afb5c1fa6057109a168524bcd140338b4c8512255168b9101cc3ce2802e21d5c5d3f8f0baaf8aa2e363a3ec01760f27a10930f31389b80b5f0649abe534ad2228 [2] = true) := chain cert_127 (by decide +kernel)
private noncomputable def cert_129 : PLift (checkIrred 129 227 8 0x1d7964651351a4a61580cf1b8da60acdb9125c169356c923a8598b013f58095895af8e16b17cd94c59c6134ab10fc33a5c85b2e0664089c45f27d2b1155f822754793f6f5dce389b680c438e6d1a4c416e5dd923d8d94865065b994d372ab324b1909c717e4c0610b3ae3b514a38be608632693443a798da716e304b684922c86f [3, 43] = true) := chain cert_128 (by decide +kernel)
private noncomputable def cert_130 : PLift (checkIrred 130 373 9 0x1a4b47706642a66bd4c510c36350db4f3f0a5e29daf91514120dd58f6593c33dbcad6d40085388cb7c5ea2b6bc07b4704d7d53376a88124d39b309782899aa5a6a77e2896f66b05b6e0873823e9089860358d0b6a40108a01a53442eaa514846997a18d76539f392975d27c60560e8e25c7ce7a9199030a43a395253243151a3b9a00a382f274b99550910d80b499ba266ea4 [2, 5, 13] = true) := chain cert_129 (by decide +kernel)
private noncomputable def cert_131 : PLift (checkIrred 131 307 9 0x955e43363f5ceec02459488763bce46ec80835eefb4a0b9903b573d8ccf0809614c22478f25037253b93b11003a8ad204e171709f03c990701209c2368e043f006ca79a5cbef9443a078050c119028c841249f0b51938e293649ed9eeb483910a3280b29b6a05713a5d324c324204757961fa842438c2ad80d434325d7d8718c1564a04607f1717878f063ab25c69162ce1701 [131] = true) := chain cert_130 (by decide +kernel)
private noncomputable def cert_132 : PLift (checkIrred 132 241 8 0x7749964e6ba52e8ea123b6b7869e1f8e0a3cbe611585d156eb4ab9b98e3ed728d550e7b0163e45d64a100b04566c7094e06db303b242efe77061bf2020a40c4bd2a1d0ce5f34e47ee948a3d354670c7a02cfa392b788bf9eed31addc8c86167b4d95352e90c2eba6b5d9ed82c6afc4c1db52e5eba911007b5fe6a62544e80b60cfbe39b6 [2, 3, 11] = true) := chain cert_131 (by decide +kernel)
private noncomputable def cert_133 : PLift (checkIrred 133 557 10 0x1e5205180550d634d7550bc6c90136134591cf2d07681501599cc2b932271ce47825561742a0305f479575d92c1754045a1c9cb1a876385481c5da6b8665c5bd61c4d7b19f4fd73680e00b4977854151d764911762857065b2700de4bcff041cb8087d1b9324b43948889375ff0187a7283e365415fe1a0c8e24451b84d8a198f873933031ff4314a5260d248397cce08a827276082d80d0d4a61d81a7dd081a585195cf06c5f [7, 19] = true) := chain cert_132 (by decide +kernel)
private noncomputable def cert_134 : PLift (checkIrred 134 613 10 0x5892355026d121598113f25e4a5ce56e388243b0c0ab1bcb11ad95380db730538ed960f16c184e043cbb379362503e3805309043010197994f1e9374c9692e4891555f1c0cd0f0a3254006f0563a8826342d4024b5810301843164ca56c77979414095555d7b00c6e291ec62e2c6149f00df68aa20126012360a7b98a8390d4284257c4c5c650385b88fde33800a740324cd6b5649302599328d14955b684ce23d986dd3521183 [2, 67] = true) := chain cert_133 (by decide +kernel)
private noncomputable def cert_135 : PLift (checkIrred 135 10321 14 0xeeb3054d2633647a05ce8f8e544ce0f107a3a095b4bbe82ecc053c988f50a7d4173cd8bd47d1e40e31e5baf7234e6830551a03a782402dfe3704319f0652a08c7802de5222ac1ca8ee05529d863ea715135d65102587b91d825ba89e077a43f10e512738ac27d811ec8d668e5082534d0ae2f206ef9c2cfef4bb240b11f4cce8a29f146e18c9e056a04597d65e51578ca7105d7603d7015a82e971e87ccc19791d23e752810647620145e251c334c852711d20f377258a50cf50496a3dea978a985e01a9f7c5ec45975228dc86740c127f8e2a441b5e506634ce6316940f99565fc706ca955191390879c321 [3, 5] = true) := chain cert_134 (by decide +kernel)
private noncomputable def cert_136 : PLift (checkIrred 136 569 10 0x8281919cde28d4c3850359162495fc6c8c30e0cd6f09b518b58bcea1e9de7908159e246d49f7993374c824104a30df05d5a204469795ae18902421017e5c7415454819712d9e86c404086b2b5d18c8b86ed81486120b5e60b8163b0cd0c41637519171a708d1c0dc21279e7819466650d3453f7cd4d780c40553820db17040b2a0d71f5ae3411d109924b0468858c5bca7099310742e668cb121658c409191b9745f739528360ea2b4d1 [2, 17] = true) := chain cert_135 (by decide +kernel)
private noncomputable def cert_137 : PLift (checkIrred 137 281 9 0x7903a3cd4361ab795e60394393acf0ac0db5025924d16467da3050da55844cefe2404010ae8c168450c1d06602f801c41ccee60c08d6a83e92a04a7463b046355a8dc0eba3b14613045c449aadd069394a43802dd3cce6118c980017b89808f1d93026a241259848180308ba8621121d6c35035de41f2403dd0736bb4d2ede5a3a9ca2c492c412b8219c53e16001351ec5684241896093ee08ff [137] = true) := chain cert_136 (by decide +kernel)
private noncomputable def cert_138 : PLift (checkIrred 138 521 10 0x6490a58d1841de2484f7799f074c7f0c02b0993421533345dd2458d595d24445a554a35444a5d4ba18cf275d3516cfb7fc980e18737cce175d319cfa390b062cf672c3e38109609d0810192600622d016fc775ac3638d724f118279723056763c4d00ca704d692ade145daf6e99e05d6e731666f5265f6014013e3599b219534c0ab6b4251b16d0410d7a99675578589f94bc8b424590480728db0615272241d5b1ad5ec1a6aa0834958210f8 [2, 3, 23] = true) := chain cert_137 (by decide +kernel)
private noncomputable def cert_139 : PLift (checkIrred 139 227 8 0x937be0693e8cd879b9007e5704297032a6bd4ec402da7a411724cf04cd4a744647abc7c2745c048ec8c59930c56dad9d221cdab00f321d36d85a35af6f0d23248505b89a3fc48ea052dd12ce9e742946ce213360bf03bb1a74877da846382e2e24896d94673c0e7f30104dac2d3e5654bf9f9451d66ecccce2b034e1ab832f0ea78db233b4688b02c3ada9 [139] = true) := chain cert_138 (by decide +kernel)
private noncomputable def cert_140 : PLift (checkIrred 140 229 8 0x842d7fe25892dccb84950599959e8dc866815947598a72115677bf6aab297ae41020284d398071a19191593b2f3b1e019bc1538d026166547a872a28c404acb1786514e201a556268538cf59bfca18d6825036be0ea24592b720c52c729508818a8c8e761fa0ca2171ad4c633d7422564b2f43420c8dbb187d3e1b6822273a46cf6621964b7212584180a5d5 [2, 5, 7] = true) := chain cert_139 (by decide +kernel)
private noncomputable def cert_141 : PLift (checkIrred 141 733 10 0x87b18a53744ba357d368f5029f6011ce8d6461755d1994492a985cea7578559ac47b24d47926d2b4349cca611ea61385737ec3485ed90102656237b29a0922f368b1991da5ba6fa14e3418eb57576615e15a810346cf07e3b619a8132093cec43981da0cdf31e91aeeca2c619aa5d172d0fafed30e9e99a2319e816988386d6803dd6b59417a683cb20cf63e451edb70203b0b1c037023ac53d3c67604a1bae688998c681e3996ce3136477441607045 [3, 47] = true) := chain cert_140 (by decide +kernel)
private noncomputable def cert_142 : PLift (checkIrred 142 2251 12 0x274d416f3bf70e3ab42a5d73b185028d29e1354ab2fe1655666756e70e967f3203ac73081121d1ed4521e76fc1933d33a86310ea45e69f5e80bb82c78d7eb0142a41481fe04e41f66f3600fd1663736c115c42789874a6cb64f4c52446a01ac4744a217a68066002786b4801b35643de8577ae6b46150ca28d74451a10e4f27116e95011015904ef3be54302b69e4c623827b22706d3f362555944d50161e3625c24c854528040a2006214ac89e1f445083c3b25f90d00a18048a583977d26e7ff2ec5f92e53db0d246620a46324d0585bb30c674 [2, 71] = true) := chain cert_141 (by decide +kernel)
private noncomputable def cert_143 : PLift (checkIrred 143 251 8 0xb0179170d1b0c5f8b663377d6848accf54e2f12e89f54059f03786793a2d60118d737c6230ca0159651019d13bd7e47b673676c914c19639627bedf743a9f87294c867d66873c497d85735561583afb7c3bb9f50cec9953b1932e0483f5e83e023f71468847f55f753f6903b77e9193daff892345f88310a0c5faab3d4f7cf05b6f7a54dd857e72d8e8dbaf1fa8ac5 [11, 13] = true) := chain cert_142 (by decide +kernel)
private noncomputable def cert_144 : PLift (checkIrred 144 613 10 0x8b61f711682426350d724c58118cf3988d5575872dc318a4a727dae58a270e63d89125940a02561371cac914cd6053d1714a28e36968f8865453c8bf4b51053d467b4ec92c6f3a0b88e83a7f17093da8919a023933801fa264df4ce18469762b535628a222e2050134515582a99571e048986d83d18880017f8202280d2851f0ae5116a557182b7001d5be040d21e4940762646914c4586098818268c3859c8c210c93dd819398d26a147b5eb495cb51c81409c8 [2, 3] = true) := chain cert_143 (by decide +kernel)
private noncomputable def cert_145 : PLift (checkIrred 145 643 10 0x4d4364133e3d6f52b1a4370e93d88e0b844cf7b0f89e52f6401321a7369d763e17a956814b0fc6ec9e68926544904f46c2b55991c580f0017116e459958e0f0521cb1b19d4656c97a1b1f0f2425349c9825fde51e8e0060866701c6e989234404acda2e1ac580fa9d46848e56960ba97d1d238076b88a7fa27620d276a79426008dd1f6356a4e1f2808db484114a5042046d62cd76bcbd1bd3a74df63762327a71221cd2f8029da669e112005f62293e4ccb42366d [5, 29] = true) := chain cert_144 (by decide +kernel)
private noncomputable def cert_146 : PLift (checkIrred 146 577 10 0x421945d78659dd8950987e0f075bc8f63d3160b749283961b7c177021502ed216740e005983de1926d068c14d8915b151fe3092e1a87d4889304a0e8dc2e22e0f1cda8290ff7dd937b22a185a03949119e370421f601d98ee3732c183a1f21813c6e921010532d8b1518eb611bd89c7905caa60c653e9a003c1861884265536602f6b582734f13f89f46c3f499282da1541cbe7787f7c1ed84c6481c1c265305806e59e175fe2f08c7a6ecbf0d88e4d19a4e6145cc46 [2, 73] = true) := chain cert_145 (by decide +kernel)
private noncomputable def cert_147 : PLift (checkIrred 147 271 9 0x28d52501daadc436069f84eab65a645e7f4526d3007618e8cf0a03adc78da8293018e55d9c546495a36c2a1465a99fefa02208a80948b90347428b7410cd32bfc723b07020849b6fb9d361c794300637708ea1cf23507d28d85b8d8060365c18aac63a0dc2e927a90d605480415fc8f7386528525dbc4a8876742c01030b001625c348d870837c8548a317f971741b8689536d681b11bce471895421d77c19f42c791ad68e7 [3, 7] = true) := chain cert_146 (by decide +kernel)
private noncomputable def cert_148 : PLift (checkIrred 148 863 10 0x2ece515f794d7593c6a179230a65aae260970bb1663223eaa650ab671162a81324717588bd8924f4d962635b7b796a56170502742bed04ac64620656ed02ced18211e039904caf577e553141947392d9299db624c06162244dcc76b6b1c545c23cc563d6c0b7d6f1d48f00370664590e75977c052159c700adddd7896d5046aa50d8cdb146e2c6257c328520ff1c4f8a3a14f623da6a624bceeac5a5aa0243820b475e926d17201f08785dcd32b4fb424a0cc0c495125e6e2 [2, 37] = true) := chain cert_147 (by decide +kernel)
private noncomputable def cert_149 : PLift (checkIrred 149 6073 13 0x8f754c316d4f61ff17c985144ec5c093871943708378c921e5831de654d078116d5617d22e1b9126373ea29c39e862845a2f29cca322661c328bf4ab4fd39b966c57c8ed51689629d5aeedaf51d686c434d16de211e8b6b9921ad03960522fcd79aeeca6cab3858817d2b6c3b24f872239db76d324dbd015490677f2f61bc03c69c2cee831499e7bd6cb96355861568d2134c592c00b7f23a4d22dfaf647e1dd3ab896c82e04b01808b44327a0003e883668c9dcc2f48e341f09e4caf283439c2a5e82fabaa6907ecbcd77004cc506c54711d3ab410b4de8b060a625013fda54d7c0bd704b3ccdd5ae071573ed96141e2c71 [149] = true) := chain cert_148 (by decide +kernel)
private noncomputable def cert_150 : PLift (checkIrred 150 331 9 0x5a86762d09901469e8e2eb698009f302a0a44efb57c04d8139a4ec1e187641150219e07126d5291a55d3528245368c339ac0eba730ae345342330e8b783945cc4e980d840dc549f4781d0a02d9ac83a3b416c693014f12c1707db0c372a323a4702289465e780845efa09cc9d44c382050cfc0820d4f4a852446c78960d188f026200191a119261b415409a4afc2e8759c7e5612a249d4d03064a521940f5475d144e54a70b354f21 [2, 3, 5] = true) := chain cert_149 (by decide +kernel)
private noncomputable def cert_151 : PLift (checkIrred 151 467 9 0x3ac5a85d3ed5df9f1d17ce8f856dc74af969092bc7f46162333266ee49a4e34ca58a3bb8ce9feb195242e7802c6192d59d0f2e507952901b95e15cb66819104ef2b4db1d62181ad66fb06e5be1285d1b1fd94687f8b3117d0a8b4aab7d1474de510e7429c503f24912e6232722f150fc504d34dc971aa0d81932c58fd2c1b4c933f9609df22452ab976d669f398564ab1350a000318524aeceecee7a5c76b0133275aad90c7202850816 [151] = true) := chain cert_150 (by decide +kernel)
private noncomputable def cert_152 : PLift (checkIrred 152 461 9 0x9f898dac302e52eee5d498f6cda6c0facec6d3e74f4277fb8972124a2c0fcd65dd5f26404eeaa3f0e89d36647b7d2c72f5f710b699ad9890e50443a6381c1c69ac55b50d32262b9c4f50771901520168dc00695c22c4ce66db8105c832710495c615921c50222143d6a49f4ed3b2e9a6f59c5a3c8ccef278a9ca3180c139b741b6a0c5245c507e2ba498e119601178ed6023a3ecbdb9360818b204f8cb60c3c12e6532bfe5c5fde9a1ba77 [2, 19] = true) := chain cert_151 (by decide +kernel)
private noncomputable def cert_153 : PLift (checkIrred 153 241 8 0x707b003dd9ba07aadb42d31a8764957e3364389a668d18bb70ac79a4c4cd2579b1979f0ac9e7bce5dff0da1f899c7213643cd56ab765d2887a5824c3c04c781e7c23c25d2215aa9697b8eba12e99edb1be0505b9224ad01d809159c044dece3f118648c56896da53ea5d9983142622bee255728f1634ccee1c26c5a0dbbcb09dae9516d37774026ebabbc120e4177636072ed8e64fbb479e7b [3, 17] = true) := chain cert_152 (by decide +kernel)
private noncomputable def cert_154 : PLift (checkIrred 154 1889 11 0x4ee27b915f44abd1b1f7f9d3d1884bbac522c067b68cbe0c99c836eb3d387a95beca89281c5d44422705a06d0623f8cb502f936ca217614a1dbc61ba40d12bd3e8c9dcd93aabc490f2307002af7fa07a7c1ac08ddd0bc58dc7ab33ad35de2bedbefb25411c3db4c6883b47cfeffb0631a0f5c2021efce883583c21ad6f6a9905ba6fa07b38ca5332cb31d8d5836e35df107ea96140d2bf4679c7acc8b0d7270742f5163cfb88dd2106ed804514e285d04639b72465e86846d7dd71ed6718dc5eb410deea01e1a63609a8fc9330ad01d6d8f834f [2, 7, 11] = true) := chain cert_153 (by decide +kernel)
private noncomputable def cert_155 : PLift (checkIrred 155 673 10 0xd30402d554625c63089dec01d313ac495dcff142762395f18d510ad8e7a18b771665b0de77d8d061b367886184a84e5af4c86d8fceb8c0c49adbb0c59b8f9335c8fc3be5d3366a696434ce1e894ae7e9c22a0176e8b091a171922b3386a3c1015bc7e954662c9b553d1d199165b5262a47f63a6a8ccad54d419149f5155753c4190149748ce710cb299e91c22b1d57e1e9bc339d94848202a6e9ee7c894b23620b3b4f08a0323e8d38fa46074c98e54c83dc16128e94592569654c25c30e1496092 [5, 31] = true) := chain cert_154 (by decide +kernel)
private noncomputable def cert_156 : PLift (checkIrred 156 227 8 0x9d3171687700924d15a44411a69edc8dd2aac50c23500384c6a7b800a387d0487f657c1940b0bf5d2f27c7734107023ba5154d7ba70cba4fd38c9bb262e2128382a638d3593f7112b5bb5bd2d751a285374010301a4ab24107d7ca619528ce5302acb1da7579154ad823561ed10b86ab61da327fcab66f5e6adfdf01dc2cb283aa87d044c86694887a3b7110096569571889d18c4d73562f5e3c748e [2, 3, 13] = true) := chain cert_155 (by decide +kernel)
private noncomputable def cert_157 : PLift (checkIrred 157 1877 11 0x731a53280eb4d80e98af05e1d1f4899736152721775c90b5227aa6f0c734e13c2121c460ca416b685acab0d898abe4d7273ee6aa9219c83a7038eaca36de04b6bb48ec44a5cb5d4d5dc24c00d5f3e091021ea708b70d688d4268970502fa03d75b620f2304badca224dc5cd52abf1764504b8d8a3a971b885512bddbb70bd1802ea153181b582d2055a6c66ce1ea2f24213d1d6fa1b64d079368a0f48acae3182a2e110f5ae1ebb38854274c11bb7f670e70e92610b2a343fc383263e16eead2fada8a9550c4cad1198970991d2e907d19ed43c0449a2511 [157] = true) := chain cert_156 (by decide +kernel)
private noncomputable def cert_158 : PLift (checkIrred 158 1031 11 0x2c90d5a2e557f2a06a89c9f33103fa5750333461c15158b202e6764c99cd4ec1257fb9675684d8a3a007a0b1d6385198a21002411089b0299d0276abcbf066308fc8078bf2e64fd56be76fc480468660eede9d59bf3e4644eca9c7409a48829a0b6a801c1878065210a3f97a6d61301022a46a8911244e4a01f210832ae509fbd77448f44002a5a68091d3e4240150310682fa198963e13925f8b1a18148328e62dd2808297383c34ac041521f1dad48169495c654dada9224417c7b8437befed23b726200013914565c75c50a8435ef6117ab30befdd659a9 [2, 79] = true) := chain cert_157 (by decide +kernel)
private noncomputable def cert_159 : PLift (checkIrred 159 631 10 0x837fd677b55c78d6a8d00e6797847c7a0857540cd73151b5ba325915c02a396cdc78f5ac9719d7a1435a202665848d03c4322a47c08111f8779841a4c94b4648388d29de41149785218105ce788529364673dba60c0992e050e92f9c5080c8647e9ef7c271038a7045b6454aa49c9f6ecbd94c07179e6939728b48171c7e8a0285c8670a0759487e9b2319b49c7a5b685dcf33d8a3b86835a679619f8a870285391c55f6891275a3c74080418c3070d8591e764d68664ef9b8ae7c88d0656a0c491605988b857 [3, 53] = true) := chain cert_158 (by decide +kernel)
private noncomputable def cert_160 : PLift (checkIrred 160 607 10 0x69489095e9048f34e53a59066135968f5a20c51e695db051ee305c42d9646085d78c093e4cf311b81bcf5254551b2575081b18411454d2695773207c0b1bf0ddb858db7140ae7f53f67c714e0ce4d1f144cd46405c94801901a312c640843e03d0315078480068d9b81d6052f23055a587745a7a9b076c4f3fe525d4857012815d3a31da2476158105b3a250952068a4903a65a32d2b87e1a26d8c138ef428902b0302c9397f03112d890188f6c477289d7451cf0152f1c57910172529c0059ab5f1316153489000 [2, 5] = true) := chain cert_159 (by decide +kernel)
private noncomputable def cert_161 : PLift (checkIrred 161 569 10 0x1585855317c39229d101d88540880062c3c5dd4646665521599ba18c6e62c7c2a16f785277b1922c4f374c911517a1fe05009bc791a76a83b234d47c5a4850aa635878510c841604fd8171c1b608f44c61551435614e027128369c52f9e51599b889610a0c97a0f56a8e86694b058b186cbe0448e7861b0a21f064ab821d15b19f4b84782c904b4068c5118d8b80a209664c288218658ac18c56115bc8591a7212a2447d889c33ec096ad155a5ec369ce4a93e5b8887c9a711dec25511035d084435060273c4356c5de [7, 23] = true) := chain cert_160 (by decide +kernel)
private noncomputable def cert_162 : PLift (checkIrred 162 347 9 0x12e6e82ac8f4cca7d290304ad2449721764f980e81654e7f44a6875b6b797d5e2c46338d1dd3f09201a65393311350300ca486c829c249c34874c0e8a15ca5642489b4b1e9452ba5e32f3402a46b2742080184e5bafe4005561860c8e0e4e92e59813f4bd1b0b13c40405d88160a576b60cac40a04d8c0217d662af06cbac993750a9e9c78a3c58bb4172a382e206a13da8fea747cd1333da5d78b5690900ee94749a39285215d00ec499e8eaa1165669a63034ca8c73 [2, 3] = true) := chain cert_161 (by decide +kernel)
private noncomputable def cert_163 : PLift (checkIrred 163 431 9 0x1da56e181e7de2e25603c034a6445b32633a5b1dad6d6da6680232a79a61463a3476dd0ea8599839035407600e3d8339443cb27ec07c156639ad2d88641a129ccfb3868bfca1412460b1c7982c7d70478fcaa7713ac01ce789294d82e0184a7d7ee9abe99eb7f0409aad8116ba00b85a9ddc9b57a205d379ea31edcf435b24e2694280b904452929e4546c564cf6cb6258d301fc0bd5f8efd2d631b6ea3d7f07994828e1ad0073d5251a92df5d45dd0557038e3cce29b37 [163] = true) := chain cert_162 (by decide +kernel)
private noncomputable def cert_164 : PLift (checkIrred 164 827 10 0xb11be85d130bce43f2967ef0f2396846c322261aadade33b061d9414832f6ae7d28e22af58768c27795a21404752c3c9e6db1ee584fea06b5822870a7cd002742165020a65289e2265a96b042feaf80123854c3dff1d663c8dda6c0521b00bca2807e13d6429ac4ee8674bfa39eb4e6b31e9f07cf21b7cd541e196ab297f6e34e0e5b745414693b308d42a9b6c0bf67d8d48ce53260c67a08af603c1057bd59ec48bb1459480a642457eb384063d97518dd649105ada3aeb23745ec9a54a62cf434cd6bb30f34abe5542a20920 [2, 41] = true) := chain cert_163 (by decide +kernel)
private noncomputable def cert_165 : PLift (checkIrred 165 1597 11 0x5fe9f740a4353da0b0f2c64e1a66b830360b59d68dce878a80a6295d5b02613c08d76ae07e206230007814bdc6b05ae5acde22b403aeb6ab3bc8ff29b98b1e425dede2b02961687a8d3cab2e2ee0695aab85357b9e57bd223a695c4a0444f6c683319fde485e4e00a4c7ba4a5405a21bcaecd40bfe76965c78af1a3f78d0559f77e14e26a5f40610a9e415364ed27dbb09523c22cc2063016e714bbb4175431601548d0436c623613bc8aa8e7984cb18ce4a446487fa24afa554ffd8b558f4003099496e80e5c3d378b6df9b4958b8c9b210573cd009e576b9c22dfb0b240b4db0fbd8 [3, 5, 11] = true) := chain cert_164 (by decide +kernel)
private noncomputable def cert_166 : PLift (checkIrred 166 181 8 0xa4aa1fad293146973fa40197143c9476aa6c8e719a01462d2617615012a88ca7621a4f2885293e3159a55fa1378b57737eb106001a19992e6c358070a6a5491e74640c4f310e35552297a99f0432707f147c9c06052d9e264db1746d3608426d6225860713347c8c3b7f18803e587c242a5a3d6a5569620c71a7392873626d209bb325952147755e84940c2a0cb3634593684fa711740943098d0087353a290941627c575e5e [2, 83] = true) := chain cert_165 (by decide +kernel)
private noncomputable def cert_167 : PLift (checkIrred 167 1021 10 0x13ca39908543442efaa6875ad3e06446f072ec017c1cd05c90942c9bc2ace928f5b2db76f44798500f46139e5ec4ff5460bc25e4749e4cef0dada2964a5afe8cf398a061ccb4911f0c299ecaf7487292663fcf206c7e8efeee4eb540cf230fb86c73e3baa7dfdbc485b955848780aabfd7d86172ff7a9ec18a14f68714c842401411d952535c64639e5f4779ce40ad3ba5a0ae93176c9978cc570ad05abb428dadf32efc1ecd0a2d735dcd3797bd8891ad4efe4a607948ac53dc430e90d89240ad1f67506536d90bba7260e30e8303a897 [167] = true) := chain cert_166 (by decide +kernel)
private noncomputable def cert_168 : PLift (checkIrred 168 433 9 0x162fa27a36a01c0c489d06f5b470fb9908bc95268cf73be0d4d2e7000baa0785b061f2af0b4033ced8a16e3f99c5472e67eccb85ec0d1b5ea5f1169aeed5a7a74c0ca470c1da321f7dd2754de040d40c553568a7ca401de8ab17ca9bb44c168444915376e18daf68fc54867aae829e05c439235d525612d26d28416c68d41154b1193c3cf24a9f54e3b23978763c2e52a6031eda62d1a9540949ced32a670c834948c780747a8b346c866e8fd04ad240304a928fc9293259f9b8bdfe64 [2, 3, 7] = true) := chain cert_167 (by decide +kernel)
private noncomputable def cert_169 : PLift (checkIrred 169 383 9 0x1239b25446335c2f467442f9249e83000ec18e1720dc59046ed1c14976782422a4a907e1087b53ca3d233502d37139f95260c066b6972e4620a29d1203070b879043a1c432b82f2684580246be472fcc2375093c746271b4bfd408529542f22db505cfe7042212dd1b705563413aba26acf0954ea0779639d5075bb435cad0333b8004979ddd5110193559a808014b27aaf605b9e2dea18f52152969fda444a7471b3345c99e22b21a498f2d9790ba64aa99bf901338dd41d075875e6ca3f [13] = true) := chain cert_168 (by decide +kernel)
private noncomputable def cert_170 : PLift (checkIrred 170 643 10 0x29d2c07dff4a1c8459753480e508a60b23e82a057f8410d64116c8b2f43c8d09d1290f0640b0e95f51d4a55e424965731132774e4438403553b0d00e605224ccb46e41b45d33231338aa0a935a260c195f4e45154106251271594f9636bc509666b4d4a9291d33bcc42791f025465ae298f05b2fd9810e0a9685451114214ac35c3b04457240d25ec7735de030e215d0332e9026d0ea67a7816895939924205a839b73055120a462e8f7920e84d5193526d6f40e809403596151a5c8d8fa71cc56c53e590573cd3879e3166547078e619d41609d3 [2, 5, 17] = true) := chain cert_169 (by decide +kernel)
private noncomputable def cert_171 : PLift (checkIrred 171 1061 11 0x1019a61973c6ffd8527e3d29fd743f04d9051722163f223a028d67fc69caf11353aa451e3316b4eac6d9635c4b69b8ba536cc6d0b235452c85fc2651ecf7c4b377270465c2b4127a7ac91aa261816cb491756c0197691f1640cd0b2314fc40202bba364d04908e70709ca102b21b2970aa1ed6188b9d224f8125151ba9936502def16a7a04cd6b40b37423d0e8f7678998c61d76ea0e45aaed6a89218d97d74ea3d3a8975063a1cabb937a57ccf82e00abc8fa9f65f45a44abf142af8185b71124d7875841568cccc4bbc73e37d6aab355a119b02e14b4ccca1a8d6cecd8af9a770cd898489802c2b9089b5 [3, 19] = true) := chain cert_170 (by decide +kernel)
private noncomputable def cert_172 : PLift (checkIrred 172 887 10 0x7a03b5e42f922f3900fb949bc9b6807605195ae383827c25a7709b5c8df6a43460546013e5c1e4e316465a959306cc9b2d7a9688c026ad4906ad369bd0f1040a156c558dce08b1cc35b1dab56b4d528223ebe95cfab262dc503cd074598e2eb910a18b6459c7fa30903f8d9936fb9b8551e2674deb00dd28a7eff3c2a105ccbbdeaa5f2b7a259b41f4d2f2005a27693e1e58a4f54e2e951aecd1082e6538bb1672b4e10062c53397eec989b17c50898deea58d0d71966ada842e1f56f80c1b4699a5a56fac4a490dd4d15cdd378ea222155909e1a33c90 [2, 43] = true) := chain cert_171 (by decide +kernel)
private noncomputable def cert_173 : PLift (checkIrred 173 233 8 0x579d095b84965a1481bf16b0026f3b628dd73e7c8232840264205e39dd5d448664671353de57b10737d8c1bc19c3547bce8cad474945de318f3d18444c025dce55db150a1c0282a849dbc66bda94c9e261805c06a9cb8bbf77152911b37657747a813b42de5d2161585408bca25b953ebf392303b5c089e01f92e49a7164e2186e705e20b1713c1cc9aa59b74f9f98d311de569dc8cd50950604b08067cbdb7bc058a59250e61e04e29dd8d763 [173] = true) := chain cert_172 (by decide +kernel)
private noncomputable def cert_174 : PLift (checkIrred 174 571 10 0x5da557c2465d270d43f1e9d7789cf6145e378de83d4f8454f270e5381778250d51d085622305c152c95776600831fd5ad772bd80648d7284071c8b0288e8395310dc5f74dfd4112c2d1a3169a60a4d066cc25516266c8137dca861188bc8f6ae040359e60114648f9499ac12c5d804c36011f865901f971125075956e6e58722e3a8d5e26ed6c5d9aa24d9d2cd3c2b1b079ce60f8df19ca32246c315ea4e53b56de9118bb1edb739639621ef2a5e01cc3d574472f0a42e4af49442080c103408788e953c4c33c814c1dd13975434b27cdce2f9ef079b14cc02 [2, 3, 29] = true) := chain cert_173 (by decide +kernel)
private noncomputable def cert_175 : PLift (checkIrred 175 1867 11 0x13282308204a0e41d1a540426eab102912455f326785c25e03e39b243e44d658e69101091bd10ba6e5fc18539769e48a700fba4c025bc721037aec5d931ed152e602c70a832e1dfb4ec2dba9d24e8ab647b85fba531c4b8f0da1e8e6d16c3a1121e2bd11e82e237dc622b212911c6fd4a30d7d2716a0509768d2c1acaf27e917ea22bfcfbba0b2240721ad884d566a85fe374d2a6c4331ee9860734ccb30f4998f835d07d2f2686f4e3ac6dee88b35663b0abd39631465b62e3d8a18d9b8836c6f963868134c700229dc68594a9f60542627cb23c0ccfd6a1292cbab233a0966665d9974121f8271f91f2fe12627797a84 [5, 7] = true) := chain cert_174 (by decide +kernel)
private noncomputable def cert_176 : PLift (checkIrred 176 1129 11 0x7fc074323517ca21e2197343a65d6b0c971ac611921b48c5a1d30f10eaf4633296202408988a48b0740fc3c03d48a9fe112046ff85c3d051ef4e0dba64a4f3d0c0e15a8e05c68c761c3442c03f01685d5832389297c0099548812c03b7a6609f829a1d1f233cdca8323708d84a58726c918dba44ce68c2a05a5961693f9010705b814ae35d20f8439597081a9dd04b4024d87042c710178da819252321dd0fb08cc29918a32c22698f38b78268187330814541b687869025625aa343a9adc59051eaf447f30e756e295e38584e5ed4b9f68c6c61e444340ce04ba032874899db91202447010125298b64c69946c079d74b1c [2, 11] = true) := chain cert_175 (by decide +kernel)
private noncomputable def cert_177 : PLift (checkIrred 177 1483 11 0x4a859ecd44e1c57ff57c8e11a765074fca128e29c428c557ee031e0cc0454982b728d4b214d3dac8397575cab430da471d7c849d8fe4958219b95f0a652a8470e4ab50aa64584f2ccb0e05a9cf2ad7441540094249433816ccd435110798fa49c438b5456947148fdccf23766d2927b56242171ca534add5b3a0ea7ad02e206026610e4f9036675326889f52ca522b2eb6f70c6cf9af77b56085b83361504962e52f0eb9f282b79008a331163a14226344a822d2ccca708336c807bfd85256032d1b17b53076564b4d2e95fa3d5b11a1c513d0f8f9a041d93114fd5d041796af5c45c6a936d0d40fe9a0740ee2683a0222118aa [3, 59] = true) := chain cert_176 (by decide +kernel)
private noncomputable def cert_178 : PLift (checkIrred 178 433 9 0x3503a59aadc60db7e631c344d4fe26ef7583436bcccd5846bc450e1439840e495ea211ba30f3e612592319491f9e36d5149296c7a6d22f70e9823d193457cfb1b800962f3ae9c6a2671704e2c069a5b8c1d55a31da310c320b6a238c31b398268bbe193098fa5d658c41c01b86176414af2e6da2532e0ae204bc05445788136bf4b21e7a1d345a8070323c022a295e8d6542329084a45e40bc83d3146c1e03805056aaf54d16a5389095aca0da711e45b097d32a1832456260fc1b541f6b1555b63e2c7fb18fcdc8e [2, 89] = true) := chain cert_177 (by decide +kernel)
private noncomputable def cert_179 : PLift (checkIrred 179 4421 13 0x3874ab449d71e21913a4819316375c9180bb6d39d40d1ce0c32fb0644003b713a0899b9ec986679855ae42ff74f44516426903c8b33a1061d9773a9bd2528d62efa418d38b1f05622a1d58f7645b07507b23c75222b58fc251e24d950054051f2501311036cea184ab3961905277f8e60f1e442423b31951817d11d90c40b11044dd9fed70eb4266d9a06036f597cd91346a41a905e3d9c6ee5b9062a35450c58f03c4051b770b051abe9d92c8673252efc46606d4d593fc71e78d5e02d75906159475b64072ac2f2fab2d447aad586da9602a6d2e3cb96f55683187aa318d9d8e850f74510650f6d6e2ac68d8a8c2387b3914d6782849925d8f8a3e0b70d54e949b0533b86cac0d07159c0a1ec42f50cd22a8e9859c427aa650c4e09103074e060422 [179] = true) := chain cert_178 (by decide +kernel)
private noncomputable def cert_180 : PLift (checkIrred 180 5449 13 0x3b3a29c74d0b714a17d10521438a4c74a9ce70211f50704b8b5d013955853220b72abfa07b016421898090cc4283f430160603281ba3a15466741505c154e463808dac5020def19a0b4dedd76ace0790e1206e66b13424b5a80d1a59ad4020ba7456ccb7b033713112bab8cade61ba73ce35c6f0f65f1b89c7d70f717a13acf9a4fc9e943741263d03fea44a3366738f415e5da74112de00526ba2459f69348b8207e9e31e31ace0af49d908937f0347743174afe72886e31818f4e3049340d23a2c49607a4008a097e53d5321014502946b51584a2579be3dbd19229d32d219e130a7c430adf95ce8bb4eb213de02f8b7ea9249e0d438432004c7881d50a40ad92fefdf2bebe64a80d1c9d4aef4a170b46e51a8e0431f97b42555c2d42094d1d187de1a7 [2, 3, 5] = true) := chain cert_179 (by decide +kernel)
private noncomputable def cert_181 : PLift (checkIrred 181 359 9 0x16130a0240ad2f068acb49ca1dd23c95cf23eb682c84a90854b7c0c50ab10850df1c48a2c210bc4002033d16a1e64143e429067eb45c94393d414ad1298646c108e37cb23557c7ebc184aac8f0bcb287a365592196c4739b2c99924b02127f4883801705d3e55a68a520b1a93230201a70cb31179123cb248d9746a9952289b8bc2e6a923189df7388528d182b2727e2f546fb11704194581fa4d15d89bee83f208eb2c192084a4958c8276cd93b45840a9da1cb70b2a8f0d1122bc809b1a362223a8b9a3f468298fb508f50 [181] = true) := chain cert_180 (by decide +kernel)
private noncomputable def cert_182 : PLift (checkIrred 182 311 9 0x24e97274b13a6b0a809c8bb9587d84a978c71f49d17cc56e2c07879ba8e704300ad86b8e0f4b79a98622ad06bc636637f1ea648627499be76834362cf207005443d3445c623a289fa0917052fa52ed8c209867b0a408f64b8f448808b06244cf251fbf8d6ff3987cd612278dc5cf218828469223cc1a05c90178a91523420c6a17fa845c78708464edb3f1c930ae9a105092c6eaf920e028bdce2e1880e84c772e4ca6c4725b40aa963b925843102021e0fd170b1872f2ab762a4885059d6b64fa4580d5618dd0a4658b964e2e [2, 7, 13] = true) := chain cert_181 (by decide +kernel)
private noncomputable def cert_183 : PLift (checkIrred 183 587 10 0x13c1da02245f871451788fd1d45b1954c7b461760c58d5aa8a4b01d93c690c03b8d615e1851c7351c3781a3a7b545910ae5c1c41755f0c15f3c9420748c0d8de7fc2e2797d6a064245576a4b83ad980460276a46200c81ca048b9a31fe14478860a48c690da4f92730e39004c32f5ee5013a4de31461bf67d8d8e4da0a9fd5398159cfa705e920929548fe0b836580291ac527852a444c66bc6e738d975072271156ac0b37c1d3b4178c51660cf05b594140cb074fe340478f86b02631670aa644e53e8a52bd8848d368c9206b8055ac247698a72c1d421d23919954517089757e2402f561 [3, 61] = true) := chain cert_182 (by decide +kernel)
private noncomputable def cert_184 : PLift (checkIrred 184 1019 10 0xb06700ecde4cb08cb611458ab844c570b33a16313b5bcbe9bdac66fc2ef11a115eb77a5e5d13a69cfc2246df7211daeca250898c2cd38ea2df4fc8436abc0d77b18d1f532be3e7d97ae6c8de37c94dcec5c6a89ced564ba4537e1ff3bc26aeecac00a153003083e06f5b9cc82f293262225624c95ed5fd599d013a1c23d57c1ef1e9d228059fe4d50a1a4ad8f166245a4b5d58010a3600304d133725303b3c735139aed7ca3f4d70576ce49c116d8f94d6f9eeebd2283821bdc2eba9a9c0e9500403890d10e5ad43a68c4f1d176151d7aac9a34da48d2882213aff39c25e91be5e46f10ac2fc [2, 23] = true) := chain cert_183 (by decide +kernel)
private noncomputable def cert_185 : PLift (checkIrred 185 3541 12 0x85e851b67664c0893d8975fd083b5a4f062a61b986401803ad474683075916c5b3d6ecbe7bd98352d9d2d62d3761db1e9fa9c092f24abc8dcc9d8628099dc6982c9bb54bae7b826b699749250b937426890a5587aee5d33a461c0e7a3a07ac2c06406b4d30f92b5b0583683424846dd58c47827a4a7168685fa82f2a58b327f57d28fc7e568b1b7573281ca981447d723dbb05cc6907c55b9648fdc8588d621350136cb94461aa4f31d1214848bb072cb70140cb6695dab841a22a470e7a23adad56fc370d18355b099ec8b191f0430f34ca42f0335c30be89abe696a5b18bc28d09976f86cd336e9b216376fba50458bddbbf79988cce10539ad74b4a8bef35858c2cccb285a9b97a99e898d84901405a9815d6691 [5, 37] = true) := chain cert_184 (by decide +kernel)
private noncomputable def cert_186 : PLift (checkIrred 186 1319 11 0x138a2b0cc12de18f70ab05091061a2f24ccf978110889329a95ca2f62342b018d4975cf2654a2c1c98f1a905c9880383e391f480e29e445182619205f8f62ae13f06ca51b903acf18c95f19342caabd337cd5ccabd0018561588f557ca5d054e1324f5c0abea7f4d9dad0688caee62c4b348c35c5a8d2492da1fb98651725c053151c842db2c4a56c8967742a2547411a37a8cc8d44d1ca84516033308888924464738d2e510f3c84e505e4ac8a064731854834a227d2eb40734f4cdf39110f050230d51b01746b1f14c2e304c3916dc6427baf12b52706bba85a12841745b4d0a0c40c9192e824e58e736ce823c9b183cb0c3a1078ef17194302688f9025044 [2, 3, 31] = true) := chain cert_185 (by decide +kernel)
private noncomputable def cert_187 : PLift (checkIrred 187 1523 11 0xa6058d364f8512c7bcf046ec1160fc00eb0856b0000554a544723e4ca68986d6d7679f80038fa53ac7b53b2b53d2e05cab510ded36289e3dcc5ad457c661f75b9942352ced933748182f21a18a7e4848eb4923863d35e072f06eb582a6554ae63b07b70704338e23f7a5a2cbbbe4d883c29845086542c3d194776928bd5527dd9e85922e3e49a1d2a72e3519bf7b966ec9fa50a0ca3ae98f33722ae5423f17c5c8c7d9d8340b570939290b8e7696cb4a32c94832332e6c6fcd5846b15a4adb4121a65402eadecb4c3829600c488446f5f47fe3c31a684535b45c21924baaa39756a8927bc9e9206e2c21254227b825815146be26f02e712e2c1c06d2aa111ca0e0 [11, 17] = true) := chain cert_186 (by decide +kernel)
private noncomputable def cert_188 : PLift (checkIrred 188 2789 12 0x31411d3a20fd9e57a422729a73844a8096b1ad99cd7568e70210f6abe7145aaab443b81a29077c48a32122169743f0db11070b3ee8055b423e89b3cc459626abe4b33e34094a29cd72e0e725b3334d262609c2301bb18013e4b27674ee90e6751161e67cf06f3a98d5a3c66264d3d527d23a6b63750578da208323ab8717154a7f01c3ee4a845296548e22a0993c24e29de00113e6685448f61fa6695e726a69a4ea0689f55e337028f6ec36e67363083d73897d87a30f02b6678d63253643643f0880ab224320c0d987730f1de04741c9d27e42ca73586a38f1365754093fb99e56a3205218506055ad40f49783919917d8f99f830aa6d8457dd4a543343323556988194162454760f3fe53b7240232df8624bb5e03013558c6 [2, 47] = true) := chain cert_187 (by decide +kernel)
private noncomputable def cert_189 : PLift (checkIrred 189 2903 12 0x5488ba97686745b5cd8a70678e529818e11152e236ab13f45f5a4d07d43bae67ec15e58c07701a20cadf93d5cc44b8352233ada04b3250c2dc85283b3a30903f724a74f11e18660d70750726d66cb185933ab80d7460187a442186a7d81429c944ba3f6421ac94e4de926a4c66790d6faafb88d6b77fb9e3a7e6105084e27373ce80d47a01808e261021a298a453964e88416d53da232baa640315183f4a765b644444a9c6505b088db677b2f269b35aceabe80293a0517cf3855ef4ff5d0ac943207a3f69c105c68620979a2f99ca99a5280e638232c0ac0c19182af90764d13aaf55ba7f13cb10a460a5c5e002cb3fb407f1398942b151aba1264b3398dc4b5a5855541faba35b85c5452089fa62a1380d81134afad5b450e92cb [3, 7] = true) := chain cert_188 (by decide +kernel)
private noncomputable def cert_190 : PLift (checkIrred 190 1151 11 0x97b171ce9402e3bf72ce68e23158b6954e7b965ed07cc9bd71bad104910727022593b0b3f8aad2592c6ec858b29fe2c2edcffa01062a61ff3e350efd120bc86ef15e0f92f698db9a78ad856b980d124836a51028956dcb954502d536bd94137d31a52d16c54652c28639484a0bf9908c97265cd2e2d70760ba260c203ac5cde1566c112a249ec896ed1a1a2d8eafed78c5724aa1d581c2538a318e3d61141c9ac28c226185120a54f6619fab473b6c01ed8d66e22fd0432b5f914152a6a574f0588c17726d6a331eb8802b89015b87493922a62536a00be398774bc46fb6a2a4bc547135392ece223ba7d60a17baad7b8ba51da7235ea198c8f909a169ac8c2754a918f873 [2, 5, 19] = true) := chain cert_189 (by decide +kernel)
private noncomputable def cert_191 : PLift (checkIrred 191 919 10 0x24fd92a74eca06a2d5405d59bc7e63271d1a0562428d02f8d5acf1661274f53dca5090c36715318f09778884d25e64783677225a10a38b6b954f79286525bdcd099d3820cc9e17c06ea724e68ce239d511130aaf021b031d21bee07bbcd6015946d58a669acb8b007cc15278152f0737e57076da66c70dd6892d32c9a293a040e68ea3a6177e274e1bd57ec123aaf38f6ede44ea3b1a6337f6e5df66be42322723f179308bdcd2acd998d37392246b53c85f8d86a30218e8d95d18caadcb615c0892a86af0ed2bc82bbce4a8a1698da6bddc051691ad4fd0cb53258051a6249ba0b6d982456068809ab16cf425cdaa [191] = true) := chain cert_190 (by decide +kernel)
private noncomputable def cert_192 : PLift (checkIrred 192 1321 11 0x24e2583e11e624524db83c0523d11b4b1454fe8bfc0e3a11ce9188b3de30d2931c4fa430b704426aa852d45a39e708e297c28747d14ba33d620175c1e5d0bb8ccb9610aa3877900914cc0a5c637b0fc0752c49d66456899724e58d2e02f6d8785763429e42f4a4c3d69e11d2224e7168be5d27d19527cc246b5a2b3473b5142e53e1614c8462453d8c51e455650b545e0a245c86d87c4e291ad484b496221ef6bce2d07bf66b83b17fc5c33ebbc942f59c20d0994d080910c4f15f0ea4e04ea536b4c14aa29415ce10b64cc24a9c187ae97c26e85bb377340bd4d01a38c4fcb33806fcabd9e09137aa0e100fa8ca20e2f41422cc79e4371455041d309e700ea01c9807725be94199 [2, 3] = true) := chain cert_191 (by decide +kernel)
private noncomputable def cert_193 : PLift (checkIrred 193 277 9 0x1d6f830c6e116b713c231e3656e391618174334b816006f561adf8fa6dc09240819090020a3aa85aa1a20378f31312aec920340154e50c3f25dfd1056918f6901487cf208148a4c2ef2194998230197d7a5c09079ba2d690ea06e53dbc47cee13261545d4e44454a43b1b55e75592ec94496c91d8d1441b0042e1672f4deeb6923146454f275a0ed188fd64b32a2b8d20266a859a840e1f5ba0756b81e62161ad9ca1b7ea9a003626b00446b68224a2de833d812ab279b444da092745252623883a9303245d23370b29ca1b0e8e816fb64ad8d44d5a0c4329a [193] = true) := chain cert_192 (by decide +kernel)
private noncomputable def cert_194 : PLift (checkIrred 194 443 9 0x309219f0be34bcc455258511c21ee172d8e48ce8f29a7939a37215a2274dade2d19acf33e199924616a04c61dfa0d143aa22292e62cb46c81ca80df2517bcbd33903fd32eebfdb00f1f09ba0705c7b1e4fa0b2baddba17b2a08404722cd3f46b29ce3f0b122c85136b02a3281845e7bcccf34162daefabd6119a1ea8b6c703b520de523e56a3909171a21a0c90ae0a4a4e2c92db9e706a1bc9a1338326976705d69d13902dd448f06fa0ba55a8d8b0951e149e836aa713945684562a5a6c8f4676732558aeb3d968475510afb129ca40089cdbad5d758a64ac48b [2, 97] = true) := chain cert_193 (by decide +kernel)
private noncomputable def cert_195 : PLift (checkIrred 195 1999 11 0x65f3d497e8bb28425575f675cc90a56cff256b91a056e45060ae4c0aaf985eeb2657ba52333a3650d43368741b56143124ec8dca7603532aef0e672d181509dc5f6d0da04d66ce9cc4c54c1a919e88c153a3203630f3c63b308d2542a2efc89fd1452381062fa886c9d42207fee7f2142a522f10a682ad30852c7676f4e78fc6c1b980fcbe439e58f32538882b6f19225271b4153c6929ee11ec5e11761f0942e65ca2d5a406cc0bc5426cb9e313b3a2f40252f9e89cea2c1e0312eabadecb547a1829d3222684935458563e917b2c2194fdb87d4e869e7ed4082490dd5b24d2b67806fac062a8e7704d96c994e11816e93a179689b4684b6b64ba4e63e119f4ad52745b4b2c077ae239d62c [3, 5, 13] = true) := chain cert_194 (by decide +kernel)
private noncomputable def cert_196 : PLift (checkIrred 196 947 10 0x5d850e68eac2db421f7a9cae06f4312e9ba272885c346c2e2d31503a5750e471a832eb7e89cdf6ee259b53ce2923ed8a9129c35c98b2f4891a919593bee6fb5b4b3e8428f2d9e394f8f95e28750c550da03156554475422e161bb0d95974b6df2177cb1d7ef573bdfb4873ac5020cc059d7c863a038db81241b54560b9324a0e6c28e501136d351ce091153874aaed137ab2cf154e5b66b589ba93aa626d1887cdacc02b4456f230b92644e0084df007ce913a114179c1d6b45bf6bbb4a60bd76513a60d0692291b13631550aa168a41cefc1465c4ba610da160cc539303ca34d059b31cac09a9cf50fd808b9c0ba31c75034939a0 [2, 7] = true) := chain cert_195 (by decide +kernel)
private noncomputable def cert_197 : PLift (checkIrred 197 1879 11 0x1513cac1e3eeb243e2045e916e3811ec23b4db4e30fb8d2cf5092db5a44fc6455fc27d81290b12c52c8d40673c00b3049b2b50c6c62adae4482c87ae01d9c925e0f94ec228a9ac63089767549f0cd0bd31d3cf0c93f5e75b5b114b865d14aa4716631689909f771c2cb4d9a141e36860d4210777178bd5b6fce03d631ecad4839a997cd1b2eddd5ef1722d50e3df7a6fc4adc10319e8ea7d0858f21057599c2983978f6d61cfec8987750cc6c18a638a7483d19040e3ba62401e6cc0c29654a3d3f54bf5bf9fb713916615a121dc65f0d32801c6ec356d235f3c4e7de98a0fb9098ead2e6346d532dd5dc79889f8714ac863351a950fa68b527f7206abdb4e2ab0f84db09fe541eb36b218b4b8fd4c [197] = true) := chain cert_196 (by decide +kernel)
private noncomputable def cert_198 : PLift (checkIrred 198 233 8 0x9d28b0cf2e40b7cd65d874323b000b129d646866d7216a442db0c839e0b03738b73c9dcbb673a29fb2710d83d41266e3c83bc6a9b3e266975d4e495f9722184ab7b45f21b0641e24916e9c0aaae7b9a70093926401ba802bac9ad752110a89c1ab4618ab126162ab8edc4a46b06705cc19796e363d4b4f35d5bb0f7cc8e7c31d22c1c16785484b3a5650787e0bb8433ee50bd4b1764e2d8063c1283dd5527f846c262f04a3d01b3adf82db58dc9a4c190e1f89adc9e01b10a0d4d851a9b64205379764b3ca6c [2, 3, 11] = true) := chain cert_197 (by decide +kernel)
private noncomputable def cert_199 : PLift (checkIrred 199 431 9 0x4e2ea8142da4f55b23a5ee794860a89e6b4db41ceda58bcd3318c1c08974d21620dcdf17acb0a0027e0132f5b9dea44966208f1eb1519e6c16034b2d7875789720f040b01e2e1a1d5d59c1c176b5fe567444685443eb11405b986918914c136944d869520aef000b9a939e5eac93f9940901540c30955b9973abbc5d5c1058f2c1f731a466e4d59ed0b3809e7187670751efd971014359ac9c59b1c42ae195ff0833af08d181759cfa7751d8de54a7c1f4ac6c7cd36f2fed4d1304331e27110b12d34c1d27b20dc270cc9be6629b388db4b05afa0ce894542bcacef75da1c059 [199] = true) := chain cert_198 (by decide +kernel)
private noncomputable def cert_200 : PLift (checkIrred 200 3023 12 0xb8e5849cb22b5d696a0f850e54832b5dc3c67722f2a45b7120522e72f8347938ba0463b5125219457b5347eb041f47c8543732acc7d04fd6893a39850492af0e34341cab4d1385141408426c298686a36926266f1197063ff062a396d8692a3b309a405810c588eba8614a447c94bc6d068d5f824281821135cbcd11cace3b984bbce9cd3b329490132544f4ef25aa9b9da24a93c23c1d8575b5440523c3648c24218fe1cf3814bd90231a83e91415138b24b60b1023e6bb77073eb3b204e2cc80c1e7ace8609faa0e2ceabf7b92288262c59b0b148705e08e14b90479e97663349645f76c774d9a283502a6c5b1d2274c04beb78797808ba800e7f252590a06149b5271ab95264018fb431761ab4d51cb6954751d95c63cb22c2cdb35b4a4ba8c8add99044295b96b695668 [2, 5] = true) := chain cert_199 (by decide +kernel)
private noncomputable def cert_201 : PLift (checkIrred 201 1171 11 0x3e7434b9e25a3a3827ddc1c793ec420e8c5d69d1192922b339159b848e06cf88a7a123ca2ac2ec676c4c91028ee4130c8e23c062cfc025b8f250fd0d940f61e7663524104a34016b1e7d4ba4dbabb8145c1f9127397180738756644452a38a3bb1fd280c452d23101b7b1f295129c4e7045219a14305f0c4a1c1e2a414c0b08408a454bf95f2c432d893c97510a03ea88556f49892f40d4e515fb7b5f41a8b42795e45491d07b5d6b4d712408762197b1383640748e9645f6c58de2bb80ee0c601708b055d0eb7e882f85f23de0b8e45b7c4f8d9134d5ae36ca069b805146265a1422224cfc1d510c65b1b036492872735f426c4ce6f56d80c586d1c66b5f5a817daab8a414fc202a257e304c5d3791a099031462 [3, 67] = true) := chain cert_200 (by decide +kernel)
private noncomputable def cert_202 : PLift (checkIrred 202 2657 12 0x6477816c865c4240700439499526994a04e58487a22b027773e27b4e375584a0da9d416971a1cf7a2594a0475a3e75a018e82528511617a1caa4c8f304e87e1c61ed41056d1b94126fe5239b05f870d54d3930a455802f5c14a45579a954894c4e515c4524b97fe3c55d98ad4e64779a36d764b99b34a1789ec8d742c66f9a44ad3c360c2f36e64c72a21a944724e3cb29d81c86830e43401094f3661251b68485d341b68a82c5c47ea2d361368d1c731b4ef97d5c92f64235525006c593761a8a473477d9794bba5233449418970680b9dd2f04c754e3ee9ca5610087e05aa9a17af6f703415864e7270519ff9b57c9a268af3e19b658800a4bd9a17c790b1eb6f29ed47b7b947190c7df32707334080c22913f07589fa0172f9c08d086999e611a3513f2d54860f09569f3a4b406 [2, 101] = true) := chain cert_201 (by decide +kernel)
private noncomputable def cert_203 : PLift (checkIrred 203 379 9 0x2642ced208ce5b2d6959eea505aa00248b93ae0fa485ca589825a58749693245704f6cbd0825442bbd86c252128b2d209841fc3c87815a4b86f449a99647a530266662abf674ee89319054f28859024bb2d856cc101ae06ab566191b1107c0021a3bacd3c2a0b09089bc85638980968a6495e81939c1950e812388a33e4336ac6e63ace26a9c950ea14ef119bc4aad2b50df67a14c1672556dab4ba9f15b38831e7b9c91008688fa3a548e2c8eb326d1ca80e906539a3652ac39062f3750410b073474f222b4229f32f5edc2aab0b4518aaa833bf526b3418a9af7041dd5f0f2901d6dd76 [7, 29] = true) := chain cert_202 (by decide +kernel)
private noncomputable def cert_204 : PLift (checkIrred 204 307 9 0x32c04ce52140f867123c9f974698f3a81a07681593e6d53a7054f7802b5d87f373fe509e24191fe8349a8e1e4b930556eba3c45c52ad6394522046c0563d253ab9dac8d46a1134c3528b02ab10e1dda0947d915fab65a420b45959490d0ce903d8c81b252408ae061b4908897dc7422805ea3a6465881f2652967c28ecd278395771816c018a563780485101ec4c6443022393868588c10aca2091921077bc20cf2068cc59b26504c5e060028f4cc4424b70812f6cbed4eca914699ead7f8fd685f96ca0dc1494aa0908c75238a8b4502c45e6d2e9217ef14cc158afd24cb24a8f5f3796450 [2, 3, 17] = true) := chain cert_203 (by decide +kernel)
private noncomputable def cert_205 : PLift (checkIrred 205 2591 12 0x4fa3a098d5a76079464ee2b69076ab5524366994fd3896d45da6955c158f63da0e9ea5ed01432496a4163478839414d70db05351187913f1790943f43af8926468cb8487a494479c3489104ca2d68519477b62c33b58906bc48ea176d925c11c35398088688f9fe1d486f3363814f976469f58677d8878a18c68b948d6d74136e676e1573f925495466d0e41c74796921c91025743469657591235d42af9877c29395a041f4162a82659f537372f2b014e5c20c30591c686b7bb9df06e9040158397cf6aa58802178e6f57f377b6e19a15205c39d15fe2d791b5a503a36706d4173e61298129b608868168844e48336835a73d3d04113a595782f72a93612f8b864f77f72f9c98d21e145502e1823d495093076c8c07986d079d84e5ae5674e318d5231a16727c0010826a19a128aa93d3cc1e0 [5, 41] = true) := chain cert_204 (by decide +kernel)
private noncomputable def cert_206 : PLift (checkIrred 206 1787 11 0x1562e1c12c60c1ec38ca1ec82d998ff8836c6d7cdf36c79310171a05ce4867f0618e9ba2296bda45437292182318e8b2dbc0f4de14082c928a8aa616a0675c75f49a09c1309ad2004416b2526dd86e19455718643b68776a745a7dcdb020c93f9251b6c0446c3160ae27055bb16635fb9f7299cd725004c728e77a1ec48a730c45d56a5608150146d5297a13a9ea9c466207deef7510d006fe879b42bbcd6b127925819e48a458919d621d1655122d214fabfe4f76c224abe466bd40a1e449fa1f4fa827b813ae54a56c4ebb12b8262c3a193cec95e711d8bbfd433d90f2bb9274f51fd66ce0f7878675a725551e51823565219ab2791a7b3a86a068098adcc498ad69ad58369a13c2860e30d37de9471c69b2a5e4fd78bbe5231fe [2, 103] = true) := chain cert_205 (by decide +kernel)
private noncomputable def cert_207 : PLift (checkIrred 207 331 9 0x1e94c2c024f27117011204c6d58459086e8fcc1d4bf6422c5f4149a69ee9b3601dda2435b8532cd8fc6c9c782dcc12aee8d121e23f35afc01292c48036c18533d9a325089802805c214d310178287c331305da8b5a20e49b42904f80b2a248c8c84d881699b25693ac870e0f174daa81b05876f667cf8ff3717cc64712555167d420c4210a500fc20eec90915e787017506760b489dd1716112c2646c450d57ec2384e291355ea21db0e86130431756bc582a3534167ed4193619ec6460ae02576942a02741825596e17d1fcd6228782d5e410b8d0562d3cc8830f245c4c413d50339730644d102a9b [3, 23] = true) := chain cert_206 (by decide +kernel)
private noncomputable def cert_208 : PLift (checkIrred 208 1049 11 0x4b64c0c48fe562c2545a625ee351484006cae489d81a3ac4b01aa8a15e2f855af00d8c88b9ad67a8bd855b510f656d8e865490de59636d364469c3a2f33e7fc879f21c697cf718216251890a5562e451ee8113402b910b4465a07c68ace244c789831e6ea260eda2e7f4d10ef17753a615021841908e5249047981b84e261352ca59d2ac5527886c02e804190e702c406f49df30c3224605281a3c06f1e02a924ed74e4a5542cb69d52f839467c5909668622d3e9b54aaf91c2ace092a34d23205845f81db1e7b05cd7390f7fa6cd8e27a45c1310e0cd5cea294e3d43308b52c8683e42951c9c974a47c0d8d279e4e884b140262355917434ccc98303d0a25ecba0aa0a874cc03af5c0b69e61e34e6245f621e16c28107b8c5fc700d9a73 [2, 13] = true) := chain cert_207 (by decide +kernel)
private noncomputable def cert_209 : PLift (checkIrred 209 2647 12 0x7447ab3ff50b1db0988d11237072378ec49046c6b39a64e44d849d01914a7382855da3543fc1bf5354e31bf0737cc45f7dc1a98270735a0a455aa0b79a595a8419276310c39c41561b26c286d7ab3f44e467a2a17cf0638076289632098b73926cc4c1490a3497331e5a091c8e85ad10b6318d714429330f8626992834607a37ca26d7e279c95c4fb36a6360aa25d52701b3482b05774587f278325249e2d67d66a403086000654e5c38e86f393c1b14049e94cda251d171a9f17d63f188462c1fa29f7b69836307fa8c53e44f51f355080c9086719ab5713098410d6171a1f5d379a8d0059421a28a560e63d65ef80271c10307437222b1eb7cb3b84355c7a2b6032e07ec0783e085470c4f080d22e7896596bb9cca4133571a3a7a0e03662c6934614c7a046a432028d9a56e6a070cd2bc6615cc90d7d629b [11, 19] = true) := chain cert_208 (by decide +kernel)
private noncomputable def cert_210 : PLift (checkIrred 210 2531 12 0x94906664621893e4b30ab58540c36988211d7571eb7184565e764c55c93306974a75b11c61331a9be7ff6f132311a8b210c76f1bc4a74394b544160696373d60a62f85b7ec0cd0ea52169b2bf6545983210231565ae1017b794f3da8268503ec36545319567b3e655e4e218b6e77298df27a60a8506837a17b62f57478522e070608b34643f06e5590db62c03a6525fe99b02268547a2f46280ef99d2c543d28a5626b94ee1de6032e387130d5d78187415f802f8b71fb2399817d27de36197964d8c25ae78f5a60f08a825d63a27f16e6a72bf30739478d4241d09d47cb64b8453358c637d68864e7d806f93a3701c88c89573df4702df6805c11fd0c33c106699982a2184c31d673a58e6813c692648363f52935745385e2f169977e7ca14e98b56b56d9922f47a30a11b816665d2c48643504135a27752785b7 [2, 3, 5, 7] = true) := chain cert_209 (by decide +kernel)
private noncomputable def cert_211 : PLift (checkIrred 211 3257 12 0x130cd2501da36b94c8c91d8c625ad01cb4567cc43487b6e256b85a32bed21a2931eba757636259a2972be6551b65c01a81c63590318a692cba4b5405e77b9132bdc80b8090d2320af827aa870fc0e3237b8b06cbfc17281450f22db452dd78c7eabbd4d43e19b682f9cd2388d0413b650a58c485c757412b2c38d6fc01fa0107835b2eea68932893b529bf3ff221c244b8c6298e3317bb0676af20c84e85b8dca19b8721c121742abaa667a67e804b8b3a598871c9707b109058a4c7fabc8764fe598030791a3f2d49864cba4b6956bd4faa6d94133a4688242770a189c954c43995854a616c4a3b5131a54791ce4ffc2bc235bc62908324f392651a1ba3061e9bd2b1a2c7c092e390aa93dfa316ef61ebd006f0b046f2d14908b4aeea480a85f286f826a2232facd03585937d488aaa01e9126c12bf022aec4303b8 [211] = true) := chain cert_210 (by decide +kernel)
private noncomputable def cert_212 : PLift (checkIrred 212 1487 11 0xc70d5609e787eeda0f35525163291d9e89c2a84f381380431d12d459026ce985d8e8b9dedc5a9f2d00282e75f13d0a326e2ee955c6a67244f71514fc1090f056c461d025abba8da1b19584c75304bf94cd5b2005ee7494952afd52dd0425965eb432866849c6cc2d322c4cd855574470deecb77e24f0092cda049c65f33e69d7181ca668873bee38c65401c64308133b5ac5313bb34229d3b0804b3067a2946fa615870a052c4cdcf59b248928e4c8e76a554370e17ed1858b24d9aad348933e72463578b5e2965763e4448dc3e5beaa37eb63d1a1b693f0a9ad00c88770ead8ca26f21c5bc98415652d8d8a738f21951fb51610de2b5f5cb6cd7a3e80b8e220533a6068415c9c8920631ed3440686ceab1b787b14dd851d070bb55dc880948343390e [2, 53] = true) := chain cert_211 (by decide +kernel)
private noncomputable def cert_213 : PLift (checkIrred 213 461 9 0x1409d0715e44e5ca1d6ed1da9a0db08f1417693ab8114ce350e56e2ad86bd1bb757d1224c85e0350101726ed2fc50baa888a7bd83921cfd7f93e4c7fa6c54f27c150f11dabd8a54c195bca25aa78abc996fa516aad3c4cc462b55c918a0ce06a2a95daf95ba4c4f6d050265180d5d23e1d6467d81298c3a18461a24d72f8c7323e4767378768941517818820cc34c96c96e739f06e62cd8b4f4114c53d73856511188bf66d194b9acfc59f44e0443da31929d868817c01e87bad252f38ed407ada8a18cee4617c3c54fc559065581f2b5dc069d8da7520e2462891261c881a842537fbb519f072c14c4b0939ce024b5b [3, 71] = true) := chain cert_212 (by decide +kernel)
private noncomputable def cert_214 : PLift (checkIrred 214 3733 12 0x44ed9b1ee8548875daa05b1d89cc324d2446db9621688c001ae2f71d1a305be66d3d57967cfcb2a612bcd6481b0e78b13060e767a27da63772e30e4663398c26a3175836d33008aa0e60d5d848512df1fe5cc4a01caac203bd50861108356abf68e3aecd9908aa008e29eb64c740ee213b77a144a4e2419fb64c8e829ddabe68f70f23fbb0a7f7a2570ebf13021fc15bbf0dfc6f03ab6c2de6e541d622775a46c6fa1edc24abe20526ec9c4d76ae1268898158a35ab8653841fb339af8a46bc21867e73449749ef9c6df5d237bb0c151d2ddc4b81e8fb6cfd0fab37682410da4ad703606d0508eab7060a9269b253a0981f2bdb81344a1d9969068cb50750e15c4ddc4b33f489308d7662c42f89e42a74d0997b1bfd80ab3c3172dbc05c938e0e14b7974e4bfaebcc01685bbb06143c1e3c7172047191dbf0daae867ee04671992 [2, 107] = true) := chain cert_213 (by decide +kernel)
private noncomputable def cert_215 : PLift (checkIrred 215 2879 12 0x54e3ec66b5a19f58531b72fd5dc2246ab61da509b06271683e65e976a7bc11049b9a549c25a6066021009ba1f492e4e791533db1144b15e0005297ca9384b639462c8c4b3e77059880778328e5880001753b77859294fb9ee8b65b855647660c2d07fbacc33085e40537955b02836b2cd51e474adb000862318401b0789d7450490236f6863aef59c4ba1f779a0323e5a7117f95017e39998838e7f278b1f52c840f36c8eb6a67bc1580d55d912827fafc6e068494164d8400e6a8eaec6f09c0a7212d62801461d59c1fb19ca720734b32f743f61689a32672d5df5ab7ea5c921e7256839c774da1a9945352bc06e6d054007e5a1070afab1baee3d61c45abaf6a823395ef0d77da2f383c4d424e04661b4543147122f8b3dafc9d05c1a183e3598b103cc6337817826fd55804ba672a004851920479e8fc44483c8478c48777882ff [5, 43] = true) := chain cert_214 (by decide +kernel)
private noncomputable def cert_216 : PLift (checkIrred 216 359 9 0x6bc14495162d75fd2884550e2d97250c95510b152ad1da62d10f059fc9d128612ac6be060488c0f1174cee813532ba2902032bce2f20ab846873c93d15d10633288cc785a50d12fa73508b92c942f41942a68cd368b328ba3e0f69b3d6624a9a90c6b22ca9c93608d49116401fc4dd5037ba0cf10c3dc9a8d17180cc5a4887864b1422d4b8eadb373b5be719a4bac68c0917e403f25459b8d68ec824edc9cc9c00841f0a16ed15520808756da96262e69506a137048a08b481db4cccd8041785b444627688390344a8e515f03dbe567435280e130422ab385dba8915e9d80182549c2f90564a28e1066f43048471e9cc64392a [2, 3] = true) := chain cert_215 (by decide +kernel)
private noncomputable def cert_217 : PLift (checkIrred 217 1697 11 0x26e4ca0dcadd263519c04512337e7757fa916cc439b63688644a575a213d0c2960c4cb910890ee66cc19511733c046ed2cea769a8e2e11a51b780ce3547a3807b6622bd2fc0893d3483d2a872a66f4696220b1d04d3979e7dc8a9c57929108c7e7887a3e98629798ebbd1e92c1c107c5cace4bfd4e5a8929bf31dd0a5cd62306b0a6e09657e6ed980425425f43631f2d09a86757c3d491f6c59e6409f4c065525abc965cc0b0476c1e0be62e2b14f88a3f41b4b3e823b260e17084e2731eb68c65d617e6151ee715f49853fc076538fea5e6b8badc346080c0c972461ee91889e6edff6d2751b453b5ea1acf320d7fb0c283284b2e01ed9c9fb9f37aff5a85a0a54dbaa2b254e2e6b53bac7d4f598fc32a8cf1a72d26341d899cbcc601c864543987ac91ef6c05c4b336f [7, 31] = true) := chain cert_216 (by decide +kernel)
private noncomputable def cert_218 : PLift (checkIrred 218 4621 13 0x234a2458e2b8b84d457a2041099a90b9a74f17c91a60f58eb330409ce5281cb608f646011a03b3528b1e587886bd11cf84140a8fd820e3a1b0bf64bb0dc5579965d3902cf6032f9cfe2e357453a7a31c1261dc9edd58e3cb5110cc5d768608d32231226be302217b8ab881031819c4c3e42668488257e414c2921c449d870e52d1bcd83272761b17f125e9ce8180608ea10f10b60745d9028d1bc0e5989448d75011ca294a0e4149ce220245b59535b00e86630b09c3cae04fa1f9316d8880f41b7b9e55b672e270b7211b218733c3deca40a0f19719adf0ea205569215cc41015d0bb8811839a4f13d316343d658986b466f16e177329d862623564280e2f868d7629b5d86ec955fe4324cf20772c6869e1fe68c359837cd46c290078ec0656f471fa9ef8be42e8023b7b979237a23ac425f360988cd3a7590249602190e9af4cca173c17cc3c9e384833da29858a1fc91bd4ad0b433e43594e8f77065411cee832f [2, 109] = true) := chain cert_217 (by decide +kernel)
private noncomputable def cert_219 : PLift (checkIrred 219 503 9 0x19621d646b643f5e8ab21ce174aac55487b86c356cbdd43fca786b5c88b5790d7c40ead11e5b05a5f89b52ce388cb3e9a2e13bbe1043882e37ca44725f2b59e63d241ef9d54e3591a1a60f13cdff7abc043af7c6ab5566e16051819005ad3c33df418abfc5393aab62c77b4b4b389c6178f07f5a878e98fe45f46f15d9eb7276e97d28154eecebd608434dec73d4aaa60f480339517b01a78b3b95d0d7d4b8c8f8734e8511ae24b3af72ac89402d3abda65c58713296234bc31bb5729c3805c66b94834d7e90f0f2867f71a962ebf6428dc3b6e8da630cd267da13228e8f45b92ef26e3312d258c0f707d0f934982a55ec1762e0556bf [3, 73] = true) := chain cert_218 (by decide +kernel)
private noncomputable def cert_220 : PLift (checkIrred 220 659 10 0x971ee8d94709055610da838af6b95d9ed7e240db7856b11d0a6ce2a019f36b1d826c4d718695de4861d375462e28a21a0271889016a811708147423501953306340751d478541423d984bc37da04d85f2d2621d4936dc030dc692467509e134d27882c440516d338e948a077924aa10b54a1871982682dcf019d499047419fe98e22668385d41f0723b5464e4f5429795a1215982111120440a8e05cc7e10936002137091628c2c9b08b7cdb17557108c10131ce8bd8f2517f0aded6404e07964981919452a70ddc4a61f734530fe0b6ed7e421002e44a3ee282dd89885f72cc04469572dd369540a1c4b5488d243c1261872210b039252448ef1ea4554c0165d6734c318e4db000749a11e8ad4c8a8aa6621e [2, 5, 11] = true) := chain cert_219 (by decide +kernel)
private noncomputable def cert_221 : PLift (checkIrred 221 2857 12 0xae709159523b8704738a50291ff6f14b30a94077a1a9320d14f0630800441bd3c62ec97353435a55a4deafa1067386ca8de8d97002bb03a1d391311b64a42b54626b2341ba21963a5e347e09ea3a86a34d8a6ab04fc5b647d9bdae2366b0e18b2936357078fe71264359b9c471c9ec9790ae47070b3822c340c55976849d4121621ec8d36744157e25fc2e02083d95bb4bf43da0576c42ca65a158386de5b5334aea9547ad0de05161386d81c43372a8d6a063380308428982fe0900537593ff98eab94dab208362a85e378047ea8a2229843ce2335f726104f9e443044218341b5ea2fe3977fd92641e4831e668e86757d07a8029334ab12f2898850be508b2604e20604702b69b8d770e4527f173d75da3e855a9f7f34b20a158672b54349b793b16aa17d45494af59f63f4a818ba808599820e676b096b25a5835f9a86a506c322763837a5cacd903ac9 [13, 17] = true) := chain cert_220 (by decide +kernel)
private noncomputable def cert_222 : PLift (checkIrred 222 1657 11 0xd2051a813e5f53c717e37ab3ca12caa0673cf17cc4254ac7e978e92f10f2069264e93b4222eb286db21b89da652719752027f91257505550199aca7a53857fc7af02d58424a9317032076ff417232e9a6a82e5ce3b9f42ce9e85d8d735a8c9bc5ef478cb1855f03d92cbf6624b1e3d51049e7a075d096251213904029392a800d608143a82bfc273896c3e27a4d7502f3e67fcda42238bb35764efc5e70235336c030077f09e814aac69de3bf60506fe7f0c4358f50f0b962f0c5697b81c70c2da88651c4189fcd4a4aecb091c7aa682d735d3398a51c2f664b976e2c3caf76c740dc266aa94995f4cea4ae3631a88a0762091182b2732a1d53912f09e020be0ef758512247d08f51a27671d0246cb9f5186fa2aa4f52b8be83d3ab3882ca6dfec39329660d669b71ebda06906d36588c7 [2, 3, 37] = true) := chain cert_221 (by decide +kernel)
private noncomputable def cert_223 : PLift (checkIrred 223 977 10 0x3be554fc5935ba42704cc00b40e05ae9e189702ac747e6a529f07084c1c40284bcaf581904cf3342cb1cf55a5122d5b535be39aa916d3a6fa545f7d592f721d4518eb2f6c596450efb2c71f6b46ee4265b4c8983b9e83e974c6b9d44dfac462ec545184f9b5d56236a995afaa13175cd40ab2888037256d04b8a154cd74f323439d49c935cd82ed0c7ec03019eff34708c09e0929db79f19013dd5a99d440148827807bde1a95232a2e651d6efae3ba07350059d0cec2b432e5a8e80e42337a337784f9f13761739c76dd71586ca4c748c94eea9676e7dd3a287bf844e03055089831444372defc96a19523ca3eb6cdb135c61706ec15a16df5a24578b037eed6921a18e1097f8be24a212e70f45e7bafc70ee4ad7adbe [223] = true) := chain cert_222 (by decide +kernel)
private noncomputable def cert_224 : PLift (checkIrred 224 6163 13 0xbaeb14ae0658c1ed2f01d3d16524800821a17cc792d5280fa0e256354aea0f50c38a47402d6d6b6bccba0fba4ff5960e1d2e6a6905405fc0950b6abac5f68d43cac02b4acf2100c9dd01690e48f8bc219eee14e5889e81b696cd0d5772ec2eb4e512ee3bd2f4d401b0a834960617a2ac18f0ffed1276bc718f4a50687738c67becdc311570a03d17c19e8cca86b6e795802e5414c3f0c7bcaa47eca592311564df1a1ba23bc6aa058716950864caaea2ef545db0d3af4b52f48e0d45e7a3bed183525a27b3582f2b6c535036a04ee6f50d6b6e05e2df354a6002e7529a7fe38f9cd12fa6214f098883e10c3950e2264780255abab649ff99ace195235de74ea3060e94c289dc8b015909410ad5c0ed571ba3b140e880a1696b2822a880813dd3b9d9f0ba72c946a6801007378c3249786a37da4ede3a23df0b038d47ae7d02010539687250be482eabfa6ac19f330534cc3a9a409c02b134b7310dda2f231466cc6d9a4c8a0a823d9df8cdb6 [2, 7] = true) := chain cert_223 (by decide +kernel)
private noncomputable def cert_225 : PLift (checkIrred 225 1489 11 0xdb9d966cdb4455b4ace4ba64508ea12a201b4b485a0c631f956a1fada7335bc31cdcac23fd064785324180c10a1cf6c9418a51e2dcaa25701fb0c4aa43037865dc7a2810ab995d209404324d41c592c099ef18da5e41937afa986caccb3cd0576415aaca4369313446b2026590b1e9aef2497607d384e05e414d4e225502bf101844a80cd72149784ba8394ad4a77c18718a09468e73c11a27a3f28e0c4d0c14034696609a192780e0b4d9e3f52d4728150c93f1262e1a5438abeb262649fce1a7e9b02aa66c6f568da84a044018842aeca739ac3cfb09a2181c02596f6c74bd86cc83d887a830c359e8c2384985d03f5af46d87b325fb9258d30093481e38a94c80bd70d41095f8330284b55d39944a8c8c52fc07d0507ac3c5e6431fc4690277417654241d4887c1cc3a6716c55238c2249e951a [3, 5] = true) := chain cert_224 (by decide +kernel)
private noncomputable def cert_226 : PLift (checkIrred 226 2851 12 0x8bab094d24809172dd0fc7471d873f4313722946af0ec96524458f5b613c685854a8440554630aa1422976c21a6205e145896a7d23bca402467c521339169756c2f20dc32e3c749049456f63434a95e37933d98f4b917db0c0df296797064980a8e27454a8370a154b7202189c39a1a4b0a94032590702579ce4a0a4285e13071a03516349d93b620ae65140e765428fa9d1fc3ec076a907986814072809e402b78e8c808377323c62c06694c30593d3d819c1ad406976a2503e30931e5e968a51b1458d610b0a497b4460273ff5332fda6236a0739835ac26e0d0592964adc1564a363542b7ca52448243009a8a25d18d70dd65b9637dd84c8f25e53569109df3709887808395d45be5ff4ce23523642aa446cc33c37739485b53771d49d609a8f18a95024a7ec55c8866d79bf8444418921690891fe1252e860265855c9c16c61af56f89503086577d3928394998a660c905 [2, 113] = true) := chain cert_225 (by decide +kernel)
private noncomputable def cert_227 : PLift (checkIrred 227 719 10 0xab299da7e643b0e749e9ee500625821a5bc93070ad1fecd15c1c679a3916233a16946db72b82a5b87ea4422b080507cf2888b8ac6053929d77e092d2a562274152a988d5b96dab2be0f6e94f55e6767e0e8d9f05ca1373a9103ce472cee8352009dce24d2086635a4a38a0506114fa1d8d83a971678d69388eadcfa8e1973541e6c5fd4409b23007735a98b98214cff7198f6d0c6710ca20050aa952ac1e939e7a0bd828e277505ad51db17bab870c0b114636e11f0423f718b6828f330e113c5321e9262e084a79a0709119d0f07995c9384f851640ba197a044549d3a5de09b49e7aebe6a0b8759288c424284eb541bd9a1100c0e71222c345af3548e091131cd468ed58a60a980e4a35cbd959a36041c41e24aee8c4055d21260 [227] = true) := chain cert_226 (by decide +kernel)
private noncomputable def cert_228 : PLift (checkIrred 228 1627 11 0x7d24051ed3a0913a4ced1a75cb19104704e6e58ba370a24facc6388aa16941f1f64dc8eab302d98edd0a38a420b16085b920a4e02672cb5f75698d427096e2de4836ae685d5633a1603aaa22f1ad971cc98dca4e8a2563257f31e9dca7410a49ca85da4ed55638aaa4d16daedab88e77569a09b7663d439ca4a27252e915235655c0554b25a4d03248509e6d22424d2be3ee9f142c9ae59752b953a6dcc7ac00c194a114525a271315cf137ab291e2f59187eb23bde0a63b27b28a2757e0fb1aa9cb0c92c12b708eaa941aa4aa7a64c3230f8da83c1903b553e492153867f52d3dda5b3771f0aa224a7e22849c5e2fcefd4408e4049858dc5137e6e86028f70431cb734ae32e0d9577b65d084a5a94c763381c87f8ea31e57b2c4111ad3f14a0564331ec037be11bfc95f612dc121358b6df5585a62350f1083 [2, 3, 19] = true) := chain cert_227 (by decide +kernel)
private noncomputable def cert_229 : PLift (checkIrred 229 2381 12 0x41b6066e68165e43408ca2a18fd2df6531607e25506df5922681370a434c57b7f88fc7ee36c20591d8a345077951b85650145d91c8b051e8703524285c10329452003268386b366d7128ce4cb4245cd93e3a385565d72193436292450609c43e6f901d39f84e59556068c6d142b85c35b04393d30153e0ae3e65de30b82a7535698122b537e0a68727ad42420494646a50263f2d884f7903c66389041f054652701432f3cc8d82eb7675df89923c3fa13c0f41378dc70d01e3714e58fe6194d17ec7850473604b98104d81d63d43fd5050fe9376b00ff03869a57a33a82e8733f951387a75e7d42ab5f61b04eb1dd4332c852723f0ae0385c965974d4f07c41992cb5a113d05e1f468729f4078cd74c4bc29323213b1c36b46ca6169213198aa86502365f5bb3134695988078cf76c6291067954b75f608085639276f39261794914191a6d229189b6d462f5c07ff0c42813c60a212b083 [229] = true) := chain cert_228 (by decide +kernel)
private noncomputable def cert_230 : PLift (checkIrred 230 2671 12 0x38b7c72dc7cc1e82036653837868fe5129959866ea3478780ac2e90c036249470e10a24045d9be4023fc46b0c4a0759f7dc75725e34374523046838b9b996f6a318183920c21f1c8a2d6d40d690d64c5328c354e6a482b92c7ca4b84597f57a82b398b18473ea0d9920016ab7796423a31751c140b57f08871e3702b21157555755649384c796b371a2515c2e27695db92415e88b8c20f244b9d45a036b2d96d39a318b7b050286687485b1323da2b272a69374d94f10803979469a0d493578181401b5a39051048bf8179e22a432a3b028e14e0e783133760e8605617ad9364788ae9152c826e22d3d86d90558fa3d5270a4a35b7e384d8dc9e260e01c7437c49630374ec04e1a27a79451f96551468814d829787806b98b76e5f12870fd3f00a51d9a4f1812b12f34d353a2538520637ec1bd83834c36740592e1ab8679bf0a958944c4ed3889329b439178509fa5772e97508582208e5a9 [2, 5, 23] = true) := chain cert_229 (by decide +kernel)
private noncomputable def cert_231 : PLift (checkIrred 231 4127 13 0x30eca2674234c13c8a54fe12a599e4fe01aa7c789f54827950d9bfa504cb792bf90987a0ac2057267860694d585abe41b4e101bb2d501fed0556294c5f827a442395793ea32a4c33094c346f420c0a99d1232e11824a4c587a4068b78580c60c5651234e4a04544c03498fa4a73a32121618d9c1953ae8b8684e0c59c3d2be29b16f9ff1a688f01a205343cc90258ca568b3057b515065d1bcc957aa3e68368ef522610e139442d4ac0b68e145754ad27bc6f6a994992088f223ff3eb130ce8af4f4c8bcd58cabed3731d8923aeea13222cd82812210292bd4ba3637c028a0b90a273710af1c7016041790105aa7f87893a81bdef4a37c972d692575727b6fd6aa6925402295baa71f0d3bf2cca076c3152bfd6183053a2324d1a66c57010c415880ca2a08d11e942864f215549b8df51b61165430e984d88c554b25b86cd2b78c5e8b22492ee1d049c13bf9e7da8ea1d1ac11e9e9ae8a4ac8a944e82134be8414856e0e43804a4c8eba56408f24f847f31640ac980ebfe [3, 7, 11] = true) := chain cert_230 (by decide +kernel)
private noncomputable def cert_232 : PLift (checkIrred 232 4751 13 0x37b8d51af07824afc1602988e169ea7463b2d7019b1fbceb22d428021d0bff00f84838be0ea9c287ac1bcf6b23979d82997df07f1069fe5c1058905f2688e571427e3976ce50a7248c220a5143d50f814a8e060e36e38805848a8c4612f3c732888151b2684e4eb26ff901807f0ca13132781c4d125759ef116c8521314290d2afa77b3aae5c4c5711161e24df6e066b79fb02522ea6b5951d134b9684fbb7df78dd08fe0dea45003d8fb3db94c4c3f282b48cffd1890c7b7803bc2c009ebfe17d649293e072da58fe62e9b9913e882366394e59a686d823b4fc4a6a9671d46d16eee3158db8902f886e07c20d022693982d0630e2091339d2934686a953e395b973e3260c4b991950b7a4043f8c21e8ef7a5157954b14f3951188b30e3831746d96e238f1c245543548ac93b17b9772ada3afc40a0a0e9a84f34e598d13c8818ec440e5d81d4032dd5ae397caab51af005d7e1989a30c7cd6448a31312b4a647b81ccd678e20019acb643d641f9eee51c3220d611bda6a356 [2, 29] = true) := chain cert_231 (by decide +kernel)
private noncomputable def cert_233 : PLift (checkIrred 233 479 9 0xcccc65ace036c1848a313c14acc0cd5c4f350e3e0de407ea5b11c76c78d28bf2e7a0a21c00978225e6dbb11124b0d4c11bb36617450c2e78f478cc171e87172f8bac6d6231af66c21a7921bb3708b36913d08611d00e672543b370679d45c972c3cc44445da1a7251972aacc1c88024426434db78656e244a7e626314b4d6ee063268109cea392f24216a099cb28109ba531f6704baab3d77dc6eccfe64e6720079665debf66f5ebe2bde8377e975ff2e11d28a4c42751786d488edb5a26bf229ef4a1dea285cf60a23660214724e36d18d06cbd9054715f4bb983cf5cc91acca03d511aadbace71e3250d325518f8fb5dccd00a010d8097a9b4704a3579dc801880f8995d09 [233] = true) := chain cert_232 (by decide +kernel)
private noncomputable def cert_234 : PLift (checkIrred 234 1249 11 0x26903d7cf29dee04f24a13a0e28b8b25c9280ec96ef25c042a8f4e0cbc4bc10abcc303f8396aaa3383e2328a25dc8142855da08cc5fcc253eba84207a485a3b4b6511a0bcf10a5e99b41d8a84398c8f53668bd223d50ad0c5e22eb056209e9b617e2431624c546c6481faa55268f164b1563a4b264b145ea4747921a3b440d8423e2c90e1288cd7184e45a19620a7b63681b5f2045023c2744b0929b788ee400aa28212a1e847992522e4d414ce274aaa673818870648944f83916a381e9748215089d7554b08438eb3f40a4c435e93edb55d8f9482ff82dcb386cd7a002a4944515c43325c04e4c3cb604b3140214a6db08561a1954f128b5b422a013ce41c22c68162c32a6c48b1d3ccb2e8da82eb13168839a7a6e8186b4190688dd0a94fcb19a6c4d5ac60246901188df94ee26073568648cc8d237764670d9b350589b98904c [2, 3, 13] = true) := chain cert_233 (by decide +kernel)
private noncomputable def cert_235 : PLift (checkIrred 235 977 10 0x2eebe17255e248c8e50485ce3ccef2b003e62d57a1a9d5c7db5c96e7b03a9f8915ae47b48c3d08339918991d14ceeb83a4cda4f7e78466b5d551408f3565984b629adee932c0dfc8ed3d8d30d799baada7eda94fcdd943d58d38e864d547b93aad66301a25d01a7c3eb1b114857ff0a9933bece2d8589bc68e88ba9f188cbbccff10afea7082223a455655146c26e2b98b98d1b79228f17eea715c0e7a80b7e05582f76424babf34cd2a6ee73ef0960c323880c5ebee143b8f8c7584c5d297e2b80430a5b779feafb49b2f12aa5f6d7ced549fd504ebe061d8e15a4548bcaa4e98c30ac2153e7bbd39e22a57533d0dcbfc49e9cb2c911babce37a045b15e280f315963068d96fcb6b29fd534b1a9846f129bd50c5124a68685e9e01fc95487c721f1910b507f [5, 47] = true) := chain cert_234 (by decide +kernel)
private noncomputable def cert_236 : PLift (checkIrred 236 3011 12 0x255f32ce1fe4be4cb605bba51d3964cd013496b248276441ef75f0193a327c6326955be1404e666602783da6256e60ab68754536bb13f61470ff04800467f6ae1e39e9abcaf2524a2f5e5b9f2543f3a7282cb2f896b1513cba099da5869d7033e13b994c604345b1928d98b6903630691106b0606aa741b55c373886b9045475c8e23c18335566473096d57435809a21153701a03870cb37b37d51137425f0f63d059258947b9ac26a1b894ca0746065fade2ea64f9196d00f613a17539247b294ae68785b1acc90507d34974312208813e73e428a453eb0f39620286e53a82b223893734b1150a06cd5603fb0d29b6a7e31f726197a0167dbc1af02ac63d29f1879db497ba03cb80015d1048b402b46ca792d15f6a3d63b1d84c177277231c84c5e98dd7ee35cae054b5921b548508585897c86d74b01aaa1b9b6e35dd47ba249b32671533ed04632ba071d7420916798575a47484ad630491ca615dc6da623952 [2, 59] = true) := chain cert_235 (by decide +kernel)
private noncomputable def cert_237 : PLift (checkIrred 237 5857 13 0x14e718c8a10b3876f4e7367d8054864110c366763ee4420abce420b9094c93406c5f74b4d7726e50108ca39843115f06241c2519f2519c13ab5a5b3ad64ad2500540681dd81b1dae1f7a5f5939fc89a0580a4cd1936953dfae062910214a057c1416aa79e09c2ac0769a82db835e7711989a80f9f0ac418338e8cf1c79f9543e387231bf9881be11820e59670a2cc2b1fb2ba415a32073fb03239119a9ef8809602c3228382125316e56b35704cfed356d10e18624ff296c5bc2338a606a8b4cb88a8dc1c7b1100ec6840e0723a1be8150eca10a8fc25cc19061484c74d43b11f3caec54447981bfa968c36c5fd50154e90643f0b9e6d24e268770686bfc69982cc1acfc40e0b0dc2a147049470345ea83b1967ca11400b355f70bbef6b5a69b0c787b0f4681367b9161ca547f726d3c242c98c80babde0a087b690ad79b48a0c4bada108969c18e5b62ca410c6099553ce923701bfb8921a94c819343f963b4bd19e919e0f83797991899f40085235cdb9c060245c632004f13be184c439aad6ad [3, 79] = true) := chain cert_236 (by decide +kernel)
private noncomputable def cert_238 : PLift (checkIrred 238 977 10 0xcb0455fbbb2338bd3e42e880ddf6e167016c610e2c523546522591426ea99574138f7c0e13d8e552d087646acf38d7d2535704ecad438225737104fe00c1302e8f741c2765f76b70204b831b11ce2b14d6d738185aa58dd74b1ce8e7da5cf7a514d672f48a429132a73fb37d41790c05eab37aa1b75d51011eeb9803b40fe79de6ca84a3f29f1ebed6ddd352cdc93916dc381f74f0546b63d85f908b3419b316db9259a95ddc4eb5ad2cb52ed36341a76b6a6c782b66658c1216e01c2504922f6e0f737223532b8e28f2bc6bc69cabf48ddc8e2e08c38f26f79ceacc12982990adc63a175262d80cc9f54153fa910db0d18ef65133eeb6ba3fac06845ac757e04ee63dbe750bca40df5eee7d1c092b27c865855d97daa6f8c9ed0b8634c5404deb514938cc21bd2f970 [2, 7, 17] = true) := chain cert_237 (by decide +kernel)
private noncomputable def cert_239 : PLift (checkIrred 239 3433 12 0x8908943d880518d4cea7214ec2440a6ffa2820b9cd31e14b934bf1246b6bbda3df2fa533b2fbc65e241891c5ac6f8c547feb5c7fccac7f237fa9b126087c38a422a43395278d589caf86e13dbd2a0476f39521a8b1561b0144c5d5c8dd772a49c34cfc9c2c2e757be48f121e1b3c1f6390a953b7d237242e0eb417bdab316d83355c46065b0c15c1c1260aa73fabc21a81850c7f01bad055b01d8733d54b114884e475a81455f61b203851ac7001713afb6cc6c03a88bf7ed2aece11c21d6209b8359b6da87ad4b1b41367347db23f7c90c37dfccf3e2a464c5341af56c577911fc4675cc769a73c549ad088665ffd0c683a13a85b69660a4b20b80836a710b1342c481a283033cea963e624789f07e4361a67cc1bd44cd52b5a05da155486eb8dcc8602cacc240c804439bfa391224413eb01952a63a3494a6a189fa7ecd1c396156a753654fdbb576daef5ccb9c61abd5416ab80c5b456665c03d20395a617cb9ac358f1958 [239] = true) := chain cert_238 (by decide +kernel)
private noncomputable def cert_240 : PLift (checkIrred 240 2179 12 0x5c41b34260ab35e6183fc15b0d355c0682590fd14f8106a412980d7465ab4225542d78417ae2527261674d873046f30f15738135469c6b66587a474300f0e681a4405542c131f6fc79113a66153c3c85bc8201a651880225f6ee67180134463002a08b77a4e75e446e1f901a86345424c6763b51fd17528a2d313a1d850b5fb62b1d275d21a2440b20c66c961d6043a771c16105d0f939b4e454b28d45c05921a8182120d81e355527a2167320b065a08137f2124ab7d16fe2f81df29c6984af5434676731c737625d87a4ad0b673628780c01e7e78284a05dd4cb6ce2790402414b38318698422db2e41203c81011146f23d06ae6a51c71e467b6c17c37fe3f506743268331e24860c5a94797b215d25b59441242449e4b978a7811e624d4eb5e080f7e63ea7d035f5362801636f16ff0cc55d1df2ab22b1086162c67f74526d04737c987b71415887b00284a3411665ec4c25027bd7d91c45205182e16497717834af6782ca170 [2, 3, 5] = true) := chain cert_239 (by decide +kernel)
private noncomputable def cert_241 : PLift (checkIrred 241 1637 11 0x555038e01a2b8b28ab9663a220731d6b8d8b306562f42c2b8169c0199a8785652e23eae640eabc0f13e9ae582ba5765ab0d1f6520efa9a96dc88a232d51e23c33ce6e1f1be138d187b49907a34067b9c74e0447a6dd0300c38b87f66843d0d40a216d50ab89081d078f0c4970a9d28732c139f2ace3dc63447c7c71afcd1018c4450392dcaab06bb15a2343d925995337a7f93676537b0348e6884dc01371005ed1fd6549255805ef85b021746a546b785b60e58c1e5c4c82a1dd105bae4c2cda34c572ed6d696c35f4110330780d856c424335c7257945d7e09f6df344b5d0dcedcc822a9fd3750476009dad17c8a43d6b083566ca51a45db7d86c4d43d50a96e453b9b72aae6edb64ba17828b9908d176e65d774e05bf2e9db3e75c460b75120986055974258cd0794e75919195a563cc3e40e0312d8b488f493056046f15a0a524146006dc82ebaf0185 [241] = true) := chain cert_240 (by decide +kernel)
private noncomputable def cert_242 : PLift (checkIrred 242 439 9 0x168dd7d8d8c9a5954b1ff722c89f346087a3a191a07681108fa905304bd0d29544033c49b524d0c9b44ba57ecc87ea441e4412d3ad170e150ac8460ee5ade8e18bd69ba1fa8704dac46e5d9e19627ad1ba491821650278f582ba8a05a4a82a0171a530e3ecb0f60ed39eadeada55f7fc060d8cb764d58dc29b9dc76ac92bd9967c3601655076b18d88e664f13a8514c253f1da0da248521a2d742a77f2ad16b5d4a0304538e42dbc4fc11df01946bcc640877fa668a7a949eb5ae640982aecdb7126f44c2218a0d859c6c8b9900cd183c99170e9b0dd4963322b3939896e046843e8c61344b04f2a08ca0ec6ab6d8a54fa75b170ce4763bee8a69b8e05a443903e4f3ed4c9c45297a1b4cd7f4c39710a0 [2, 11] = true) := chain cert_241 (by decide +kernel)
private noncomputable def cert_243 : PLift (checkIrred 243 1619 11 0x159cbe9fac0f321009205fe3f95dc7766769ab3861343796cde4f7689242a1519e672a26a1a03d6498430d0b16ea2a03f68c628dd1ff855574cc9bd737714f6d545310b16fa4369a745a71a369a86072a21550db8eeab48593826d875c32288a706605e5cde8c8b7b129e6cbd04070eed738c4968e8b6ca149c129cb8a040a19e955f919e64319ae38e64d851c16b55006f895393cea20ec04928fc5dfae84756ba7043f06507d2ca7c7e07f31edcda9263527b92108cc5523c26b06ba275d069a6910bcc33fa4151b09937ce6b1750125a0cac645b6d6001f836331031ddf0f8212b94758fa1da076395c420e1457796b9ac7b2f45772a86c142e2d530a202133c5cb499f0e075cc0ea37b3388661c4542a7496413d1803722f83862e872208f324fb8a3fc9e287b4c360ff2d37aed3a3110a162b4d4bc3148c24ec223a376689392e493272cdf59613c7f2910e4 [3] = true) := chain cert_242 (by decide +kernel)
private noncomputable def cert_244 : PLift (checkIrred 244 743 10 0x6fa2b2267cb1a6c05a69894fd3bac6328a001ca3154919e289170162e103a0e836c17e74517698c8564f90dd00b3deb7be3f5ad131353e4ce571167aaac90b8c237168829e8735d64458dc1d14bb7c82084966a62a5b9d901ed161d13ab987ae97c1886527cda8bdc901a446f5f1731baa86577a4d73a15c178bb8e298788401690062d151b95e15c7b4c8864895dae8d7856e02ae8b5440828a086fc5c6f45e43d31624c66f82338ca20885855e6e43171b34e9402aeabeba2085a199e41389353e9849a9c862a189a1994e3eac00440d7b5a8030a0bc42e0d9716581d861a52e45abbb6eb24013c1d6ae09c4744da4522d62aa8b6a6c49c0d5b5a797e803558daa4d1218d5b8e41d024b2b195114a180483d638d2b466d27cbd192e60f9e213e856e1140a43b6d0fb275818a63f0ea6e [2, 61] = true) := chain cert_243 (by decide +kernel)
private noncomputable def cert_245 : PLift (checkIrred 245 719 10 0x2206d6c4a22826bea055c0f84099849d0642754c27a4c8ee7b037674f234de523c3560d0bac22c8806c6e1f4a19454b26a561316560c512a69b0d906e5c415523fe318882c948586c28daba484c17c1548bb28a9068dfa4d477ee7a5cc99220619e9b7669899990869165038beb3540851f487df23046b818bf940d5610f07580a051f5052850246e1110c2126174d945b86d5c1798ae91b01dd554189fe866996a5f28e80c8222e58a38dd49e811d421296b14f06e34190368477f02b5502c8250529406276120e5cf11db62dcb09fe9fa6e8d13d234fc9114a0a60c8f5e972544462067609c6714a7791a13115fda11cf8016c4b8baae51f969a962a2a7ed79331b3a9ea52d12085627870786a10b6b0ce0a45a6bcb5226963a1766807d1c1124f52c73cdd21411b2886a759d7ac631ee3d [5, 7] = true) := chain cert_244 (by decide +kernel)
private noncomputable def cert_246 : PLift (checkIrred 246 1063 11 0x194b0944aed11e977144b460c95d822ea12517d616840788838460457483c5dc089bc1b32a0ae0558e50e6c1c3a98d536191830107ad004d2825674fac769f48325fa133d219d06037bb01680c9638cf6fcdec8eaa4152c7c61ace7228095b3c35b059cb483a1ee49dc7beb01eee5dd88b0d4ce9b196a234ed1be8e6514321ab96a7a808d3228c8030991636d43efb55ea0112ae20e795826c548800953e2634c996227acccca290052f6433216320591f6b136cad0c6ba89290a98c60b24d3095769f41faff020bed386a353b3b76742510d34d82e235b29fc1bca853021a5ccc9c330370530009d12927a905070c66b4025beae2116fe02e08b81c2e04431b196da54935f4fcddc420db3d635606892774451263c78006493e2ae33c878ab3fc290374b93d1078819128c354ef1de1bc541aec8de9566da0cc4c3fd7f0fcdae2bc15401e0b0e7735039e18a418049cf3231 [2, 3, 41] = true) := chain cert_245 (by decide +kernel)
private noncomputable def cert_247 : PLift (checkIrred 247 1021 10 0xec34d271c45afee906f22a428d805cdd8e86b0710e8d79d43ea7b2ef07cc145d27a7bab95efcf5c119879477203e12e311caf2148d67830d30ddccc3889ba615c2b66b0826e6349bf9d68e06c106c5997975a4a0c8170ff8b32543db805cf7cc832945e3e35d407f2e07cb5138cb524b34f9a5fa7ba4e32dfbc6b0306f3fcdae505fa4d8f3a7f43dc2f08e8c9bfcc5663d0c47266cfc1d530a08ad6ea5c21b6c4692e5695086bb1b6a4c84e7ee952975fc2911b05e4a33778ba89d5784dfa1ac25dcaf3e3f5fbd00a1a7f9bac73ef1ac0047ca318cc31bae7447a3548f35183d92a1dca4c665e41c0b368455280efa7d41120fd7602e65a12e2f6fd0cfdc26a790e639091550a58bf4695ab48bc638c73c82e1c3e414f51621b360c027478f828589994c4c3c6ab5ed7743a5ff08aa5e2d486996a [13, 19] = true) := chain cert_246 (by decide +kernel)
private noncomputable def cert_248 : PLift (checkIrred 248 457 9 0x6f22b4cef914deea5437a1122fadd6247125140908393aa83c6f773694b3c0b9aa5026aecdd1c726fc9436910d6befc5c047bb660c39bf202e3080f6d1df00c221f1f900be50c4554d184d6a005b2026db0a1f2c2a8d0865faff0fda074259604c0db13a66601a2b395a4da108347240c6324b303f4aa8a2434c6dd70abe624b006f38abaf70e354cb51c278bd82b1ad0c2e62731c602e0aa2c655da6a87741028db6e30c9edb268e589073d0d92dc6d49cb43aadc28a22ed081400c95019bd7a8d2faaf301b650061a481311b4796c02852f740e8223a7965cf737458fdf2829378d019cb5938decf97cfa8dbb4c8635026e7416c13ef187bdf106744810cd78675495073cedf4fb77232740eaa31bc832db1cea517bf [2, 31] = true) := chain cert_247 (by decide +kernel)
private noncomputable def cert_249 : PLift (checkIrred 249 397 9 0xa281204b2559658c0e279c4ecbf183fb89ae57451905699378fd5a495fb1418fab3d18e5786aaa92ebc060b8511a6fc710ed86359986160d3f9f6697e3210176a68ed0499762fd3c5c3583a4d5f44aeb113191a0a890f39a66e56180bc8d51d791690f3bc4dd6278461c2a2ae1c41315b16382a4385339d05a4b70aa304e8e08bdda75aa905114ee588d2360d18d800256b7529cb00268688f06c20085a8c655009d078ce22065db54ca90eeb54d928f4a710cbc0e940796eac30bbdc062821b0bf12b6b915cf40125e40ec9d396b2a0972aaeaec8f13e0e496bb124c3a0daa7065e5623cb736b4b264099801aa3119939f0bea7745a1482fbfaa6175f1fd20d84e540f55ed317b40029f6c4a1ee8e5a5310b5f41d454871 [3, 83] = true) := chain cert_248 (by decide +kernel)
private noncomputable def cert_250 : PLift (checkIrred 250 349 9 0x56df801c000438e894a627961e9b06f972bd7c817fb993ec78a92a8c6b2f26a0ec4265269270aa84a600f19c443d468f47d80e29047d784e9f430733942010b06e21be99235600044e2a07555cad0ae32cc225089a42911249dc14c44b1f43b450150a72b20f531b67b53d4a7d1c71824d8135280e86a77f55972659087d98656abfc7f2d262d8412bab1511d5809ad918849229676ec9ec8e71535802eb81d64b3df4795fd1628989b00038471245d20000e9209a3b8fc6944bf568f0391f26a3dacc958b54c343a835258c64d166344aa7c659c8a9e19a5d512db816f4c06949ac3b291dc053b1ca023e46723a2284a2505ce071a6ac120e3588a9e8711286d7b33569ed587b053f677589f40ccd064537c50b525819bc95 [2, 5] = true) := chain cert_249 (by decide +kernel)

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
    Valid m (2 * q) r1 ∧ ∀ i, lane r1 i % q = lane c i % q) := chain cert_250 (by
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

-- ============================================================
-- Soundness of buildF (connects F to OeisA217703.polyS n mod q)
-- ============================================================

private lemma valid_shrink {m m' M a : Nat} (h : Valid m' M a) (hle : m ≤ m') (hM : M ≤ B)
    (hzero : ∀ i, m ≤ i → lane a i = 0) : Valid m M a := by
  refine ⟨?_, h.2⟩
  rw [eq_sum_lanes h.1]
  have hsum : ∑ i ∈ Finset.range m', lane a i * B ^ i = ∑ i ∈ Finset.range m, lane a i * B ^ i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hle)
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [hzero i hi, zero_mul]
  rw [hsum]
  exact sum_lt_pow (fun i _ => lt_of_lt_of_le (h.2 i) hM)

private lemma polyS_step_sound {n q k a b : Nat}
    (hq : 2 ≤ q) (hq16 : q < 16384) (hk : k + 2 ≤ n)
    (ha_v : Valid (k + 1) q a) (hb_v : Valid (k + 2) q b)
    (ha_d : decode (k + 1) q a = (OeisA217703.polyS k).map (Int.castRingHom (ZMod q)))
    (hb_d : decode (k + 2) q b = (OeisA217703.polyS (k + 1)).map (Int.castRingHom (ZMod q))) :
    let onesN1 := mkOnes (n + 1)
    let mask25N1 := (Q25 - 1) * onesN1
    let hqOnesN1 := (H - q) * onesN1
    let m := k + 1
    let c1 := (2 * m * (m + 1)) % q
    let mm := (m * m) % q
    let c2 := (q - (mm * mm) % q) % q
    let raw := (b <<< 64) + c1 * b + c2 * a
    let nxt := swarModExact q (H / q) mask25N1 onesN1 hqOnesN1 raw
    Valid (k + 3) q nxt ∧
    decode (k + 3) q nxt = (OeisA217703.polyS (k + 2)).map (Int.castRingHom (ZMod q)) := by
  intro onesN1 mask25N1 hqOnesN1 m c1 mm c2 raw nxt
  have hqB : q ≤ B := by dsimp only [B]; omega
  have hqq : q * q ≤ 268435456 := qq_le hq16
  have hshift := shiftAdd_step hqB hb_v (show 0 < q by omega)
  simp only [add_zero, Nat.cast_zero, map_zero] at hshift
  have hsh_v : Valid (n + 1) q (b <<< 64) := valid_le_len hshift.1 (by omega)
  have hc1_lt : c1 < q := Nat.mod_lt _ (by omega)
  have hc2_lt : c2 < q := Nat.mod_lt _ (by omega)
  have hb_n : Valid (n + 1) q b := valid_le_len hb_v (by omega)
  have ha_n : Valid (n + 1) q a := valid_le_len ha_v (by omega)
  have hc1b_mul := lane_mul_scalar (c := c1) hb_n (fun i => by
    have hlt : c1 * lane b i < q * q := Nat.mul_lt_mul_of_lt_of_lt hc1_lt (hb_n.2 i)
    dsimp only [B]; omega)
  have hc1b_v : Valid (n + 1) (q * q) (c1 * b) :=
    ⟨hc1b_mul.1, fun i => by rw [hc1b_mul.2]; exact Nat.mul_lt_mul_of_lt_of_lt hc1_lt (hb_n.2 i)⟩
  have hc2a_mul := lane_mul_scalar (c := c2) ha_n (fun i => by
    have hlt : c2 * lane a i < q * q := Nat.mul_lt_mul_of_lt_of_lt hc2_lt (ha_n.2 i)
    dsimp only [B]; omega)
  have hc2a_v : Valid (n + 1) (q * q) (c2 * a) :=
    ⟨hc2a_mul.1, fun i => by rw [hc2a_mul.2]; exact Nat.mul_lt_mul_of_lt_of_lt hc2_lt (ha_n.2 i)⟩
  have hadd1 := lane_add_of_valid hsh_v hc1b_v (by dsimp only [B]; omega)
  have hadd2 := lane_add_of_valid hadd1.1 hc2a_v (by dsimp only [B]; omega)
  have hraw_H : q + q * q + q * q ≤ H := by dsimp only [H]; omega
  have hraw_1300 : q + q * q + q * q ≤ 1300 * q * q + 1 := by
    have hq_le : q ≤ q * q := Nat.le_mul_self q
    have h1300 : 1300 * q * q = 1300 * (q * q) := by ac_rfl
    omega
  have hswar := swarModExact_sound hq (by dsimp only [H]; omega)
    (valid_mono hadd2.1 hraw_H)
    (fun i => lane_mul_mu_lt_B hq (hadd2.1.2 i) hraw_1300 hq16)
  have hnxt_mod : ∀ i, lane nxt i = lane raw i % q := hswar.2
  have hraw_add : ∀ i, lane raw i = lane ((b <<< 64) + c1 * b) i + lane (c2 * a) i := hadd2.2
  have hzero : ∀ i, k + 3 ≤ i → lane nxt i = 0 := by
    intro i hi
    rw [hnxt_mod i, hraw_add i, hadd1.2 i, hc1b_mul.2 i, hc2a_mul.2 i]
    rw [lane_eq_zero_of_lt hshift.1.1 hi,
        lane_eq_zero_of_lt hb_v.1 (by omega),
        lane_eq_zero_of_lt ha_v.1 (by omega)]
    simp only [mul_zero, add_zero, Nat.zero_mod]
  have hnxt_v : Valid (k + 3) q nxt := valid_shrink hswar.1 (by omega) hqB hzero
  refine ⟨hnxt_v, ?_⟩
  rw [← decode_eq_of_lt hnxt_v.1 (by omega : k + 3 ≤ n + 1)]
  rw [decode_mod_eq (fun i _ => hnxt_mod i)]
  dsimp only [raw]
  rw [decode_add (fun i _ => hadd2.2 i), decode_add (fun i _ => hadd1.2 i)]
  rw [decode_mul_scalar (fun i _ => hc1b_mul.2 i), decode_mul_scalar (fun i _ => hc2a_mul.2 i)]
  rw [decode_eq_of_lt hshift.1.1 (by omega : k + 3 ≤ n + 1),
      decode_eq_of_lt hb_v.1 (by omega : k + 2 ≤ n + 1),
      decode_eq_of_lt ha_v.1 (by omega : k + 1 ≤ n + 1)]
  rw [hshift.2, hb_d, ha_d]
  have hrhs1 : ((2 * ((k : ℤ) + 1) * (((k : ℤ) + 1) + 1) : ℤ) : ZMod q) = ((c1 : Nat) : ZMod q) := by
    dsimp only [c1, m]
    rw [ZMod.natCast_mod]
    push_cast
    ring
  have hrhs2 : ((((k : ℤ) + 1) ^ 4 : ℤ) : ZMod q) = -((c2 : Nat) : ZMod q) := by
    dsimp only [c2, mm, m]
    have hlt : ((k + 1) * (k + 1) % q * ((k + 1) * (k + 1) % q)) % q < q := Nat.mod_lt _ (by omega)
    rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub,
        ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod]
    push_cast
    ring
  rw [OeisA217703.polyS]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, Int.coe_castRingHom]
  rw [hrhs1, hrhs2, map_neg]
  ring

private noncomputable def buildSInner_sound_cert : PLift (∀ (n q cnt : Nat),
    2 ≤ q → q < 16384 →
    ∀ (rem k a b : Nat), rem + k + 1 = n →
    Valid (k + 1) q a → Valid (k + 2) q b →
    decode (k + 1) q a = (OeisA217703.polyS k).map (Int.castRingHom (ZMod q)) →
    decode (k + 2) q b = (OeisA217703.polyS (k + 1)).map (Int.castRingHom (ZMod q)) →
    let onesN1 := mkOnes (n + 1)
    let mask25N1 := (Q25 - 1) * onesN1
    let hqOnesN1 := (H - q) * onesN1
    let res := buildSInner q (H / q) mask25N1 onesN1 hqOnesN1 cnt rem k a b
    let step := min cnt rem
    res.1 = rem - step ∧
    res.2.1 = k + step ∧
    Valid (k + step + 1) q res.2.2.1 ∧
    Valid (k + step + 2) q res.2.2.2 ∧
    decode (k + step + 1) q res.2.2.1 = (OeisA217703.polyS (k + step)).map (Int.castRingHom (ZMod q)) ∧
    decode (k + step + 2) q res.2.2.2 = (OeisA217703.polyS (k + step + 1)).map (Int.castRingHom (ZMod q))) :=
  chain swarModExact_sound_cert (by
  intro n q cnt hq hq16
  induction cnt with
  | zero =>
    intro rem k a b _ ha_v hb_v ha_d hb_d
    dsimp only
    simp only [buildSInner, Nat.zero_min, Nat.sub_zero, add_zero, ha_v, hb_v, ha_d, hb_d, and_self]
  | succ cnt ih =>
    intro rem k a b hsum ha_v hb_v ha_d hb_d
    dsimp only
    cases rem with
    | zero =>
      simp only [buildSInner, Nat.min_zero, Nat.sub_zero, add_zero, ha_v, hb_v, ha_d, hb_d, and_self]
    | succ rem' =>
      simp only [buildSInner, force_eq]
      have hstep := polyS_step_sound (n := n) hq hq16 (by omega) ha_v hb_v ha_d hb_d
      dsimp only at hstep
      have hih := ih rem' (k + 1) b _ (by omega) hb_v hstep.1 hb_d hstep.2
      dsimp only at hih
      have hmin : min (cnt + 1) (rem' + 1) = min cnt rem' + 1 := Nat.succ_min_succ cnt rem'
      have hk1 : k + (min cnt rem' + 1) = k + 1 + min cnt rem' := by omega
      rw [hmin, hk1]
      exact ⟨by rw [hih.1]; omega, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2⟩)

private lemma buildSInner_sound (n q cnt : Nat) (hq : 2 ≤ q) (hq16 : q < 16384)
    (rem k a b : Nat) (hsum : rem + k + 1 = n)
    (ha_v : Valid (k + 1) q a) (hb_v : Valid (k + 2) q b)
    (ha_d : decode (k + 1) q a = (OeisA217703.polyS k).map (Int.castRingHom (ZMod q)))
    (hb_d : decode (k + 2) q b = (OeisA217703.polyS (k + 1)).map (Int.castRingHom (ZMod q))) :
    let onesN1 := mkOnes (n + 1)
    let mask25N1 := (Q25 - 1) * onesN1
    let hqOnesN1 := (H - q) * onesN1
    let res := buildSInner q (H / q) mask25N1 onesN1 hqOnesN1 cnt rem k a b
    let step := min cnt rem
    res.1 = rem - step ∧
    res.2.1 = k + step ∧
    Valid (k + step + 1) q res.2.2.1 ∧
    Valid (k + step + 2) q res.2.2.2 ∧
    decode (k + step + 1) q res.2.2.1 = (OeisA217703.polyS (k + step)).map (Int.castRingHom (ZMod q)) ∧
    decode (k + step + 2) q res.2.2.2 = (OeisA217703.polyS (k + step + 1)).map (Int.castRingHom (ZMod q)) :=
  buildSInner_sound_cert.down n q cnt hq hq16 rem k a b hsum ha_v hb_v ha_d hb_d

private noncomputable def buildSOuter_sound_cert : PLift (∀ (n q outer : Nat),
    2 ≤ q → q < 16384 →
    ∀ (rem k a b : Nat), rem ≤ 20 * outer → rem + k + 1 = n →
    Valid (k + 1) q a → Valid (k + 2) q b →
    decode (k + 1) q a = (OeisA217703.polyS k).map (Int.castRingHom (ZMod q)) →
    decode (k + 2) q b = (OeisA217703.polyS (k + 1)).map (Int.castRingHom (ZMod q)) →
    let onesN1 := mkOnes (n + 1)
    let mask25N1 := (Q25 - 1) * onesN1
    let hqOnesN1 := (H - q) * onesN1
    let res := buildSOuter q (H / q) mask25N1 onesN1 hqOnesN1 outer rem k a b
    Valid (n + 1) q res ∧
    decode (n + 1) q res = (OeisA217703.polyS n).map (Int.castRingHom (ZMod q))) :=
  chain buildSInner_sound_cert (by
  intro n q outer hq hq16
  induction outer with
  | zero =>
    intro rem k a b hrem hsum _ hb_v _ hb_d
    dsimp only
    have h0 : rem = 0 := by omega
    have hkn : k + 1 = n := by omega
    subst h0
    simp only [buildSOuter]
    rw [← hkn]
    exact ⟨hb_v, hb_d⟩
  | succ outer ih =>
    intro rem k a b hrem hsum ha_v hb_v ha_d hb_d
    dsimp only
    simp only [buildSOuter]
    by_cases h0 : rem = 0
    · subst h0
      have hkn : k + 1 = n := by omega
      simp only [beq_self_eq_true, ite_true]
      rw [← hkn]
      exact ⟨hb_v, hb_d⟩
    · have hne : (rem == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ite_false]
      have hin := buildSInner_sound n q 20 hq hq16 rem k a b hsum ha_v hb_v ha_d hb_d
      dsimp only at hin
      cases hres : buildSInner q (H / q) ((Q25 - 1) * mkOnes (n + 1)) (mkOnes (n + 1)) ((H - q) * mkOnes (n + 1)) 20 rem k a b with
      | mk rem' rest1 =>
        cases rest1 with
        | mk k' rest2 =>
          cases rest2 with
          | mk a' b' =>
            simp only [hres, force_eq] at hin ⊢
            obtain ⟨hrem', hk', ha'_v, hb'_v, ha'_d, hb'_d⟩ := hin
            rw [← hk'] at ha'_v hb'_v ha'_d hb'_d
            exact ih rem' k' a' b' (by omega) (by omega) ha'_v hb'_v ha'_d hb'_d)

private lemma buildF_sound {n q : Nat} (hn2 : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384) :
    Valid (n + 1) q (buildF n q (H / q)) ∧
    decode (n + 1) q (buildF n q (H / q)) = (OeisA217703.polyS n).map (Int.castRingHom (ZMod q)) := by
  have h0_v : Valid 1 q 1 := valid_one (le_refl 1) hq
  have h1_v : Valid 2 q B := valid_B (le_refl 2) hq
  have h0_d : decode 1 q 1 = (OeisA217703.polyS 0).map (Int.castRingHom (ZMod q)) := by
    rw [decode_one (le_refl 1)]; simp [OeisA217703.polyS]
  have h1_d : decode 2 q B = (OeisA217703.polyS 1).map (Int.castRingHom (ZMod q)) := by
    rw [decode_B (le_refl 2)]; simp [OeisA217703.polyS]
  exact buildSOuter_sound_cert.down n q 20 hq hq16 (n - 1) 0 1 B (by omega) (by omega) h0_v h1_v h0_d h1_d

private noncomputable def polyAdd (k : Nat) : Polynomial ℤ :=
  X + C (2 * (k + 1 : ℤ) * (k + 2))

private noncomputable def polyScale (k : Nat) : Polynomial ℤ := C ((k + 1 : ℤ) ^ 4)

private lemma polyS_monic_degree (n : Nat) :
    (OeisA217703.polyS n).Monic ∧ (OeisA217703.polyS n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [OeisA217703.polyS]
  | one => simp [OeisA217703.polyS]
  | more n h0 h1 =>
    let f := polyAdd n * OeisA217703.polyS (n + 1)
    let g := polyScale n * OeisA217703.polyS n
    have hcast : ((n : ℤ) + 1) + 1 = n + 2 := by omega
    have heq : OeisA217703.polyS (n + 2) = f - g := by
      unfold OeisA217703.polyS f g polyAdd polyScale
      dsimp only
      rw [hcast]
    have ha : (polyAdd n).Monic := monic_X_add_C _
    have hma : (polyAdd n).natDegree = 1 := natDegree_X_add_C _
    have hfm : f.Monic := ha.mul h1.1
    have hfdeg : f.natDegree = n + 2 := by
      rw [show f = polyAdd n * OeisA217703.polyS (n + 1) from rfl,
        natDegree_mul ha.ne_zero h1.1.ne_zero, hma, h1.2]
      omega
    have hgdeg : g.natDegree ≤ n := by
      unfold g polyScale
      exact (natDegree_C_mul_le _ _).trans (le_of_eq h0.2)
    have hlt : g.natDegree < f.natDegree := by omega
    rw [heq]
    exact ⟨hfm.sub_of_left (degree_lt_degree hlt), (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hfdeg⟩

private lemma polyS_map_natDegree {n q : Nat} [Fact q.Prime] :
    ((OeisA217703.polyS n).map (Int.castRingHom (ZMod q))).natDegree = n :=
  ((polyS_monic_degree n).1.natDegree_map _).trans (polyS_monic_degree n).2

private lemma transferMod {q n : Nat} (hq : q.Prime)
    (h : Irreducible ((OeisA217703.polyS n).map (Int.castRingHom (ZMod q)))) :
    Irreducible ((OeisA217703.polyS n).map (Int.castRingHom ℚ)) := by
  let : Fact q.Prime := ⟨hq⟩
  have hm := (polyS_monic_degree n).1
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (Monic.irreducible_of_irreducible_map _ _ hm h)

private noncomputable def mul_lanes_decomp_cert : PLift (∀ {n1 n2 M1 M2 q a b : Nat},
    Valid n1 M1 a → Valid n2 M2 b → n1 * M1 * M2 + 1 ≤ B →
    let e : Nat → Nat := fun k =>
      ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2, if i + j = k then lane a i * lane b j else 0
    (∀ k, e k ≤ n1 * M1 * M2) ∧
    Valid (n1 + n2) (n1 * M1 * M2 + 1) (a * b) ∧
    decode (n1 + n2) q (a * b) = decode n1 q a * decode n2 q b) := chain buildSOuter_sound_cert (by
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

private lemma mkCtx_FG_valid {n q : Nat} (hn2 : 2 ≤ n) (hn400 : n ≤ 400)
    (hq : 2 ≤ q) (hq16 : q < 16384) :
    let ctx := mkCtx n q
    Valid (n + 1) q ctx.F ∧ Valid (n + 1) q ctx.G ∧
    decode (n + 1) q ctx.F = (OeisA217703.polyS n).map (Int.castRingHom (ZMod q)) := by
  intro ctx
  have hF := buildF_sound hn2 hn400 hq hq16
  have hG0 : Valid (n + 1) 16384 (Nat.land (buildG n q (H / q) (buildF n q (H / q))) (16383 * mkOnes (n + 1))) :=
    land_mask14_valid
  have hG := swarModExact_sound hq (by dsimp only [H]; omega)
    (valid_mono hG0 (by dsimp only [H]; omega))
    (fun i => by
      have h1 := hG0.2 i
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
    Irreducible ((OeisA217703.polyS n).map (Int.castRingHom ℚ))) := chain prodDiffs_sound_cert (by
  intro n q bw uPack pfs hmeta hirred
  simp only [checkMeta, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨hn100, hn250⟩, hq_prime_b⟩, hq16⟩, hpfs_all⟩, hstrip⟩ := hmeta
  have hq_prime : q.Prime := isPrimeBool_sound hq_prime_b
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hn2 : 2 ≤ n := by omega
  have hn400 : n ≤ 400 := by omega
  apply transferMod hq_prime
  set ctx := mkCtx n q
  obtain ⟨_, _, hF_eq⟩ := mkCtx_FG_valid hn2 hn400 hq2 hq16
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
            rw [hF_eq]; exact polyS_map_natDegree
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
    (hirred : checkIrred n q bw uPack pfs = true)
    (hmeta : checkMeta n q pfs = true) :
    Irreducible ((OeisA217703.polyS n).map (Int.castRingHom ℚ)) :=
  irred_of_check_cert.down hmeta hirred

private noncomputable def block_0 : PLift (∀ n : Nat, 101 ≤ n → n ≤ 110 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain irred_of_check_cert (by
  intro n hlo hhi
  have hcases : n = 101 ∨ n = 102 ∨ n = 103 ∨ n = 104 ∨ n = 105 ∨ n = 106 ∨ n = 107 ∨ n = 108 ∨ n = 109 ∨ n = 110 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_101.down (by decide +kernel)
  · exact irred_of_check cert_102.down (by decide +kernel)
  · exact irred_of_check cert_103.down (by decide +kernel)
  · exact irred_of_check cert_104.down (by decide +kernel)
  · exact irred_of_check cert_105.down (by decide +kernel)
  · exact irred_of_check cert_106.down (by decide +kernel)
  · exact irred_of_check cert_107.down (by decide +kernel)
  · exact irred_of_check cert_108.down (by decide +kernel)
  · exact irred_of_check cert_109.down (by decide +kernel)
  · exact irred_of_check cert_110.down (by decide +kernel)
)

private noncomputable def block_1 : PLift (∀ n : Nat, 111 ≤ n → n ≤ 120 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_0 (by
  intro n hlo hhi
  have hcases : n = 111 ∨ n = 112 ∨ n = 113 ∨ n = 114 ∨ n = 115 ∨ n = 116 ∨ n = 117 ∨ n = 118 ∨ n = 119 ∨ n = 120 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_111.down (by decide +kernel)
  · exact irred_of_check cert_112.down (by decide +kernel)
  · exact irred_of_check cert_113.down (by decide +kernel)
  · exact irred_of_check cert_114.down (by decide +kernel)
  · exact irred_of_check cert_115.down (by decide +kernel)
  · exact irred_of_check cert_116.down (by decide +kernel)
  · exact irred_of_check cert_117.down (by decide +kernel)
  · exact irred_of_check cert_118.down (by decide +kernel)
  · exact irred_of_check cert_119.down (by decide +kernel)
  · exact irred_of_check cert_120.down (by decide +kernel)
)

private noncomputable def block_2 : PLift (∀ n : Nat, 121 ≤ n → n ≤ 130 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_1 (by
  intro n hlo hhi
  have hcases : n = 121 ∨ n = 122 ∨ n = 123 ∨ n = 124 ∨ n = 125 ∨ n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 130 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_121.down (by decide +kernel)
  · exact irred_of_check cert_122.down (by decide +kernel)
  · exact irred_of_check cert_123.down (by decide +kernel)
  · exact irred_of_check cert_124.down (by decide +kernel)
  · exact irred_of_check cert_125.down (by decide +kernel)
  · exact irred_of_check cert_126.down (by decide +kernel)
  · exact irred_of_check cert_127.down (by decide +kernel)
  · exact irred_of_check cert_128.down (by decide +kernel)
  · exact irred_of_check cert_129.down (by decide +kernel)
  · exact irred_of_check cert_130.down (by decide +kernel)
)

private noncomputable def block_3 : PLift (∀ n : Nat, 131 ≤ n → n ≤ 140 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_2 (by
  intro n hlo hhi
  have hcases : n = 131 ∨ n = 132 ∨ n = 133 ∨ n = 134 ∨ n = 135 ∨ n = 136 ∨ n = 137 ∨ n = 138 ∨ n = 139 ∨ n = 140 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_131.down (by decide +kernel)
  · exact irred_of_check cert_132.down (by decide +kernel)
  · exact irred_of_check cert_133.down (by decide +kernel)
  · exact irred_of_check cert_134.down (by decide +kernel)
  · exact irred_of_check cert_135.down (by decide +kernel)
  · exact irred_of_check cert_136.down (by decide +kernel)
  · exact irred_of_check cert_137.down (by decide +kernel)
  · exact irred_of_check cert_138.down (by decide +kernel)
  · exact irred_of_check cert_139.down (by decide +kernel)
  · exact irred_of_check cert_140.down (by decide +kernel)
)

private noncomputable def block_4 : PLift (∀ n : Nat, 141 ≤ n → n ≤ 150 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_3 (by
  intro n hlo hhi
  have hcases : n = 141 ∨ n = 142 ∨ n = 143 ∨ n = 144 ∨ n = 145 ∨ n = 146 ∨ n = 147 ∨ n = 148 ∨ n = 149 ∨ n = 150 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_141.down (by decide +kernel)
  · exact irred_of_check cert_142.down (by decide +kernel)
  · exact irred_of_check cert_143.down (by decide +kernel)
  · exact irred_of_check cert_144.down (by decide +kernel)
  · exact irred_of_check cert_145.down (by decide +kernel)
  · exact irred_of_check cert_146.down (by decide +kernel)
  · exact irred_of_check cert_147.down (by decide +kernel)
  · exact irred_of_check cert_148.down (by decide +kernel)
  · exact irred_of_check cert_149.down (by decide +kernel)
  · exact irred_of_check cert_150.down (by decide +kernel)
)

private noncomputable def block_5 : PLift (∀ n : Nat, 151 ≤ n → n ≤ 160 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_4 (by
  intro n hlo hhi
  have hcases : n = 151 ∨ n = 152 ∨ n = 153 ∨ n = 154 ∨ n = 155 ∨ n = 156 ∨ n = 157 ∨ n = 158 ∨ n = 159 ∨ n = 160 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_151.down (by decide +kernel)
  · exact irred_of_check cert_152.down (by decide +kernel)
  · exact irred_of_check cert_153.down (by decide +kernel)
  · exact irred_of_check cert_154.down (by decide +kernel)
  · exact irred_of_check cert_155.down (by decide +kernel)
  · exact irred_of_check cert_156.down (by decide +kernel)
  · exact irred_of_check cert_157.down (by decide +kernel)
  · exact irred_of_check cert_158.down (by decide +kernel)
  · exact irred_of_check cert_159.down (by decide +kernel)
  · exact irred_of_check cert_160.down (by decide +kernel)
)

private noncomputable def block_6 : PLift (∀ n : Nat, 161 ≤ n → n ≤ 170 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_5 (by
  intro n hlo hhi
  have hcases : n = 161 ∨ n = 162 ∨ n = 163 ∨ n = 164 ∨ n = 165 ∨ n = 166 ∨ n = 167 ∨ n = 168 ∨ n = 169 ∨ n = 170 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_161.down (by decide +kernel)
  · exact irred_of_check cert_162.down (by decide +kernel)
  · exact irred_of_check cert_163.down (by decide +kernel)
  · exact irred_of_check cert_164.down (by decide +kernel)
  · exact irred_of_check cert_165.down (by decide +kernel)
  · exact irred_of_check cert_166.down (by decide +kernel)
  · exact irred_of_check cert_167.down (by decide +kernel)
  · exact irred_of_check cert_168.down (by decide +kernel)
  · exact irred_of_check cert_169.down (by decide +kernel)
  · exact irred_of_check cert_170.down (by decide +kernel)
)

private noncomputable def block_7 : PLift (∀ n : Nat, 171 ≤ n → n ≤ 180 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_6 (by
  intro n hlo hhi
  have hcases : n = 171 ∨ n = 172 ∨ n = 173 ∨ n = 174 ∨ n = 175 ∨ n = 176 ∨ n = 177 ∨ n = 178 ∨ n = 179 ∨ n = 180 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_171.down (by decide +kernel)
  · exact irred_of_check cert_172.down (by decide +kernel)
  · exact irred_of_check cert_173.down (by decide +kernel)
  · exact irred_of_check cert_174.down (by decide +kernel)
  · exact irred_of_check cert_175.down (by decide +kernel)
  · exact irred_of_check cert_176.down (by decide +kernel)
  · exact irred_of_check cert_177.down (by decide +kernel)
  · exact irred_of_check cert_178.down (by decide +kernel)
  · exact irred_of_check cert_179.down (by decide +kernel)
  · exact irred_of_check cert_180.down (by decide +kernel)
)

private noncomputable def block_8 : PLift (∀ n : Nat, 181 ≤ n → n ≤ 190 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_7 (by
  intro n hlo hhi
  have hcases : n = 181 ∨ n = 182 ∨ n = 183 ∨ n = 184 ∨ n = 185 ∨ n = 186 ∨ n = 187 ∨ n = 188 ∨ n = 189 ∨ n = 190 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_181.down (by decide +kernel)
  · exact irred_of_check cert_182.down (by decide +kernel)
  · exact irred_of_check cert_183.down (by decide +kernel)
  · exact irred_of_check cert_184.down (by decide +kernel)
  · exact irred_of_check cert_185.down (by decide +kernel)
  · exact irred_of_check cert_186.down (by decide +kernel)
  · exact irred_of_check cert_187.down (by decide +kernel)
  · exact irred_of_check cert_188.down (by decide +kernel)
  · exact irred_of_check cert_189.down (by decide +kernel)
  · exact irred_of_check cert_190.down (by decide +kernel)
)

private noncomputable def block_9 : PLift (∀ n : Nat, 191 ≤ n → n ≤ 200 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_8 (by
  intro n hlo hhi
  have hcases : n = 191 ∨ n = 192 ∨ n = 193 ∨ n = 194 ∨ n = 195 ∨ n = 196 ∨ n = 197 ∨ n = 198 ∨ n = 199 ∨ n = 200 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_191.down (by decide +kernel)
  · exact irred_of_check cert_192.down (by decide +kernel)
  · exact irred_of_check cert_193.down (by decide +kernel)
  · exact irred_of_check cert_194.down (by decide +kernel)
  · exact irred_of_check cert_195.down (by decide +kernel)
  · exact irred_of_check cert_196.down (by decide +kernel)
  · exact irred_of_check cert_197.down (by decide +kernel)
  · exact irred_of_check cert_198.down (by decide +kernel)
  · exact irred_of_check cert_199.down (by decide +kernel)
  · exact irred_of_check cert_200.down (by decide +kernel)
)

private noncomputable def block_10 : PLift (∀ n : Nat, 201 ≤ n → n ≤ 210 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_9 (by
  intro n hlo hhi
  have hcases : n = 201 ∨ n = 202 ∨ n = 203 ∨ n = 204 ∨ n = 205 ∨ n = 206 ∨ n = 207 ∨ n = 208 ∨ n = 209 ∨ n = 210 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_201.down (by decide +kernel)
  · exact irred_of_check cert_202.down (by decide +kernel)
  · exact irred_of_check cert_203.down (by decide +kernel)
  · exact irred_of_check cert_204.down (by decide +kernel)
  · exact irred_of_check cert_205.down (by decide +kernel)
  · exact irred_of_check cert_206.down (by decide +kernel)
  · exact irred_of_check cert_207.down (by decide +kernel)
  · exact irred_of_check cert_208.down (by decide +kernel)
  · exact irred_of_check cert_209.down (by decide +kernel)
  · exact irred_of_check cert_210.down (by decide +kernel)
)

private noncomputable def block_11 : PLift (∀ n : Nat, 211 ≤ n → n ≤ 220 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_10 (by
  intro n hlo hhi
  have hcases : n = 211 ∨ n = 212 ∨ n = 213 ∨ n = 214 ∨ n = 215 ∨ n = 216 ∨ n = 217 ∨ n = 218 ∨ n = 219 ∨ n = 220 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_211.down (by decide +kernel)
  · exact irred_of_check cert_212.down (by decide +kernel)
  · exact irred_of_check cert_213.down (by decide +kernel)
  · exact irred_of_check cert_214.down (by decide +kernel)
  · exact irred_of_check cert_215.down (by decide +kernel)
  · exact irred_of_check cert_216.down (by decide +kernel)
  · exact irred_of_check cert_217.down (by decide +kernel)
  · exact irred_of_check cert_218.down (by decide +kernel)
  · exact irred_of_check cert_219.down (by decide +kernel)
  · exact irred_of_check cert_220.down (by decide +kernel)
)

private noncomputable def block_12 : PLift (∀ n : Nat, 221 ≤ n → n ≤ 230 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_11 (by
  intro n hlo hhi
  have hcases : n = 221 ∨ n = 222 ∨ n = 223 ∨ n = 224 ∨ n = 225 ∨ n = 226 ∨ n = 227 ∨ n = 228 ∨ n = 229 ∨ n = 230 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_221.down (by decide +kernel)
  · exact irred_of_check cert_222.down (by decide +kernel)
  · exact irred_of_check cert_223.down (by decide +kernel)
  · exact irred_of_check cert_224.down (by decide +kernel)
  · exact irred_of_check cert_225.down (by decide +kernel)
  · exact irred_of_check cert_226.down (by decide +kernel)
  · exact irred_of_check cert_227.down (by decide +kernel)
  · exact irred_of_check cert_228.down (by decide +kernel)
  · exact irred_of_check cert_229.down (by decide +kernel)
  · exact irred_of_check cert_230.down (by decide +kernel)
)

private noncomputable def block_13 : PLift (∀ n : Nat, 231 ≤ n → n ≤ 240 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_12 (by
  intro n hlo hhi
  have hcases : n = 231 ∨ n = 232 ∨ n = 233 ∨ n = 234 ∨ n = 235 ∨ n = 236 ∨ n = 237 ∨ n = 238 ∨ n = 239 ∨ n = 240 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_231.down (by decide +kernel)
  · exact irred_of_check cert_232.down (by decide +kernel)
  · exact irred_of_check cert_233.down (by decide +kernel)
  · exact irred_of_check cert_234.down (by decide +kernel)
  · exact irred_of_check cert_235.down (by decide +kernel)
  · exact irred_of_check cert_236.down (by decide +kernel)
  · exact irred_of_check cert_237.down (by decide +kernel)
  · exact irred_of_check cert_238.down (by decide +kernel)
  · exact irred_of_check cert_239.down (by decide +kernel)
  · exact irred_of_check cert_240.down (by decide +kernel)
)

private noncomputable def block_14 : PLift (∀ n : Nat, 241 ≤ n → n ≤ 250 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))) := chain block_13 (by
  intro n hlo hhi
  have hcases : n = 241 ∨ n = 242 ∨ n = 243 ∨ n = 244 ∨ n = 245 ∨ n = 246 ∨ n = 247 ∨ n = 248 ∨ n = 249 ∨ n = 250 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact irred_of_check cert_241.down (by decide +kernel)
  · exact irred_of_check cert_242.down (by decide +kernel)
  · exact irred_of_check cert_243.down (by decide +kernel)
  · exact irred_of_check cert_244.down (by decide +kernel)
  · exact irred_of_check cert_245.down (by decide +kernel)
  · exact irred_of_check cert_246.down (by decide +kernel)
  · exact irred_of_check cert_247.down (by decide +kernel)
  · exact irred_of_check cert_248.down (by decide +kernel)
  · exact irred_of_check cert_249.down (by decide +kernel)
  · exact irred_of_check cert_250.down (by decide +kernel)
)

end A217703Cert

theorem OMA.solution : OMA.R_OeisA217703_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro n hn1 hn2
  by_cases h_180 : n ≤ 180
  ·
    by_cases h_140 : n ≤ 140
    ·
      by_cases h_120 : n ≤ 120
      ·
        by_cases h_110 : n ≤ 110
        ·
          exact A217703Cert.block_0.down n (by omega) (by omega)
        ·
          exact A217703Cert.block_1.down n (by omega) (by omega)
      ·
        by_cases h_130 : n ≤ 130
        ·
          exact A217703Cert.block_2.down n (by omega) (by omega)
        ·
          exact A217703Cert.block_3.down n (by omega) (by omega)
    ·
      by_cases h_160 : n ≤ 160
      ·
        by_cases h_150 : n ≤ 150
        ·
          exact A217703Cert.block_4.down n (by omega) (by omega)
        ·
          exact A217703Cert.block_5.down n (by omega) (by omega)
      ·
        by_cases h_170 : n ≤ 170
        ·
          exact A217703Cert.block_6.down n (by omega) (by omega)
        ·
          exact A217703Cert.block_7.down n (by omega) (by omega)
  ·
    by_cases h_220 : n ≤ 220
    ·
      by_cases h_200 : n ≤ 200
      ·
        by_cases h_190 : n ≤ 190
        ·
          exact A217703Cert.block_8.down n (by omega) (by omega)
        ·
          exact A217703Cert.block_9.down n (by omega) (by omega)
      ·
        by_cases h_210 : n ≤ 210
        ·
          exact A217703Cert.block_10.down n (by omega) (by omega)
        ·
          exact A217703Cert.block_11.down n (by omega) (by omega)
    ·
      by_cases h_240 : n ≤ 240
      ·
        by_cases h_230 : n ≤ 230
        ·
          exact A217703Cert.block_12.down n (by omega) (by omega)
        ·
          exact A217703Cert.block_13.down n (by omega) (by omega)
      ·
        exact A217703Cert.block_14.down n (by omega) (by omega)
