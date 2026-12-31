import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Source: proofs/OeisA233549.conjecture_3.R1.H2.R1.H1.R1.H2.R1.H1.lean
-- Credit: @BAIPIAOKER
-- Source: reductions/OeisA233549.conjecture_3.R1.H2.R1.H1.R1.lean
-- Credit: @Alewawa
/-!
The new interval admits a single certificate for both sieve estimates.
For each candidate write x = (p+1) φ(n-p), y = x²+1. By basis_iff the
represented indices are exactly the composites passing the cube test.

A batch gcd certifies 884 selected prime values of y. Only x divisible
by four are selected, so we can index the mask by x/4. An index gets
four units for such a prime, one for a certified failure of the cube
test, and zero otherwise. The latter test uses the largest applicable
factorial from 64!, 512!, 1024!, 2048!.

If the sum exceeds the number of candidates by m, then 4R + m ≤ 3S.
Here R counts represented indices and S counts survivors. We check
m = 3⌊(n-1)/D⌋ + 1 with D = 162 below 1024 and D = 200 thereafter.
Thus D·S ≥ n. This proves the companion lower estimate on the same
interval, even without assuming that the prime 2 fails.
-/

namespace RatioSieve

-- Low fields come first. The factor table uses 0 for the full number.
/-- Tabulated 11-bit values, certified by prime multiplication. -/
def phi (n : ℕ) : ℕ :=
  if n ≤ 1612 then
    (0x2d085884324210c8cb41a8320ab084320280780b831e1b08c0c720a318bd0682a63187e8b42781e0c5ca81e0270c54832e23105a0c4a94208c449c20a2a0c3c7e2702c0820af29a180c2cb42043089b06c308300730963061f8900c1198300c0c802d61e0798c02d8200990ae1b02fcbf4602b22f87f0a22581f8be4be1d42409d86e2d02f4640bd2c01b0bcc961f62a0aa07d1f82e07c8bbabe190bb49f1f22808407b2ea2e8690942e81e0b9cb9968270b946c2e4240700b8a761e0910a51ea2c0b7c542a02dc798b72481e0870a81e6240b6479ab2240600b5ad61b8b548c18c2d0b4c782202ac6c09928a180b3cb39de2cc780772cc2c8750782ca180b24a51682c0b1c7524c230690b12881d08d0961d42c0a405c2c0280630a22301b0a50af1d21e0aec742762b85a0a02521c09f08a1ce2b4a205a2282b0730acab21609309c1b02a07d0722ae24c7208829a1b0aacaa920258a10712a82007089027e1c0870a91902709005a2762a0700a82181809c0961bc2109906f23a2985809a2761b09746c1ba290a5c602082945e8a5294140a4ca49b62288306c258280630821e01b0a34a3150288a2c5a28a1e06c0912881b06c0a19ae240a14542842105a0a0a001a8a04a01682009fc6927e2305007e2521a09607e19e278870691b82706909da401209d4901a22707d05a2162706787d2701809308414826c8c0632401e05709aa6a1986c09a1981e099c50266264660991a418098c8a1681e08f05426024051097a5e1908106e1682588c0631e01f864096258140870959442107706325425063060230168944941382407506224e1d06188721215073092960248924481f2240610821d01809147b17a1c0870602102203c0902401808fc6e17e1e08705f1c81e05e88e9e61208408e17a230710511fe234540702341707388c92c2308c45020a1805d07e22e1686f08b1382287d04822a2285a07518016089c7e16e1907505a22422048088a221208846c14a20087c5a16821c558871fa1207b069166218690591f82104806a216160780781181b084c572121a05807e9c21406907814420c8343c20c208570829681506f08215a18081c561e01b04207320415080c66126200750511902004b06c1fe1007f47f1501f85404e1fa1b8540641f81207507d9081f4740531681905107c9f21486306914a1e07bc3c1ce1b0450701881407ac7a9441506e0511e81e03c07999e144794601201b878c421801e04f86c1d1100660779181dc5f04e1dc1804f05a1b0138764690d81d06e04e1d61704e0631d4120500749361d05e83c1d01c04c8739680f06907313216072c481861c83c07219a12071c4812c1c47144b1681c03f0641a00f0690701081805904a19e1bc4385817a1206ec6e8e81806e43f1b81404906d9b61204b0631201b0630381861684406c1581206bc6b8f01506b43c1ac1a83605a1aa1186305011a1a0528451381a4460691960c068c6890e168530451501804505219e108674570c819866c4419a1403606617a1005105a10e150654361941904305a1081085a0641081405c03618e18c340631680f05404e106188624411381503f05815e0c05a0610d81804b03f1821804003c1801005705f8c017c5103f17c1203705e97a0d84b0540fa1705dc3213e1403d85d1280f05cc4e0d81205c43c14a1602a05b96e0f0540480f31205ac371181683c0559320c059c598ee1643c03014a1603a8461620e84b0580b81405103615e0f03a0571400e0450568b41585642c138150390499100d85544b0e2100480381521382d0541500c04b0420de14c4d0360d81483005294a0a0524450d8140410361461442d03c1220d850c480a810850435140100348460fc0d03f04f0d21384ec241201382d04e0fa0c04204d8c60f04d4331340f02804c9320c04503c0a81204bc320dc12c3183f12c0a04ac420c61283002d1281203103a10e0a849449090120410300f60e0300441200c03703c0be0f04742411c118288468e00b8464460a00c03f02d116114240450ea0b03f0320b4110444240d81002d04390e090348430b21083502c0f00d82b8340fd0a03c0418781044142a1040c02b0360e60a8330400a2100360200fe0fc270370c80903ec3e8a60c83e4290d20f01e0360e00a03d42a0a20f03cc288c00dc2103c0d80803bc3b89c0c02d0270d20e82702e0c60903a43a0780e039c1e0e60b0240390e4090240388960e03201e0e00c0250378b00903743007e0a036c240c60d81c02d0d809035c2a0780d42d0230a00d0228348d20603442d08a0c0290210ae0cc220280cc0802d02a06c0c82d0210c80a01b0318c6078270310820a82c0180c20c01f8300780802fc2f87e0902f41b0a80b8190280ba078270240780b02dc1e0900901b82d0ab0602cc2c8600b02301d0b00a01b01e0ae0702b42b0580a824c1b0960801c0270a80602102986c0a42941408a0a01b02887806c2402106a0802301a09e09c1202709c06026c1e066078264180780901902587e0502102505a0901d0150920901801c0880601e01e04808c2341708c0601682288a0581902204808021c120860841601b06805020c208540601b0150800801001f86e0481f4190520781b0140540781441b8780401dc1804e074170120740700f0160720481c41c03c0601bc120600501201b05a0481501a8460681a40c05a060108198500401501904205018c0f0620540c01806004017c1203605c1400f0480580f01205a0301641603a0500f00e0560540d81004e03014c148280501440d8420400d01384e0300f00f03004812c0a04a0480a8120380300f01182e0301140b044040090108360281040c02a0400fc0903203c0a00f0370200c00e8240380b0090380300900a0360240d40d0180300cc080320280780a8300200900b81e02c0900602c0280700a8200180a40a01b02009c0601e0240500902401808c06016020084050180200480781e010074070120180500481a0180400501501005c0580c014054030140100300481200c0300400a01003c0200e00c0240300a00802c0280600802401808008010018060040140100300400c0080200200400400800 >>> (11*n)) % 2048
  else n.totient

private def phiFac (n : ℕ) : ℕ :=
  let x := (0x20c20020020c21c20020c20021420c29421c20c21420020c20024c20c22c20020c20021420c21c20020c21420020c20021c20c20025c20c27421420c20022c20c21420020c21c29420c24420020c22c21420c24c20020c21420020c20020020c20020020c21c21420c20023420c21421c20c20027c20c20020020c20021420c22c20020c21420020c20020020c20021c20c23421420c24420020c21425c20c20022c20c21c23420c24c21420c20021c20c21420020c29420020c27420020c25c21420c21c24c20c21424420c23421c20c27c22c20c20021420c20020020c21423420c21c20020c20020020c20021420c20020020c21420020c20020020c24c27c20c21c21420c23420020c21421c20c20027420c22c24420c20021420c20020020c21420020c25c20020c20021c20c24421420c20022c20c21420020c27420020c21c20020c22c21420c20021c20c21420020c24c23420c20020020c27c21420c21c24420c21422c20c20021c20c20024c20c20021420c22c20020c21420020c21c20020c20020020c20021420c25c23420c21427420c20022c20c20020020c21c21420c20020020c21421c20c20024420c20020020c23421420c20020020c21420020c20024c20c24421c20c20021420c20025c20c21420020c22c20020c21c20020c20021420c27c21c20c21420020c23420020c25c20020c20021420c21c20020c21423420c20021c20c22c20020c20021420c24427420c21424c20c21c20020c20020020c20021420c23422c20c21420020c20020020c20025c20c21c21420c27420020c21421c20c20020020c20020020c24c21420c20020020c21422c20c24420020c23421c20c20021420c22c24c20c21420020c20023420c21c20020c20021420c20021c20c21420020c20022c20c20024420c20021420c21c20020c21425c20c20021c20c24c20020c24421420c20023420c21420020c21c20020c20022c20c25c21420c20020020c21420020c22c20020c20020020c21c21420c20024420c21421c20c20020020c20023420c20021420c20020020c21420020c24c20020c22c21c20c20021420c20020020c21420020c23420020c21c24c20c20021420c20021c20c21423420c25c24420c20020020c22c21420c21c20020c21420020c20021c20c24420020c20021420c23420020c21422c20c21c20020c20020020c20021420c22c20020c21420020c20024c20c20020020c21c21420c20020020c21421c20c20022c20c23420020c20021420c24420020c21420020c20023420c20021c20c20021420c24c20020c21420020c20020020c21c22c20c20021420c20021c20c21424420c22c20020c20020020c20021420c21c23420c21420020c24421c20c20020020c20021420c20020020c21420020c21c20020c22c20020c23421420c20020020c21420020c20020020c20023420c21c21420c20022c20c21421c20c20020020c20020020c22c21420c20020020c21420020c23420020c20021c20c20021420c20020020c21422c20c20020020c21c20020c20021420c22c21c20c21420020c20020020c20020020c20021420c21c20020c21420020c20021c20c20020020c20021420c20020020c21420020c21c20020c20020020c20021420c20020020c21420020c20020020c20020020c2002002000000 >>> (6*n)) % 64
  if x = 0 then n else x

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem phi_cert : ∀ i : Fin 1611,
    let n := i.val + 2
    let p := phiFac n
    let d := n / p
    2 ≤ p ∧ p ≤ 1612 ∧
    (∀ j : Fin 39, (j.val+2)^2 ≤ p → ¬(j.val+2) ∣ p) ∧
    0 < d ∧ d < n ∧ p*d = n ∧
    phi n = (if p ∣ d then p else p-1) * phi d := by
  decide +kernel

private theorem phiFac_prime {p : ℕ} (hp : 2 ≤ p) (hmax : p ≤ 1612)
    (test : ∀ j : Fin 39, (j.val+2)^2 ≤ p → ¬(j.val+2) ∣ p) : p.Prime := by
  by_contra h
  have lo := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  have sq := Nat.minFac_sq_le_self (show 0 < p by omega) h
  have hi : p.minFac < 41 := by
    by_contra! h29
    have bound := Nat.pow_le_pow_left h29 2
    omega
  have ht := test ⟨p.minFac-2, by omega⟩
  change (p.minFac-2+2)^2 ≤ p → ¬(p.minFac-2+2) ∣ p at ht
  rw [Nat.sub_add_cancel lo] at ht
  exact ht sq (Nat.minFac_dvd p)

theorem phi_ok (n : ℕ) (h : 0 < n) : phi n = n.totient := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1612
    · by_cases h1 : n = 1
      · subst n
        rw [Nat.totient_one]
        decide +kernel
      let p := phiFac n
      let d := n / p
      have cert := phi_cert ⟨n-2, by omega⟩
      dsimp only at cert
      rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at cert
      obtain ⟨hp, hmax, test, hd, hlt, prod, val⟩ := cert
      have prime : p.Prime := phiFac_prime hp hmax test
      rw [val, ih d hlt hd]
      change (if p ∣ d then p else p-1) * d.totient = n.totient
      have eq : (p*d).totient = n.totient := congrArg Nat.totient prod
      rw [← eq]
      split
      · exact (Nat.totient_mul_of_prime_of_dvd prime ‹_›).symm
      · exact (Nat.totient_mul_of_prime_of_not_dvd prime ‹_›).symm
    · simp [phi, hn]

open Finset

theorem charge_bound (C : Finset ℕ) (R S : ℕ → Prop) [DecidablePred R] [DecidablePred S]
    (credit : ℕ → ℕ)
    (pt : ∀ p ∈ C, credit p + 4 * (if R p then 1 else 0) ≤ 1 + 3 * (if S p then 1 else 0))
    (m : ℕ) (mass : C.card + m ≤ ∑ p ∈ C, credit p) :
    4 * (C.filter R).card + m ≤ 3 * (C.filter S).card := by
  have total := Finset.sum_le_sum pt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id,
    Finset.sum_const, nsmul_eq_mul, mul_one] at total
  change (∑ p ∈ C, credit p) + 4 * (C.filter R).card ≤ C.card + 3 * (C.filter S).card at total
  omega

private def block : ℕ → ℕ → ℕ
  | 0, a => a + 1
  | k+1, a => block k a * block k (a + 2^k)

private def roots : List ℕ := [
  131040, 129740, 129276, 129090, 129000, 128700, 128304, 128271, 128016, 127680, 127344, 126990, 126480, 125280, 125216,
  124956, 124740, 123984, 123240, 123000, 122130, 121980, 119340, 118560, 117450, 117300, 116250, 115236, 115080, 114920,
  114660, 114400, 114390, 113724, 112800, 112700, 112670, 112560, 111996, 111540, 111384, 111240, 111104, 111000, 110670,
  110520, 109980, 109440, 109350, 108855, 108810, 108570, 108324, 107334, 107250, 106860, 106400, 106176, 106120, 105600,
  105336, 105216, 105000, 104880, 104580, 104040, 104016, 103800, 103680, 103356, 102816, 102480, 101964, 101790, 101640,
  100464, 99684, 99200, 99189, 99120, 98910, 98766, 98640, 97560, 97416, 97344, 97280, 96924, 96720, 96564,
  96300, 95940, 95004, 95000, 94815, 94710, 94320, 93840, 93744, 93600, 93456, 93240, 93090, 92400, 92106,
  91584, 91250, 91140, 90720, 90480, 90090, 90000, 89600, 89544, 89460, 89424, 89376, 89250, 89136, 89040,
  88914, 88776, 88550, 88290, 88140, 87759, 87516, 87000, 86700, 86130, 86064, 85960, 85680, 85544, 85536,
  85400, 84980, 84864, 84600, 84384, 84360, 84000, 83850, 83056, 83040, 83025, 82896, 82844, 82800, 82720,
  82620, 82584, 82176, 81984, 81900, 81360, 80736, 80625, 79820, 79800, 79716, 79626, 79464, 78780, 78540,
  78480, 78204, 78174, 78030, 77700, 77490, 77280, 77220, 77175, 77024, 76944, 76840, 76800, 76734, 76440,
  76401, 75960, 75816, 75591, 75570, 75264, 75240, 74880, 74844, 74294, 74175, 74100, 73680, 73600, 73476,
  73200, 72960, 72930, 72900, 72864, 72800, 72716, 72666, 72600, 72240, 72036, 71856, 71456, 71370, 71064,
  71040, 71000, 70980, 70920, 70720, 70716, 70596, 70000, 69966, 69960, 69930, 69660, 69575, 69520, 69144,
  69120, 68600, 68400, 68320, 68160, 67800, 67716, 66360, 66240, 66150, 66000, 65736, 65640, 65625, 65424,
  65376, 65190, 65016, 64900, 64746, 64600, 64500, 64476, 63960, 63840, 63756, 63720, 63504, 63261, 63140,
  62856, 62700, 62496, 62316, 62016, 61965, 61900, 61886, 61880, 61776, 61740, 61716, 61600, 61560, 61500,
  61236, 61160, 60720, 60489, 60480, 60420, 59976, 59904, 59700, 59426, 58806, 58716, 58560, 58410, 58100,
  58080, 57960, 57834, 57500, 57420, 56856, 56706, 56700, 56520, 56430, 56200, 56000, 55900, 55620, 55350,
  55125, 55080, 54954, 54684, 54675, 54630, 54600, 54594, 54240, 54120, 54116, 54060, 54054, 53775, 53724,
  53550, 53325, 53244, 53200, 53190, 53156, 53130, 53100, 52866, 52500, 52380, 52360, 52200, 51930, 51876,
  51870, 51840, 51810, 51520, 51360, 51216, 50796, 50700, 50600, 50400, 50380, 50344, 50301, 50184, 49824,
  49731, 49720, 49686, 49640, 49464, 49404, 49329, 49296, 49200, 48906, 48780, 48760, 48576, 48321, 48240,
  48000, 47610, 47336, 47304, 47160, 47124, 47025, 46944, 46926, 46740, 46284, 46080, 45990, 45980, 45800,
  45696, 45570, 45414, 45396, 45360, 45080, 45024, 44946, 44856, 44415, 44400, 44160, 44064, 44030, 43800,
  43736, 43620, 43560, 43520, 43440, 43330, 43326, 42984, 42966, 42834, 42800, 42744, 42660, 42636, 42624,
  42504, 42471, 42276, 42186, 41916, 41796, 41344, 41310, 41280, 41076, 41040, 41024, 40755, 40641, 40256,
  40200, 39816, 39435, 39384, 39380, 39326, 39120, 39096, 38789, 38520, 38280, 38160, 38151, 38070, 37989,
  37980, 37944, 37920, 37791, 37440, 37290, 37250, 37170, 37050, 36936, 36900, 36894, 36876, 36846, 36750,
  36676, 36640, 36520, 36504, 36414, 36360, 36344, 36225, 35516, 35490, 35360, 35250, 35231, 35200, 35190,
  34980, 34830, 33975, 33900, 33660, 33561, 33345, 33306, 33210, 32870, 32780, 32700, 32604, 32490, 32445,
  32436, 32256, 32000, 31920, 31779, 31556, 31460, 31440, 31416, 31320, 31284, 31240, 31200, 31140, 31080,
  30960, 30816, 30510, 30464, 30400, 30336, 30000, 29986, 29880, 29784, 29696, 29400, 29376, 29295, 29280,
  29160, 29106, 29064, 28980, 28665, 28386, 28350, 28320, 28254, 28196, 28116, 27936, 27840, 27810, 27600,
  27450, 27440, 27390, 27370, 27144, 27040, 27000, 26936, 26901, 26896, 26676, 26550, 26460, 26304, 26280,
  26214, 26040, 26000, 25680, 25670, 25520, 25434, 25410, 25020, 24990, 24900, 24840, 24684, 24336, 24300,
  24250, 24180, 24120, 24080, 24024, 23940, 23796, 23744, 23616, 23520, 23490, 23436, 23430, 23316, 23184,
  23124, 22776, 22680, 22600, 22389, 22350, 22260, 22204, 22104, 21824, 21636, 21546, 21420, 21390, 21320,
  21120, 20900, 20736, 20610, 20440, 20400, 20300, 20286, 20250, 20220, 20124, 19916, 19800, 19776, 19764,
  19695, 19656, 19584, 19560, 19305, 19200, 19170, 19116, 19110, 19080, 18936, 18585, 18504, 18486, 18450,
  18396, 18270, 18156, 18060, 18030, 17920, 17904, 17429, 17250, 17226, 17181, 17160, 17010, 16896, 16860,
  16800, 16796, 16770, 16665, 16640, 16500, 16416, 16385, 16380, 16376, 16224, 16176, 15785, 15729, 15645,
  15621, 15600, 15561, 15540, 15500, 15480, 15444, 15330, 15246, 15120, 14904, 14800, 14544, 14535, 14345,
  14175, 14100, 14076, 14000, 13965, 13961, 13950, 13840, 13671, 13500, 13464, 13365, 13356, 13320, 13260,
  13230, 13200, 13130, 13056, 13020, 12876, 12840, 12614, 12555, 12540, 12420, 12240, 12180, 12150, 12136,
  12100, 12000, 11970, 11960, 11940, 11856, 11790, 11736, 11550, 11504, 11475, 11430, 11205, 11200, 11180,
  11040, 11025, 10976, 10920, 10904, 10890, 10850, 10731, 10656, 10469, 10416, 10344, 10296, 10244, 10200,
  10185, 10136, 9984, 9975, 9920, 9854, 9780, 9690, 9639, 9476, 9456, 9420, 9396, 9324, 9261,
  9240, 9200, 9165, 9120, 9086, 8820, 8704, 8690, 8640, 8624, 8600, 8560, 8360, 8300, 8100,
  7964, 7961, 7910, 7866, 7860, 7800, 7760, 7755, 7680, 7650, 7550, 7524, 7350, 7296, 7250,
  6984, 6809, 6804, 6720, 6624, 6426, 6400, 6390, 6300, 6219, 6200, 6150, 6149, 6096, 6039,
  5984, 5859, 5586, 5495, 5400, 5364, 5346, 5316, 5260, 5244, 5061, 5060, 5040, 4950, 4884,
  4806, 4746, 4680, 4650, 4644, 4620, 4596, 4590, 4554, 4536, 4464, 4401, 4400, 4284, 4224,
  4185, 4176, 4160, 4104, 4060, 3984, 3920, 3906, 3830, 3815, 3645, 3504, 3500, 3264, 3220,
  3204, 3156, 3104, 3101, 3075, 3024, 3000, 2880, 2800, 2640, 2630, 2476, 2436, 2400, 2331,
  2320, 2310, 2295, 2280, 2244, 2170, 2016, 1876, 1864, 1620, 1605, 1600, 1560, 1544, 1530,
  1456, 1440, 1431, 1356, 1314, 1236, 1230, 1176, 1044, 1020, 996, 906, 880, 876, 840,
  820, 799, 784, 724, 684, 624, 584, 576, 520, 480, 456, 454, 395, 365
]

private def mask (xs : List ℕ) : ℕ :=
  xs.foldr (fun x bits => 2^x ||| bits) 0

private def prodY (xs : List ℕ) : ℕ :=
  xs.foldr (fun x acc => ((4*x)^2+1)*acc) 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 42000000 in
private theorem batch : Nat.gcd (prodY roots) (block 19 0) = 1 := by
  decide +kernel

private def level (y : ℕ) : ℕ :=
  if 2048^3 ≤ y then 11 else if 1024^3 ≤ y then 10 else if 512^3 ≤ y then 9 else 6

private def margin (n : ℕ) : ℕ :=
  3 * ((n-1) / (if n < 1024 then 162 else 200)) + 1

private def score (x : ℕ) : ℕ :=
  let y := x^2+1
  let k := level y
  if Nat.gcd y (block k 0) = 1 then
    if 0 < x ∧ x ≤ 524288 ∧ 4 * (x / 4) = x ∧ (mask roots).testBit (x / 4) then 4 else 0
  else
    if (2^k)^3 ≤ y then 1 else 0

private def primes : ℕ := 0x28220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private def valid (n p : ℕ) : Bool :=
  primes.testBit p && decide ((n-p)%2 = 1)

private def tally (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => tally n p +
      if valid n p then 3 + score ((p+1)*phi (n-p)) else 4

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice0 : ∀ i : Fin 31,
    let n := 808 + 2 * (0+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice1 : ∀ i : Fin 31,
    let n := 808 + 2 * (31+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice2 : ∀ i : Fin 31,
    let n := 808 + 2 * (62+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice3 : ∀ i : Fin 31,
    let n := 808 + 2 * (93+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice4 : ∀ i : Fin 31,
    let n := 808 + 2 * (124+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice5 : ∀ i : Fin 31,
    let n := 808 + 2 * (155+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice6 : ∀ i : Fin 31,
    let n := 808 + 2 * (186+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice7 : ∀ i : Fin 31,
    let n := 808 + 2 * (217+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice8 : ∀ i : Fin 31,
    let n := 808 + 2 * (248+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice9 : ∀ i : Fin 31,
    let n := 808 + 2 * (279+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice10 : ∀ i : Fin 31,
    let n := 808 + 2 * (310+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice11 : ∀ i : Fin 31,
    let n := 808 + 2 * (341+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem slice12 : ∀ i : Fin 31,
    let n := 808 + 2 * (372+i.val)
    4*n + margin n ≤ tally n n := by
  decide +kernel

private theorem counted : ∀ i : Fin 403,
    let n := 808+2*i.val
    4*n + margin n ≤ tally n n := by
  intro i
  by_cases h0 : i.val < 31
  · have h := slice0 ⟨i.val - 0, by omega⟩
    change (let n := 808 + 2 * (0+(i.val-0)); 4*n + margin n ≤ tally n n) at h
    rw [show 0+(i.val-0) = i.val by omega] at h
    exact h
  by_cases h1 : i.val < 62
  · have h := slice1 ⟨i.val - 31, by omega⟩
    change (let n := 808 + 2 * (31+(i.val-31)); 4*n + margin n ≤ tally n n) at h
    rw [show 31+(i.val-31) = i.val by omega] at h
    exact h
  by_cases h2 : i.val < 93
  · have h := slice2 ⟨i.val - 62, by omega⟩
    change (let n := 808 + 2 * (62+(i.val-62)); 4*n + margin n ≤ tally n n) at h
    rw [show 62+(i.val-62) = i.val by omega] at h
    exact h
  by_cases h3 : i.val < 124
  · have h := slice3 ⟨i.val - 93, by omega⟩
    change (let n := 808 + 2 * (93+(i.val-93)); 4*n + margin n ≤ tally n n) at h
    rw [show 93+(i.val-93) = i.val by omega] at h
    exact h
  by_cases h4 : i.val < 155
  · have h := slice4 ⟨i.val - 124, by omega⟩
    change (let n := 808 + 2 * (124+(i.val-124)); 4*n + margin n ≤ tally n n) at h
    rw [show 124+(i.val-124) = i.val by omega] at h
    exact h
  by_cases h5 : i.val < 186
  · have h := slice5 ⟨i.val - 155, by omega⟩
    change (let n := 808 + 2 * (155+(i.val-155)); 4*n + margin n ≤ tally n n) at h
    rw [show 155+(i.val-155) = i.val by omega] at h
    exact h
  by_cases h6 : i.val < 217
  · have h := slice6 ⟨i.val - 186, by omega⟩
    change (let n := 808 + 2 * (186+(i.val-186)); 4*n + margin n ≤ tally n n) at h
    rw [show 186+(i.val-186) = i.val by omega] at h
    exact h
  by_cases h7 : i.val < 248
  · have h := slice7 ⟨i.val - 217, by omega⟩
    change (let n := 808 + 2 * (217+(i.val-217)); 4*n + margin n ≤ tally n n) at h
    rw [show 217+(i.val-217) = i.val by omega] at h
    exact h
  by_cases h8 : i.val < 279
  · have h := slice8 ⟨i.val - 248, by omega⟩
    change (let n := 808 + 2 * (248+(i.val-248)); 4*n + margin n ≤ tally n n) at h
    rw [show 248+(i.val-248) = i.val by omega] at h
    exact h
  by_cases h9 : i.val < 310
  · have h := slice9 ⟨i.val - 279, by omega⟩
    change (let n := 808 + 2 * (279+(i.val-279)); 4*n + margin n ≤ tally n n) at h
    rw [show 279+(i.val-279) = i.val by omega] at h
    exact h
  by_cases h10 : i.val < 341
  · have h := slice10 ⟨i.val - 310, by omega⟩
    change (let n := 808 + 2 * (310+(i.val-310)); 4*n + margin n ≤ tally n n) at h
    rw [show 310+(i.val-310) = i.val by omega] at h
    exact h
  by_cases h11 : i.val < 372
  · have h := slice11 ⟨i.val - 341, by omega⟩
    change (let n := 808 + 2 * (341+(i.val-341)); 4*n + margin n ≤ tally n n) at h
    rw [show 341+(i.val-341) = i.val by omega] at h
    exact h
  by_cases h12 : i.val < 403
  · have h := slice12 ⟨i.val - 372, by omega⟩
    change (let n := 808 + 2 * (372+(i.val-372)); 4*n + margin n ≤ tally n n) at h
    rw [show 372+(i.val-372) = i.val by omega] at h
    exact h
  omega

private theorem block_contains (k a p : ℕ) (l : a < p) (u : p ≤ a+2^k) :
    p ∣ block k a := by
  induction k generalizing a with
  | zero =>
    rw [block, show a+1 = p by norm_num at u; omega]
  | succ k ih =>
    rw [block]
    rw [pow_succ] at u
    by_cases hm : p ≤ a+2^k
    · exact dvd_mul_of_dvd_left (ih a l hm) _
    · exact dvd_mul_of_dvd_right (ih (a+2^k) (by omega) (by omega)) _

private theorem block_bound (k a p : ℕ) (hp : p.Prime) (hd : p ∣ block k a) :
    p ≤ a+2^k := by
  induction k generalizing a with
  | zero =>
    rw [block] at hd
    simpa using Nat.le_of_dvd (Nat.succ_pos a) hd
  | succ k ih =>
    rw [block] at hd
    rw [pow_succ]
    rcases hp.dvd_mul.mp hd with h|h
    · have := ih a h
      omega
    · have := ih (a+2^k) h
      omega

private theorem prime_of_large (x : ℕ) (hx : 0 < x) (hb : x ≤ 524288)
    (test : Nat.gcd (x^2+1) (block 19 0) = 1) : (x^2+1).Prime := by
  by_contra bad
  have pos : 1 < x^2+1 := by have := pow_pos hx 2; omega
  have hf := Nat.minFac_prime pos.ne'
  have sq := Nat.minFac_sq_le_self (by omega) bad
  have sm : (x^2+1).minFac ≤ x := by
    by_contra! h
    have := Nat.pow_le_pow_left (show x+1 ≤ (x^2+1).minFac by omega) 2
    nlinarith
  have mem := block_contains 19 0 _ hf.pos (by norm_num; omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd _) mem
  rw [test] at hd
  exact hf.ne_one (Nat.eq_one_of_dvd_one hd)

private theorem excluded (y k : ℕ) (hg : Nat.gcd y (block k 0) ≠ 1)
    (hb : (2^k)^3 ≤ y) : ¬ y < y.minFac^3 := by
  let g := Nat.gcd y (block k 0)
  have hp : g.minFac.Prime := Nat.minFac_prime hg
  have hd := Nat.minFac_dvd g
  have h1 : y.minFac ≤ g.minFac :=
    Nat.minFac_le_of_dvd hp.two_le (hd.trans (Nat.gcd_dvd_left _ _))
  have h2 := block_bound k 0 g.minFac hp (hd.trans (Nat.gcd_dvd_right _ _))
  rw [zero_add] at h2
  exact not_lt.mpr ((Nat.pow_le_pow_left (h1.trans h2) 3).trans hb)

private theorem mask_dvd (xs : List ℕ) (x : ℕ) (hit : (mask xs).testBit x) :
    (4*x)^2+1 ∣ prodY xs := by
  induction xs with
  | nil => simp [mask] at hit
  | cons a xs ih =>
    change (2^a ||| mask xs).testBit x = true at hit
    change (4*x)^2+1 ∣ ((4*a)^2+1)*prodY xs
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hit
    rcases hit with rfl|h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

private theorem mask_test (x : ℕ) (eq : 4 * (x / 4) = x) (hit : (mask roots).testBit (x / 4)) :
    Nat.gcd (x^2+1) (block 19 0) = 1 := by
  have hd := mask_dvd roots (x/4) hit
  rw [eq] at hd
  have h := (Nat.gcd_dvd_left (x^2+1) (block 19 0)).trans hd
  have g := Nat.dvd_gcd h (Nat.gcd_dvd_right (x^2+1) (block 19 0))
  rw [batch] at g
  exact Nat.eq_one_of_dvd_one g

private theorem upper (x : ℕ) (R S : Prop) [Decidable R] [Decidable S]
    (hs : S ↔ x^2+1 < (x^2+1).minFac^3)
    (hr : R ↔ S ∧ ¬ (x^2+1).Prime) :
    score x + 4 * (if R then 1 else 0) ≤ 1 + 3 * (if S then 1 else 0) := by
  unfold score
  dsimp only
  generalize level (x^2+1) = k
  split
  · split
    next good =>
      have hp := prime_of_large x good.1 good.2.1 (mask_test x good.2.2.1 good.2.2.2)
      have h : S := by
        apply hs.mpr
        rw [hp.minFac_eq]
        have hl := hp.two_le
        have ht := Nat.pow_lt_pow_right (by omega : 1 < x^2+1) (show 1 < 3 by decide)
        rwa [pow_one] at ht
      have r : ¬ R := fun e => (hr.mp e).2 hp
      simp [h,r]
    next =>
      by_cases h : R
      · simp [h,(hr.mp h).1]
      · simp [h]
  next hg =>
    split
    next hb =>
      have h : ¬ S := fun e => excluded _ _ hg hb (hs.mp e)
      have r : ¬ R := fun e => h (hr.mp e).1
      simp [h,r]
    next =>
      by_cases h : R
      · simp [h,(hr.mp h).1]
      · simp [h]


set_option maxRecDepth 9000 in
set_option maxHeartbeats 3000000 in
private theorem prime_bits : ∀ i : Fin 1612, primes.testBit i.val =
    decide (2 ≤ i.val ∧ phi i.val = i.val-1) := by
  decide +kernel

private theorem valid_iff (n p : ℕ) (lt : p < 1612) :
    valid n p ↔ p.Prime ∧ Odd (n-p) := by
  have hp := prime_bits ⟨p,lt⟩
  change primes.testBit p = decide (2 ≤ p ∧ phi p = p-1) at hp
  simp only [valid, hp, Bool.and_eq_true, decide_eq_true_eq, Nat.odd_iff]
  by_cases h : 2 ≤ p
  · rw [phi_ok p (by omega), Nat.totient_eq_iff_prime (by omega)]
    simp [h]
  · have hn : ¬ p.Prime := fun hp => h hp.two_le
    simp [h, hn]

open Finset

private theorem tally_spec (n t : ℕ) (ht : t ≤ 1612) :
    let C := (range t).filter fun p => p.Prime ∧ Odd (n-p)
    tally n t + C.card = 4*t + ∑ p ∈ C, score ((p+1)*phi (n-p)) := by
  dsimp only
  induction t with
  | zero => simp [tally]
  | succ p ih =>
    specialize ih (by omega)
    have fresh : p ∉ (range p).filter (fun i => i.Prime ∧ Odd (n-i)) := by simp
    rw [tally, range_add_one, filter_insert]
    by_cases h : p.Prime ∧ Odd (n-p)
    · rw [if_pos h, card_insert_of_notMem fresh, sum_insert fresh,
        if_pos ((valid_iff n p (by omega)).mpr h)]
      omega
    · rw [if_neg h, if_neg ((valid_iff n p (by omega)).not.mpr h)]
      omega


private theorem enough (n count : ℕ) (lo : 806 < n) (hm : margin n ≤ 3 * count) :
    n ≤ 2 * (Nat.log 2 n) ^ 2 * count := by
  unfold margin at hm
  split at hm
  · have hl : 9 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
    have hp : 162 ≤ 2 * (Nat.log 2 n) ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hl 2)
    exact le_trans (show n ≤ 162 * count by omega) (Nat.mul_le_mul_right count hp)
  · have hl : 10 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
    have hp : 200 ≤ 2 * (Nat.log 2 n) ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hl 2)
    exact le_trans (show n ≤ 200 * count by omega) (Nat.mul_le_mul_right count hp)

open scoped Classical

theorem bounds (n : ℕ) (lo : 806 < n) (hi : n ≤ 1612) (he : Even n) :
  let root := fun p : ℕ => (p + 1) * (n - p).totient
  let candidates := (range n).filter fun p => p.Prime ∧ Odd (n - p)
  let sifted := candidates.filter fun p => root p ^ 2 + 1 < (root p ^ 2 + 1).minFac ^ 3
  let represented := candidates.filter fun p =>
    let x := root p
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a * d = b * c + 1 ∧ a * c + b * d = x ∧
      (a ^ 2 + b ^ 2).Prime ∧ (c ^ 2 + d ^ 2).Prime ∧
      a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 ∧ c ^ 2 + d ^ 2 < (a ^ 2 + b ^ 2) ^ 2
  4 * represented.card ≤ 3 * sifted.card ∧
  n ≤ 2 * (Nat.log 2 n) ^ 2 * sifted.card := by
  extract_lets root candidates sifted represented
  suffices h : 4 * represented.card + margin n ≤ 3 * sifted.card by
    exact ⟨by omega, enough n _ lo (by omega)⟩
  apply charge_bound _ _ _ (fun p => score ((p+1)*phi (n-p))) _ (margin n)
  · have h := counted ⟨(n-808)/2, by omega⟩
    let a := 808+2*((n-808)/2)
    change 4*a + margin a ≤ tally a a at h
    obtain ⟨k,hk⟩ := he
    rw [show a = n by dsimp [a]; omega] at h
    have e := tally_spec n n hi
    dsimp only at e
    dsimp only [candidates]
    omega
  · intro p hp
    have ho := (mem_filter.mp hp).2.2
    rw [phi_ok _ ho.pos]
    apply upper
    · rfl
    · exact OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1.basis_iff
        (Nat.mul_pos (Nat.succ_pos p) (Nat.totient_pos.mpr ho.pos))

end RatioSieve

theorem OMA.solution : OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu he _
  exact (RatioSieve.bounds n hl hu he).1
