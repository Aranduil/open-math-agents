import OMAReductions.R_oeis_a084758_R1_H2_R1_H2_R1_H2_R1

/-!
# A084758. A common window with four prime translates

At index 1201 exactly three positive half-gaps below 1200 are missing.
Every even shift through 2400 has at least four prime translates in the
next 120 positions, including position 1201. The proof uses the deficit
of the earlier gaps, so the earlier interval need not be complete.

The mask invariant and greedy step adapt the proofs on main in
proofs/oeis-a084758.R1.H2.R1.H1.lean (vavo) and
proofs/oeis-a084758.R1.H2.R1.H2.R1.H1.lean (blob c0f9e2a6d0fedb686e5357009f35e8a4ddb8b001).
The certificates here were generated anew from the recurrence.
-/

namespace GapWindows
open OMA.S_oeis_a084758

-- Between b and b² one gcd tests all possible small prime factors.
private lemma window {b n : ℕ} (hb : 1 ≤ b) (lo : b < n) (hi : n ≤ b*b) :
    n.gcd b.factorial = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    rw [sq] at hsq
    have hle : n.minFac ≤ b := by
      by_contra! big
      exact (Nat.not_lt_of_ge (hsq.trans hi)) (Nat.mul_self_lt_mul_self big)
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos hle)
    rw [h] at hd
    exact hp.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (n : ℕ) : Bool :=
  if n ≤ 1350 then decide n.Prime else decide (n.gcd (Nat.factorial 1350) = 1)

private lemma test_iff {n : ℕ} (h : n ≤ 1822500) : test n = true ↔ n.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  · rw [decide_eq_true_eq]
    exact window (b := 1350) (by decide) (by omega) h

private def reject (x m t : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (m.testBit (t+i) || !test (x+2*(t+i))) && reject x m t i

private def valid (x m j t : ℕ) : Bool :=
  let z := x+2*j
  (Nat.ble 3 x && Nat.beq (x%2) 1 && Nat.ble 1 j && Nat.ble z 1822500) &&
    (!m.testBit j && test z) &&
    (Nat.beq (m &&& (2^t-1)) (2^t-1) && reject x m t (j-t))

-- Each 24-bit record holds the selected half-gap and a lower cutoff.
private def verify : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, m, _, y, s => Nat.beq x y && Nat.beq m s
  | r+1, x, m, w, y, s =>
    let j := w % 4096
    let t := w / 4096 % 4096
    valid x m j t && verify r (x+2*j) (m ||| 2^j) (w/16777216) y s

private def point : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | r+1, x, w => point r (x+2*(w%4096)) (w/16777216)

private def prefixOK (n x m : ℕ) : Prop :=
  a n = x ∧ ∀ j : ℕ, m.testBit j = true ↔ j = 0 ∨
    ∃ i < n, a (i+1) - a i = 2*j

private lemma firstGap : prefixOK 1 3 1 := by
  have h0 : a 0 = 2 := by rw [a]
  have h1 : a 1 = 3 := by
    rw [a, h0]
    have hm : 3 ∈ {p : ℕ | p.Prime ∧ 2 < p ∧ ∀ i < 0, p - 2 ≠ a (i+1) - a i} :=
      ⟨by decide, by decide, by simp⟩
    exact le_antisymm (Nat.sInf_le hm) (Nat.sInf_mem ⟨3, hm⟩).2.1
  refine ⟨h1, fun j => ?_⟩
  rw [show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · exact fun h => Or.inl h.symm
  · rintro (h | ⟨i, hi, he⟩)
    · exact h.symm
    · have : i = 0 := by omega
      subst i
      change a 1 - a 0 = 2*j at he
      rw [h0, h1] at he
      omega

private lemma advance {n x m : ℕ} (h : prefixOK n x m) (k : ℕ)
    (odd : x % 2 = 1) (lo : 3 ≤ x) (pos : 0 < k)
    (fresh : m.testBit k = false) (hp : Nat.Prime (x+2*k))
    (hb : ∀ j < k, m.testBit j = true ∨ ¬ Nat.Prime (x+2*j)) :
    prefixOK (n+1) (x+2*k) (m ||| 2^k) := by
  have hn : a (n+1) = x+2*k := by
    rw [a, h.1]
    let S := {p : ℕ | p.Prime ∧ x < p ∧ ∀ i < n, p - x ≠ a (i+1) - a i}
    have good : x+2*k ∈ S := by
      refine ⟨hp, by omega, fun i hi he => ?_⟩
      have hh := (h.2 k).mpr (Or.inr ⟨i, hi, by omega⟩)
      simp [fresh] at hh
    refine le_antisymm (Nat.sInf_le good) ?_
    obtain ⟨pr, lt, diff⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_, good⟩)
    have ho := pr.eq_two_or_odd
    let j := (sInf S - x) / 2
    change x + 2*k ≤ sInf S
    have hj : sInf S = x+2*j := by unfold j; omega
    by_contra small
    have hjk : j < k := by omega
    rcases hb j hjk with hu | hc
    · rcases (h.2 j).mp hu with hz | ⟨i, hi, he⟩
      · omega
      · exact diff i hi (by omega)
    · exact hc (hj ▸ pr)
  refine ⟨hn, fun j => ?_⟩
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, h.2]
  constructor
  · rintro ((hz | ⟨i, hi, he⟩) | hk)
    · exact Or.inl hz
    · exact Or.inr ⟨i, by omega, he⟩
    · exact Or.inr ⟨n, by omega, by rw [hn,h.1]; omega⟩
  · rintro (hz | ⟨i, hi, he⟩)
    · exact Or.inl (Or.inl hz)
    · by_cases hi' : i < n
      · exact Or.inl (Or.inr ⟨i,hi',he⟩)
      · have : i = n := by omega
        subst i
        rw [hn,h.1] at he
        right
        omega

private lemma rejected {x m t r j : ℕ} (h : reject x m t r = true)
    (lo : t ≤ j) (hi : j < t+r) (small : x+2*j ≤ 1822500) :
    m.testBit j = true ∨ ¬ Nat.Prime (x+2*j) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [reject, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    by_cases eq : j = t+r
    · subst j
      exact h.1.imp_right fun ht hp => by
        rw [(test_iff small).mpr hp] at ht
        contradiction
    · exact ih h.2 (by omega)

private lemma follow {n x m j t : ℕ} (h : prefixOK n x m) (ok : valid x m j t = true) :
    prefixOK (n+1) (x+2*j) (m ||| 2^j) := by
  simp only [valid, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨lo, odd⟩, pos⟩, top⟩, free, prime⟩, full, rem⟩ := ok
  refine advance h j odd lo pos free ((test_iff top).mp prime) ?_
  intro i hi
  by_cases lt : i < t
  · left
    have hbit := congrArg (fun z : ℕ => z.testBit i) full
    simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true lt,
      Bool.and_true] using hbit
  · exact rejected rem (by omega) (by omega) (by omega)

private lemma trace {n x m r w y s : ℕ} (h : prefixOK n x m)
    (ok : verify r x m w y s = true) :
    prefixOK (n+r) y s ∧ ∀ i ≤ r, a (n+i) = point i x w := by
  induction r generalizing n x m w with
  | zero =>
    rw [verify, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨h, ?_⟩
    intro i hi
    rw [show i = 0 by omega, point, Nat.add_zero, h.1]
  | succ r ih =>
    rw [verify, Bool.and_eq_true] at ok
    obtain ⟨fin, walk⟩ := ih (follow h ok.1) ok.2
    refine ⟨by rwa [show n + (r+1) = n+1+r by omega], ?_⟩
    rintro (_|i) hi
    · exact h.1
    · rw [point, show n + (i+1) = n+1+i by omega]
      exact walk i (by omega)

-- Each block starts from the certified endpoint of its predecessor.
private def m151 : ℕ := 0x1dbffffffffffffffffffffffffffffffffffff
private def w1 : ℕ := 0x9209709209809209409209608c08c08c09108c08f08c09008c09308708708708d08108108108808108a08108908108b08108607f07f07f08407f08007f08507d07d07907907908307908e07407406a06a06a07706a07c06a07e06a07a06a07806a07506a08206a07b06806806807606807106806d06807206506506506f06507306506b06507006506e06506706506606506c06506906206205205204704704706304706404705f04706104706004705304705e04705d04705a04705c04705804705904704f04704d04705704705b04705604705504705104705004304303e03e03e04603e05403e04a03e04c03e04b03e04203e04e03803803804503804903804403804003804103803d03804803803c03203202b02b02b03b02b03a02b03f02b03902b03602902902903102902c02903702903302903502502502502602503402502702502f02502802503002302302302e02302402302d02302a02002002002201a01a01a01f01a02101a01d01901901401401401e01401501401601401701401b01401c01401800f00f00b00b00b01300b01200b01100b01000b00e00b00d00b00c00800800800900800a006006005005005007002002002004002003001001

set_option maxRecDepth 8192 in
private theorem block1 :
    verify 150 3 1 w1 22669 m151 = true := by decide +kernel

private lemma state151 : prefixOK 151 22669 m151 :=
  (trace firstGap block1).1

private def m301 : ℕ := 0x10d6dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def w151 : ℕ := 0x12512c12513412512712512e12512f12412410110110112a10111910112110111d10112910112310111f10111e10112210111810111c10111b10111710112610111010111510111410110d10110610110410111210111a10110210110b10112010111310110310110a10110f10110e10111110111610110c0ff0ff0ff1080fb0fb0f70f70f70f80f71050f71090e90e90e90fa0e90f60e90ef0e91000e90fe0e90fc0e90fd0e90f50e90ee0e90f90e91070e90f10e90f20e90f40e90ec0e90eb0e90f00e90f30e60e60e50e50e30e30e30e40df0df0da0da0da0e80da0de0da0ed0da0ea0da0e10da0e70da0e00d80d80d60d60d60d70d60e20d60db0d40d40d00d00c50c50c50ca0c50ce0c50d90c50d50c50d10c50d30c50c80c40c40c40cb0c40cf0c40c70c30c30c30cc0c30dd0c30c90c30cd0bf0bf0be0be0bc0bc0bc0dc0bc0c20bc0c00bc0c60b70b70b70c10b70b90b70bd0b20b20b20b60b20d20b20bb0b20ba0ae0ae0ae0b30ae0b80aa0aa0aa0b10a90a90a70a70a70a80a70b50a70ad0a70af0a70b00a70ab0a50a50a30a309e09e09d09d09b09b09b0ac09b0a409b0a009b09f09b0b409b0a109b0a609b09c09b0a209909909509509509a092092

set_option maxRecDepth 8192 in
private theorem block151 :
    verify 150 22669 m151 w151 90353 m301 = true := by decide +kernel

private lemma state301 : prefixOK 301 90353 m301 :=
  (trace state151 block151).1

private def m451 : ℕ := 0x93cf67fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def w301 : ℕ := 0x1b51b51b51c31b51cb1b51c51b51c41b51c81b51bd1b51bc1b51c21b51bf1b21b21b21ba1b21b61af1af1af1b11ac1ac1a71a71a71b919f19f19f1a019f1ae19f1a619f1a519f1be19f1b419f1a919f1ab19f1aa18b18b18b1a118b19c18b19d18b18d18b1b018b19a18b1a818b1b318b1a318b1a218b1ad18b1a418b19518b19118b19818b19918818818819618819418819318819b18819718819018818e18819e18418418419218418618218218218c18218a18218f17917917918917918717918517918317918117317317317b17317717317f16616616618016617c16617a16617816616a16616f16617d16616e16416416417516417116417016417e16417415e15e15e16c15e16715e17215e16d15e16915e17615e16815e16b15e16515e16015815815815d15816114e14e14e15c14e15b14b14b13113113115613115f13115113116213115913114f13115713114713115013115213116313114913115a13114113115513114513114d13114c13114813113d13115413114313113313113e13114613115313114413113913114013114a13013012812812813612813a12813c12812b12813212813812814212813712813f12512512513b12512d125135

set_option maxRecDepth 8192 in
private theorem block301 :
    verify 150 90353 m301 w301 203057 m451 = true := by decide +kernel

private lemma state451 : prefixOK 451 203057 m451 :=
  (trace state301 block301).1

private def m601 : ℕ := 0x5c4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def w451 : ℕ := 0x25425c25425e24f24f24f25b24e24e24e25224a24a24a25a24a25024224224224d24225124224724224b24225324224c24224824225624224922d22d22d24422d24522d24122d24622d23f22d24022d23822d23922d23b22d23c22d23d22d23a22c22c22c23622c24322c23e22a22a22322322323322323722323522322722322f22322b22322e22323022322921e21e21e22621e22421e22821e23221e23121e23421e22521e22221b21b21721721721821722021721921721f21722121721d20c20c20c20e20c21220c21120920920921c20920b20921520921a20921320320320220220220f2022142002002002101ff1ff1ff2161ff2061ff2081ff20d1ff2071fa1fa1f61f61e81e81e820a1e82041e81f81e82051e81f21e81f71e81f91e81fe1e81f41e81f31e82011e81f11e41e41e41fb1e41e51e41fc1e41fd1de1de1de1ee1de1e61de1ed1de1f51de1ef1d91d91d91f01d91eb1d91ea1d91df1d91e71ca1ca1ca1e11ca1dc1ca1e31ca1e91ca1d81ca1e01ca1d71ca1da1ca1d01ca1cc1ca1e21ca1d51ca1d61c61c61c61ec1c61d41c11c11c11dd1c11db1c11cd1c11cf1c11c71c11c91bb1bb1b71b71b71ce1b71b81b71d21b71d11b71d31b71c0

set_option maxRecDepth 8192 in
private theorem block451 :
    verify 150 203057 m451 w451 360649 m601 = true := by decide +kernel

private lemma state601 : prefixOK 601 360649 m601 :=
  (trace state451 block451).1

private def m751 : ℕ := 0x20654fbfbfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def w601 : ℕ := 0x2cc2f62cc2e02cc2e72cc2fd2cc2e22cc2f52cc2db2cc2f22cc2f02cc2e92cc2e52cc2e12cc2ce2cc2eb2cc2d52cc2dd2cc2e82cc2ee2cc2ea2cc2da2cc2e42cc2df2cc2d42cc2d62cc2cf2cc2d32cc2d12cc2d22cc2e32c62c62bf2bf2bd2bd2bd2d72bd2d92bd2c02bd2c82bd2d82bd2c22b82b82b82dc2b72b72b72cb2b72cd2b72c42a52a52a12a12a12c72a12b42a12bc2a12d02a12bb2a12ba2a12b52a12b92a12c92a12c52a12b12a12b62a12c32a12ca2a12b32a12ab2a12ad2a12be2a12c12a12a82a12a72a12af29d29d29c29c2952952952a22952b02952ac2952ae2952b229529e2952992952aa29529a2932932932a92932a429329f29329b2932972932a02932a32932962932a628f28f28f29028f29128e28e28e29828a28a28a29427727726f26f26f28826f28c26f28526f28126f28626f28426f27a26f28726f29226f28d26f28226f27c26f28926f27e26f28326f27226f27f26f28026426426427b26427d26427926427826427426427526426526427326426c26427026427126426626426e26427626426a26426926426b26426726426d26326326126126126825d25d25d25f25d28b254254254259254260254262254257254258254255

set_option maxRecDepth 8192 in
private theorem block601 :
    verify 150 360649 m601 w601 563447 m751 = true := by decide +kernel

private lemma state751 : prefixOK 751 563447 m751 :=
  (trace state601 block601).1

private def m901 : ℕ := 0x8c216dfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def w751 : ℕ := 0x37437437438237437537438937438e37439337137137138137137337138f37137f37137837137236e36e36e38436e37c36e37a36e37936e37736d36d36d37b36c36c35635635636f35535535537e35536535536a35535f35235234134134136634137034136834136134136b34134c34136934136234136034136434135934136734135c34135b34135334134f34136334135434135734135034135e34135d34134734135834134b34135134135a34134a34134633b33b33b34033b34833b34433733733734d33733a33733e33734333734233633633233233233f33233d33233533234932932932934e32933c32932e32933032933932932c32934532932b32933832933432332332332832332632333332332432332d31f31f31f32f31931931932a31731731732731733131731b30830830832230831430831c30832030832130832530831a30830d3083182f92f92f93132f931d2f931e2f93102f93122f930f2f93152f93052f930a2f93062f93092f93032f93112f93162f930e2f930c2f92fb2f32f32f33072f330b2f33002f33042cc2cc2cc3012cc3022cc2f82cc2f72cc2fc2cc2ec2cc2ff2cc2fe2cc2fa2cc2ed2cc2ef2cc2de2cc2f12cc2e62cc2f4

set_option maxRecDepth 8192 in
private theorem block751 :
    verify 150 563447 m751 w751 811037 m901 = true := by decide +kernel

private lemma state901 : prefixOK 901 811037 m901 :=
  (trace state751 block751).1

private def m1051 : ℕ := 0x40fbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def w901 : ℕ := 0x40a41b40a42240a40c40a41940a41540740740740f40741a4074174044044044184044144044113fe3fe3fe4063fe4133fe4123fe40b3fe40d3fe4093fe4023fe4053f23f23f24033f23ff3f24103f23f73f23f83f24083f23fc3f24003e33e33e33ee3e33f53e33fd3e340e3e33f93e34013e33fa3cb3cb3cb3f43cb3fb3cb3f63cb3f13cb3ef3cb3e83cb3f33cb3f03cb3ed3cb3e93cb3eb3cb3e03cb3df3cb3e63cb3e53cb3ec3cb3e43cb3e73cb3e23cb3d13cb3e13cb3d83cb3dc3cb3ea3cb3de3cb3da3cb3db3cb3d93cb3dd3cb3d03cb3d73cb3d53cb3d33cb3ce3cb3d23cb3d63cb3cc3bc3bc3bc3cd3bc3d43bc3ca3bc3c93bc3c83a93a93a93c03a93c23a93cf3a93b43a93c63a93c73a93b93a93c13a93ba3a93b73a93c33a93c53a93b23a93bf3a03a03a03b63a03c43a03b03a03bb3a03b33a03bd3a03ae3a03b53a03ad3a03b13a03a63923923923be3923aa3923a33923a83923ab3923a539239b3923b83923a73923af3923a23923a439239a39239e3923ac3923a139239439239839239d39239639239f38338338339138338637637637639c37638037638b37637d37638837638d37639037638c37639937638537638737639537639737638a

set_option maxRecDepth 8192 in
private theorem block901 :
    verify 150 811037 m901 w901 1103611 m1051 = true := by decide +kernel

private lemma state1051 : prefixOK 1051 1103611 m1051 :=
  (trace state901 block901).1

private def m1201 : ℕ := 0x553fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def w1051 : ℕ := 0x47f4b647f4ac47f4a847f4a347f48747f49d47f4b447f4b247f4b047f4ab47f4ad47f4a747f49747f49947f48b47f4a247f4a047f49347f4aa47f4a647f4a147f4a547f49847f49447f49647f4a446a46a46a49c46a48646a49146a49046a4a946a49f46a48f46a49a46a49b46a47246a48546a49546a48d46a48846a48a46a48e46a48946a48346a47846a49e46a49246a47346a48441c41c41c47b41c48241c47541c47c41c48041c45a41c48c41c47941c48141c47741c47d41c47041c46f41c46741c46341c47a41c45e41c47e41c47441c47641c46641c47141c45b41c43f41c46841c46d41c46e41c46041c46441c46241c46c41c45841c46941c45f41c44c41c46541c45d41c45541c44e41c45641c44f41c45141c44641c44d41c45c41c46b41c45041c45741c45341c45241c44241c46141c45441c44041c45941c44741c44b41c43a41c44a41c44841c44341c43e41c43641c43441c44541c44941c43c41c43d41c43941c44141c43741c43341c43841c44441c43b41c41f41c42f41c42a41c42841c42141c42e41c43541c42c41c42341c42741c42541c43241c43041641641642d41642040a40a40a41e40a42940a42b40a42440a41d40a42640a431

set_option maxRecDepth 8192 in
private theorem block1051 :
    verify 150 1103611 m1051 w1051 1441331 m1201 = true := by decide +kernel

private lemma state1201 : prefixOK 1201 1441331 m1201 :=
  (trace state1051 block1051).1

private def m1320 : ℕ := 0x806be5bbff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def w1201 : ℕ := 0x50f53750f52650f52850f52550f51550f52250f52950f52d50f51d50f52e50f51b50f52050f51250f52b50f51150950950951450951f50951850950b50951350650650651750652750250250250a50251050251650050050050550050d50050c50051c5005085005195005074f44f44f450e4f45034d54d54d55014d54f74d54ff4d55044d54ef4d54fd4d54fc4d54fa4d54f84d54f64d54dc4d54f04d54fe4d54f14d54f54d54f94d54f24d54ec4cd4cd4cd4ed4cd4e94cd4da4cd4e54cd4ea4cd4e64ca4ca4ca4e14ca4d64ca4e04ca4e44ca4eb4ca4de4ca4d14ca4e24ca4cf4ca4e84ca4fb4bd4bd4bd4ee4bd4f34bd4ce4bd4e34bd4d94bd4e74bb4bb4bb4db4bb4df4bb4d74bb4d24bb4dd4bb4c14bb4c94bb4bc4bb4d34bb4cc4bb4d04bb4c64bb4c74bb4c04af4af4af4d44af4d84af4b54af4c34af4cb4af4be4af4ba4af4c54af4c84af4b94af4b34af4b84af4bf4af4b74af4c247f47f47f4b147f4c447f4ae

set_option maxRecDepth 8192 in
private theorem block1201 :
    verify 119 1441331 m1201 w1201 1741273 m1320 = true := by decide +kernel

-- Lookup table in 21-bit fields, verified against the last block.
private def suffix : ℕ := 0xd48ecea1daf4fa3fa72cfd3442e9796f4a82fa49c5d1fb5e8d4c7455aba209fd0b2fe830ef403cb9f7c3cf6d8e78e273b2979cf1bce282e6eb7f361a79a6a5cce2be6494f3107f97e1fcb9f9e5a7cf2bfd3955cfca5dbe505ff26edf92d3dc9197e4651f21e5790525c7dbde3c5e71cf178dd8dc69c2e3269f17f5b8b5b5c55e0e2874712fcb88e2dc4226e1e9470e0df86685c2e49e14abf091af83f3dc1ab1e0ae47043bb81813c071fe011ceff5bf7f11dbf3b8df76c6fa7d37ca13be02bdedad6f59e37a353bccc1de3e36f0c2777c37bb928dda2d6ebddf7553dba5b7dd07e6e708772e85b926bdc6ccee22f3707f7b7f32dbd3b6dd68f6e1afb6c07db3a0ed89eb6bb75b590bdaa1bed3d7f69555b45e7da08e6cf17b66f49b32dfd970beca57b64957b1ff3d8d9a6c59f762377b0d3cd8445ec0f1f5fe33
private def entry (i : ℕ) : ℕ := (suffix >>> (21*i)) % 2097152

private theorem lookup : ∀ i : ℕ, i ≤ 119 → point i 1441331 w1201 = entry i := by
  decide +kernel

private lemma value {i : ℕ} (h : i ≤ 119) : a (1201+i) = entry i :=
  ((trace state1201 block1201).2 i h).trans (lookup i h)

private def missed : Finset ℕ := {1151,1198,1199}

set_option maxRecDepth 8192 in
theorem deficit {j : ℕ} (lo : 1 ≤ j) (hi : j < 1200) :
    (∃ i < 1201, 1 ≤ i ∧ a (i+1) - a i = 2*j) ↔ j ∉ missed := by
  have mask : ∀ u : ℕ, u < 1200 → (m1201.testBit u = true ↔
      (u ≠ 1151 ∧ u ≠ 1198 ∧ u ≠ 1199)) := by decide +kernel
  have eq : m1201.testBit j = true ↔ j ∉ missed := by
    rw [mask j hi]
    simp [missed]
  rw [← eq, state1201.2]
  constructor
  · rintro ⟨i,hi',_,hg⟩
    exact Or.inr ⟨i,hi',hg⟩
  · rintro (h|⟨i,hi',hg⟩)
    · omega
    refine ⟨i,hi',?_,hg⟩
    by_contra! h
    have : i = 0 := by omega
    subst i
    change a 1 - a 0 = 2*j at hg
    rw [firstGap.1, show a 0 = 2 by rw [a]] at hg
    omega

-- Four increasing seven-bit offsets per half-gap.
private def tile0 : ℕ := 0x20284055a548063a30405708cf9b3e7080d1014202243c4834064a8d8468b093a483821a181812c5060a304438478c15991c282001424302cf5d91f68b929b3868c0340343011e241001a1c1804470b90686cd08141c304663418118242001424385485ca811c30282203c5856090b866ed0d802e381815088303284428224446896ac868636687892c40700381c3037ae539d284c8824070b8130302001c242033e406861824405325478982cd003305888a241c1805680c934c6cb0e0a0c10066b49064c687840a10101808901c4a8428414244066a90c973428488263c4035aac3011420284141c20382f199c86c47883c38405325c9906ca4d0a1a3050260ad420365888e1624305bf4a4833a608852a4c48244708073658480324860682e090d68c4d020e100802e5468142507802648606487ce172c5070510182844864a83346078916201822434301687488e243820026483865e3840536485075090a8696f928b386860a5490a831814200140c10124343864c68a081c2028282cd5aa3658580203c5072a4c6814c3858938405823e70c816cd17114a344028f05c303a6c4050c101012e4c9104c447845480481c2ad50716284001e2c5042e4c80668b0d1810101804880e19284478c0c142009ac0c933c2828414141008d01a8722304881e2c18280c96a82c2c1002238687404c9077499185305888070c8e1534386002a4c384487ce172828202
private def tile1 : ℕ := 0x1418180325c383343c5092a4c18250909062230485284460bbead51c3660488447428138549909915d8f24403858cad51c22385082a50985324c9063660a0a16242816ac8e0730305882438603445c68784e98a706080802e4c910182c4800c08080cec01817cbd4a51e2828092f0f8d1e3048226244026680e106294e895298c9170cd4155e984050c1010120343032838480645ca0c60a101f5c94404142028180f03861e201003660b1366acf923c5878414243034070a90a33d198283418226343815c74d111e3448178e111394b919d1e384876ac968718142003460b89448090746845022e3c384568900674d9a0f244050278cd5014c7888e4268507407cb8122282820e182022a343834c9460a2a3c18256a09073c74c001e385862a4c9062c3c7082238503407cb953c3058a284c4006091115222c405080c1008cc981772987852a4c4035488e103c68c0a4674b9064b5506cc6cb08283460680f15864a507001a1c2845080a9358a41002234400eda582434284842a201013834381282c509181820364406811c2c405202c20040709873c74d0f121820056a92158b09eac1a3018132549105294f081e2c48180a12222c2c280284868066c950d685840522101003e4868128282000e182819af0e036e8488c263c60988b4a9372dd09d346078b48486874c84d082e3c6874454901305878e36445072034383345088452648806664b831414100
private def tile2 : ℕ := 0x1424282ef6a91718101003e5cb0e5688f9c4674589203c50432548011624405244070678a8f973c44580344878770c1583526c7040a1018264b4f8d6cbd4944e6448282e0803283c500284c8846aa098d72d8d8f1a30508384c90d42684841e20384507ca810a101001018101cf7ed1918202824e2c402407ce0d3058782223458056a89864c384882848887601c303345888b26403015491115162828024446033e5c906689ce8430587823e486811628488182c303386430174c4589101420360a09904c5870c1e3450878cd21336607083660a868cf16995c9ca0a1e141013e4880d303c7044874d03405c681689c58520202012e4c80768b0f1d0e080804870b811614202180c1013e64b9322284854e90988507068322386002210180324c80134202820e1010140543864c95096182840070ccc831014100101c1814864686346050816141018cad510305878c344858a5a5ca871e3858230302036090c975268a0e283030578cd4195874d91181c2842a4880d4e6c2002e58701447ce0d3c74d0f283458070b501c346058922181804048806182c48418283828280f992c50502182c3048c90a904c95091385c7856aa891046142001e385094070a925e6848820344035aac68334584845aa02824480f934230280223868b487cc973c3c4881e241825a888032c3c58522345805aa8c97303848810182825088a902c4470b203c3853e70b931420280
private def tile3 : ℕ := 0x121c300604c80636444002c4c78ee59d1124c688895cb0d1470809016cd07821008080407c9924c78a001210101807ce014660b1412182813e406872230502122018254a121f365060a3e64b095aa8a868a8c705203460570889876cb96251a30301569101c1828402325078d9b263b54a6040536604058d01210182c4881628480325ca871e3858220301809280b953458a1118203027088c832c50282262c38564b49071e2410040644031a1c3033c3c588223820064ad4015868588101418160acf9922385845cacf15487c981586058a180c1002a403033660889101410189059301c284052a4c50650546871c202821a300803e70a8116284841e2038292f1c205260a02160c1016490f8d4c601001e382815aa06831c302841624304264868168c560810141815064983345878414243815090f9c2238202100c0805a5c3033a305084068c835a88807523c4801e30483ec709107ee931b421c1004888a9022305091018200325ca835e5088a36303805a4c3033a201005e80a8248403031e3850960b93124070a8d848cb093658382203430116242001e1828466c15aa2844584121c2016a90a877260a02344c28350701813668c081a1c1805088a8634607082c485853e703831c305093050300931e30118282821e3440178c921f22284843260b8948803013650580344c7074480c90588cd0e1a2840624403836898b0a121810182e18281c2c505
private def tile4 : ℕ := 0x1e1c28332486862228400101418250889062c50788424c9094070986629cd8b18284031a1c3015cb128a224078d4880b9316202822a3460878c891036504002a4c78254911103450282283438432488069709318080c08032541814c7878b281c201a11d01f30284023e5c68632549074e78d054e8c4013e709071e284841824304545c686305878518203014888a933a50589403c60250709832c30400121018132549833028404263c282cee100d16242003a504835470c8d62382820a10100384830190fc88c182038060a90032238282141c181325c98d1414202407ce0f54a12035884c092a34603564c807366078816283026ac8a923a685842028406325ca934a7860414142015a64686426c788324c7018d01003182c2021818180385c80d466cb0e3044804241c301284470a121408066aca83162820014241015a4c8063a504885470b96384830112202003c5c88b4064381303c482182c3802e4030328304844e6448056a8c83303058512182802e4c80718284881c24405df4a0b8223c2801c243842e546874e3c7021a3018126486873428480304450580f10191828282080c100785c68336607841e2018166ad501305088e16281804064b8184e931a1018282506498168b1484345480d547ce1528302821c304019300a925c9c785325c98882d55863050602182c380385c30136604053a2820232548032c2c504121828293058223058888
private def tile5 : ℕ := 0x1220380884038322305093668982407c301365088e24345808ec838130385820c142024048806525888922403015080f932c2028022203818d0169530505043464b03384030312202841628486b54208772d979b16284006a88a878a94709222028270a1119362c2001424381203430328302804070d9654a0e0d1c2c5052038180264880194982820e1410088ad2175c9c78b1218281485498336508852240682325c303366888a363c585541c1812c28282203c3862e4880d2c3c70258a890132543011e38584261420180c1593162028410141819b01e241214100263818182e080716282841e243035480a928afcd0e101420332483865298a002634604c890e15467450024448065a5c98d1e202823668101404038628101002630589d2ccc924e987850c141826690c83343c60b1e305083e70c8128386081a1c2849b01e303a445042c3c701644868614241002228180264868186fd18836604013e70a863a6860b385048860ace1722141000a10080d2d4c833430484345c985504880d4a84e80223c203544c3817ee538e30386062a4c6831e2c200386888a488901742385041a201012e54687223c2803e70d8b567c8061e2c2022638604385ca8d6c582823634200243438322305004c5488c56a018136202801c243866ac96957a7878c74d18ac5680f9c1c2c50920385802e5480d6268c051c1c20140706814e94b09203c504507ca83468458a
private def tile6 : ℕ := 0x202430180c8c92303c280325858960ace0d2c386045c9890f405ca8d84d1788161c30344649904678a0e2224284b4f1c1c5c78c050c0c0803e4c6833c68280365cb0844703863668405284c7006480e0d12202820a101002e54683222c5092e4848832541816294d911c2c402890080722202022a3c48548809105e8cc0e22405062634381589c4820a0808026343863a6888b1a3038580acf994a6c60b0e141008c90803304478a162418220343833428400243c70c56a8901346058536503845080f90223c484524048170ccf9546587041c100809ac0a901e304802a3c703407c8014684f0f1c305045aacc877298d0f0c1018056703815c5070c1220284af5a0b04a787082028385787ca872844505322418148343013a68400141c20332486873660585243868624401816844609121c300a0a0e152c3860b0a101823248303304460a1e3858256a83034e5870816283845488e103058785385090e56889833c6878e101420282e1817141410014244059ac890d1e3028268c4b0350910073660a041a2c383264880768b0c16080808024403834e74a0f2648781d8f0f9c30506002038403325ca8d1824404162010164890073a44509284c68b8f059923038485501c20138649811c28484122028254a0e152c385080c0c08088d5690223c5002e5498e3e4868314141002e5868a64b4a9312202822c443859b1a0324684e80221c10180f121f2230582
private def tile7 : ℕ := 0x2a5099064c0c9314142002a2c48340488062c38405322848026406817268b0e28305004480e06283848030303058f059932c447081c1420180c8b9310141004c7cb813e481812c2c508343c5033864381303c58536502001a181813c38580261c281445ca834278c0c3e4c9093e4c8037ef9eb6304c583661c3011e202021c243865080b955eb13883050800447090d72d8f0c101c08078cd5815c6c58a16182028cc09031824405343c403507068314242841a303043254381bd65d081814181564c9067668a0f2440482547098328281001824181261c303423c482323c70164b48073044604244078e5670c977ebc7020e182816a80a8d2c304841214100405c9815e847082a4c18032549064e94d91304c101d9910101e3840034505065aa03011e384021c2c3815090e135268a0b181c08078a92195c84f040a10100487cb876e98d983e60989a07c806305070c283c70950889925868582244470178c86861e284803868a0854889811c202800e101823e5ca9228302001620283d2c9212283c70c203c18078d540db8e9b0f18202032e483035294b0928303045088c952838504182438126343033460488406cb8954a030146787881a2c5044454986363c588140c100545c9061e2c20014181013e64b9522302840e141802e4c3035274d08262440580b552234585042e305872e488075e6cd183e74c0880cd82d182c4802028200447cb813c6c505

private def packed (q : ℕ) : ℕ :=
  if q ≤ 150 then tile0 >>> (28 * (q - 1)) else
  if q ≤ 300 then tile1 >>> (28 * (q - 151)) else
  if q ≤ 450 then tile2 >>> (28 * (q - 301)) else
  if q ≤ 600 then tile3 >>> (28 * (q - 451)) else
  if q ≤ 750 then tile4 >>> (28 * (q - 601)) else
  if q ≤ 900 then tile5 >>> (28 * (q - 751)) else
  if q ≤ 1050 then tile6 >>> (28 * (q - 901)) else
  tile7 >>> (28 * (q - 1051))

private def hit (q i : ℕ) : Bool :=
  Nat.ble (entry i + 2*q) 1822500 && test (entry i + 2*q)

private def checkFour (q i j k l : ℕ) : Bool :=
  (decide (i < j) && decide (j < k) && decide (k < l) && decide (l ≤ 119)) &&
  (hit q i && hit q j && hit q k && hit q l)

set_option maxRecDepth 8192 in
private theorem hits : ∀ q : ℕ, q ≤ 1200 → 1 ≤ q →
    checkFour q (packed q % 128) ((packed q >>> 7) % 128)
      ((packed q >>> 14) % 128) ((packed q >>> 21) % 128) = true := by
  decide +kernel

private lemma primeAt {q i : ℕ} (h : i ≤ 119) (ok : hit q i = true) :
    (a (1201+i) + 2*q).Prime := by
  rw [value h]
  simp only [hit, Bool.and_eq_true, Nat.ble_eq] at ok
  exact (test_iff ok.1).mp ok.2

private lemma collect {q i j k l : ℕ} (ok : checkFour q i j k l = true) :
    ∃ T : Finset ℕ, T.card = 4 ∧
      ∀ n ∈ T, 1201 ≤ n ∧ n ≤ 1320 ∧ (a n + 2*q).Prime := by
  simp only [checkFour, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hij,hjk⟩,hkl⟩,hl⟩,⟨⟨hi,hj⟩,hk⟩,hp⟩ := ok
  refine ⟨{1201+i,1201+j,1201+k,1201+l}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert,Finset.mem_singleton] <;> omega
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega, primeAt (by omega) hi⟩
    · exact ⟨by omega, by omega, primeAt (by omega) hj⟩
    · exact ⟨by omega, by omega, primeAt (by omega) hk⟩
    · exact ⟨by omega, by omega, primeAt hl hp⟩

theorem four_hits {q : ℕ} (lo : 1 ≤ q) (hi : q ≤ 1200) :
    ∃ T : Finset ℕ, T.card = 4 ∧
      ∀ n ∈ T, 1201 ≤ n ∧ n ≤ 1320 ∧ (a n + 2*q).Prime :=
  collect (hits q hi lo)

-- For the shift 898, the first three hits precede the fourth at 1320.
theorem sharp_end {n : ℕ} (hn : 1201 ≤ n) (hu : n < 1320)
    (hp : (a n + 898).Prime) : n = 1224 ∨ n = 1283 ∨ n = 1291 := by
  have cert : ∀ i : ℕ, i < 119 → entry i + 898 ≤ 1822500 ∧
      (test (entry i + 898) = true → i = 23 ∨ i = 82 ∨ i = 90) := by decide +kernel
  have h := cert (n-1201) (by omega)
  have eq := value (i := n-1201) (by omega)
  rw [Nat.add_sub_of_le hn] at eq
  rw [eq] at hp
  have := h.2 ((test_iff h.1).mpr hp)
  omega

/-- At a fixed cut, charge at most one early index per smaller half-gap.
A set of later hits larger than the deficit makes up the difference. -/
theorem count_windows {a : ℕ → ℕ} {N q : ℕ} {D T : Finset ℕ}
    (hn : 1 ≤ N)
    (missing : D.card < T.card)
    (early : ∀ j : ℕ, 1 ≤ j → j < q → j ∉ D → ∃ i < N, 1 ≤ i ∧ a (i+1) - a i = 2*j)
    (late : ∀ i ∈ T, N ≤ i ∧ (a i + 2*q).Prime) :
    ∃ s : Finset ℕ, q ≤ s.card ∧ ∀ i ∈ s, 1 ≤ i ∧
      ((i < N ∧ a (i+1) - a i < 2*q) ∨ (N ≤ i ∧ (a i + 2*q).Prime)) := by
  let F := (Finset.range N).filter (fun i => 1 ≤ i ∧ a (i+1) - a i < 2*q)
  have hFT : Disjoint F T := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi ht
    exact (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).not_ge (late i ht).1
  have hsub : Finset.Ico 1 q ⊆ D ∪ F.image (fun i => (a (i+1) - a i) / 2) := by
    intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hj
    by_cases h : j ∈ D
    · exact Finset.mem_union_left _ h
    obtain ⟨i,hi',pos,eq⟩ := early j lo hi h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi',pos,by omega⟩, by omega⟩)
  refine ⟨F ∪ T, ?_, ?_⟩
  · have bound := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have bound' := bound.trans (Nat.add_le_add (le_refl D.card) Finset.card_image_le)
    rw [Finset.card_union_of_disjoint hFT]
    rw [Nat.card_Ico] at bound'
    omega
  · intro i hi
    rcases Finset.mem_union.mp hi with hf | ht
    · obtain ⟨hr,hpos,hl⟩ := Finset.mem_filter.mp hf
      exact ⟨hpos, Or.inl ⟨Finset.mem_range.mp hr,hl⟩⟩
    · exact ⟨hn.trans (late i ht).1, Or.inr (late i ht)⟩

theorem through_2400 {q : ℕ} (lo : 1 ≤ q) (hi : q ≤ 1200) :
    ∃ s : Finset ℕ, q ≤ s.card ∧ ∀ i ∈ s, 1 ≤ i ∧
      ((i < 1201 ∧ a (i+1) - a i < 2*q) ∨ (1201 ≤ i ∧ (a i + 2*q).Prime)) := by
  obtain ⟨T,hT,ht⟩ := four_hits lo hi
  exact count_windows (D := missed) (T := T) (by decide)
    (by rw [hT]; decide)
    (fun _ hj hjq => (deficit hj (lt_of_lt_of_le hjq hi)).mpr)
    (fun i h => ⟨(ht i h).1, (ht i h).2.2⟩)

end GapWindows

theorem OMA.solution : OMA.R_oeis_a084758_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro e lo hi he
  obtain ⟨q,rfl⟩ := he
  refine ⟨1201, by decide, ?_⟩
  rw [← two_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact GapWindows.through_2400 (by omega) (by omega)
