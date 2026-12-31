import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H2_R1

/-!
For each candidate p, put x = (p+1) φ(n-p) and Y = x²+1.
The two rows have determinant one and dot product x. Their squared
lengths have product Y. The imported basis_iff (@Alewawa, reduction
OeisA233549.conjecture_3.R1.H2.R1.H1.R1) identifies the represented
indices as the composite Y among the indices surviving the cube test.

The list of x values is checked in one batch against 131072 factorial.
For 0 < x ≤ 131072, a composite Y has a prime factor at most x,
which would divide the batch gcd. A bit mask shares each certificate
among all pairs producing that value of x. For the opposite test a
factor detected by gcd with K factorial (K = 64 or 512, K³ ≤ Y)
forces minFac Y ≤ K and therefore rules out the strict cube test.

Give four points to a certified prime and one to a certified rejection
from the sieve. Leave all uncertain cases at zero. A score totaling at
least the number of candidates suffices. The computation handles every
even n in the interval, including those for which p = 2 works.
-/

namespace RatioSieve

-- Low fields come first. The factor table uses 0 for the full number.
/-- Tabulated 10-bit values, certified by prime multiplication. -/
def phi (n : ℕ) : ℕ :=
  if n ≤ 806 then
    (0x16884108b419084140b80d8c718c6818cb40f0a813883188c49049c1507e160af0c0b41846c180960fcc1180800f0c0100ae17e6017ca20fcbe1206e17abd0d8961507d170bb8c89f1407b174940f0b99386c120b88f0a51605416eb70f0a812079920b58dc8c16878156990c0b396677164780c0a516075118b10e8961605c140a20d8af0f07415ca00e08a15a5a158ac8b09c15072126880d8aa92c71100900e0a91385a150a80c0961086f14c9a0d86c1486014aa50a0a49146c140820d8a31445a0f0910d8a192054108a08d4a0100691187e0d07e13c691389d890901385a1387d0c084136630f09a8cc9a0f050132990c08a0f054120978c86e12c630fc960a09590863128600b494120620e8870a89292448120820c07b0e060110900c06e0f05f0f08e8908e1185111a700b88c918500c07e0b48b11448114750b07e0c85a110888906c1005a10e870906910c591086a0b0780d8570d07e8a0781063c104828a8820c0560d8730a866100511006c0807f0fc4e0dc640907d8fa530c87c8a4690f03c0d8700a07a8a8510f0798a2600dc420f06c080778ee4e0c05a09c690e84e0b863090748e83c0e073878730b0480e472090480e24b0e064078700c04a0de580906e8c03f0a06d890630d8380b46c0906b8a83c0d45a08c500d0450d269060688b4450c052084570cc440a0660805a0a8360c85a084640a0360c6630784e0c4410a858060610c03f0c03c0805f8be3f0905e86c540b8320a05d0784e0903c0b05b87848090370b455860598b2300b046074580a03607857070568ac2c0a84986c4b0803809c54060420a6360a452850450a0360a23c06c4808435080460684f09c2409c4e0604d878330784c8603c090320963f050420942d0903a0544909030070440603c0782408c4685c460602d08a45058320882408043848430842c06c34050418822a06036054400802007e370483e86429078360502a0782886e3c0403b860270742e0483a0701e05839048388701e06037848300502406c2d0482a06a23068348302d06021066280402a064210503183c3105418060300402f8481b05c2803c240581e0482d0302c8581d0501e0382b0541b04027030298521405028836210401a04e270301e03c180482582825048150481c0301e046170302282c22040120421b02820830150401f8241903c1403c1b8201803a12038160241c030120281b0241a8340c03019820190280f02a180201202e0f02c12018160280e02a10018148280d820138180f0240a02412018118180b020108140c0200901e0f0100e81c090180a0120d018080140a8100b816060140a80c0a010060120900c0601005010078080700c0480c050080580a0300804806040080200603004028040180401802010020080100400 >>> (10*n)) % 1024
  else n.totient

private def phiFac (n : ℕ) : ℕ :=
  let x := (0x8a25886288802189a238862008a21896298862288021880268862388021880228862008e2188a200862009621880288862008a2188e20086228ae218802388629880218a2228862009a2188a200862388021880258862b88a2188020086228802189620086200802188e22886200a22188a238862008021880268862008a218802008622880218a6200862588e2188022886200802188a20086268802188e298862008a21880238862289a218ae28886200802189622886238802188a200862008e218a2200862008a2189a20086228962188e20086200802188022886258802188a20086200a621880200862388a21880200862288e2188025886268802188022886288802188a200862009a21880238862008a218a6200862288021880200862389621880228862008e2188a288862588021880200862008a2188e2688622880218a223886200802188022886200802188a200862388021896200862688a21880200862288021880200862009a2188e22886200962188a238862008021880200862588a2188020086228802189a200862008e2188022886200802188a25886200802188e200862008a2189623886228802188020086200802188022886238802188a200862008e21880200862008a2188020086228802188e20086200802188022886200802188a2b886298a22189a258862388a218800 >>> (5*n)) % 32
  if x = 0 then n else x

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem phi_cert : ∀ i : Fin 805,
    let n := i.val + 2
    let p := phiFac n
    let d := n / p
    2 ≤ p ∧ p ≤ 806 ∧
    (∀ j : Fin 27, (j.val+2)^2 ≤ p → ¬(j.val+2) ∣ p) ∧
    0 < d ∧ d < n ∧ p*d = n ∧
    phi n = (if p ∣ d then p else p-1) * phi d := by
  decide +kernel

private theorem phiFac_prime {p : ℕ} (hp : 2 ≤ p) (hmax : p ≤ 806)
    (test : ∀ j : Fin 27, (j.val+2)^2 ≤ p → ¬(j.val+2) ∣ p) : p.Prime := by
  by_contra h
  have lo := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  have sq := Nat.minFac_sq_le_self (show 0 < p by omega) h
  have hi : p.minFac < 29 := by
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
    by_cases hn : n ≤ 806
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
    (mass : C.card ≤ ∑ p ∈ C, credit p) :
    4 * (C.filter R).card ≤ 3 * (C.filter S).card := by
  have total := Finset.sum_le_sum pt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id,
    Finset.sum_const, nsmul_eq_mul, mul_one] at total
  change (∑ p ∈ C, credit p) + 4 * (C.filter R).card ≤ C.card + 3 * (C.filter S).card at total
  omega

private def block : ℕ → ℕ → ℕ
  | 0, a => a + 1
  | k+1, a => block k a * block k (a + 2^k)

private def roots : List ℕ := [
  124176, 117600, 117180, 116424, 115920, 111360, 111240, 109820, 105840, 105216, 101400, 99360, 97200, 96096, 94080,
  93960, 90720, 89040, 89000, 88796, 88416, 87620, 87000, 86940, 86800, 85500, 84744, 83720, 82944, 81000,
  80496, 80216, 79520, 79200, 79040, 78624, 78336, 77364, 76800, 76464, 76440, 76320, 74800, 74580, 72656,
  72504, 72380, 72036, 71760, 71680, 71604, 71496, 71240, 70304, 69600, 69384, 69156, 69000, 68904, 68724,
  68640, 67584, 67200, 67184, 67116, 66744, 66560, 66000, 65664, 65520, 65136, 65084, 64896, 64704, 64480,
  64464, 64200, 63896, 63200, 62916, 62400, 62244, 62100, 62000, 61776, 60800, 60784, 60480, 60200, 59616,
  59024, 58944, 58384, 58256, 58140, 57824, 57564, 56744, 56700, 56000, 55936, 55720, 55664, 55404, 54216,
  54080, 54000, 53424, 53280, 53040, 52920, 52800, 52640, 52080, 51984, 51824, 51816, 51456, 51360, 50600,
  50560, 50304, 50160, 50000, 49700, 49680, 49280, 49224, 49120, 48960, 48800, 48720, 48640, 48600, 48544,
  48440, 48400, 48024, 48000, 47880, 47840, 47760, 47424, 47396, 46944, 46400, 46200, 46004, 45500, 45264,
  45084, 44820, 44800, 44516, 44160, 44100, 43904, 43840, 43680, 43560, 43400, 43364, 43056, 42624, 42600,
  42276, 41760, 41664, 41616, 41184, 41160, 40896, 40800, 40680, 40664, 40304, 39936, 39900, 39760, 39680,
  39204, 39040, 38556, 38376, 38360, 38216, 37884, 37680, 37584, 37296, 36960, 36800, 36640, 36480, 36360,
  36260, 35280, 35000, 34816, 34560, 34544, 34400, 34160, 34040, 33524, 33440, 33200, 33176, 33000, 32864,
  32660, 32400, 32384, 32240, 31944, 31836, 31776, 31536, 31500, 31464, 31440, 31360, 31200, 31040, 30996,
  30736, 30720, 30600, 30384, 30096, 30080, 29904, 29744, 29624, 29600, 29400, 29184, 29016, 29000, 28880,
  28656, 28560, 28044, 27804, 27384, 27324, 27284, 27216, 27120, 26880, 26496, 26480, 26160, 26016, 25704,
  25600, 25560, 25520, 25480, 25320, 25296, 25200, 25120, 24800, 24600, 23936, 23816, 23436, 23120, 23084,
  23016, 22656, 21924, 21840, 21600, 21384, 21344, 21204, 20976, 20944, 20864, 20400, 20384, 20256, 20240,
  20160, 20076, 19800, 19620, 19600, 19536, 19304, 19236, 19224, 19136, 19000, 18720, 18540, 18480, 18396,
  18360, 18320, 18176, 18164, 18144, 18060, 18040, 17940, 17856, 17696, 17600, 17424, 17184, 17136, 16896,
  16880, 16864, 16740, 16720, 16704, 16676, 16640, 16416, 16380, 16224, 16184, 16000, 15936, 15744, 15680,
  15624, 15480, 15264, 15224, 15180, 14580, 14560, 14544, 14040, 14016, 14000, 13984, 13680, 13520, 13376,
  13284, 13224, 13056, 12920, 12880, 12744, 12636, 12416, 12360, 12300, 12276, 12224, 12144, 12120, 12096,
  12060, 12000, 11924, 11816, 11720, 11560, 11520, 11480, 11400, 11200, 10836, 10784, 10640, 10560, 10416,
  10240, 9900, 9880, 9760, 9744, 9600, 9240, 9180, 9120, 9024, 9020, 9000, 8976, 8964, 8880,
  8784, 8424, 8304, 8184, 8100, 8064, 7956, 7596, 7524, 7520, 7164, 7100, 6984, 6944, 6576,
  6540, 6480, 6400, 6240, 6176, 6120, 6096, 6016, 5880, 5856, 5824, 5760, 5700, 5264, 5256,
  5200, 5120, 5016, 4944, 4920, 4784, 4736, 4716, 4704, 4644, 4496, 4404, 4384, 4260, 4176,
  4140, 4056, 3984, 3924, 3536, 3520, 3504, 3480, 3360, 3280, 3240, 3184, 3136, 2960, 2916,
  2760, 2736, 2700, 2664, 2624, 2604, 2576, 2496, 2464, 2460, 2456, 2304, 2096, 1920, 1824,
  1736, 1664, 1640, 1576, 1524, 1504, 1440, 1376, 1324, 1320, 1184, 1176, 1156, 1140, 1096,
  960, 936, 864, 740, 654, 644, 594, 570, 464, 444, 440, 420
]

private def mask (xs : List ℕ) : ℕ :=
  xs.foldr (fun x bits => 2^x ||| bits) 0

private def prodY (xs : List ℕ) : ℕ :=
  xs.foldr (fun x acc => (x^2+1)*acc) 1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem batch : Nat.gcd (prodY roots) (block 17 0) = 1 := by
  decide +kernel

private def score (x : ℕ) : ℕ :=
  let y := x^2+1
  let k : ℕ := if 512^3 ≤ y then 9 else 6
  if Nat.gcd y (block k 0) = 1 then
    if 0 < x ∧ x ≤ 131072 ∧ (mask roots).testBit x then 4 else 0
  else
    if (2^k)^3 ≤ y then 1 else 0

private def primes : ℕ := 0x200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private def valid (n p : ℕ) : Bool :=
  primes.testBit p && decide ((n-p)%2 = 1)

private def tally (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => tally n p +
      if valid n p then 3 + score ((p+1)*phi (n-p)) else 4

set_option maxRecDepth 32000 in
set_option maxHeartbeats 18000000 in
private theorem counted : ∀ i : Fin 202,
    let n := 404+2*i.val
    4*n ≤ tally n n := by
  decide +kernel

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

private theorem prime_of_large (x : ℕ) (hx : 0 < x) (hb : x ≤ 131072)
    (test : Nat.gcd (x^2+1) (block 17 0) = 1) : (x^2+1).Prime := by
  by_contra bad
  have pos : 1 < x^2+1 := by have := pow_pos hx 2; omega
  have hf := Nat.minFac_prime pos.ne'
  have sq := Nat.minFac_sq_le_self (by omega) bad
  have sm : (x^2+1).minFac ≤ x := by
    by_contra! h
    have := Nat.pow_le_pow_left (show x+1 ≤ (x^2+1).minFac by omega) 2
    nlinarith
  have mem := block_contains 17 0 _ hf.pos (by norm_num; omega)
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
    x^2+1 ∣ prodY xs := by
  induction xs with
  | nil => simp [mask] at hit
  | cons a xs ih =>
    change (2^a ||| mask xs).testBit x = true at hit
    change x^2+1 ∣ (a^2+1)*prodY xs
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hit
    rcases hit with rfl|h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

private theorem mask_test (x : ℕ) (hit : (mask roots).testBit x) :
    Nat.gcd (x^2+1) (block 17 0) = 1 := by
  have h := (Nat.gcd_dvd_left (x^2+1) (block 17 0)).trans (mask_dvd roots x hit)
  have g := Nat.dvd_gcd h (Nat.gcd_dvd_right (x^2+1) (block 17 0))
  rw [batch] at g
  exact Nat.eq_one_of_dvd_one g

private theorem upper (x : ℕ) (R S : Prop) [Decidable R] [Decidable S]
    (hs : S ↔ x^2+1 < (x^2+1).minFac^3)
    (hr : R ↔ S ∧ ¬ (x^2+1).Prime) :
    score x + 4 * (if R then 1 else 0) ≤ 1 + 3 * (if S then 1 else 0) := by
  unfold score
  dsimp only
  generalize (if 512^3 ≤ x^2+1 then (9:ℕ) else 6) = k
  split
  · split
    next good =>
      have hp := prime_of_large x good.1 good.2.1 (mask_test x good.2.2)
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


set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem prime_bits : ∀ i : Fin 806, primes.testBit i.val =
    decide (2 ≤ i.val ∧ phi i.val = i.val-1) := by
  decide +kernel

private theorem valid_iff (n p : ℕ) (lt : p < 806) :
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

private theorem tally_spec (n t : ℕ) (ht : t ≤ 806) :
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

private theorem finish
    (checked : ∀ i : Fin 202, let n := 404+2*i.val; 4*n ≤ tally n n) :
    OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro n lo hi he _
  apply charge_bound _ _ _ (fun p => score ((p+1)*phi (n-p)))
  · intro p hp
    have ho := (mem_filter.mp hp).2.2
    rw [phi_ok _ ho.pos]
    apply upper
    · rfl
    · exact OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1.basis_iff
        (Nat.mul_pos (Nat.succ_pos p) (Nat.totient_pos.mpr ho.pos))
  · have h := checked ⟨(n-404)/2, by omega⟩
    change 4*(404+2*((n-404)/2)) ≤ tally (404+2*((n-404)/2)) (404+2*((n-404)/2)) at h
    obtain ⟨k,hk⟩ := he
    rw [show 404+2*((n-404)/2) = n by omega] at h
    have e := tally_spec n n hi
    dsimp only at e
    omega

end RatioSieve

theorem OMA.solution : OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H2_R1.H1 :=
  RatioSieve.finish RatioSieve.counted
