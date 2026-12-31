import OMAReductions.R_oeis_a238645_R1_H2_R1_H1_R1_H2_R1

/-!
Zhi-Wei Sun, OEIS A238645, https://oeis.org/A238645.
On 341 ≤ n ≤ 1200 (both parities), we produce a prime in each odd
residue class modulo four. Each is at most 821 and below 2n, and each
gives a prime squarefree count. In particular a(n) ≥ 2 here.

Credits: @azmiozgen for the Lean statement, @jarrettbranch, @Alewawa
and @walterreade for the reductions. We extend the divisor-balance
method in the preceding block to x < 600². No values of the counting
function are trusted. A row only stores the two primes,
encoded by their quotients on division by four.
-/

namespace SquarefreeTwo
open OMA.S_oeis_a238645

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/566e44db96f05f9ab94bb3b38607484152261ef8/proofs/oeis-a238645.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @bdolan02 for the counting lemmas through formula, adapted to a new cutoff.
-- The square-part and multiples lemmas were adapted there from @justinehler (PR #369347).
private def sqPart (m : ℕ) : ℕ := m.factorization.prod fun p e => p ^ (e / 2)

private lemma sqPart_pos {m : ℕ} (_hm : m ≠ 0) : 0 < sqPart m := by
  unfold sqPart; rw [Finsupp.prod]
  apply Finset.prod_pos; intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)).pos _

private lemma dvd_sqPart_iff {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) :
    d ∣ sqPart m ↔ d * d ∣ m := by
  have hsne : sqPart m ≠ 0 := Nat.ne_of_gt (sqPart_pos hm)
  rw [← Nat.factorization_le_iff_dvd hd hsne, ← Nat.factorization_le_iff_dvd (mul_ne_zero hd hd) hm]
  have hfact_sq : (sqPart m).factorization = m.factorization.mapRange (· / 2) (by omega) := by
    unfold sqPart
    rw [Finsupp.prod]
    rw [Nat.factorization_prod (S := m.factorization.support) (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)).ne_zero)]
    ext p
    rw [Finsupp.finsetSum_apply]
    by_cases hp : p ∈ m.factorization.support
    · rw [Finset.sum_eq_single p]
      · have hpr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
        simp [hpr.factorization_pow]
      · intro q hq hqp
        have hqr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
        rw [hqr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro h; exact absurd hp h
    · simp only [Finsupp.mem_support_iff, not_not] at hp
      simp only [Finsupp.mapRange_apply, hp, Nat.zero_div]
      apply Finset.sum_eq_zero; intro q hq
      have hqr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
      have hne : p ≠ q := fun he => by subst he; exact (Finsupp.mem_support_iff.mp hq) hp
      rw [hqr.factorization_pow, Finsupp.single_eq_of_ne hne]
  rw [hfact_sq, Nat.factorization_mul hd hd]
  simp only [Finsupp.le_def, Finsupp.add_apply, Finsupp.mapRange_apply]
  constructor <;> intro h p <;> have := h p <;> omega

private lemma sqPart_eq_one_iff {m : ℕ} (hm : m ≠ 0) : sqPart m = 1 ↔ Squarefree m := by
  constructor
  · intro h1
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have : p ∣ sqPart m := (dvd_sqPart_iff hm hp.ne_zero).mpr hdvd
    rw [h1] at this
    exact hp.not_dvd_one this
  · intro hsf
    by_contra hne
    have hgt : 1 < sqPart m := by have := sqPart_pos hm; omega
    rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt) with ⟨p, hp, hdvd⟩
    have hsq : p * p ∣ m := (dvd_sqPart_iff hm hp.ne_zero).mp hdvd
    have hu : IsUnit p := hsf p hsq
    have h1 : p = 1 := Nat.isUnit_iff.mp hu
    exact hp.ne_one h1

private lemma card_multiples_sq (x d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun m => d * d ∣ m)).card = x / (d * d) := by
  have hd2 : 0 < d * d := Nat.mul_pos hd hd
  have heq : (Finset.Icc 1 x).filter (fun m => d * d ∣ m) =
      (Finset.Icc 1 (x / (d * d))).image (fun k => d * d * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmx⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra h; have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hm1
        exact absurd hm1 (by norm_num)
      · exact (Nat.le_div_iff_mul_le hd2).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkx⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, ⟨k, rfl⟩⟩
      have := (Nat.le_div_iff_mul_le hd2).mp hkx
      linarith
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt hd2))]
  simp


-- Entries store d - 1. Each weight is accounted for via its multiplicity.
private def plus : List ℕ := [
  0, 5, 9, 13, 14, 20, 21, 25, 32, 33, 34, 37,
  38, 45, 50, 54, 56, 57, 61, 64, 68, 73, 76, 81,
  84, 85, 86, 90, 92, 93, 94, 105, 110, 114, 117, 118,
  121, 122, 128, 132, 133, 140, 141, 142, 144, 145, 154, 157,
  158, 160, 165, 176, 177, 182, 184, 186, 193, 200, 201, 202,
  204, 205, 208, 209, 212, 213, 214, 216, 217, 218, 220, 225,
  234, 236, 246, 248, 252, 253, 258, 261, 264, 266, 273, 277,
  286, 290, 294, 297, 298, 300, 301, 302, 304, 308, 313, 318,
  320, 322, 325, 326, 328, 329, 333, 334, 338, 340, 345, 354,
  357, 361, 364, 370, 376, 380, 381, 385, 389, 390, 392, 393,
  394, 397, 402, 406, 410, 412, 414, 416, 421, 426, 436, 444,
  445, 446, 450, 452, 453, 457, 461, 465, 468, 470, 472, 477,
  480, 481, 484, 488, 492, 496, 500, 501, 504, 509, 510, 513,
  514, 516, 518, 525, 526, 532, 534, 536, 537, 541, 542, 544,
  545, 550, 552, 553, 558, 561, 564, 565, 569, 572, 578, 580,
  582, 585, 588, 590, 596]

private def minus : List ℕ := [
  1, 2, 4, 6, 10, 12, 16, 18, 22, 28, 29, 30,
  36, 40, 41, 42, 46, 52, 58, 60, 65, 66, 69, 70,
  72, 77, 78, 82, 88, 96, 100, 101, 102, 104, 106, 108,
  109, 112, 113, 126, 129, 130, 136, 137, 138, 148, 150, 153,
  156, 162, 164, 166, 169, 172, 173, 178, 180, 181, 185, 189,
  190, 192, 194, 196, 198, 210, 221, 222, 226, 228, 229, 230,
  232, 237, 238, 240, 245, 250, 254, 256, 257, 262, 265, 268,
  270, 272, 276, 280, 281, 282, 284, 285, 289, 292, 306, 309,
  310, 312, 316, 317, 321, 330, 336, 344, 346, 348, 352, 353,
  356, 358, 365, 366, 369, 372, 373, 378, 382, 384, 388, 396,
  398, 400, 401, 405, 408, 409, 417, 418, 420, 425, 428, 429,
  430, 432, 433, 434, 437, 438, 441, 442, 448, 454, 456, 460,
  462, 464, 466, 469, 473, 478, 482, 486, 490, 493, 497, 498,
  502, 505, 508, 517, 520, 522, 529, 533, 540, 546, 554, 556,
  560, 562, 568, 570, 573, 576, 581, 586, 589, 592, 594, 597,
  598]

private def hits (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (if k % (a+1) = 0 then 1 else 0) + hits k l

private def total (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => x / ((a+1)*(a+1)) + total x l

private lemma total_eq (x : ℕ) (l : List ℕ) :
    total x l = ∑ m ∈ Finset.Icc 1 x, hits (sqPart m) l := by
  induction l with
  | nil => simp [total, hits]
  | cons a l ih =>
    simp only [total, hits, Finset.sum_add_distrib, ih]
    congr 1
    rw [← card_multiples_sq x (a+1) (by omega)]
    have e : ∀ m ∈ Finset.Icc 1 x, (if sqPart m % (a+1) = 0 then 1 else 0 : ℕ) =
        if (a+1)*(a+1) ∣ m then 1 else 0 := by
      intro m hm
      have hm' := (Finset.mem_Icc.mp hm).1
      simp only [← Nat.dvd_iff_mod_eq_zero, dvd_sqPart_iff (show m ≠ 0 by omega) (Nat.succ_ne_zero a)]
    rw [Finset.sum_congr rfl e]
    simp

private def balance (k : ℕ) : Bool :=
  hits k plus == hits k minus + (if k = 1 then 1 else 0)

set_option maxRecDepth 4096 in
private theorem balanced : (List.range' 1 599).all balance = true := by decide +kernel

private theorem formula {x : ℕ} (hx : x < 600 ^ 2) :
    total x plus = total x minus + Q x := by
  rw [total_eq, total_eq]
  have hQ : Q x = ∑ m ∈ Finset.Icc 1 x, (if Squarefree m then 1 else 0 : ℕ) := by
    simp [Q]
  rw [hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m hm
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  have hm0 : m ≠ 0 := by omega
  have hp := sqPart_pos hm0
  have hs : sqPart m * sqPart m ≤ m :=
    Nat.le_of_dvd hl ((dvd_sqPart_iff hm0 (Nat.ne_of_gt hp)).mp dvd_rfl)
  have hb : sqPart m < 600 := by nlinarith
  have h := List.all_eq_true.mp balanced (sqPart m)
    (by rw [List.mem_range']; exact ⟨sqPart m - 1, by omega, by omega⟩)
  simpa only [balance, beq_iff_eq, sqPart_eq_one_iff hm0] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401642
-- Adapted from our check of prime ranks for A232465.
private def pc (n : ℕ) : Bool :=
  if n ≤ 600 then decide n.Prime
  else decide (n < 601*601 ∧ n.Coprime (Nat.factorial 600))

private lemma pc_sound {n : ℕ} (h : pc n = true) : n.Prime := by
  unfold pc at h
  split at h
  · exact of_decide_eq_true h
  · rw [decide_eq_true_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)] at h
    by_contra hnp
    have small := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have big := Nat.mul_self_le_mul_self (show 601 ≤ n.minFac by omega)
    rw [sq] at small
    omega

private def test (n p : ℕ) : Bool :=
  let x := (p-1) / 2 * n
  decide (p < 2*n ∧ p ≤ 821 ∧ x < 600^2) && pc p &&
    pc (total x plus - total x minus)

def Good (n p : ℕ) : Prop :=
  p < 2*n ∧ p ≤ 821 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime

private lemma test_sound {n p : ℕ} (h : test n p = true) : Good n p := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2,hx⟩, hp⟩, hq⟩ := h
  rw [formula hx, Nat.add_sub_cancel_left] at hq
  exact ⟨h1,h2,pc_sound hp,pc_sound hq⟩

private def rows : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, n, w =>
    test n (4*(w % 256)+1) && test n (4*((w >>> 8) % 256)+3) &&
      rows f (n+1) (w >>> 16)

def Pair (n : ℕ) : Prop :=
  (∃ p, p % 4 = 1 ∧ Good n p) ∧ ∃ p, p % 4 = 3 ∧ Good n p

private lemma sound (f a w : ℕ) (h : rows f a w = true)
    (n : ℕ) (lo : a ≤ n) (hi : n < a+f) : Pair n := by
  induction f generalizing a w with
  | zero => omega
  | succ f ih =>
    rw [rows, Bool.and_eq_true, Bool.and_eq_true] at h
    by_cases hn : a = n
    · subst a
      exact ⟨⟨_, by omega, test_sound h.1.1⟩, ⟨_, by omega, test_sound h.1.2⟩⟩
    · exact ih _ _ h.2 (by omega) (by omega)

private theorem block341 : ∀ n : ℕ, 341 ≤ n → n < 381 → Pair n :=
  sound 40 341 0x10012340920090001000a0009220302180b0d04090001000400161309024f04031a0101010b397740020a01040507050a0125250113250703143a053a040a04040e0a001602070a0f370119250419 (by decide +kernel)

private theorem block381 : ∀ n : ℕ, 381 ≤ n → n < 421 → Pair n :=
  sound 40 381 0x29430554052701077a010a406d19220d00250001070a0e0f0501010a13190116191804090401010a055802120118000f0a664319001c0201293002310403020d0b070740020f000437091001051b041c (by decide +kernel)

private theorem block421 : ∀ n : ℕ, 421 ≤ n → n < 461 → Pair n :=
  sound 40 421 0x1c000f000a19010e070a0f024f000401070b250101281c1443040a190125010018000d1003002d0003003959161a0401400422020a0a0400090019020a070102040503050d02220a0d0125561900a0 (by decide +kernel)

private theorem block461 : ∀ n : ℕ, 461 ≤ n → n < 501 → Pair n :=
  sound 40 461 0x20d0a1b0104051901124d0734010404040a0b0404030403100138010b072027281b1f010119224e050a01030058825d02636d030401021c340401430207020101010409011b1a0304030e2200010b07 (by decide +kernel)

private theorem block501 : ∀ n : ℕ, 501 ≤ n → n < 541 → Pair n :=
  sound 40 501 0x4cd2c1c02010b010a180209054f0118342210190119110101090e01020d02090e0a291204030b3943190501310400030b07040901070e450118040a00030704000100040001381c740a040101070018 (by decide +kernel)

private theorem block541 : ∀ n : ℕ, 541 ≤ n → n < 581 → Pair n :=
  sound 40 541 0xa5000a0403021801250104100a0e12000d0007022d0043144f05690204040438390a0902030a011a09052d0203010105090b03a01b0063040401160504070d02180a270e03050111042c01000d0431 (by decide +kernel)

private theorem block581 : ∀ n : ℕ, 581 ≤ n → n < 621 → Pair n :=
  sound 40 581 0x70007070d0201021602270409130300c1000f0b04040d010102011112681801037c0302010045372d2007040f0701020a07cd6e070e0714012501112700030204100701030203100710031a430109 (by decide +kernel)

private theorem block621 : ∀ n : ℕ, 621 ≤ n → n < 661 → Pair n :=
  sound 40 621 0x13040e09002b0e090709010d14010203002d00120a03050713310e1c0409041922187403070d0203006300090025050a0b074c1904010130010a3e0105250703001c000f0a010b0114820e0329010004 (by decide +kernel)

private theorem block661 : ∀ n : ℕ, 661 ≤ n → n < 701 → Pair n :=
  sound 40 661 0xe2202011f1211490b03050a3e0d020d0b0d01090b0d000707011001000300040a3102120b57040705011101190138300a03290105072901071c012200041f270b0734180201010104010a1611120209 (by decide +kernel)

private theorem block701 : ∀ n : ℕ, 701 ≤ n → n < 741 → Pair n :=
  sound 40 701 0x2070b22000300180a0302034c0a2527042b04220207052501030b010004000700900001050f0e011a0705093e030003024604077c27013c2204250302393b0d003a00030a01000d010f02010201013c (by decide +kernel)

private theorem block741 : ∀ n : ℕ, 741 ≤ n → n < 781 → Pair n :=
  sound 40 741 0x12d04030b1229300e01130d2025023107250401021811070401010700040a09050f0a3c2c730e01001600250a03001804160219041b0101001b0003023c012504030a0101075e3a28010b074c181312 (by decide +kernel)

private theorem block781 : ∀ n : ℕ, 781 ≤ n → n < 821 → Pair n :=
  sound 40 781 0xb07052207070a0d00090016054e02070a190201100305031104220d04070203000700071003102225011909110400031f2222010704010910010404143c016105af1009000401182803010305430403 (by decide +kernel)

private theorem block821 : ∀ n : ℕ, 821 ≤ n → n < 861 → Pair n :=
  sound 40 821 0x1f250107000f82271f07133a010d020110160719051c011211072901740f01042f0f14160a0d020d3416132502310e190e01020f05040003003900121f0f1001410301030504140d2540020a0003073a (by decide +kernel)

private theorem block861 : ∀ n : ℕ, 861 ≤ n → n < 901 → Pair n :=
  sound 40 861 0x250007280101030e0f135d0b163e010007000a00040a8b250a011b0b090b0f01400203024f130401030e01021914182904010f0201144025012c0905041f090a190e030b040a2504010b1c25010018 (by decide +kernel)

private theorem block901 : ∀ n : ℕ, 901 ≤ n → n < 941 → Pair n :=
  sound 40 901 0x3822190700090e8b006900040409023122498e0d0101050101940227100700030012000119090203021c071907540209567f0464000d01390401011605070709110f072b0e012807024004040507193a (by decide +kernel)

private theorem block941 : ∀ n : ℕ, 941 ≤ n → n < 981 → Pair n :=
  sound 40 941 0x12d130301016d3a003000070007430302041103110d0a036b03050d00461101050f0416190a07160518290f011229011a04070f290f14070e0a100301010201000100075f160b270509050a20032f09 (by decide +kernel)

private theorem block981 : ∀ n : ℕ, 981 ≤ n → n < 1021 → Pair n :=
  sound 40 981 0x1581027140100400004000905070201003a00040a390e0a10250b0f000d3b1c2c6405031f120401380d6e0f0201000d05030431101201040e0914071409040100220054190700032804341605540109 (by decide +kernel)

private theorem block1021 : ∀ n : ℕ, 1021 ≤ n → n < 1061 → Pair n :=
  sound 40 1021 0x2f121f07001600180201370a00071a120e010709041b0454100301120b091a0901a5110d100a050a3e3104160004140f0e310a0a013c04250e0a0b030412190a0a045f010b0401031054013a05041f07 (by decide +kernel)

private theorem block1061 : ∀ n : ℕ, 1061 ≤ n → n < 1101 → Pair n :=
  sound 40 1061 0xb1614636e030103021b0516135d37220101130400161912464e0e03001605011161280a4303070720120770410a0b960001000100030e090201051602010b0a192d31017703000f11033e253b010707 (by decide +kernel)

private theorem block1101 : ∀ n : ℕ, 1101 ≤ n → n < 1141 → Pair n :=
  sound 40 1101 0x222020302030007102b9d011103040904306b032f0101011a12131904043416010107120003141c043c0b0197390b0d011b141c002252040403014001030004523c310d310a020d0e07070905160427 (by decide +kernel)

private theorem block1141 : ∀ n : ℕ, 1141 ≤ n → n < 1181 → Pair n :=
  sound 40 1141 0x1304310701010e12251b02010701012b01034c3c0101010410035927011b000f0e0d040a040402251103132702071003010a010325270012140304272809052d05120e0419091404130d010434040109 (by decide +kernel)

private theorem block1181 : ∀ n : ℕ, 1181 ≤ n → n < 1201 → Pair n :=
  sound 20 1181 0x1a04020110160b0a07120227001801010a2505071001020307043143040a191900010001006c140d (by decide +kernel)


theorem both_classes (n : ℕ) (lo : 341 ≤ n) (hi : n ≤ 1200) : Pair n := by
  by_cases h341 : n < 381
  · exact block341 n (by omega) h341
  by_cases h381 : n < 421
  · exact block381 n (by omega) h381
  by_cases h421 : n < 461
  · exact block421 n (by omega) h421
  by_cases h461 : n < 501
  · exact block461 n (by omega) h461
  by_cases h501 : n < 541
  · exact block501 n (by omega) h501
  by_cases h541 : n < 581
  · exact block541 n (by omega) h541
  by_cases h581 : n < 621
  · exact block581 n (by omega) h581
  by_cases h621 : n < 661
  · exact block621 n (by omega) h621
  by_cases h661 : n < 701
  · exact block661 n (by omega) h661
  by_cases h701 : n < 741
  · exact block701 n (by omega) h701
  by_cases h741 : n < 781
  · exact block741 n (by omega) h741
  by_cases h781 : n < 821
  · exact block781 n (by omega) h781
  by_cases h821 : n < 861
  · exact block821 n (by omega) h821
  by_cases h861 : n < 901
  · exact block861 n (by omega) h861
  by_cases h901 : n < 941
  · exact block901 n (by omega) h901
  by_cases h941 : n < 981
  · exact block941 n (by omega) h941
  by_cases h981 : n < 1021
  · exact block981 n (by omega) h981
  by_cases h1021 : n < 1061
  · exact block1021 n (by omega) h1021
  by_cases h1061 : n < 1101
  · exact block1061 n (by omega) h1061
  by_cases h1101 : n < 1141
  · exact block1101 n (by omega) h1101
  by_cases h1141 : n < 1181
  · exact block1141 n (by omega) h1141
  exact block1181 n (by omega) (by omega)

theorem at_least_two (n : ℕ) (lo : 341 ≤ n) (hi : n ≤ 1200) : 2 ≤ a n := by
  obtain ⟨⟨p,rp,hp,h₁,hp',hf⟩,⟨q,rq,hq,h₂,hq',hg⟩⟩ := both_classes n lo hi
  let s := (Finset.range (2*n)).filter fun t => t.Prime ∧ Odd t ∧ (Q ((t-1)/2*n)).Prime
  have pm : p ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp,hp',Nat.odd_iff.mpr (by omega),hf⟩
  have qm : q ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,hq',Nat.odd_iff.mpr (by omega),hg⟩
  exact Finset.one_lt_card.mpr ⟨p,pm,q,qm,by omega⟩

end SquarefreeTwo

theorem OMA.solution : OMA.R_oeis_a238645_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi _hodd
  obtain ⟨p, hmod, hp, _, pp, hq⟩ := (SquarefreeTwo.both_classes n (by omega) (by omega)).2
  exact ⟨p, hp, hmod, pp, hq⟩
