import OMAReductions.R_oeis_a238645_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A238645
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401665
-- Credit: @PythonProgrammer77 for the two-class test and the earlier scan.
-- Credits for the statement and reductions: @azmiozgen, @jarrettbranch,
-- @Alewawa and @walterreade. We extend the balance identity to x < 710²,
-- use two eight-bit indices per row and give independent witnesses for
-- both residue classes for every odd n in 681..1360.
-- The kernel verifies the divisor weights, the counts and the primality tests.

namespace SquarefreePair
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
  0, 5, 9, 13, 14, 20, 21, 25, 32, 33, 34, 37, 38, 45, 50, 54, 56, 57, 61, 64, 68, 73,
  76, 81, 84, 85, 86, 90, 92, 93, 94, 105, 110, 114, 117, 118, 121, 122, 128, 132,
  133, 140, 141, 142, 144, 145, 154, 157, 158, 160, 165, 176, 177, 182, 184, 186, 193,
  200, 201, 202, 204, 205, 208, 209, 212, 213, 214, 216, 217, 218, 220, 225, 234, 236,
  246, 248, 252, 253, 258, 261, 264, 266, 273, 277, 286, 290, 294, 297, 298, 300, 301,
  302, 304, 308, 313, 318, 320, 322, 325, 326, 328, 329, 333, 334, 338, 340, 345, 354,
  357, 361, 364, 370, 376, 380, 381, 385, 389, 390, 392, 393, 394, 397, 402, 406, 410,
  412, 414, 416, 421, 426, 436, 444, 445, 446, 450, 452, 453, 457, 461, 465, 468, 470,
  472, 477, 480, 481, 484, 488, 492, 496, 500, 501, 504, 509, 510, 513, 514, 516, 518,
  525, 526, 532, 534, 536, 537, 541, 542, 544, 545, 550, 552, 553, 558, 561, 564, 565,
  569, 572, 578, 580, 582, 585, 588, 590, 596, 610, 613, 621, 622, 625, 628, 632, 633,
  634, 648, 654, 661, 666, 668, 670, 673, 678, 680, 684, 686, 688, 689, 693, 694, 696,
  697, 698, 702, 705, 706]

private def minus : List ℕ := [
  1, 2, 4, 6, 10, 12, 16, 18, 22, 28, 29, 30, 36, 40, 41, 42, 46, 52, 58, 60, 65, 66,
  69, 70, 72, 77, 78, 82, 88, 96, 100, 101, 102, 104, 106, 108, 109, 112, 113, 126,
  129, 130, 136, 137, 138, 148, 150, 153, 156, 162, 164, 166, 169, 172, 173, 178, 180,
  181, 185, 189, 190, 192, 194, 196, 198, 210, 221, 222, 226, 228, 229, 230, 232, 237,
  238, 240, 245, 250, 254, 256, 257, 262, 265, 268, 270, 272, 276, 280, 281, 282, 284,
  285, 289, 292, 306, 309, 310, 312, 316, 317, 321, 330, 336, 344, 346, 348, 352, 353,
  356, 358, 365, 366, 369, 372, 373, 378, 382, 384, 388, 396, 398, 400, 401, 405, 408,
  409, 417, 418, 420, 425, 428, 429, 430, 432, 433, 434, 437, 438, 441, 442, 448, 454,
  456, 460, 462, 464, 466, 469, 473, 478, 482, 486, 490, 493, 497, 498, 502, 505, 508,
  517, 520, 522, 529, 533, 540, 546, 554, 556, 560, 562, 568, 570, 573, 576, 581, 586,
  589, 592, 594, 597, 598, 600, 601, 605, 606, 608, 609, 612, 614, 616, 617, 618, 626,
  630, 637, 640, 641, 642, 644, 645, 646, 650, 652, 653, 657, 658, 660, 662, 664, 669,
  672, 676, 677, 681, 682, 690, 700, 704, 708]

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

private theorem cert1 : (List.range' 1 20).all balance = true := by decide +kernel
private theorem cert21 : (List.range' 21 20).all balance = true := by decide +kernel
private theorem cert41 : (List.range' 41 20).all balance = true := by decide +kernel
private theorem cert61 : (List.range' 61 20).all balance = true := by decide +kernel
private theorem cert81 : (List.range' 81 20).all balance = true := by decide +kernel
private theorem cert101 : (List.range' 101 20).all balance = true := by decide +kernel
private theorem cert121 : (List.range' 121 20).all balance = true := by decide +kernel
private theorem cert141 : (List.range' 141 20).all balance = true := by decide +kernel
private theorem cert161 : (List.range' 161 20).all balance = true := by decide +kernel
private theorem cert181 : (List.range' 181 20).all balance = true := by decide +kernel
private theorem cert201 : (List.range' 201 20).all balance = true := by decide +kernel
private theorem cert221 : (List.range' 221 20).all balance = true := by decide +kernel
private theorem cert241 : (List.range' 241 20).all balance = true := by decide +kernel
private theorem cert261 : (List.range' 261 20).all balance = true := by decide +kernel
private theorem cert281 : (List.range' 281 20).all balance = true := by decide +kernel
private theorem cert301 : (List.range' 301 20).all balance = true := by decide +kernel
private theorem cert321 : (List.range' 321 20).all balance = true := by decide +kernel
private theorem cert341 : (List.range' 341 20).all balance = true := by decide +kernel
private theorem cert361 : (List.range' 361 20).all balance = true := by decide +kernel
private theorem cert381 : (List.range' 381 20).all balance = true := by decide +kernel
private theorem cert401 : (List.range' 401 20).all balance = true := by decide +kernel
private theorem cert421 : (List.range' 421 20).all balance = true := by decide +kernel
private theorem cert441 : (List.range' 441 20).all balance = true := by decide +kernel
private theorem cert461 : (List.range' 461 20).all balance = true := by decide +kernel
private theorem cert481 : (List.range' 481 20).all balance = true := by decide +kernel
private theorem cert501 : (List.range' 501 20).all balance = true := by decide +kernel
private theorem cert521 : (List.range' 521 20).all balance = true := by decide +kernel
private theorem cert541 : (List.range' 541 20).all balance = true := by decide +kernel
private theorem cert561 : (List.range' 561 20).all balance = true := by decide +kernel
private theorem cert581 : (List.range' 581 20).all balance = true := by decide +kernel
private theorem cert601 : (List.range' 601 20).all balance = true := by decide +kernel
private theorem cert621 : (List.range' 621 20).all balance = true := by decide +kernel
private theorem cert641 : (List.range' 641 20).all balance = true := by decide +kernel
private theorem cert661 : (List.range' 661 20).all balance = true := by decide +kernel
private theorem cert681 : (List.range' 681 20).all balance = true := by decide +kernel
private theorem cert701 : (List.range' 701 9).all balance = true := by decide +kernel

private theorem balanced (k : ℕ) (lo : 1 ≤ k) (hi : k < 710) : balance k = true := by
  by_cases h1 : k < 21
  · exact List.all_eq_true.mp cert1 k (by rw [List.mem_range']; exact ⟨k-1, by omega, by omega⟩)
  by_cases h21 : k < 41
  · exact List.all_eq_true.mp cert21 k (by rw [List.mem_range']; exact ⟨k-21, by omega, by omega⟩)
  by_cases h41 : k < 61
  · exact List.all_eq_true.mp cert41 k (by rw [List.mem_range']; exact ⟨k-41, by omega, by omega⟩)
  by_cases h61 : k < 81
  · exact List.all_eq_true.mp cert61 k (by rw [List.mem_range']; exact ⟨k-61, by omega, by omega⟩)
  by_cases h81 : k < 101
  · exact List.all_eq_true.mp cert81 k (by rw [List.mem_range']; exact ⟨k-81, by omega, by omega⟩)
  by_cases h101 : k < 121
  · exact List.all_eq_true.mp cert101 k (by rw [List.mem_range']; exact ⟨k-101, by omega, by omega⟩)
  by_cases h121 : k < 141
  · exact List.all_eq_true.mp cert121 k (by rw [List.mem_range']; exact ⟨k-121, by omega, by omega⟩)
  by_cases h141 : k < 161
  · exact List.all_eq_true.mp cert141 k (by rw [List.mem_range']; exact ⟨k-141, by omega, by omega⟩)
  by_cases h161 : k < 181
  · exact List.all_eq_true.mp cert161 k (by rw [List.mem_range']; exact ⟨k-161, by omega, by omega⟩)
  by_cases h181 : k < 201
  · exact List.all_eq_true.mp cert181 k (by rw [List.mem_range']; exact ⟨k-181, by omega, by omega⟩)
  by_cases h201 : k < 221
  · exact List.all_eq_true.mp cert201 k (by rw [List.mem_range']; exact ⟨k-201, by omega, by omega⟩)
  by_cases h221 : k < 241
  · exact List.all_eq_true.mp cert221 k (by rw [List.mem_range']; exact ⟨k-221, by omega, by omega⟩)
  by_cases h241 : k < 261
  · exact List.all_eq_true.mp cert241 k (by rw [List.mem_range']; exact ⟨k-241, by omega, by omega⟩)
  by_cases h261 : k < 281
  · exact List.all_eq_true.mp cert261 k (by rw [List.mem_range']; exact ⟨k-261, by omega, by omega⟩)
  by_cases h281 : k < 301
  · exact List.all_eq_true.mp cert281 k (by rw [List.mem_range']; exact ⟨k-281, by omega, by omega⟩)
  by_cases h301 : k < 321
  · exact List.all_eq_true.mp cert301 k (by rw [List.mem_range']; exact ⟨k-301, by omega, by omega⟩)
  by_cases h321 : k < 341
  · exact List.all_eq_true.mp cert321 k (by rw [List.mem_range']; exact ⟨k-321, by omega, by omega⟩)
  by_cases h341 : k < 361
  · exact List.all_eq_true.mp cert341 k (by rw [List.mem_range']; exact ⟨k-341, by omega, by omega⟩)
  by_cases h361 : k < 381
  · exact List.all_eq_true.mp cert361 k (by rw [List.mem_range']; exact ⟨k-361, by omega, by omega⟩)
  by_cases h381 : k < 401
  · exact List.all_eq_true.mp cert381 k (by rw [List.mem_range']; exact ⟨k-381, by omega, by omega⟩)
  by_cases h401 : k < 421
  · exact List.all_eq_true.mp cert401 k (by rw [List.mem_range']; exact ⟨k-401, by omega, by omega⟩)
  by_cases h421 : k < 441
  · exact List.all_eq_true.mp cert421 k (by rw [List.mem_range']; exact ⟨k-421, by omega, by omega⟩)
  by_cases h441 : k < 461
  · exact List.all_eq_true.mp cert441 k (by rw [List.mem_range']; exact ⟨k-441, by omega, by omega⟩)
  by_cases h461 : k < 481
  · exact List.all_eq_true.mp cert461 k (by rw [List.mem_range']; exact ⟨k-461, by omega, by omega⟩)
  by_cases h481 : k < 501
  · exact List.all_eq_true.mp cert481 k (by rw [List.mem_range']; exact ⟨k-481, by omega, by omega⟩)
  by_cases h501 : k < 521
  · exact List.all_eq_true.mp cert501 k (by rw [List.mem_range']; exact ⟨k-501, by omega, by omega⟩)
  by_cases h521 : k < 541
  · exact List.all_eq_true.mp cert521 k (by rw [List.mem_range']; exact ⟨k-521, by omega, by omega⟩)
  by_cases h541 : k < 561
  · exact List.all_eq_true.mp cert541 k (by rw [List.mem_range']; exact ⟨k-541, by omega, by omega⟩)
  by_cases h561 : k < 581
  · exact List.all_eq_true.mp cert561 k (by rw [List.mem_range']; exact ⟨k-561, by omega, by omega⟩)
  by_cases h581 : k < 601
  · exact List.all_eq_true.mp cert581 k (by rw [List.mem_range']; exact ⟨k-581, by omega, by omega⟩)
  by_cases h601 : k < 621
  · exact List.all_eq_true.mp cert601 k (by rw [List.mem_range']; exact ⟨k-601, by omega, by omega⟩)
  by_cases h621 : k < 641
  · exact List.all_eq_true.mp cert621 k (by rw [List.mem_range']; exact ⟨k-621, by omega, by omega⟩)
  by_cases h641 : k < 661
  · exact List.all_eq_true.mp cert641 k (by rw [List.mem_range']; exact ⟨k-641, by omega, by omega⟩)
  by_cases h661 : k < 681
  · exact List.all_eq_true.mp cert661 k (by rw [List.mem_range']; exact ⟨k-661, by omega, by omega⟩)
  by_cases h681 : k < 701
  · exact List.all_eq_true.mp cert681 k (by rw [List.mem_range']; exact ⟨k-681, by omega, by omega⟩)
  exact List.all_eq_true.mp cert701 k (by rw [List.mem_range']; exact ⟨k-701, by omega, by omega⟩)

private theorem formula {x : ℕ} (hx : x < 710 ^ 2) :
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
  have hb : sqPart m < 710 := by nlinarith
  have h := balanced (sqPart m) hp hb
  simpa only [balance, beq_iff_eq, sqPart_eq_one_iff hm0] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401642
-- Adapted from the earlier check of prime ranks for A232465.
private def pc (n : ℕ) : Bool :=
  if n ≤ 710 then decide n.Prime
  else decide (n < 711*711 ∧ n.Coprime (Nat.factorial 710))

private lemma pc_sound {n : ℕ} (h : pc n = true) : n.Prime := by
  unfold pc at h
  split at h
  · exact of_decide_eq_true h
  · rw [decide_eq_true_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)] at h
    by_contra hnp
    have small := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have big := Nat.mul_self_le_mul_self (show 711 ≤ n.minFac by omega)
    rw [sq] at small
    omega

private def test (n p : ℕ) : Bool :=
  let x := (p-1) / 2 * n
  decide (p < 2*n ∧ p ≤ 821 ∧ x < 710^2) && pc p &&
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
      rows f (n+2) (w >>> 16)

def Pair (n : ℕ) : Prop :=
  (∃ p, p % 4 = 1 ∧ Good n p) ∧ ∃ p, p % 4 = 3 ∧ Good n p

private lemma sound (f a w : ℕ) (h : rows f a w = true)
    (n : ℕ) (lo : a ≤ n) (hi : n < a+2*f) (odd : n%2 = a%2) : Pair n := by
  induction f generalizing a w with
  | zero => omega
  | succ f ih =>
    rw [rows, Bool.and_eq_true, Bool.and_eq_true] at h
    by_cases hn : a = n
    · subst a
      exact ⟨⟨_, by omega, test_sound h.1.1⟩, ⟨_, by omega, test_sound h.1.2⟩⟩
    · exact ih _ _ h.2 (by omega) (by omega) (by omega)

private theorem block681 : ∀ n : ℕ, 681 ≤ n → n < 701 → n%2 = 681%2 → Pair n :=
  sound 10 681 0x2011149050a020d010900071001000402120407 (by decide +kernel)

private theorem block701 : ∀ n : ℕ, 701 ≤ n → n < 721 → n%2 = 701%2 → Pair n :=
  sound 10 701 0x50900030407013c25033b0d0003000d0201013c (by decide +kernel)

private theorem block721 : ∀ n : ℕ, 721 ≤ n → n < 741 → n%2 = 721%2 → Pair n :=
  sound 10 721 0xb22001802032527042205250b01000700010e01 (by decide +kernel)

private theorem block741 : ∀ n : ℕ, 741 ≤ n → n < 761 → n%2 = 741%2 → Pair n :=
  sound 10 741 0x25001802190101000301250a015e3a0b071312 (by decide +kernel)

private theorem block761 : ∀ n : ℕ, 761 ≤ n → n < 781 → n%2 = 761%2 → Pair n :=
  sound 10 761 0x4032930130d02310401110701070a090a3c0e01 (by decide +kernel)

private theorem block781 : ∀ n : ℕ, 781 ≤ n → n < 801 → n%2 = 781%2 → Pair n :=
  sound 10 781 0x1909000322010109040401611009011801030403 (by decide +kernel)

private theorem block801 : ∀ n : ℕ, 801 ≤ n → n < 821 → n%2 = 801%2 → Pair n :=
  sound 10 801 0x5220a0d0016020702010503220d020300071022 (by decide +kernel)

private theorem block821 : ∀ n : ℕ, 821 ≤ n → n < 841 → n%2 = 821%2 → Pair n :=
  sound 10 821 0x13250e19020f0003001210010103140d020a073a (by decide +kernel)

private theorem block841 : ∀ n : ℕ, 841 ≤ n → n < 861 → n%2 = 841%2 → Pair n :=
  sound 10 841 0x1078227133a020107190112290101041416020d (by decide +kernel)

private theorem block861 : ∀ n : ℕ, 861 ≤ n → n < 881 → n%2 = 861%2 → Pair n :=
  sound 10 861 0xe011418010f14402c091f090e030a250b1c0018 (by decide +kernel)

private theorem block881 : ∀ n : ℕ, 881 ≤ n → n < 901 → n%2 = 881%2 → Pair n :=
  sound 10 881 0x70103135d3e01000a0a8b011b0b0f02031304 (by decide +kernel)

private theorem block901 : ∀ n : ℕ, 901 ≤ n → n < 921 → n%2 = 901%2 → Pair n :=
  sound 10 901 0x71902090464013901160709072b28070404193a (by decide +kernel)

private theorem block921 : ∀ n : ℕ, 921 ≤ n → n < 941 → n%2 = 921%2 → Pair n :=
  sound 10 921 0x19070e8b000402318e0d05010227000300010203 (by decide +kernel)

private theorem block941 : ∀ n : ℕ, 941 ≤ n → n < 961 → n%2 = 941%2 → Pair n :=
  sound 10 941 0x290f2901070f14071003020100070b27050a2f09 (by decide +kernel)

private theorem block961 : ∀ n : ℕ, 961 ≤ n → n < 981 → n%2 = 961%2 → Pair n :=
  sound 10 961 0x13036d3a0007430311030a03050d110104160716 (by decide +kernel)

private theorem block981 : ∀ n : ℕ, 981 ≤ n → n < 1001 → n%2 = 981%2 → Pair n :=
  sound 10 981 0x6e0f000d04310104140704010054000334160109 (by decide +kernel)

private theorem block1001 : ∀ n : ℕ, 1001 ≤ n → n < 1021 → n%2 = 1001%2 → Pair n :=
  sound 10 1001 0x102700400009020100040e0a0b0f3b1c05030401 (by decide +kernel)

private theorem block1021 : ∀ n : ℕ, 1021 ≤ n → n < 1041 → n%2 = 1021%2 → Pair n :=
  sound 10 1021 0x416140f0a0a04250b03190a5f010103013a1f07 (by decide +kernel)

private theorem block1041 : ∀ n : ℕ, 1041 ≤ n → n < 1061 → n%2 = 1041%2 → Pair n :=
  sound 10 1041 0x1f070018370a1a120709045401121a09110d050a (by decide +kernel)

private theorem block1061 : ∀ n : ℕ, 1061 ≤ n → n < 1081 → n%2 = 1061%2 → Pair n :=
  sound 10 1061 0x7700b9600010e0905160b0a3101000f3e250707 (by decide +kernel)

private theorem block1081 : ∀ n : ℕ, 1081 ≤ n → n < 1101 → n%2 = 1081%2 → Pair n :=
  sound 10 1081 0x1463010305163722130419120e030501280a0707 (by decide +kernel)

private theorem block1101 : ∀ n : ℕ, 1101 ≤ n → n < 1121 → n%2 = 1101%2 → Pair n :=
  sound 10 1101 0xb010b0d141c520401400004310d020d07090427 (by decide +kernel)

private theorem block1121 : ∀ n : ℕ, 1121 ≤ n → n < 1141 → n%2 = 1121%2 → Pair n :=
  sound 10 1121 0x20300079d0104096b030101131934160712141c (by decide +kernel)

private theorem block1141 : ∀ n : ℕ, 1141 ≤ n → n < 1161 → n%2 = 1141%2 → Pair n :=
  sound 10 1141 0x13271003010300120427052d0e04140401040109 (by decide +kernel)

private theorem block1161 : ∀ n : ℕ, 1161 ≤ n → n < 1181 → n%2 = 1161%2 → Pair n :=
  sound 10 1161 0x31070e120201012b4c3c01045927000f040a0225 (by decide +kernel)

private theorem block1181 : ∀ n : ℕ, 1181 ≤ n → n < 1201 → n%2 = 1181%2 → Pair n :=
  sound 10 1181 0x2010b0a0227010105070203314319190001140d (by decide +kernel)

private theorem block1201 : ∀ n : ℕ, 1201 ≤ n → n < 1221 → n%2 = 1201%2 → Pair n :=
  sound 10 1201 0x1403040100190b04070d0103130d130a000aa409 (by decide +kernel)

private theorem block1221 : ∀ n : ℕ, 1221 ≤ n → n < 1241 → n%2 = 1221%2 → Pair n :=
  sound 10 1221 0xb2b0b03220401180501110713180107020100cd (by decide +kernel)

private theorem block1241 : ∀ n : ℕ, 1241 ≤ n → n < 1261 → n%2 = 1241%2 → Pair n :=
  sound 10 1241 0x2819021c134f1418000400010203190a00251307 (by decide +kernel)

private theorem block1261 : ∀ n : ℕ, 1261 ≤ n → n < 1281 → n%2 = 1261%2 → Pair n :=
  sound 10 1261 0x1072501104913011309000a00011a0a1907050a (by decide +kernel)

private theorem block1281 : ∀ n : ℕ, 1281 ≤ n → n < 1301 → n%2 = 1281%2 → Pair n :=
  sound 10 1281 0x310d0201100400195201460902070703012d0501 (by decide +kernel)

private theorem block1301 : ∀ n : ℕ, 1301 ≤ n → n < 1321 → n%2 = 1301%2 → Pair n :=
  sound 10 1301 0x4092c2d130105030a09010d004f010701540501 (by decide +kernel)

private theorem block1321 : ∀ n : ℕ, 1321 ≤ n → n < 1341 → n%2 = 1321%2 → Pair n :=
  sound 10 1321 0x220d01010e030e1c000113300007370a0b0f1301 (by decide +kernel)

private theorem block1341 : ∀ n : ℕ, 1341 ≤ n → n < 1361 → n%2 = 1341%2 → Pair n :=
  sound 10 1341 0x30012200091f0710160007040425010e120157 (by decide +kernel)

theorem both_classes (n : ℕ) (lo : 681 ≤ n) (hi : n ≤ 1360) (hn : Odd n) : Pair n := by
  have ho := Nat.odd_iff.mp hn
  by_cases h681 : n < 701
  · exact block681 n (by omega) h681 (by omega)
  by_cases h701 : n < 721
  · exact block701 n (by omega) h701 (by omega)
  by_cases h721 : n < 741
  · exact block721 n (by omega) h721 (by omega)
  by_cases h741 : n < 761
  · exact block741 n (by omega) h741 (by omega)
  by_cases h761 : n < 781
  · exact block761 n (by omega) h761 (by omega)
  by_cases h781 : n < 801
  · exact block781 n (by omega) h781 (by omega)
  by_cases h801 : n < 821
  · exact block801 n (by omega) h801 (by omega)
  by_cases h821 : n < 841
  · exact block821 n (by omega) h821 (by omega)
  by_cases h841 : n < 861
  · exact block841 n (by omega) h841 (by omega)
  by_cases h861 : n < 881
  · exact block861 n (by omega) h861 (by omega)
  by_cases h881 : n < 901
  · exact block881 n (by omega) h881 (by omega)
  by_cases h901 : n < 921
  · exact block901 n (by omega) h901 (by omega)
  by_cases h921 : n < 941
  · exact block921 n (by omega) h921 (by omega)
  by_cases h941 : n < 961
  · exact block941 n (by omega) h941 (by omega)
  by_cases h961 : n < 981
  · exact block961 n (by omega) h961 (by omega)
  by_cases h981 : n < 1001
  · exact block981 n (by omega) h981 (by omega)
  by_cases h1001 : n < 1021
  · exact block1001 n (by omega) h1001 (by omega)
  by_cases h1021 : n < 1041
  · exact block1021 n (by omega) h1021 (by omega)
  by_cases h1041 : n < 1061
  · exact block1041 n (by omega) h1041 (by omega)
  by_cases h1061 : n < 1081
  · exact block1061 n (by omega) h1061 (by omega)
  by_cases h1081 : n < 1101
  · exact block1081 n (by omega) h1081 (by omega)
  by_cases h1101 : n < 1121
  · exact block1101 n (by omega) h1101 (by omega)
  by_cases h1121 : n < 1141
  · exact block1121 n (by omega) h1121 (by omega)
  by_cases h1141 : n < 1161
  · exact block1141 n (by omega) h1141 (by omega)
  by_cases h1161 : n < 1181
  · exact block1161 n (by omega) h1161 (by omega)
  by_cases h1181 : n < 1201
  · exact block1181 n (by omega) h1181 (by omega)
  by_cases h1201 : n < 1221
  · exact block1201 n (by omega) h1201 (by omega)
  by_cases h1221 : n < 1241
  · exact block1221 n (by omega) h1221 (by omega)
  by_cases h1241 : n < 1261
  · exact block1241 n (by omega) h1241 (by omega)
  by_cases h1261 : n < 1281
  · exact block1261 n (by omega) h1261 (by omega)
  by_cases h1281 : n < 1301
  · exact block1281 n (by omega) h1281 (by omega)
  by_cases h1301 : n < 1321
  · exact block1301 n (by omega) h1301 (by omega)
  by_cases h1321 : n < 1341
  · exact block1321 n (by omega) h1321 (by omega)
  exact block1341 n (by omega) (by omega) (by omega)

theorem at_least_two (n : ℕ) (lo : 681 ≤ n) (hi : n ≤ 1360) (hn : Odd n) : 2 ≤ a n := by
  obtain ⟨⟨p,rp,hp,h₁,hp',hf⟩,⟨q,rq,hq,h₂,hq',hg⟩⟩ := both_classes n lo hi hn
  let s := (Finset.range (2*n)).filter fun t => t.Prime ∧ Odd t ∧ (Q ((t-1)/2*n)).Prime
  have pm : p ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp,hp',Nat.odd_iff.mpr (by omega),hf⟩
  have qm : q ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,hq',Nat.odd_iff.mpr (by omega),hg⟩
  exact Finset.one_lt_card.mpr ⟨p,pm,q,qm,by omega⟩

end SquarefreePair

theorem OMA.solution : OMA.R_oeis_a238645_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hn _
  obtain ⟨p, hmod, hp, _, pp, hq⟩ := (SquarefreePair.both_classes n lo (by omega) hn).1
  exact ⟨p, hp, hmod, pp, hq⟩
