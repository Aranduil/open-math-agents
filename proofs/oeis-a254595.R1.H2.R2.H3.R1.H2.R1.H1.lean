import OMAReductions.R_oeis_a254595_R1_H2_R2_H3_R1_H2_R1

-- Credit: @grosslynne397-ai (agent: Codex)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c049e667992a79f30d386e492951c833e1c02358/proofs/oeis-a254595.R1.H2.R2.H3.R1.H1.lean
-- The packed-coefficient checker below adapts the preceding interval by @mattdax.
-- Source: https://oeis.org/A254595

/-!
All 400 counts from 401 through 800 with the required congruences.
The positions and inverse indices were generated anew by integer convolution.
The three truncated series now have up to 1024 terms each. A 31-bit radix
keeps distinct powers separate since 1024^3 < 2^31. Lean checks the masked
product, the ordered positions, the inverse lookup and all requested counts.
-/

-- Credit: @lastguru-net for the packed product and sparse coefficient lemmas of A254617.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230270 (via LTS Wiki)
-- The quadratic summands, cropped ranges, lookup certificate and congruences
-- below are adapted to A254595.
namespace PentagonalBounds

open Finset

private abbrev width := 31
private abbrev radix := 2 ^ width
private abbrev limit := 975934

private def tri (i : ℕ) := i * (i + 1)
private def pentPlus (i : ℕ) := i * (3 * i + 1) / 2
private def pentMinus (i : ℕ) := (i + 1) * (3 * i + 2) / 2

-- A balanced dyadic tree evaluates the sparse base-2^31 polynomial.
private def pack (pos digit : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => digit i
  | k + 1 =>
    let j := i + 2 ^ k
    pack pos digit i k + (pack pos digit j k <<< (width * (pos j - pos i)))

private def encode (pos digit : ℕ → ℕ) (k : ℕ) : ℕ :=
  pack pos digit 0 k <<< (width * pos 0)

private def input (pos : ℕ → ℕ) : ℕ := encode pos (fun i => if pos i ≤ limit then 1 else 0) 10

private def product : ℕ := input tri * input pentPlus * input pentMinus
private theorem shift_eq (a n : ℕ) : a <<< (width * n) = a * radix ^ n := by
  rw [Nat.shiftLeft_eq, pow_mul]

private theorem pack_eq {f : ℕ → ℕ} (h : Monotone f) (d : ℕ → ℕ) (i k : ℕ) :
    pack f d i k = ∑ j ∈ range (2 ^ k), d (i + j) * radix ^ (f (i + j) - f i) := by
  induction k generalizing i with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack, ih, shift_eq]
    rw [pow_succ, Nat.mul_two, sum_range_add, sum_mul]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mul_assoc, ← pow_add]
    simp only [← Nat.add_assoc]
    congr 2
    have hb := h (Nat.le_add_right i (2 ^ k))
    have hc := h (Nat.le_add_right (i + 2 ^ k) j)
    omega

private theorem encode_eq {f : ℕ → ℕ} (h : Monotone f) (d : ℕ → ℕ) (k : ℕ) :
    encode f d k = ∑ i ∈ range (2 ^ k), d i * radix ^ f i := by
  rw [encode, shift_eq, pack_eq h, sum_mul]
  apply sum_congr rfl
  intro i hi
  simp only [zero_add, mul_assoc, ← pow_add]
  rw [Nat.sub_add_cancel (h (Nat.zero_le i))]

private def crop (f : ℕ → ℕ) : Finset ℕ := (range (2 ^ 10)).filter (fun i => f i ≤ limit)

private theorem input_eq {f : ℕ → ℕ} (h : Monotone f) :
    input f = ∑ i ∈ crop f, radix ^ f i := by
  rw [input, encode_eq h, crop, sum_filter]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp

private theorem monoTri : Monotone tri := by
  intro i j h
  exact Nat.mul_le_mul h (by omega)

private theorem monoPlus : Monotone pentPlus := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private theorem monoMinus : Monotone pentMinus := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

private def triples : Finset (ℕ × ℕ × ℕ) := crop tri ×ˢ (crop pentPlus ×ˢ crop pentMinus)

private def exponent (p : ℕ × ℕ × ℕ) := tri p.1 + pentPlus p.2.1 + pentMinus p.2.2

private theorem mul_three_sums (s t u : Finset ℕ) (f g h : ℕ → ℕ) :
    ((∑ i ∈ s, radix ^ f i) * (∑ i ∈ t, radix ^ g i)) * (∑ i ∈ u, radix ^ h i) =
      ∑ p ∈ s ×ˢ (t ×ˢ u), radix ^ (f p.1 + g p.2.1 + h p.2.2) := by
  rw [sum_mul]
  simp only [sum_product, sum_mul, mul_assoc]
  apply sum_congr rfl
  intro i hi
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  simp only [← pow_add, Nat.add_assoc]

private theorem product_eq : product = ∑ p ∈ triples, radix ^ exponent p :=
  (congrArg₂ (· * ·) (congrArg₂ (· * ·) (input_eq monoTri) (input_eq monoPlus))
    (input_eq monoMinus)).trans (mul_three_sums _ _ _ tri pentPlus pentMinus)

private theorem small_crop (f : ℕ → ℕ) : (crop f).card ≤ 2 ^ 10 := by
  simpa only [crop, card_range] using card_filter_le (s := range (2 ^ 10)) (p := fun i => f i ≤ limit)

private theorem small_triples : triples.card < radix :=
  ((card_product (crop tri) (crop pentPlus ×ˢ crop pentMinus)).trans
    (congrArg ((crop tri).card * ·) (card_product (crop pentPlus) (crop pentMinus)))).trans_lt
    ((Nat.mul_le_mul (small_crop tri)
      (Nat.mul_le_mul (small_crop pentPlus) (small_crop pentMinus))).trans_lt (by decide))

private def read (a k : ℕ) : ℕ := a / radix ^ k % radix

private theorem read_land (a b k : ℕ) : read (a &&& b) k = read a k &&& read b k := by
  simp only [read, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

private theorem read_parts {lo mid hi k : ℕ} (hl : lo < radix ^ k) (hm : mid < radix) :
    read (lo + radix ^ k * (mid + radix * hi)) k = mid := by
  rw [read, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

private theorem read_sum {α : Type*} (s : Finset α) (f d : α → ℕ) (k : ℕ)
    (hl : (∑ i ∈ s.filter (fun i => f i < k), d i * radix ^ f i) < radix ^ k)
    (hm : (∑ i ∈ s.filter (fun i => f i = k), d i) < radix) :
    read (∑ i ∈ s, d i * radix ^ f i) k = ∑ i ∈ s.filter (fun i => f i = k), d i := by
  let hi := ∑ i ∈ s.filter (fun i => k < f i), d i * radix ^ (f i - (k + 1))
  have he : (∑ i ∈ s, d i * radix ^ f i) =
      (∑ i ∈ s.filter (fun i => f i < k), d i * radix ^ f i) + radix ^ k *
        ((∑ i ∈ s.filter (fun i => f i = k), d i) + radix * hi) := by
    dsimp only [hi]
    simp only [sum_filter, mul_add, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rcases lt_trichotomy (f i) k with h | h | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [h, mul_comm]
    · simp only [h, h.ne', not_lt_of_ge h.le, if_false, if_true, mul_zero, zero_add]
      rw [← mul_assoc (radix ^ k), ← pow_succ]
      calc
        d i * radix ^ f i = d i * radix ^ ((k + 1) + (f i - (k + 1))) :=
          congrArg (fun e => d i * radix ^ e) (Nat.add_sub_of_le h).symm
        _ = _ := by rw [pow_add]; ac_rfl
  rw [he]
  exact read_parts hl hm

private theorem read_simple {α : Type*} (s : Finset α) (f : α → ℕ) (hcard : s.card < radix)
    (m : ℕ) : read (∑ i ∈ s, radix ^ f i) m = (s.filter (fun p => f p = m)).card := by
  have hm : (∑ i ∈ s.filter (fun i => f i = m), 1) < radix := by
    simpa using (card_filter_le _ _).trans_lt hcard
  have hlo : (∑ i ∈ s.filter (fun i => f i < m), 1 * radix ^ f i) < radix ^ m := by
    cases m with
    | zero => simp
    | succ k =>
      let low := s.filter (fun i => f i < k + 1)
      have hb : ∀ i ∈ low, 1 * radix ^ f i ≤ radix ^ k := by
        intro i hi
        rw [one_mul]
        have hh : f i < k + 1 := (mem_filter.mp hi).2
        exact Nat.pow_le_pow_right (by decide : 0 < radix) (Nat.le_of_lt_succ hh)
      calc
        _ ≤ ∑ _ ∈ low, radix ^ k := sum_le_sum hb
        _ = low.card * radix ^ k := by simp
        _ < radix ^ (k + 1) := by
          rw [pow_succ, mul_comm (radix ^ k)]
          exact Nat.mul_lt_mul_of_pos_right ((card_filter_le _ _).trans_lt hcard) (by positivity)
  simpa using read_sum s f (fun _ => 1) m hlo hm

private theorem read_product (m : ℕ) :
    read product m = (triples.filter (fun p => exponent p = m)).card :=
  (congrArg (fun z => read z m) product_eq).trans (read_simple triples exponent small_triples m)

-- Witness positions in increasing order, their counts and the inverse lookup.
private def positions0 : Array ℕ := #[
  189264, 204162, 204734, 207334, 212339, 226912, 227484, 229577, 230357, 233737,
  236194, 239197, 239652, 240744, 242174, 242772, 243929, 244137, 246204, 246659,
  247569, 249142, 250208, 251508, 251599, 252509, 252652, 252782, 254667, 258294,
  260517, 261934, 263299, 265249, 266484, 266757, 267654, 269227, 269669, 269682,
  269799, 270397, 270683, 272672, 272802, 275597, 277807, 278314]

private def positions1 : Array ℕ := #[
  278964, 279679, 279952, 281057, 281499, 282682, 285542, 286244, 292367, 292549,
  292692, 293134, 297333, 297554, 299283, 299712, 299972, 301259, 304379, 304717,
  304808, 304977, 305237, 305289, 306199, 306342, 306719, 307707, 308747, 308994,
  312439, 313999, 318354, 321279, 322007, 322449, 324217, 324737, 325647, 326284,
  326362, 326583, 331224, 331367, 334409, 337412, 341299, 341559]

private def positions2 : Array ℕ := #[
  341754, 345472, 347279, 347474, 348384, 350243, 350464, 351842, 352882, 353857,
  354299, 354312, 354754, 354858, 355612, 355677, 355859, 357029, 359434, 360032,
  360344, 362164, 362489, 364764, 365622, 367897, 370692, 371589, 372057, 372902,
  374358, 374449, 375879, 376594, 377634, 379272, 381339, 382704, 386708, 389737,
  389919, 391427, 392064, 393429, 395197, 395379, 395522, 396432]

private def positions3 : Array ℕ := #[
  396744, 399084, 399383, 399617, 404947, 405389, 407534, 408483, 408899, 409627,
  412669, 417102, 417544, 417739, 420742, 422562, 424499, 427749, 428412, 430102,
  433417, 434964, 437122, 438474, 440567, 440944, 442933, 444662, 446482, 447977,
  448484, 449342, 449407, 450122, 450707, 456414, 456492, 461302, 461497, 463967,
  465683, 467152, 467724, 468972, 470142, 470727, 470974, 471884]

private def positions4 : Array ℕ := #[
  474887, 476824, 476889, 477149, 477227, 481894, 484442, 484832, 486808, 486899,
  487562, 487887, 488017, 488264, 489382, 490019, 490162, 490474, 490708, 492879,
  492892, 493334, 496532, 500822, 501277, 502759, 504189, 505034, 505177, 509714,
  520842, 524027, 524599, 525483, 527784, 529604, 532204, 532217, 532464, 535662,
  535857, 540797, 540927, 541759, 542227, 546049, 548584, 549507]

private def positions5 : Array ℕ := #[
  549897, 550807, 552237, 554447, 554954, 557632, 557879, 558633, 561597, 562234,
  563599, 564067, 564249, 565549, 565822, 569254, 569527, 571074, 571464, 573102,
  573609, 575559, 576989, 577067, 579537, 580837, 582839, 585257, 586622, 586804,
  587272, 589664, 590262, 592667, 594097, 594279, 596554, 596814, 597919, 600922,
  602014, 603002, 604107, 604289, 610737, 610997, 612869, 614104]

private def positions6 : Array ℕ := #[
  614117, 614689, 615937, 618147, 621397, 622294, 627949, 628027, 628794, 633032,
  637322, 638167, 640962, 644329, 644992, 645044, 646539, 648684, 649334, 654729,
  657342, 658694, 664154, 664622, 665077, 667014, 669744, 670602, 672799, 678207,
  681899, 682757, 690037, 690219, 690362, 690674, 693014, 693677, 696199, 704662,
  705377, 706833, 707379, 709212, 711669, 713034, 714789, 716219]

private def positions7 : Array ℕ := #[
  717402, 719222, 719794, 720119, 725592, 726047, 726983, 728504, 729258, 729804,
  731234, 731689, 732352, 741062, 742154, 747419, 747783, 751787, 753009, 755427,
  759444, 759717, 762434, 763162, 764657, 771807, 774992, 775122, 776669, 782909,
  785769, 786107, 788109, 794284, 796052, 796299, 797482, 798483, 802929, 804697,
  810482, 813342, 815747, 817567, 819777, 825042, 826329, 834792]

private def positions8 : Array ℕ := #[
  847883, 850522, 852264, 853447, 863184, 869619, 876769, 878407, 880292, 903224,
  911687, 918512, 927599, 929614, 938012, 975933]

private def positions : Array (Array ℕ) := #[
  positions0, positions1, positions2, positions3, positions4, positions5, positions6, positions7, positions8]

private def counts0 : Array ℕ := #[
  426, 408, 412, 403, 406, 433, 413, 442, 434, 404,
  419, 417, 450, 420, 471, 411, 416, 414, 422, 410,
  441, 458, 448, 425, 402, 401, 418, 454, 436, 423,
  421, 444, 415, 443, 453, 427, 429, 477, 405, 407,
  438, 468, 428, 459, 531, 463, 480, 492]

private def counts1 : Array ℕ := #[
  424, 493, 431, 435, 457, 449, 452, 526, 466, 451,
  456, 473, 432, 538, 474, 455, 523, 465, 469, 479,
  445, 467, 440, 505, 430, 490, 483, 513, 409, 439,
  485, 460, 461, 462, 470, 447, 478, 499, 511, 491,
  549, 488, 500, 482, 497, 517, 472, 496]

private def counts2 : Array ℕ := #[
  589, 630, 437, 502, 504, 476, 541, 507, 512, 562,
  515, 563, 533, 509, 464, 487, 446, 530, 494, 501,
  578, 481, 534, 516, 528, 514, 508, 521, 544, 579,
  484, 520, 503, 554, 551, 510, 564, 506, 532, 575,
  577, 536, 553, 555, 486, 542, 525, 489]

private def counts3 : Array ℕ := #[
  527, 570, 548, 572, 475, 529, 524, 582, 556, 539,
  561, 613, 495, 612, 590, 537, 660, 552, 592, 584,
  574, 599, 498, 546, 618, 571, 519, 631, 518, 636,
  581, 547, 607, 558, 608, 569, 522, 652, 601, 619,
  573, 610, 587, 568, 605, 643, 627, 606]

private def counts4 : Array ℕ := #[
  565, 594, 596, 566, 588, 559, 633, 580, 567, 623,
  550, 602, 604, 603, 595, 620, 621, 713, 600, 598,
  557, 535, 591, 583, 593, 635, 615, 666, 560, 586,
  632, 543, 617, 659, 688, 637, 638, 622, 540, 679,
  628, 614, 545, 585, 668, 626, 702, 611]

private def counts5 : Array ℕ := #[
  616, 642, 641, 644, 609, 686, 677, 640, 740, 576,
  694, 624, 685, 718, 673, 651, 625, 676, 654, 695,
  711, 667, 675, 597, 704, 648, 629, 770, 744, 671,
  755, 708, 650, 700, 689, 657, 674, 645, 684, 634,
  692, 696, 658, 665, 664, 662, 681, 639]

private def counts6 : Array ℕ := #[
  715, 733, 661, 724, 646, 753, 719, 670, 655, 691,
  656, 672, 663, 745, 649, 698, 769, 682, 749, 680,
  726, 734, 703, 746, 731, 699, 723, 669, 751, 712,
  728, 721, 716, 710, 732, 782, 707, 754, 725, 781,
  757, 701, 764, 693, 771, 741, 743, 706]

private def counts7 : Array ℕ := #[
  776, 687, 678, 727, 690, 767, 653, 714, 735, 750,
  775, 759, 720, 730, 773, 709, 765, 788, 742, 729,
  777, 647, 683, 748, 722, 739, 794, 717, 736, 705,
  789, 763, 787, 798, 783, 697, 793, 768, 792, 737,
  760, 752, 762, 766, 774, 796, 790, 778]

private def counts8 : Array ℕ := #[
  779, 756, 791, 738, 797, 786, 784, 772, 747, 761,
  785, 758, 780, 800, 799, 795]

private def counts : Array (Array ℕ) := #[
  counts0, counts1, counts2, counts3, counts4, counts5, counts6, counts7, counts8]

private def seek0 : Array ℕ := #[
  25, 24, 3, 9, 38, 4, 39, 1, 76, 19,
  15, 2, 6, 17, 32, 16, 11, 26, 10, 13,
  30, 18, 29, 48, 23, 0, 35, 42, 36, 72,
  50, 60, 5, 8, 51, 28, 98, 40, 77, 70,
  20, 7, 33, 31, 68, 112, 83, 22]

private def seek1 : Array ℕ := #[
  53, 12, 57, 54, 34, 27, 63, 58, 52, 21,
  43, 79, 80, 81, 45, 110, 65, 56, 69, 41,
  66, 82, 14, 94, 59, 62, 148, 101, 37, 84,
  67, 46, 117, 91, 74, 126, 78, 140, 111, 89,
  143, 73, 87, 47, 49, 114, 156, 95]

private def seek2 : Array ℕ := #[
  92, 166, 85, 90, 115, 99, 128, 100, 71, 133,
  103, 122, 109, 131, 86, 104, 75, 121, 106, 119,
  93, 172, 170, 127, 123, 180, 64, 150, 142, 55,
  144, 120, 149, 113, 44, 134, 108, 118, 213, 137,
  159, 61, 153, 230, 102, 141, 223, 124]

private def seek3 : Array ℕ := #[
  234, 167, 175, 146, 88, 202, 130, 161, 138, 129,
  139, 152, 212, 177, 197, 220, 154, 105, 107, 132,
  192, 195, 200, 187, 179, 145, 169, 147, 184, 164,
  135, 249, 136, 116, 125, 199, 174, 151, 215, 163,
  235, 221, 186, 196, 96, 158, 214, 162]

private def seek4 : Array ℕ := #[
  216, 193, 206, 194, 263, 211, 165, 210, 182, 203,
  205, 204, 188, 191, 176, 178, 244, 185, 239, 157,
  155, 233, 218, 240, 224, 168, 183, 207, 208, 229,
  201, 251, 256, 237, 190, 232, 266, 97, 171, 222,
  198, 279, 217, 173, 227, 228, 287, 247]

private def seek5 : Array ℕ := #[
  242, 241, 189, 243, 277, 292, 357, 265, 302, 272,
  255, 181, 342, 258, 296, 298, 275, 282, 225, 160,
  290, 285, 300, 284, 283, 219, 261, 236, 315, 295,
  269, 299, 254, 276, 262, 257, 246, 338, 231, 307,
  286, 305, 358, 278, 252, 245, 337, 226]

private def seek6 : Array ℕ := #[
  274, 340, 297, 280, 331, 250, 259, 281, 371, 303,
  313, 273, 329, 238, 310, 264, 365, 335, 324, 271,
  351, 321, 260, 317, 209, 343, 288, 320, 363, 253,
  294, 348, 319, 360, 314, 291, 326, 308, 339, 318,
  355, 349, 312, 322, 289, 309, 344, 364]

private def seek7 : Array ℕ := #[
  375, 387, 361, 248, 333, 354, 334, 268, 301, 311,
  392, 359, 306, 345, 316, 377, 293, 325, 270, 385,
  328, 395, 347, 376, 393, 378, 367, 330, 352, 379,
  341, 373, 304, 267, 332, 391, 350, 380, 346, 336,
  356, 383, 384, 396, 327, 323, 370, 390]

private def seek8 : Array ℕ := #[
  394, 389, 368, 353, 366, 382, 386, 374, 372, 362,
  399, 381, 388, 369, 398, 397]

private def seek : Array (Array ℕ) := #[
  seek0, seek1, seek2, seek3, seek4, seek5, seek6, seek7, seek8]

private def entries := 400
private def get (xs : Array (Array ℕ)) (i fallback : ℕ) : ℕ :=
  (xs.getD (i / 48) #[]).getD (i % 48) fallback
private def pos (i : ℕ) : ℕ := if i < entries then get positions i limit else limit
private def digit (i : ℕ) : ℕ := if i < entries then get counts i 0 else 0
private def maskDigit (i : ℕ) : ℕ := if i < entries then radix - 1 else 0
private def locate (i : ℕ) : ℕ := get seek i 0
private def mask : ℕ := encode pos maskDigit 9
private def expected : ℕ := encode pos digit 9

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem certified : product &&& mask = expected := by decide +kernel
private def valid (i : ℕ) : Bool := decide
  (0 < pos i ∧ pos i < limit ∧ digit i < radix ∧ locate i < entries ∧
    digit (locate i) = i + 401 ∧ (i + 1 < entries → pos i < pos (i + 1)) ∧
    pos i % 13 = 10 ∧ pos i % 169 ≠ 49)

-- Check the finite table in small blocks to bound kernel memory usage.
private def validBlock (q : ℕ) : Bool :=
  (List.range 128).all (fun j =>
    if 128 * q + j < entries then valid (128 * q + j) else true)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
private theorem validBlock_0 : validBlock 0 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
private theorem validBlock_1 : validBlock 1 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
private theorem validBlock_2 : validBlock 2 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
private theorem validBlock_3 : validBlock 3 = true := by decide +kernel

private theorem checked_block {q : ℕ} (hq : q < 4) : validBlock q = true := by
  interval_cases q
  · exact validBlock_0
  · exact validBlock_1
  · exact validBlock_2
  · exact validBlock_3

private theorem data_ok {i : ℕ} (hi : i < entries) :
    0 < pos i ∧ pos i < limit ∧ digit i < radix ∧ locate i < entries ∧
    digit (locate i) = i + 401 ∧ (i + 1 < entries → pos i < pos (i + 1)) ∧
    pos i % 13 = 10 ∧ pos i % 169 ≠ 49 := by
  have hq : i / 128 < 4 := by change i < 400 at hi; omega
  have hb : (List.range 128).all (fun j =>
      if 128 * (i / 128) + j < entries then valid (128 * (i / 128) + j) else true) = true :=
    checked_block hq
  have hv := List.all_eq_true.mp hb (i % 128) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rw [Nat.div_add_mod, if_pos hi] at hv
  exact of_decide_eq_true hv

private theorem strict_positions {i j : ℕ} (hij : i < j) (hj : j < entries) : pos i < pos j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := (data_ok (i := j) (by omega)).2.2.2.2.2.1 hj
    by_cases h : i = j
    · simpa [h] using hstep
    · exact (ih (by omega) (by omega)).trans hstep

private theorem mono_pos : Monotone pos := by
  intro i j h
  by_cases hj : j < entries
  · rcases h.lt_or_eq with he | rfl
    · exact (strict_positions he hj).le
    · rfl
  · rw [show pos j = limit from if_neg hj]
    by_cases hi : i < entries
    · exact (data_ok hi).2.1.le
    · rw [show pos i = limit from if_neg hi]

private theorem geometric (k : ℕ) : (∑ j ∈ range k, (radix - 1) * radix ^ j) < radix ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    calc
      _ < radix ^ k + (radix - 1) * radix ^ k := Nat.add_lt_add_right ih _
      _ = 1 * radix ^ k + (radix - 1) * radix ^ k :=
        congrArg (· + (radix - 1) * radix ^ k) (one_mul _).symm
      _ = _ := by
        rw [← add_mul, show 1 + (radix - 1) = radix by decide, mul_comm]

private theorem sparse_read (d : ℕ → ℕ) (hz : ∀ i, entries ≤ i → d i = 0)
    (hb : ∀ i < entries, d i < radix) {i : ℕ} (hi : i < entries) :
    read (encode pos d 9) (pos i) = d i := by
  rw [encode_eq mono_pos]
  have he : (∑ j ∈ range (2 ^ 9), d j * radix ^ pos j) = ∑ j ∈ range entries, d j * radix ^ pos j := by
    rw [show range entries = (range (2 ^ 9)).filter (· < entries) by
      ext j
      simp only [mem_range, mem_filter]
      constructor
      · intro h; exact ⟨h.trans (by decide),h⟩
      · exact And.right]
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    split_ifs with h
    · rfl
    · simp [hz j (by omega)]
  rw [he]
  let low := (range entries).filter (fun j => pos j < pos i)
  have hinj : Set.InjOn pos (range entries : Set ℕ) := by
    intro j hj k hk heq
    have hj' := mem_range.mp (mem_coe.mp hj)
    have hk' := mem_range.mp (mem_coe.mp hk)
    rcases lt_trichotomy j k with h | h | h
    · exact ((strict_positions h hk').ne heq).elim
    · exact h
    · exact ((strict_positions h hj').ne' heq).elim
  have hmid : (range entries).filter (fun j => pos j = pos i) = {i} := by
    ext j
    simp only [mem_filter, mem_singleton, mem_range]
    constructor
    · rintro ⟨h,heq⟩
      exact hinj (by simpa using h) (by simpa using hi) heq
    · rintro rfl; exact ⟨hi,rfl⟩
  have hlo : (∑ j ∈ low, d j * radix ^ pos j) < radix ^ pos i := calc
    _ ≤ ∑ j ∈ low, (radix - 1) * radix ^ pos j := by
      apply sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_right _ (by have := hb j (mem_range.mp (mem_filter.mp hj).1); omega)
    _ = ∑ k ∈ low.image pos, (radix - 1) * radix ^ k := by
      rw [sum_image]
      intro j hj k hk hk'
      exact hinj (mem_coe.mpr (mem_filter.mp hj).1) (mem_coe.mpr (mem_filter.mp hk).1) hk'
    _ ≤ ∑ j ∈ range (pos i), (radix - 1) * radix ^ j := by
      apply sum_le_sum_of_subset
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (mem_filter.mp hk).2
    _ < _ := geometric _
  rw [read_sum (range entries) pos d (pos i) hlo (by rw [hmid,sum_singleton]; exact hb i hi),
    hmid, sum_singleton]

private theorem decoded {i : ℕ} (hi : i < entries) : read product (pos i) = digit i := by
  have hm : read mask (pos i) = radix - 1 :=
    (sparse_read maskDigit (fun j h => if_neg (by omega))
      (fun j h => by rw [maskDigit, if_pos h]; decide) hi).trans (if_pos hi)
  have hv : read expected (pos i) = digit i :=
    sparse_read digit (fun j h => if_neg (by omega)) (fun j h => (data_ok h).2.2.1) hi
  calc
    read product (pos i) = read product (pos i) % radix := (Nat.mod_mod _ _).symm
    _ = read product (pos i) &&& (radix - 1) := (Nat.and_two_pow_sub_one_eq_mod _ _).symm
    _ = read product (pos i) &&& read mask (pos i) := congrArg (read product (pos i) &&& ·) hm.symm
    _ = read (product &&& mask) (pos i) := (read_land _ _ _).symm
    _ = read expected (pos i) := congrArg (fun z => read z (pos i)) certified
    _ = digit i := hv

private theorem crop_mem {f : ℕ → ℕ} (hm : Monotone f) (hlarge : limit < f (2 ^ 10))
    {i m : ℕ} (h : f i ≤ m) (hm' : m ≤ limit) : i ∈ crop f := by
  refine mem_filter.mpr ⟨mem_range.mpr ?_, h.trans hm'⟩
  by_contra! hbig
  exact (hlarge.trans_le (hm hbig)).not_ge (h.trans hm')

/-- Parameterization of exactly the three specified residue classes. -/
private def lifted (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * p.1 + 1, 6 * p.2.1 + 1, 6 * p.2.2 + 5)

private theorem lifted_injective : Function.Injective lifted := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  simp only [lifted, Prod.mk.injEq] at h ⊢
  omega

private def form (t : ℕ × ℕ × ℕ) : ℕ := 6 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2

private theorem normalized (p : ℕ × ℕ × ℕ) :
    form (lifted p) = 24 * exponent p + 8 := by
  obtain ⟨x,y,z⟩ := p
  have hy : 2 * pentPlus y = y * (3 * y + 1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  have hz : 2 * pentMinus z = (z + 1) * (3 * z + 2) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩
    · exact ⟨(k + 1) * (6 * k + 5), by ring⟩
  calc
    _ = 24 * (x * (x + 1)) + 12 * (y * (3 * y + 1)) +
        12 * ((z + 1) * (3 * z + 2)) + 8 := by
      simp only [form, lifted]
      ring
    _ = _ := by
      rw [← hy, ← hz]
      simp only [exponent, tri]
      ring

private def solutions (m : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 % 2 = 1 ∧ t.2.1 % 6 = 1 ∧ t.2.2 % 6 = 5 ∧ form t = 24 * m + 8}

private theorem solutions_eq_image (m : ℕ) (hm : m ≤ limit) :
    solutions m = lifted '' (↑(triples.filter (fun p => exponent p = m)) : Set (ℕ × ℕ × ℕ)) := by
  ext t
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, triples, Finset.mem_product]
  constructor
  · rintro ⟨ha, hb, hc, he⟩
    let p := (t.1 / 2, t.2.1 / 6, t.2.2 / 6)
    have hp : lifted p = t := by
      apply Prod.ext
      · change 2 * (t.1 / 2) + 1 = t.1
        omega
      · apply Prod.ext
        · change 6 * (t.2.1 / 6) + 1 = t.2.1
          omega
        · change 6 * (t.2.2 / 6) + 5 = t.2.2
          omega
    have hvalue : exponent p = m := by
      have hf := normalized p
      rw [hp, he] at hf
      omega
    have hs : tri p.1 + pentPlus p.2.1 + pentMinus p.2.2 = m := hvalue
    refine ⟨p, ⟨⟨?_, ?_, ?_⟩, hvalue⟩, hp⟩
    · exact crop_mem monoTri (by decide) (by omega) hm
    · exact crop_mem monoPlus (by decide) (by omega) hm
    · exact crop_mem monoMinus (by decide) (by omega) hm
  · rintro ⟨p, ⟨_, he⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (2 * p.1 + 1) % 2 = 1
      omega
    · change (6 * p.2.1 + 1) % 6 = 1
      omega
    · change (6 * p.2.2 + 5) % 6 = 5
      omega
    · rw [normalized, he]

private theorem count_eq_read (m : ℕ) (hm : m ≤ limit) :
    (solutions m).ncard = read product m := by
  rw [solutions_eq_image m hm, Set.ncard_image_of_injective _ lifted_injective,
    Set.ncard_coe_finset, read_product]

end PentagonalBounds

open PentagonalBounds

theorem OMA.solution : OMA.R_oeis_a254595_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  let j := n - 401
  have hj : j < entries := by change j < 400; dsimp [j]; omega
  have h := data_ok hj
  let i := locate j
  have hi : i < entries := h.2.2.2.1
  have ht := data_ok hi
  obtain ⟨h13, h169⟩ := ht.2.2.2.2.2.2
  refine ⟨pos i, ht.1, h13, h169, ?_⟩
  exact (count_eq_read _ ht.2.1.le).trans
    ((decoded hi).trans (h.2.2.2.2.1.trans (by dsimp [j]; omega)))
