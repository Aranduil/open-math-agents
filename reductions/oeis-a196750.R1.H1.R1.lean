import OMAReductions.R_oeis_a196750_R1

-- Reduction oeis-a196750.R1.H1.R1 of step oeis-a196750.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a196750_R1_H1_R1

/-!
Swinging factorials and surviving ternary prefixes

Write n = k / 2. Both parities require the same central binomial coefficient to have
no carries in four bases. For each prime power q this puts n % q below q / 2.
The lists in the finite sieve certify the two gaps [2,3160) and [3161,3^320).

For 3^a ≤ n < 3^(a+1), a surviving ternary expansion starts with 1. Extend it by
four digits at a time, each 0 or 1. A prefix m represents [mw,(m+1)w). A prime
power q excludes the whole interval if mw % q is in the upper half and the
interval ends at or before the next multiple of q. The predicate ok tests that
no such exclusion occurs. First test 5 and 7, then prune using 11.

Let A be the parent count, B the count before pruning, and C the count after it.
The two inequalities B ≤ 2A and 4C ≤ B give 2C ≤ A. If the first estimate fails, the
cost is at most a factor of 8, and if the second fails it is at most a factor of 4.
Consequently a path of length D forces 3X + 2Y ≥ D for the two exception counts.
Only D = floor(a/8) levels are needed, leaving at least half the lower digits free.

The frequency bounds below are open. They concern only exponents where the
sixth level survives. Numerical tests for 320 ≤ a ≤ 8500 found 12 such exponents.
At a = 323 the counts were X = 2 and Y = 5 for D = 40.
-/

/-- Excessive branching through the 5 and 7 tests on at most one level in six. -/
def H1 : Prop :=
  ∀ a : ℕ, 320 ≤ a →
    let ok := fun p w m : ℕ =>
      ∀ j ∈ Finset.range (a+2), 2*((m*w)%p^j) < p^j ∨ p^j < (m*w)%p^j + w
    let grow := fun (i : ℕ) (S : Finset ℕ) =>
      let w := 3^(a - 4*(i+1))
      (S.biUnion fun x =>
        ({0,1,3,4,9,10,12,13,27,28,30,31,36,37,39,40} : Finset ℕ).image
          (fun t => x*81+t)).filter (fun m => ok 5 w m ∧ ok 7 w m)
    let prune := fun (i : ℕ) (S : Finset ℕ) =>
      S.filter (fun m => ok 11 (3^(a - 4*(i+1))) m)
    let tree := fun d => Nat.rec (motive := fun _ => Finset ℕ)
      {1} (fun i S => prune i (grow i S)) d
    (tree 6).Nonempty →
    6 * ((Finset.range (a/8)).filter fun i => 2*(tree i).card < (grow i (tree i)).card).card ≤ a / 8

/-- More than a quarter survive the 11 test on at most one level in five. -/
def H2 : Prop :=
  ∀ a : ℕ, 320 ≤ a →
    let ok := fun p w m : ℕ =>
      ∀ j ∈ Finset.range (a+2), 2*((m*w)%p^j) < p^j ∨ p^j < (m*w)%p^j + w
    let grow := fun (i : ℕ) (S : Finset ℕ) =>
      let w := 3^(a - 4*(i+1))
      (S.biUnion fun x =>
        ({0,1,3,4,9,10,12,13,27,28,30,31,36,37,39,40} : Finset ℕ).image
          (fun t => x*81+t)).filter (fun m => ok 5 w m ∧ ok 7 w m)
    let prune := fun (i : ℕ) (S : Finset ℕ) =>
      S.filter (fun m => ok 11 (3^(a - 4*(i+1))) m)
    let tree := fun d => Nat.rec (motive := fun _ => Finset ℕ)
      {1} (fun i S => prune i (grow i S)) d
    (tree 6).Nonempty →
    5 * ((Finset.range (a/8)).filter fun i => (grow i (tree i)).card < 4*(tree (i+1)).card).card ≤ a / 8

open OMA.S_oeis_a196750
open Nat

lemma swing_even (n : ℕ) : swing (2*n) = n.centralBinom := by
  have H := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at H
  unfold swing
  rw [Nat.mul_div_cancel_left n (by decide : 0 < 2), pow_two, ← H,
    mul_assoc, Nat.mul_div_cancel _ (by positivity)]
  rfl

lemma swing_odd (n : ℕ) : swing (2*n+1) = (2*n+1)*n.centralBinom := by
  have H := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at H
  unfold swing
  rw [show (2*n+1)/2 = n by omega, Nat.factorial_succ, pow_two, ← H,
    mul_assoc ((2*n).choose n), ← mul_assoc, Nat.mul_div_cancel _ (by positivity)]
  rfl

-- The no_carries signature in the proof library, Erdos396.erdos_396.R1.H2.R1.H2.R3.H1
-- (open-math-agents 2b01440ad327bb932201782f111f117a0d1d4803, line 461),
-- suggests this application of Kummer. Use a cutoff above both log and j.
lemma below_half {n p : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ n.centralBinom)
    (j : ℕ) : 2 * (n % p^j) < p^j := by
  by_cases zj : j = 0
  · rw [zj, pow_zero, Nat.mod_one]
    decide
  by_contra! c
  apply h
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp
    (show Nat.log p (n+n) < Nat.log p (n+n) + j + 1 by omega)]
  apply ne_of_gt
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩⟩

lemma split_swing {k p : ℕ} (h : ¬ p ∣ swing k) :
    ¬ p ∣ (k/2).centralBinom := by
  intro d
  apply h
  rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with e | e
  · rw [e, swing_even]
    exact d
  · rw [e, swing_odd]
    exact dvd_mul_of_dvd_right d _

lemma finish_odd_cases {k : ℕ} (h : ¬ 3 ∣ swing k)
    (c : k/2 = 0 ∨ k/2 = 1 ∨ k/2 = 3160) :
    k ∈ ({0,1,2,6320} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have b : k ≠ 3 := by
    rintro rfl
    rw [show 3 = 2*1+1 by rfl, swing_odd] at h
    exact h (dvd_mul_of_dvd_left (by decide) _)
  have d : k ≠ 6321 := by
    rintro rfl
    rw [show 6321 = 2*3160+1 by rfl, swing_odd] at h
    exact h (dvd_mul_of_dvd_left (by decide) _)
  omega

-- If the current lower bound is forbidden, advance to the next multiple of q.
lemma jump_bound {n a q : ℕ} (hn : a ≤ n) (clean : 2*(n%q) < q) :
    (if q ≤ 2*(a%q) then a+q-a%q else a) ≤ n := by
  split
  · by_contra! small
    have m : a%q + (n-a) < q := by omega
    have e : n%q = a%q + (n-a) := by
      calc
        n%q = (a + (n-a))%q := by rw [Nat.add_sub_of_le hn]
        _ = a%q + (n-a) := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show n-a < q by omega), Nat.mod_eq_of_lt m]
    omega
  · exact hn

-- Code 4j + r uses the j-th power of entry r of [3,5,7,11], indexed from zero.
lemma jump_chain {n a : ℕ} (hn : a ≤ n)
    (clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j) (L : List ℕ) :
    L.foldl (fun (b c : ℕ) =>
      let q := (if c%4 = 0 then 3 else if c%4 = 1 then 5 else if c%4 = 2 then 7 else 11 : ℕ) ^ (c/4)
      if q ≤ 2 * (b%q) then b+q-b%q else b) a ≤ n := by
  induction L generalizing a with
  | nil => exact hn
  | cons c L ih =>
    rw [List.foldl_cons]
    apply ih
    exact jump_bound hn (clean (if c%4 = 0 then 3 else if c%4 = 1 then 5 else if c%4 = 2 then 7 else 11 : ℕ) (by split_ifs <;> simp) (c/4))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma first_range {n : ℕ} (hn : 2 ≤ n)
    (clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j) :
    3160 ≤ n := by
  refine le_trans ?_ (jump_chain hn clean [4,5,8,7,6,12,10,16,13,20,14,17,20,15,18,21,16,5])
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma until_64 {n : ℕ} (hn : 3161 ≤ n)
    (clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j) :
    3^64 ≤ n := by
  refine le_trans ?_ (jump_chain hn clean
    [10, 7, 13, 11, 14, 32, 18, 17, 19, 36, 15, 13, 12, 7, 4, 6, 9, 10,
     11, 24, 21, 14, 13, 19, 22, 40, 26, 44, 26, 33, 48, 30, 52, 37, 48, 30,
     56, 34, 41, 31, 30, 33, 23, 52, 38, 45, 31, 52, 30, 48, 27, 56, 38, 68,
     49, 72, 49, 42, 35, 53, 39, 80, 57, 84, 50, 43, 88, 53, 68, 45, 42, 39,
     46, 57, 84, 43, 54, 65, 47, 65, 88, 50, 53, 42, 45, 35, 49, 42, 68, 49,
     84, 43, 92, 58, 100, 65, 92, 54, 61, 43, 80, 57, 96, 58, 104, 62, 108, 62,
     104, 77, 55, 116, 81, 55, 120, 59, 124, 59, 85, 128, 89, 63, 132, 85, 78, 136,
     70, 81, 120, 70, 85, 78, 89, 67, 82, 144, 101, 86, 144, 82, 97, 78, 136, 67,
     152, 71, 86, 148, 71, 90, 109, 160, 109, 94, 113, 79, 168, 98, 172, 98, 83, 102,
     164, 75, 90, 109, 94, 168, 121, 180, 125, 184, 102, 176, 121, 102, 180, 129, 184, 87,
     121, 98, 79, 117, 83, 125, 184, 110, 133, 110, 196, 114, 95, 137, 204, 118, 95, 208,
     99, 212, 122, 145, 216, 103, 220, 103, 153, 224, 103, 204, 118, 204, 95, 200, 91, 192,
     129, 91, 153, 107, 157, 107, 232, 161, 236, 161, 228, 107, 126, 208, 118, 99, 200, 118,
     157, 111, 165, 138, 236, 103, 216, 153, 107, 130, 157, 134, 111, 244, 169, 248, 169, 244,
     115, 252, 119, 146, 256])
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma until_128 {n : ℕ} (hn : 3^64 ≤ n)
    (clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j) :
    3^128 ≤ n := by
  refine le_trans ?_ (jump_chain hn clean
    [177, 260, 150, 264, 150, 260, 146, 119, 181, 268, 185, 272, 181, 260, 127, 189, 158, 127,
     185, 272, 131, 193, 162, 280, 131, 189, 272, 185, 158, 197, 135, 166, 201, 135, 162, 284,
     127, 268, 197, 296, 170, 300, 166, 288, 197, 139, 205, 170, 304, 143, 308, 174, 213, 312,
     147, 217, 182, 320, 221, 324, 186, 225, 186, 308, 147, 316, 221, 324, 182, 221, 155, 229,
     336, 229, 190, 328, 225, 328, 155, 194, 159, 190, 336, 155, 328, 186, 225, 190, 233, 344,
     237, 348, 163, 241, 348, 202, 356, 167, 360, 206, 249, 364, 202, 163, 237, 344, 159, 190,
     340, 194, 159, 348, 171, 253, 206, 167, 202, 245, 167, 372, 210, 171, 257, 376, 253, 210,
     249, 171, 257, 380, 261, 218, 179, 218, 265, 388, 222, 392, 183, 388, 222, 396, 273, 400,
     187, 404, 273, 392, 183, 392, 222, 265, 183, 400, 187, 408, 191, 412, 191, 234, 187, 273,
     416, 238, 420, 289, 424, 242, 412, 234, 191, 404, 281, 416, 199, 420, 195, 412, 289, 242,
     195, 285, 420, 199, 246, 297, 436, 203, 420, 289, 432, 301, 436, 203, 297, 436, 301, 444,
     254, 448, 254, 309, 258, 211, 456, 313, 258, 211, 460, 262, 317, 464, 262, 317, 266, 321,
     464, 219, 468, 215, 262, 460, 325, 476, 211, 452, 258, 309, 211, 313, 219, 270, 468, 250,
     313, 266, 321, 480, 274, 484, 333, 278, 484, 270, 329, 274, 325, 464, 266, 468, 321, 223,
     492, 333, 278, 488, 270, 325, 219, 456, 313, 464, 321, 476, 329, 274, 333, 282, 341, 500,
     341, 286, 504, 235, 508, 290, 512])
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma until_192 {n : ℕ} (hn : 3^128 ≤ n)
    (clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j) :
    3^192 ≤ n := by
  refine le_trans ?_ (jump_chain hn clean
    [290, 239, 294, 353, 520, 357, 524, 298, 353, 239, 512, 349, 508, 294, 520, 361, 524, 298,
     520, 357, 524, 302, 365, 302, 536, 306, 540, 251, 369, 544, 310, 548, 255, 552, 314, 377,
     310, 556, 381, 259, 560, 314, 385, 564, 314, 385, 263, 389, 322, 263, 572, 393, 267, 393,
     572, 389, 560, 381, 556, 377, 259, 560, 385, 568, 326, 397, 330, 267, 326, 564, 318, 259,
     560, 263, 584, 401, 334, 401, 271, 580, 397, 330, 405, 275, 596, 409, 600, 279, 604, 279,
     596, 413, 608, 417, 283, 612, 342, 600, 413, 604, 271, 576, 397, 334, 405, 592, 279, 413,
     608, 421, 350, 417, 342, 596, 405, 588, 271, 401, 338, 279, 612, 421, 620, 425, 354, 620,
     346, 608, 283, 612, 346, 283, 350, 604, 342, 596, 405, 279, 608, 346, 287, 429, 291, 358,
     433, 358, 425, 350, 283, 421, 291, 636, 362, 640, 362, 287, 612, 279, 596, 409, 600, 413,
     346, 421, 616, 350, 421, 620, 425, 354, 437, 362, 644, 299, 648, 445, 652, 445, 303, 449,
     303, 374, 660, 453, 664, 378, 457, 378, 453, 664, 307, 378, 311, 461, 676, 461, 382, 311,
     465, 315, 382, 664, 303, 648, 299, 449, 656, 445, 374, 453, 307, 668, 457, 311, 465, 684,
     469, 688, 319, 692, 394, 696, 323, 700, 398, 481, 704, 323, 394, 319, 390, 692, 390, 315,
     386, 688, 394, 700, 327, 485, 327, 712, 402, 489, 716, 485, 327, 708, 489, 331, 493, 410,
     335, 497, 728, 414, 732, 339, 414, 736, 505, 740, 343, 509, 343, 740, 418, 505, 422, 748,
     513, 752, 513, 426, 756, 430, 760, 521, 764, 434, 525, 355])
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma until_256 {n : ℕ} (hn : 3^192 ≤ n)
    (clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j) :
    3^256 ≤ n := by
  refine le_trans ?_ (jump_chain hn clean
    [521, 430, 517, 347, 513, 756, 351, 434, 525, 438, 529, 776, 359, 533, 776, 525, 764, 521,
     760, 438, 772, 359, 533, 784, 446, 788, 446, 541, 450, 796, 367, 450, 800, 454, 549, 804,
     454, 549, 458, 553, 804, 549, 458, 812, 454, 557, 816, 458, 557, 462, 553, 804, 375, 820,
     466, 824, 565, 828, 383, 557, 375, 553, 458, 812, 462, 832, 565, 466, 812, 379, 824, 470,
     383, 561, 371, 808, 371, 553, 812, 462, 816, 462, 379, 474, 387, 840, 387, 478, 844, 470,
     828, 569, 832, 470, 824, 565, 828, 573, 391, 848, 482, 852, 482, 848, 585, 486, 395, 860,
     589, 395, 832, 383, 462, 549, 804, 371, 553, 816, 462, 812, 561, 466, 828, 470, 569, 478,
     383, 824, 466, 561, 820, 379, 470, 569, 383, 470, 864, 490, 848, 581, 482, 585, 860, 593,
     868, 490, 589, 486, 395, 585, 864, 494, 597, 494, 876, 399, 498, 880, 407, 884, 502, 888,
     502, 411, 506, 609, 884, 601, 498, 593, 864, 399, 490, 880, 502, 896, 613, 892, 415, 900,
     617, 904, 617, 514, 621, 900, 514, 617, 912, 625, 916, 423, 912, 617, 415, 514, 621, 518,
     629, 522, 625, 912, 423, 924, 633, 526, 633, 522, 924, 427, 637, 431, 936, 641, 940, 534,
     944, 534, 435, 645, 948, 538, 439, 948, 431, 645, 435, 944, 645, 435, 534, 948, 653, 542,
     439, 653, 960, 657, 948, 546, 960, 443, 661, 447, 550, 665, 550, 661, 960, 439, 542, 956,
     439, 649, 538, 435, 534, 952, 657, 976, 451, 980, 451, 669, 554, 984, 558, 455, 988, 677,
     992, 677, 459, 681, 558, 988, 455, 673, 566, 1000, 685, 463, 570, 1008, 570, 463, 685, 459,
     550, 972, 558, 988, 562, 992, 681, 1000, 558, 677, 562, 459, 689, 467, 693, 1016, 693, 467,
     574, 697, 471, 1024])
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma until_320 {n : ℕ} (hn : 3^256 ≤ n)
    (clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j) :
    3^320 ≤ n := by
  refine le_trans ?_ (jump_chain hn clean
    [701, 1028, 475, 1032, 586, 1036, 709, 479, 1040, 590, 1044, 582, 467, 1012, 574, 1016, 709, 1036,
     701, 586, 479, 713, 1048, 717, 590, 701, 471, 1032, 705, 475, 1036, 709, 483, 1052, 594, 721,
     487, 721, 598, 725, 602, 491, 729, 1068, 606, 1072, 495, 1076, 737, 1080, 737, 499, 741, 499,
     737, 1072, 606, 491, 1068, 495, 606, 1068, 733, 1088, 745, 1092, 745, 1080, 737, 495, 733, 1072,
     729, 606, 495, 618, 1096, 622, 507, 753, 1104, 626, 757, 511, 626, 757, 630, 761, 511, 1116,
     515, 1120, 511, 622, 749, 503, 745, 614, 499, 1100, 753, 1108, 511, 761, 511, 1100, 622, 757,
     1116, 634, 1124, 638, 1128, 638, 773, 1132, 642, 1136, 777, 523, 1140, 646, 781, 1144, 523, 646,
     781, 527, 785, 527, 1144, 781, 527, 1152, 789, 1156, 789, 654, 531, 1160, 658, 1164, 797, 1168,
     539, 1172, 539, 662, 797, 1164, 539, 666, 805, 1180, 805, 543, 670, 1184, 666, 805, 543, 797,
     535, 785, 1148, 527, 777, 523, 1140, 646, 781, 650, 793, 1164, 662, 801, 1180, 547, 813, 1192,
     674, 1188, 817, 678, 817, 1200, 821, 674, 813, 1184, 547, 674, 1204, 555, 825, 1208, 682, 555,
     825, 1212, 559, 1216, 555, 825, 690, 1220, 563, 837, 694, 1228, 694, 841, 698, 567, 1236, 845,
     698, 841, 1224, 833, 559, 690, 837, 1228, 571, 1236, 849, 1244, 849, 706, 575, 706, 1252, 710,
     1256, 579, 1248, 698, 837, 1232, 845, 702, 861, 714, 579, 1252, 849, 1228, 694, 1224, 686, 833,
     563, 837, 1240, 702, 1236, 698, 1232, 861, 1264, 583, 718, 583, 714, 1264, 714, 869, 718, 587,
     1276, 873, 722, 1280])
  decide +kernel

lemma finite_sieve {n : ℕ} (hn : 3161 ≤ n)
    (clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j) : 3^320 ≤ n := by
  exact (until_320 (until_256 (until_192 (until_128 (until_64 hn clean) clean) clean) clean) clean)

open Finset

lemma clean_block {m : ℕ} (hp : ∀ j : ℕ, 2*(m%3^j) < 3^j) :
    m%81 ∈ ({0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40} : Finset ℕ) := by
  have test : ∀ i ∈ Finset.range 81, (2*(i%3)<3 ∧ 2*(i%9)<9 ∧ 2*(i%27)<27 ∧ 2*i<81) →
      i ∈ ({0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40} : Finset ℕ) := by
    decide +kernel
  apply test _ (Finset.mem_range.mpr (Nat.mod_lt m (by decide)))
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81), Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81),
    Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81)]
  exact ⟨hp 1, hp 2, hp 3, hp 4⟩

lemma usable_box {n q w : ℕ} (hw : 0 < w) (h : 2*(n%q)<q) :
    2*((n/w*w)%q)<q ∨ q < (n/w*w)%q+w := by
  by_contra! e
  have m := Nat.mod_lt n hw
  have rem := Nat.div_add_mod n w
  rw [mul_comm w] at rem
  have l : (n/w*w)%q + n%w < q := by omega
  have f : n%q = (n/w*w)%q+n%w := by
    calc
      n%q = (n/w*w+n%w)%q := by rw [rem]
      _ = _ := by rw [Nat.add_mod, Nat.mod_eq_of_lt (show n%w < q by omega), Nat.mod_eq_of_lt l]
  omega

lemma prefix_ok {n a : ℕ} (clean : ∀ j : ℕ, 2*(n%3^j) < 3^j) (j : ℕ) :
    2*((n/3^a)%3^j) < 3^j := by
  have y := clean (a+j)
  rw [pow_add] at y
  suffices 2 * ((n / 3^a) % 3^j) * 3^a < 3^j * 3^a from Nat.lt_of_mul_lt_mul_right this
  rw [← Nat.mod_mul_right_div_self]
  rw [mul_comm (3^j), mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)) y

lemma leading_one {n a : ℕ} (clean : ∀ j : ℕ, 2*(n%3^j) < 3^j)
    (h : 3^a ≤ n) (t : n < 3^(a+1)) : n / 3^a = 1 := by
  have pos : 0 < 3^a := by positivity
  have lhs : 1 ≤ n / 3^a := (Nat.one_le_div_iff pos).mpr h
  have m := clean (a+1)
  rw [Nat.mod_eq_of_lt t, pow_succ] at m
  have rhs : n / 3^a < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  omega

-- The population inequality holds for any tree with these branching limits.
lemma branching_bound (A B : ℕ → ℕ) (initial : A 0 = 1) (big : ∀ i, B i ≤ 16 * A i)
    (trim : ∀ i, A (i+1) ≤ B i) (d : ℕ) :
    2^d * A d ≤ 2^(3*((range d).filter fun i => 2*A i < B i).card +
      2*((range d).filter fun i => B i < 4*A (i+1)).card) := by
  induction d with
  | zero => simp [initial]
  | succ d ih =>
    have bound : 2 * A (d+1) ≤
        2^(3*(if 2*A d < B d then 1 else 0) + 2*(if B d < 4*A (d+1) then 1 else 0)) * A d := by
      have h := big d
      have k := trim d
      split_ifs <;> norm_num <;> omega
    have add (p : ℕ → Prop) [DecidablePred p] :
        ((range (d+1)).filter p).card =
        ((range d).filter p).card + (if p d then 1 else 0) := by
      rw [range_add_one, filter_insert]
      split <;> simp
    rw [add, add, mul_add, mul_add (2 : ℕ), add_add_add_comm, pow_add, pow_succ, mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ bound) ?_
    rw [mul_left_comm, mul_comm _ (2^d * A d)]
    conv_rhs => rw [pow_add]
    exact Nat.mul_le_mul_right _ ih

-- Embed an actual survivor at every depth, then apply the bound at depth a / 8.
lemma prefix_constraints {n a : ℕ}
    (clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j) (lo : 3^a ≤ n) (hi : n < 3^(a+1)) :
    let ok := fun p w m : ℕ =>
      ∀ j ∈ Finset.range (a+2), 2*((m*w)%p^j) < p^j ∨ p^j < (m*w)%p^j + w
    let grow := fun (i : ℕ) (S : Finset ℕ) =>
      let w := 3^(a - 4*(i+1))
      (S.biUnion fun x =>
        ({0,1,3,4,9,10,12,13,27,28,30,31,36,37,39,40} : Finset ℕ).image
          (fun t => x*81+t)).filter (fun m => ok 5 w m ∧ ok 7 w m)
    let prune := fun (i : ℕ) (S : Finset ℕ) =>
      S.filter (fun m => ok 11 (3^(a - 4*(i+1))) m)
    let tree := fun d => Nat.rec (motive := fun _ => Finset ℕ)
      {1} (fun i S => prune i (grow i S)) d
    (∀ i : ℕ, 4*i ≤ a → (tree i).Nonempty) ∧
    a/8 ≤ 3*((Finset.range (a/8)).filter fun i => 2*(tree i).card < (grow i (tree i)).card).card +
      2*((Finset.range (a/8)).filter fun i => (grow i (tree i)).card < 4*(tree (i+1)).card).card := by
  intro ok grow prune tree
  have h3 := clean 3 (by decide)
  have path (i : ℕ) (h : 4*i ≤ a) : n / 3^(a-4*i) ∈ tree i := by
    induction i with
    | zero =>
      change n / 3^a ∈ ({1} : Finset ℕ)
      exact Finset.mem_singleton.mpr (leading_one h3 lo hi)
    | succ i ih =>
      let t := a-4*(i+1)
      let w := 3^t
      have hw : 0 < w := by unfold w; positivity
      let m := n/w
      have okm (p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) : ok p w m :=
        fun j _ => usable_box hw (clean p hp j)
      change m ∈ prune i (grow i (tree i))
      apply Finset.mem_filter.mpr
      refine ⟨?_, okm 11 (by decide)⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, okm 5 (by decide), okm 7 (by decide)⟩
      have parent : m / 81 = n / 3^(a-4*i) := by
        change n / 3^t / 81 = _
        rw [Nat.div_div_eq_div_mul, show a-4*i = t+4 by unfold t; omega, pow_add]
        rfl
      refine Finset.mem_biUnion.mpr ⟨m / 81, parent.symm ▸ ih (by omega), ?_⟩
      refine Finset.mem_image.mpr ⟨m%81, clean_block (prefix_ok (a:=t) h3), ?_⟩
      rw [mul_comm, Nat.div_add_mod]
  refine ⟨fun i h => ⟨_, path i h⟩, ?_⟩
  have last : 1 ≤ (tree (a/8)).card :=
    Finset.card_pos.mpr ⟨_, path (a/8) (by omega)⟩
  have size (i : ℕ) : (grow i (tree i)).card ≤ 16*(tree i).card := by
    apply le_trans (Finset.card_filter_le _ _)
    rw [mul_comm]
    apply Finset.card_biUnion_le_card_mul
    intro x _
    refine le_trans Finset.card_image_le ?_
    decide
  have trim (i : ℕ) : (tree (i+1)).card ≤ (grow i (tree i)).card :=
    Finset.card_filter_le _ _
  have h := branching_bound (fun i => (tree i).card) (fun i => (grow i (tree i)).card)
    (Finset.card_singleton _) size trim (a/8)
  by_contra! lt
  apply (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge
  exact le_trans (by simpa using Nat.mul_le_mul_left (2^(a/8)) last) h

lemma no_high (growth : H1) (pruning : H2) {n b : ℕ} (hb : 320 ≤ b) (hn : 3^b ≤ n)
    (clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j) : False := by
  let a := Nat.log 3 n
  have ha : 320 ≤ a := hb.trans (Nat.le_log_of_pow_le (by decide) hn)
  have lo : 3^a ≤ n := Nat.pow_log_le_self 3 (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < (3:ℕ)^b) hn))
  have hi : n < 3^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨path, bad⟩ := prefix_constraints clean lo hi
  have hs := path 6 (by omega)
  have h := growth a ha hs
  have g := pruning a ha hs
  omega

theorem main : H1 → H2 → OMA.R_oeis_a196750_R1.H1 := by
  intro growth pruning k hk
  obtain ⟨h3,h5,h7,h11⟩ := hk
  apply finish_odd_cases h3
  let n := k/2
  have clean : ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) → ∀ j : ℕ, 2*(n % p^j) < p^j := by
    intro p h
    rcases h with rfl|rfl|rfl|rfl
    · exact below_half (by decide) (split_swing h3)
    · exact below_half (by decide) (split_swing h5)
    · exact below_half (by decide) (split_swing h7)
    · exact below_half (by decide) (split_swing h11)
  by_cases small : n < 2
  · omega
  have hn := first_range (le_of_not_gt small) clean
  by_cases last : n = 3160
  · exact Or.inr (Or.inr last)
  exact (no_high growth pruning (b := 320) le_rfl (finite_sieve (by omega) clean) clean).elim

end OMA.R_oeis_a196750_R1_H1_R1
