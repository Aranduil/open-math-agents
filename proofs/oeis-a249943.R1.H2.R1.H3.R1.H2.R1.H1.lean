import OMAReductions.R_oeis_a249943_R1_H2_R1_H3_R1_H2_R1

-- Credit: @vavo

-- Greedy checker adapted from para1lel, https://github.com/lefttosolve2/open-math-agents/pull/368835
-- Recomputed prefix and positions through term 1366.
open OMA.S_oeis_a249943

private lemma terms_len (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (next (terms k) :: terms k).length = k + 1 + 3
    simp [ih]

private lemma terms_reverse_getD_add (k d i : ℕ) (hi : i < (terms k).length) :
    (terms (k + d)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : i < (terms (k + d)).reverse.length := by
      rw [List.length_reverse, terms_len]
      rw [terms_len] at hi
      omega
    have hstep : terms (k + (d + 1)) = next (terms (k + d)) :: terms (k + d) := rfl
    rw [hstep, List.reverse_cons]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    exact ih

private def scanWord (a b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | cnt + 1, k, w =>
    (decide (w % 2 = 1) || decide (Nat.gcd k a ≠ 1) || decide (Nat.gcd k b ≤ 1)) &&
    scanWord a b cnt (k + 1) (w / 2)

private lemma scanWord_sound (a b : ℕ) :
    ∀ cnt k w j, scanWord a b cnt k w = true → j < cnt → w.testBit j = false →
      Nat.gcd (k + j) a ≠ 1 ∨ Nat.gcd (k + j) b ≤ 1
  | 0, _, _, _, _, hj, _ => by omega
  | cnt + 1, k, w, 0, h, _, hbit => by
      unfold scanWord at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have hmod : w % 2 = 0 := by
        rw [Nat.testBit_zero] at hbit
        have : w % 2 ≠ 1 := by
          intro h1
          rw [h1] at hbit
          exact Bool.noConfusion hbit
        omega
      rcases h.1 with (h1 | h2) | h3
      · omega
      · exact Or.inl (by simpa using h2)
      · exact Or.inr (by simpa using h3)
  | cnt + 1, k, w, j + 1, h, hj, hbit => by
      unfold scanWord at h
      simp only [Bool.and_eq_true] at h
      have hbit' : (w / 2).testBit j = false := by
        rw [Nat.testBit_div_two]
        exact hbit
      have ih := scanWord_sound a b cnt (k + 1) (w / 2) j h.2 (by omega) hbit'
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih

private def scanBlocks (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | blocks + 1, cnt, k, mask =>
    if cnt ≤ 64 then
      scanWord a b cnt k (mask % 18446744073709551616)
    else
      scanWord a b 64 k (mask % 18446744073709551616) &&
      scanBlocks a b blocks (cnt - 64) (k + 64) (mask / 18446744073709551616)

private lemma scanBlocks_sound (a b : ℕ) :
    ∀ blocks cnt k mask j, cnt ≤ 64 * blocks → scanBlocks a b blocks cnt k mask = true →
      j < cnt → mask.testBit j = false →
      Nat.gcd (k + j) a ≠ 1 ∨ Nat.gcd (k + j) b ≤ 1
  | 0, _, _, _, _, hle, _, hj, _ => by omega
  | blocks + 1, cnt, k, mask, j, hle, h, hj, hbit => by
      unfold scanBlocks at h
      have hpow64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
      by_cases hc : cnt ≤ 64
      · rw [if_pos hc] at h
        have hbit' : (mask % 18446744073709551616).testBit j = false := by
          rw [hpow64, Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
          exact hbit
        exact scanWord_sound a b cnt k _ j h hj hbit'
      · rw [if_neg hc, Bool.and_eq_true] at h
        by_cases hj64 : j < 64
        · have hbit' : (mask % 18446744073709551616).testBit j = false := by
            rw [hpow64, Nat.testBit_mod_two_pow, decide_eq_true hj64, Bool.true_and]
            exact hbit
          exact scanWord_sound a b 64 k _ j h.1 hj64 hbit'
        · have hbit' : (mask / 18446744073709551616).testBit (j - 64) = false := by
            rw [hpow64, Nat.testBit_div_two_pow]
            have : j - 64 + 64 = j := by omega
            rw [this]
            exact hbit
          have ih := scanBlocks_sound a b blocks (cnt - 64) (k + 64) _ (j - 64)
            (by omega) h.2 (by omega) hbit'
          have hadd : k + 64 + (j - 64) = k + j := by omega
          rw [hadd] at ih
          exact ih

private def advLo : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, mask, lo => if mask.testBit lo then advLo fuel mask (lo + 1) else lo

private lemma advLo_sound (l : List ℕ) (mask : ℕ) (hmask : ∀ k, mask.testBit k = true → k ∈ l) :
    ∀ fuel lo, (∀ k, 0 < k → k < lo → k ∈ l) → ∀ k, 0 < k → k < advLo fuel mask lo → k ∈ l
  | 0, _, hlo, k, hk0, hkl => hlo k hk0 hkl
  | fuel + 1, lo, hlo, k, hk0, hkl => by
      unfold advLo at hkl
      by_cases hb : mask.testBit lo = true
      · rw [if_pos hb] at hkl
        refine advLo_sound l mask hmask fuel (lo + 1) ?_ k hk0 hkl
        intro j hj0 hjl
        by_cases hjeq : j = lo
        · subst hjeq; exact hmask j hb
        · exact hlo j hj0 (by omega)
      · rw [if_neg hb] at hkl
        exact hlo k hk0 hkl

private def checkStep (a b mask lo m : ℕ) : Bool :=
  decide (0 < m) && decide (lo ≤ m) && !(mask.testBit m) &&
  decide (Nat.gcd m a = 1) && decide (1 < Nat.gcd m b) &&
  scanBlocks a b ((m - lo) / 64 + 1) (m - lo) lo (mask >>> lo)

private lemma checkStep_sound (l : List ℕ) (a b mask lo m : ℕ)
    (ha : l.getD 0 0 = a) (hb : l.getD 1 0 = b)
    (hmask : ∀ k, mask.testBit k = true ↔ k ∈ l)
    (hlo : ∀ k, 0 < k → k < lo → k ∈ l)
    (hc : checkStep a b mask lo m = true) :
    next l = m ∧
    (∀ k, (mask ||| (1 <<< m)).testBit k = true ↔ k ∈ m :: l) ∧
    (∀ k, 0 < k → k < advLo 32 (mask ||| (1 <<< m)) lo → k ∈ m :: l) := by
  unfold checkStep at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hm0, hlom⟩, hnotmem⟩, hga⟩, hgb⟩, hscan⟩ := hc
  have hm_not : m ∉ l := by
    intro hmem
    have := (hmask m).mpr hmem
    rw [hnotmem] at this
    exact Bool.noConfusion this
  have hmemS : m ∈ {x : ℕ | 0 < x ∧ x ∉ l ∧ Nat.gcd x (l.getD 0 0) = 1 ∧ 1 < Nat.gcd x (l.getD 1 0)} := by
    refine ⟨hm0, hm_not, ?_, ?_⟩
    · rw [ha]; exact hga
    · rw [hb]; exact hgb
  have hnext : next l = m := by
    unfold next
    apply le_antisymm
    · exact Nat.sInf_le hmemS
    · refine le_csInf ⟨m, hmemS⟩ ?_
      intro k hk
      by_contra hlt
      have hkm : k < m := Nat.lt_of_not_ge hlt
      obtain ⟨hk0, hk_not, hkga, hkgb⟩ := hk
      by_cases hkl : k < lo
      · exact hk_not (hlo k hk0 hkl)
      · have hlo_le : lo ≤ k := Nat.le_of_not_lt hkl
        have hbit : (mask >>> lo).testBit (k - lo) = false := by
          rw [Nat.testBit_shiftRight]
          have hadd : lo + (k - lo) = k := by omega
          rw [hadd]
          cases htk : mask.testBit k with
          | false => rfl
          | true => exact absurd ((hmask k).mp htk) hk_not
        have hbad := scanBlocks_sound a b ((m - lo) / 64 + 1) (m - lo) lo (mask >>> lo) (k - lo)
          (by omega) hscan (by omega) hbit
        have hadd : lo + (k - lo) = k := by omega
        rw [hadd] at hbad
        rw [ha] at hkga
        rw [hb] at hkgb
        rcases hbad with h1 | h2
        · exact h1 hkga
        · omega
  have hmask' : ∀ k, (mask ||| (1 <<< m)).testBit k = true ↔ k ∈ m :: l := by
    intro k
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        decide_eq_true_eq, List.mem_cons, hmask k]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h
  have hlo' : ∀ k, 0 < k → k < advLo 32 (mask ||| (1 <<< m)) lo → k ∈ m :: l :=
    advLo_sound (m :: l) (mask ||| (1 <<< m)) (fun k hk => (hmask' k).mp hk) 32 lo
      (fun k hk0 hkl => List.mem_cons_of_mem m (hlo k hk0 hkl))
  exact ⟨hnext, hmask', hlo'⟩

private def runChunk : ℕ → ℕ → ℕ → ℕ → List ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | a, b, mask, lo, [] => some (a, b, mask, lo)
  | a, b, mask, lo, m :: rest =>
    if checkStep a b mask lo m then
      let mask' := mask ||| (1 <<< m)
      runChunk m a mask' (advLo 32 mask' lo) rest
    else none

private lemma runChunk_sound :
    ∀ (steps : List ℕ) (n a b mask lo a' b' mask' lo' : ℕ),
      (terms n).getD 0 0 = a →
      (terms n).getD 1 0 = b →
      (∀ k, mask.testBit k = true ↔ k ∈ terms n) →
      (∀ k, 0 < k → k < lo → k ∈ terms n) →
      runChunk a b mask lo steps = some (a', b', mask', lo') →
      terms (n + steps.length) = steps.reverse ++ terms n ∧
      (terms (n + steps.length)).getD 0 0 = a' ∧
      (terms (n + steps.length)).getD 1 0 = b' ∧
      (∀ k, mask'.testBit k = true ↔ k ∈ terms (n + steps.length)) ∧
      (∀ k, 0 < k → k < lo' → k ∈ terms (n + steps.length))
  | [], n, a, b, mask, lo, a', b', mask', lo', ha, hb, hmask, hlo, hrun => by
      unfold runChunk at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hrun
      exact ⟨by simp, ha, hb, hmask, hlo⟩
  | m :: rest, n, a, b, mask, lo, a', b', mask', lo', ha, hb, hmask, hlo, hrun => by
      unfold runChunk at hrun
      split at hrun
      · rename_i hc
        obtain ⟨hnext, hm1, hl1⟩ := checkStep_sound (terms n) a b mask lo m ha hb hmask hlo hc
        have hsucc : terms (n + 1) = m :: terms n := by
          change next (terms n) :: terms n = m :: terms n
          rw [hnext]
        have ha1 : (terms (n + 1)).getD 0 0 = m := by rw [hsucc]; rfl
        have hb1 : (terms (n + 1)).getD 1 0 = a := by rw [hsucc]; exact ha
        have hmask1 : ∀ k, (mask ||| (1 <<< m)).testBit k = true ↔ k ∈ terms (n + 1) := by
          rw [hsucc]; exact hm1
        have hlo1 : ∀ k, 0 < k → k < advLo 32 (mask ||| (1 <<< m)) lo → k ∈ terms (n + 1) := by
          rw [hsucc]; exact hl1
        have ih := runChunk_sound rest (n + 1) m a (mask ||| (1 <<< m))
          (advLo 32 (mask ||| (1 <<< m)) lo) a' b' mask' lo' ha1 hb1 hmask1 hlo1 hrun
        have hidx : n + (m :: rest).length = n + 1 + rest.length := by simp; omega
        rw [hidx]
        refine ⟨?_, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
        rw [ih.1, hsucc, List.reverse_cons, List.append_assoc]
        rfl
      · cases hrun

private def st0 : ℕ × ℕ × ℕ × ℕ := (3, 2, 0xe, 4)
private def ch0 : List ℕ := [4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22, 39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40, 69, 50, 23, 48, 115, 52, 75, 46, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105, 37, 70, 111, 76, 117, 80, 123, 86, 41, 43, 82, 129, 88, 135, 92, 125, 78, 145, 84, 155, 94, 165, 47, 90, 329]
private def st1 : ℕ × ℕ × ℕ × ℕ := (329, 90, 0x2000000000000000000000000000000000000008022080200a228a88208fdf77d77d7dffffffffffffe, 53)
set_option maxHeartbeats 3000000 in
private lemma okCh0 : runChunk st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 ch0 = some st1 := by decide +kernel
private def ch1 : List ℕ := [96, 203, 100, 147, 104, 141, 98, 153, 106, 171, 53, 102, 265, 108, 185, 112, 195, 116, 143, 114, 121, 118, 187, 59, 110, 177, 122, 159, 61, 120, 427, 124, 183, 128, 189, 130, 201, 136, 67, 126, 335, 132, 205, 134, 215, 138, 235, 142, 225, 71, 140, 213, 146, 207, 73, 144, 365, 148, 219, 152, 231, 158, 209, 79, 154, 237, 160, 243, 164, 249, 170, 83, 150, 581, 156, 217, 162, 245, 166, 255, 172, 221, 168, 169, 174, 247, 176, 273, 178, 259, 89, 182, 267, 184, 261, 188, 279, 190, 291, 196]
private def st2 : ℕ × ℕ × ℕ × ℕ := (196, 291, 0x2000000000000000000000000000000000000008000000000000002000000082000000000800820a2882a828822aa2aa187bc7df77df5ff5f77ffdd75dfffffffffffffffffffffffe, 97)
set_option maxHeartbeats 3000000 in
private lemma okCh1 : runChunk st1.1 st1.2.1 st1.2.2.1 st1.2.2.2 ch1 = some st2 := by decide +kernel
private def ch2 : List ℕ := [97, 180, 679, 186, 287, 192, 301, 194, 315, 202, 275, 101, 198, 505, 204, 295, 206, 285, 103, 200, 309, 208, 297, 212, 253, 210, 299, 214, 325, 107, 220, 321, 218, 303, 109, 216, 545, 222, 305, 224, 345, 226, 327, 113, 228, 565, 232, 339, 230, 333, 236, 351, 238, 363, 244, 319, 234, 341, 240, 403, 242, 377, 246, 455, 248, 343, 250, 357, 254, 289, 127, 272, 381, 256, 369, 260, 387, 262, 375, 131, 252, 655, 258, 355, 264, 395, 266, 405, 268, 385, 274, 371, 137, 280, 411, 278, 393, 139, 270, 973]
private def st3 : ℕ × ℕ × ℕ × ℕ := (973, 270, 0x2000000000000000000000000000000000000000000000000000000000000000000000000080000080000000000000000020002000020000000002000000000000800000080008280a0a228a282882a8a2a28822aa8aa1cf5f7df7fd7dd77ff7ff5d7fd7df77df5ffffffffffffffffffffffffffffffffffffe, 149)
set_option maxHeartbeats 3000000 in
private lemma okCh2 : runChunk st2.1 st2.2.1 st2.2.2.1 st2.2.2.2 ch2 = some st3 := by decide +kernel
private def ch3 : List ℕ := [276, 413, 282, 469, 284, 399, 286, 323, 288, 361, 290, 437, 292, 391, 294, 425, 296, 415, 298, 435, 149, 300, 1043, 302, 441, 151, 306, 755, 304, 445, 308, 465, 314, 417, 157, 312, 785, 316, 471, 310, 423, 320, 429, 322, 407, 318, 451, 324, 473, 326, 495, 163, 330, 1141, 328, 483, 332, 447, 334, 453, 167, 336, 835, 338, 475, 344, 485, 342, 515, 346, 525, 173, 340, 519, 350, 459, 352, 477, 356, 489, 358, 501, 179, 348, 895, 354, 535, 362, 555, 181, 360, 1267, 366, 497, 368, 511, 370, 539, 372, 517]
private def st4 : ℕ × ℕ × ℕ × ℕ := (517, 372, 0x8000000000000000000000000000000200000000000000000000000080000000000000000200000000000000000008000000000000008000000000002000000080000000000000000008000008000000000000000002000200802088020a8822282282aa208a8a2282a82a8a88a8a229f6f7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7ffffffffffffffffffffffffffffffffffffffffffffffe, 191)
set_option maxHeartbeats 3000000 in
private lemma okCh3 : runChunk st3.1 st3.2.1 st3.2.2.1 st3.2.2.2 ch3 = some st4 := by decide +kernel
private def ch4 : List ℕ := [364, 561, 376, 493, 378, 527, 380, 629, 382, 481, 191, 390, 1337, 374, 553, 384, 595, 386, 567, 193, 392, 579, 388, 507, 394, 513, 197, 396, 985, 398, 575, 199, 400, 597, 404, 531, 406, 537, 410, 543, 412, 549, 416, 573, 418, 585, 422, 533, 211, 442, 633, 424, 591, 428, 603, 430, 609, 436, 551, 402, 589, 408, 665, 414, 605, 426, 583, 420, 649, 432, 671, 434, 627, 446, 615, 223, 438, 1115, 444, 625, 448, 635, 452, 645, 454, 559, 227, 468, 1135, 456, 685, 458, 675, 229, 440, 687, 460, 639, 464, 621]
private def st5 : ℕ × ℕ × ℕ × ℕ := (621, 464, 0x2000000000000000008000000000000000000000000000000208000080000000000000000080000000000000200200000000000000000008000000000000008000000000002000000080000000000000000a088820082208a2a20822828a2a8a0a28aa28aa8a0aa8a22a22a2ab31df9f77d7fd7fdfddfdf77df7f7dd7fdf7ffdd77ffdff5df5f7df7fd7dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 233)
set_option maxHeartbeats 3000000 in
private lemma okCh4 : runChunk st4.1 st4.2.1 st4.2.2.1 st4.2.2.2 ch4 = some st5 := by decide +kernel
private def ch5 : List ℕ := [466, 529, 233, 506, 699, 470, 651, 472, 623, 450, 637, 474, 611, 462, 689, 476, 715, 478, 663, 239, 480, 1673, 482, 693, 241, 484, 723, 488, 657, 490, 669, 494, 681, 496, 705, 502, 695, 251, 500, 753, 508, 711, 512, 717, 514, 729, 257, 486, 1285, 492, 725, 498, 667, 504, 713, 510, 851, 516, 703, 520, 777, 524, 707, 522, 721, 526, 735, 263, 518, 789, 530, 741, 536, 747, 532, 759, 538, 737, 269, 528, 1345, 534, 745, 542, 765, 271, 540, 1897, 544, 749, 548, 763, 550, 791, 552, 833, 554, 697, 277, 574]
private def st6 : ℕ × ℕ × ℕ × ℕ := (574, 277, 0x20000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000020200000000000020000800000000000000000000000000000020800008000000000000000008000000000000020020000000000000000000800000000008000a0000000000a20200288a2a22822a2a8a8aa2a288aa828a20aa2aa08a2828a2a8e0a28ff3dffff5ffdf77f77f7ff75dfdf77d7fd7fdfddfdf77df7f7dd7fdf7ffdd77ffdff5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 281)
set_option maxHeartbeats 3000000 in
private lemma okCh5 : runChunk st5.1 st5.2.1 st5.2.2.1 st5.2.2.2 ch5 = some st6 := by decide +kernel
private def ch6 : List ℕ := [831, 556, 771, 560, 783, 562, 795, 281, 546, 1405, 558, 805, 564, 775, 566, 815, 283, 570, 1981, 568, 819, 578, 767, 576, 793, 580, 871, 582, 845, 584, 825, 586, 781, 293, 572, 879, 590, 801, 592, 807, 596, 813, 598, 837, 602, 843, 604, 849, 608, 861, 610, 779, 588, 817, 594, 731, 600, 799, 606, 893, 612, 931, 614, 847, 307, 616, 921, 620, 867, 622, 855, 311, 618, 1555, 624, 865, 626, 875, 313, 630, 3443, 628, 803, 632, 891, 634, 869, 317, 638, 951, 640, 873, 644, 885, 646, 897, 652, 903, 650, 889]
private def st7 : ℕ × ℕ × ℕ × ℕ := (889, 650, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000020000000000000000000000000000000000000000000000000000000200000000000000000000000000000800000000000000000000000000000000000020000000000000020200000000000020000800000000000000000000000000000020800008000000000000000008000000000000020020000080000802000082aa208aaa208aa82a820aa0aa8aa2aa88a88a2a228a2a2a8a8aa2a288aa829e71ef7ff5df7d7df7fdf5f7dff7dffff5ffdf77f77f7ff75dfdf77d7fd7fdfddfdf77df7f7dd7fdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 331)
set_option maxHeartbeats 3000000 in
private lemma okCh6 : runChunk st6.1 st6.2.1 st6.2.2.1 st6.2.2.2 ch6 = some st7 := by decide +kernel
private def ch7 : List ℕ := [636, 917, 642, 959, 648, 1001, 654, 913, 656, 935, 658, 901, 660, 1003, 662, 969, 331, 666, 1655, 664, 905, 668, 915, 674, 909, 337, 672, 1685, 676, 925, 678, 955, 682, 945, 688, 927, 670, 933, 680, 939, 686, 957, 692, 841, 684, 899, 690, 961, 694, 1023, 347, 696, 1735, 698, 965, 349, 700, 1047, 704, 963, 706, 975, 353, 702, 1765, 708, 995, 712, 1005, 716, 981, 710, 987, 718, 993, 359, 714, 1795, 722, 1015, 724, 1025, 726, 943, 720, 989, 728, 1035, 734, 999, 367, 732, 1835, 736, 1045, 738, 979, 730, 1067, 740]
private def st8 : ℕ × ℕ × ℕ × ℕ := (740, 1067, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000200000000000000080000000008000000200000008000000000002002000080000000000000000000000008000000000000000000000000000000000000200000000000000202000000000000200008000000000000000000000000000000208000080000000000080000a8080280802a8a2a28a22aa88288a8a22a22aaaa208aaa208aaa2a820aa0aa8aa2aa88a88a2a37df7f7fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dff7dffff5ffdf77f77f7ff75dfdf77d7fd7fdfddfdf77dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 373)
set_option maxHeartbeats 3000000 in
private lemma okCh7 : runChunk st7.1 st7.2.1 st7.2.2.1 st7.2.2.2 ch7 = some st8 := by decide +kernel
private def ch8 : List ℕ := [1089, 742, 1011, 746, 1017, 373, 744, 1865, 748, 1055, 752, 1065, 754, 1029, 758, 1041, 379, 750, 2653, 760, 1057, 762, 1085, 764, 1071, 766, 1037, 383, 782, 1149, 770, 1053, 772, 923, 756, 949, 768, 1027, 774, 1079, 776, 1105, 778, 1075, 389, 780, 2723, 786, 1099, 788, 1113, 790, 1007, 784, 1083, 794, 1059, 397, 792, 1985, 796, 1095, 802, 1077, 401, 798, 2005, 804, 1145, 806, 1125, 808, 1101, 800, 1107, 812, 1119, 814, 1131, 818, 1073, 409, 870, 2863, 810, 1127, 816, 1081, 820, 1173, 824, 1137, 826, 1143, 830, 1161, 832, 1155, 838, 1111]
private def st9 : ℕ × ℕ × ℕ × ℕ := (1111, 838, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000080000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200002200000000000000000000200000002000000080000000008000000200000008000000000002002000080000000000000000000000008000000000000000000000000000000000000200000000000000202000000000000200008000000000000000000000020020822a288a08a8a28822aaa8a0aa0aa282a8288aa8a2a28a22aa8a288a8aa2a22aaaa208aea208aaa6bc71ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dff7dffff5ffdf77f77f7ff75dfdf77d7fd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 419)
set_option maxHeartbeats 3000000 in
private lemma okCh8 : runChunk st8.1 st8.2.1 st8.2.2.1 st8.2.2.2 ch8 = some st9 := by decide +kernel
private def ch9 : List ℕ := [419, 836, 1257, 842, 1167, 421, 822, 2105, 828, 1165, 834, 1175, 844, 1185, 848, 1179, 850, 1191, 854, 1203, 856, 1197, 860, 1121, 840, 1159, 846, 1235, 852, 1157, 862, 1183, 431, 858, 2155, 864, 1195, 866, 1205, 433, 880, 1299, 868, 1215, 872, 1209, 874, 1147, 876, 1271, 878, 1189, 439, 902, 1317, 884, 1221, 886, 1133, 443, 924, 2215, 882, 1255, 888, 1225, 892, 1169, 890, 1211, 894, 1253, 898, 1239, 449, 896, 1347, 904, 1227, 908, 1233, 910, 1251, 914, 1245, 457, 900, 3199, 906, 1295, 912, 1265, 916, 1177, 918, 1199, 920, 1243, 922, 1287]
private def st10 : ℕ × ℕ × ℕ × ℕ := (1287, 922, 0x80000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000080000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000008000000000002000000000000000000000000200002200000000000000000000200000002000000080000000008000000200000008000000000002002000080000000000000000000000008000000000000000000000000000000000000200000000000000a02000020000880a0008a02a8288a0a208a28a8a28aa2a2a82aa2a8a28a8a28822aaa8a0aa0aa282a8288aa8a2a28a22aa8a288a8bf7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dff7dffff5ffdf77f77f7ff75ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 461)
set_option maxHeartbeats 3000000 in
private lemma okCh9 : runChunk st9.1 st9.2.1 st9.2.2.1 st9.2.2.2 ch9 = some st10 := by decide +kernel
private def ch10 : List ℕ := [461, 930, 3227, 926, 1281, 463, 936, 2315, 928, 1275, 932, 1139, 934, 1207, 467, 952, 1401, 938, 1263, 940, 1293, 944, 1269, 946, 1305, 956, 1247, 942, 1333, 948, 1457, 950, 1363, 954, 1421, 958, 1309, 479, 966, 2395, 962, 1315, 964, 1325, 968, 1219, 960, 1357, 970, 1311, 974, 1273, 487, 988, 1461, 976, 1323, 982, 1329, 491, 972, 2455, 978, 1355, 984, 1375, 986, 1331, 980, 1353, 992, 1335, 994, 1341, 998, 1359, 499, 990, 3493, 996, 1351, 1000, 1379, 1002, 1393, 1004, 1365, 1006, 1261, 503, 1014, 2515, 1008, 1385, 1012, 1395, 1016, 1371, 1010, 1377]
private def st11 : ℕ × ℕ × ℕ × ℕ := (1377, 1010, 0x200000000000080000000000000000000000000000000000000000000000000000080000008000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000080000000000000000200000000000000000000000000000000008000000000000008000000000000008000000000000000000080000000000000000000000008000000000000008000000000002000000000000000000000000200002200000000000000000000200000002000000080000000008000000200000008000000000002002000080000000000000000000000008000000000000000000000022000000002000220a020a8828aa8a22aa2828a208a0a20aaaa2a8a88a0a288aa8a8a28aa2a2a82aaaa8a28a8a28822aaa8a0aa0aa282a83ddffdf7f7df77ffdf7ddfdff7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dff7dffff5ffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 509)
set_option maxHeartbeats 3000000 in
private lemma okCh10 : runChunk st10.1 st10.2.1 st10.2.2.1 st10.2.2.2 ch10 = some st11 := by decide +kernel
private def ch11 : List ℕ := [1018, 1241, 509, 1020, 3563, 1024, 1407, 1028, 1383, 1022, 1389, 1030, 1413, 1034, 1425, 1036, 1349, 1032, 1387, 1038, 1463, 1040, 1397, 1026, 1441, 1042, 1419, 521, 1044, 2605, 1046, 1415, 523, 1050, 5753, 1048, 1485, 1052, 1431, 1054, 1437, 1058, 1443, 1060, 1313, 1056, 1339, 1062, 1391, 1064, 1417, 1068, 1469, 1070, 1521, 1072, 1449, 1066, 1403, 1074, 1495, 1076, 1435, 1082, 1445, 541, 1080, 3787, 1084, 1477, 1086, 1505, 1088, 1455, 1078, 1465, 1092, 1475, 1094, 1515, 547, 1090, 1641, 1096, 1467, 1100, 1473, 1102, 1491, 1108, 1479, 1106, 1411, 1098, 1343, 1104, 1501, 1110, 1577, 1112]
private def st12 : ℕ × ℕ × ℕ × ℕ := (1112, 1577, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000000200000000000080000000000000000000000000000000000000000000000000000080000008000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000080000000000000000200000000000200000000000000000000008000000000000008000000000000008000000000000000000080000000000000000000000008000000000000008000000000002000000000000000000000000200002200000000000000000000200000002000000080000000008000000200000008000000000002002000080020000000000000002000008000000020802208820aa2aa2822a28822aa8aa2aaa8a8828aaaaaaaa282aa208a0a20aaaa2a8aa8a0a288aa8a8a28aa2a2a82aaaa8a28bdf7dd77fffdf5ff5ff7d7fd7ddffdf7f7df77ffdf7ddfdff7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 557)
set_option maxHeartbeats 3000000 in
private lemma okCh11 : runChunk st11.1 st11.2.1 st11.2.2.1 st11.2.2.2 ch11 = some st12 := by decide +kernel
private def ch12 : List ℕ := [1539, 1114, 1497, 557, 1116, 2785, 1118, 1525, 1122, 1535, 1124, 1545, 1126, 1503, 563, 1128, 2815, 1132, 1565, 1134, 1585, 1136, 1575, 1138, 1509, 569, 1140, 3983, 1130, 1519, 1142, 1533, 571, 1120, 1713, 1144, 1527, 1148, 1551, 1150, 1507, 1146, 1529, 1152, 1573, 1154, 1547, 577, 1156, 1731, 1160, 1557, 1162, 1563, 1166, 1569, 1168, 1581, 1172, 1513, 1158, 1615, 1164, 1595, 1174, 1537, 587, 1218, 2935, 1176, 1625, 1178, 1599, 1180, 1517, 1170, 1369, 1182, 1591, 1186, 1665, 593, 1184, 1779, 1190, 1587, 1192, 1541, 1188, 1633, 1194, 1679, 1198, 1725, 599, 1196, 1797, 1202, 1593, 601]
private def st13 : ℕ × ℕ × ℕ × ℕ := (601, 1593, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000800000000000000002000000000000800000000000000000000000000000000000000000000000000000800000080000000000000000000000000000000000000000000000000000000000000000080000000000000000080000000000080000002000000000000000800000000000000002000000000002000000000000000000000080000000000000080000000000000080000000000000000000800000000000000000000000080000000000000080000000000020000000000000000000000002000022000000000000000000002000000020000000800000000280008002000000088200200000020820200800202020080008a8a22a228288a2aa2a2aa2aa28820aa2aa2822a28822aa8aa2aaa8a8a28aaaaaaaa282aa208a0a20aaaa2a8aa8a0a2c8aacfdf7dff7f7fd7ffffdf7dfdf7dd77fffdf5ff5ff7d7fd7ddffdf7f7df77ffdf7ddfdff7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75ff7ff5df7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 607)
set_option maxHeartbeats 3000000 in
private lemma okCh12 : runChunk st12.1 st12.2.1 st12.2.2.1 st12.2.2.2 ch12 = some st13 := by decide +kernel
private def ch13 : List ℕ := [1200, 4207, 1206, 1561, 1208, 1589, 1210, 1603, 1212, 1631, 1214, 1617, 607, 1204, 1821, 1216, 1605, 1222, 1611, 1220, 1623, 1226, 1629, 613, 1224, 3065, 1228, 1635, 1232, 1647, 1234, 1653, 617, 1230, 4319, 1236, 1645, 1238, 1659, 619, 1242, 3095, 1244, 1675, 1246, 1695, 1252, 1671, 1240, 1677, 1250, 1651, 1254, 1703, 1256, 1729, 1258, 1687, 1248, 1715, 1262, 1701, 631]
private def st14 : ℕ × ℕ × ℕ × ℕ := (631, 1701, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000000200000000000080000000000000000000000000000000000000000000000000000080000008000000000000000000000000080000002000000000000000000000000000000008000000000000000008000000000008000000200000000000000080000000000000000200000000000200000000000000000000008000000000000008000000000000008000000000000000000080000000000000000000000008000000000000008000000000002000000000000000000000000200002200000000000000000000200000002000000080020000028000800200000008a200a00a080a0aa8208a8a20aa28288288aaa22a22a288a2aa2a2aa2aa28820aa2aa2822a28822aa8aa2aaa8a8a28aaaaaaaa282aa208a0a20aaae7fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7dfdf7dd77fffdf5ff5ff7d7fd7ddffdf7f7df77ffdf7ddfdff7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 641)
set_option maxHeartbeats 3000000 in
private lemma okCh13 : runChunk st13.1 st13.2.1 st13.2.2.1 st13.2.2.2 ch13 = some st14 := by decide +kernel
private def traceFwd : List ℕ := [1, 2, 3] ++ ch0 ++ ch1 ++ ch2 ++ ch3 ++ ch4 ++ ch5 ++ ch6 ++ ch7 ++ ch8 ++ ch9 ++ ch10 ++ ch11 ++ ch12 ++ ch13
set_option maxHeartbeats 3000000 in
private lemma terms1363_rev : (terms 1363).reverse = traceFwd := by
  have hmask0 : ∀ k, (14 : ℕ).testBit k = true ↔ k ∈ terms 0 := by
    intro k
    change (14 : ℕ).testBit k = true ↔ k ∈ ([3, 2, 1] : List ℕ)
    by_cases hk : k < 4
    · interval_cases k <;> decide
    · have hfalse : (14 : ℕ).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : (14 : ℕ) < 2 ^ 4)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hfalse]
      simp only [Bool.false_eq_true, false_iff, List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hlo0 : ∀ k, 0 < k → k < 4 → k ∈ terms 0 := by
    intro k hk0 hk4
    change k ∈ ([3, 2, 1] : List ℕ)
    interval_cases k <;> decide
  have r0 := runChunk_sound ch0 0 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 st1.1 st1.2.1 st1.2.2.1 st1.2.2.2 rfl rfl hmask0 hlo0 okCh0
  have r1 := runChunk_sound ch1 100 st1.1 st1.2.1 st1.2.2.1 st1.2.2.2 st2.1 st2.2.1 st2.2.2.1 st2.2.2.2 r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2 okCh1
  have r2 := runChunk_sound ch2 200 st2.1 st2.2.1 st2.2.2.1 st2.2.2.2 st3.1 st3.2.1 st3.2.2.1 st3.2.2.2 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2 okCh2
  have r3 := runChunk_sound ch3 300 st3.1 st3.2.1 st3.2.2.1 st3.2.2.2 st4.1 st4.2.1 st4.2.2.1 st4.2.2.2 r2.2.1 r2.2.2.1 r2.2.2.2.1 r2.2.2.2.2 okCh3
  have r4 := runChunk_sound ch4 400 st4.1 st4.2.1 st4.2.2.1 st4.2.2.2 st5.1 st5.2.1 st5.2.2.1 st5.2.2.2 r3.2.1 r3.2.2.1 r3.2.2.2.1 r3.2.2.2.2 okCh4
  have r5 := runChunk_sound ch5 500 st5.1 st5.2.1 st5.2.2.1 st5.2.2.2 st6.1 st6.2.1 st6.2.2.1 st6.2.2.2 r4.2.1 r4.2.2.1 r4.2.2.2.1 r4.2.2.2.2 okCh5
  have r6 := runChunk_sound ch6 600 st6.1 st6.2.1 st6.2.2.1 st6.2.2.2 st7.1 st7.2.1 st7.2.2.1 st7.2.2.2 r5.2.1 r5.2.2.1 r5.2.2.2.1 r5.2.2.2.2 okCh6
  have r7 := runChunk_sound ch7 700 st7.1 st7.2.1 st7.2.2.1 st7.2.2.2 st8.1 st8.2.1 st8.2.2.1 st8.2.2.2 r6.2.1 r6.2.2.1 r6.2.2.2.1 r6.2.2.2.2 okCh7
  have r8 := runChunk_sound ch8 800 st8.1 st8.2.1 st8.2.2.1 st8.2.2.2 st9.1 st9.2.1 st9.2.2.1 st9.2.2.2 r7.2.1 r7.2.2.1 r7.2.2.2.1 r7.2.2.2.2 okCh8
  have r9 := runChunk_sound ch9 900 st9.1 st9.2.1 st9.2.2.1 st9.2.2.2 st10.1 st10.2.1 st10.2.2.1 st10.2.2.2 r8.2.1 r8.2.2.1 r8.2.2.2.1 r8.2.2.2.2 okCh9
  have r10 := runChunk_sound ch10 1000 st10.1 st10.2.1 st10.2.2.1 st10.2.2.2 st11.1 st11.2.1 st11.2.2.1 st11.2.2.2 r9.2.1 r9.2.2.1 r9.2.2.2.1 r9.2.2.2.2 okCh10
  have r11 := runChunk_sound ch11 1100 st11.1 st11.2.1 st11.2.2.1 st11.2.2.2 st12.1 st12.2.1 st12.2.2.1 st12.2.2.2 r10.2.1 r10.2.2.1 r10.2.2.2.1 r10.2.2.2.2 okCh11
  have r12 := runChunk_sound ch12 1200 st12.1 st12.2.1 st12.2.2.1 st12.2.2.2 st13.1 st13.2.1 st13.2.2.1 st13.2.2.2 r11.2.1 r11.2.2.1 r11.2.2.2.1 r11.2.2.2.2 okCh12
  have r13 := runChunk_sound ch13 1300 st13.1 st13.2.1 st13.2.2.1 st13.2.2.2 st14.1 st14.2.1 st14.2.2.1 st14.2.2.2 r12.2.1 r12.2.2.1 r12.2.2.2.1 r12.2.2.2.2 okCh13
  have h13 : terms 1363 = ch13.reverse ++ terms 1300 := r13.1
  have h12 : terms 1300 = ch12.reverse ++ terms 1200 := r12.1
  have h11 : terms 1200 = ch11.reverse ++ terms 1100 := r11.1
  have h10 : terms 1100 = ch10.reverse ++ terms 1000 := r10.1
  have h9 : terms 1000 = ch9.reverse ++ terms 900 := r9.1
  have h8 : terms 900 = ch8.reverse ++ terms 800 := r8.1
  have h7 : terms 800 = ch7.reverse ++ terms 700 := r7.1
  have h6 : terms 700 = ch6.reverse ++ terms 600 := r6.1
  have h5 : terms 600 = ch5.reverse ++ terms 500 := r5.1
  have h4 : terms 500 = ch4.reverse ++ terms 400 := r4.1
  have h3 : terms 400 = ch3.reverse ++ terms 300 := r3.1
  have h2 : terms 300 = ch2.reverse ++ terms 200 := r2.1
  have h1 : terms 200 = ch1.reverse ++ terms 100 := r1.1
  have h0 : terms 100 = ch0.reverse ++ terms 0 := r0.1
  rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  unfold traceFwd
  simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]
  rfl

private lemma y_eq_traceGet (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 1366) :
    y i = traceFwd.getD (i - 1) 0 := by
  unfold y
  rw [if_neg (by omega)]
  by_cases h1363 : i ≤ 1363
  · have hadd : 1363 = i + (1363 - i) := by omega
    have hlt : i - 1 < (terms i).length := by rw [terms_len]; omega
    have hpre := terms_reverse_getD_add i (1363 - i) (i - 1) hlt
    rw [← hadd, terms1363_rev] at hpre
    exact hpre.symm
  · have hadd : i = 1363 + (i - 1363) := by omega
    have hlt : i - 1 < (terms 1363).length := by rw [terms_len]; omega
    have hpre := terms_reverse_getD_add 1363 (i - 1363) (i - 1) hlt
    rw [← hadd] at hpre
    rw [hpre, terms1363_rev]
private def pos (p : ℕ) : ℕ := (0xaac000000000000000000000000000000a7e0029c0000000029780000000000000a48000000000000028b800a240000000000000282800000000000009ec000000000000000000000000271800000000000009a80026680000000000000984000000000000025b80000000000000000000000009400000000000000248800000000000000000000000000000000000000000000008e0002358000000000000000000000000000002290000000000000088a00000000870000000000000000000084e0000000084000000000000000000008220000000000000000000000000000007f4000000007e2001f6000000001ee80000000000000000001e9000000000000007860000000077800000000000001d78007500000000000000000000000001c68007100000000000000000000000001ba80000000000000000001b2000000001ae80000000000000000001a80000000000000067e000000006680000000000000194800000000000006340000000000000000000616000000000000017f0000000017b8005e400000000000000000000000016c800000000000005a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (11*p)) % 2048

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem verified : ∀ p ∈ List.range' 320 319, p.Prime →
    1 ≤ pos p ∧ pos p ≤ 1366 ∧ 19 * pos p ≤ 43 * p ∧ traceFwd.getD (pos p - 1) 0 = p := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a249943_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro p lo hi hp
  obtain ⟨h1, h2, h3, h4⟩ := verified p (List.mem_range'_1.mpr (by omega)) hp
  exact ⟨pos p, h1, h3, (y_eq_traceGet _ h1 h2).trans h4⟩
