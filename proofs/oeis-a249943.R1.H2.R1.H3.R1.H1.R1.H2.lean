import OMAReductions.R_oeis_a249943_R1_H2_R1_H3_R1_H1_R1

/-!
Every prime p with 169 < p <= 319 is a Yellowstone term y i with 19 i <= 43 p.
Method: the first 691 Yellowstone terms are listed below and checked in the kernel, step by step, against
`next` (a bitmask of the used terms and a scan of all smaller candidates); then each prime of the band is looked up.
-/

namespace OMA.P_oeis_a249943_ys_h2

open OMA.S_oeis_a249943

/-- Bit `k` of `M` is set exactly when `k` is one of the terms `l`. -/
def Enc (l : List ℕ) (M : ℕ) : Prop := ∀ k, M.testBit k = true ↔ k ∈ l

theorem enc_base : Enc [3, 2, 1] 14 := by
  intro k
  rcases Nat.lt_or_ge k 4 with h | h
  · interval_cases k <;> decide
  · have h16 : (14 : ℕ) < 2 ^ k := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
    rw [Nat.testBit_lt_two_pow h16]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Bool.false_eq_true, false_iff]
    omega

theorem enc_cons {l : List ℕ} {M : ℕ} (h : Enc l M) (m : ℕ) : Enc (m :: l) (M ||| 2 ^ m) := by
  intro k
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, h k, List.mem_cons, decide_eq_true_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

/-- `f k` for every `k` with `lo ≤ k < lo + 2 ^ d` and `k < hi` (blocks at or above `hi` are skipped). -/
noncomputable def allR (f : ℕ → Bool) (hi : ℕ) (d : ℕ) : ℕ → Bool :=
  Nat.rec (fun lo => Nat.ble hi lo || f lo)
    (fun d r lo => Nat.ble hi lo || (r lo && r (lo + 2 ^ d))) d

theorem allR_zero (f : ℕ → Bool) (hi lo : ℕ) : allR f hi 0 lo = (Nat.ble hi lo || f lo) := rfl

theorem allR_succ (f : ℕ → Bool) (hi d lo : ℕ) :
    allR f hi (d + 1) lo = (Nat.ble hi lo || (allR f hi d lo && allR f hi d (lo + 2 ^ d))) := rfl

theorem allR_sound (f : ℕ → Bool) (hi : ℕ) :
    ∀ d lo, allR f hi d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → k < hi → f k = true
  | 0, lo, h, k, h1, h2, h3 => by
    rw [allR_zero, Bool.or_eq_true, Nat.ble_eq] at h
    have hk : k = lo := by rw [pow_zero] at h2; omega
    subst hk
    rcases h with h | h
    · omega
    · exact h
  | d + 1, lo, h, k, h1, h2, h3 => by
    rw [allR_succ, Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, hb⟩
    · omega
    · rcases Nat.lt_or_ge k (lo + 2 ^ d) with hk | hk
      · exact allR_sound f hi d lo ha k h1 hk h3
      · rw [pow_succ] at h2
        exact allR_sound f hi d (lo + 2 ^ d) hb k hk (by omega) h3

/-- `m` is the next term after the terms with mask `M`, newest `a`, before it `b`: it is new, coprime to `a`,
shares a factor with `b`, and every smaller positive number fails one of these. -/
noncomputable def stepOk (a b M m : ℕ) : Bool :=
  Nat.blt 0 m && Nat.blt m 4096 && !M.testBit m && Nat.beq (Nat.gcd m a) 1 && Nat.blt 1 (Nat.gcd m b) &&
    allR (fun k => M.testBit k || !Nat.beq (Nat.gcd k a) 1 || Nat.ble (Nat.gcd k b) 1) m 12 1

theorem stepOk_sound {l : List ℕ} {M m : ℕ} (hM : Enc l M)
    (h : stepOk (l.getD 0 0) (l.getD 1 0) M m = true) : next l = m := by
  unfold stepOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, hm⟩, hu⟩, hga⟩, hgb⟩, hall⟩ := h
  have hmem : m ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.gcd k (l.getD 0 0) = 1 ∧ 1 < Nat.gcd k (l.getD 1 0)} := by
    refine ⟨h0, fun hl => ?_, hga, hgb⟩
    rw [← hM m, hu] at hl
    exact Bool.false_ne_true hl
  unfold next
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨m, hmem⟩
  rintro k ⟨hk0, hkl, hka, hkb⟩
  by_contra hlt
  have h12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  have hk := allR_sound _ m 12 1 hall k hk0 (by omega) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at hk
  rcases hk with (hk | hk) | hk
  · exact hkl ((hM k).1 hk)
  · exact Nat.ne_of_beq_eq_false hk hka
  · omega

/-- Check a run of terms `ms` from the state (newest `a`, before it `b`, mask `M`). -/
noncomputable def chainOk : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | a, b, M, m :: ms => stepOk a b M m && chainOk m a (M ||| 2 ^ m) ms

/-- The state after the terms `ms`. -/
def stF : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ × ℕ
  | a, b, M, [] => (a, b, M)
  | a, _, M, m :: ms => stF m a (M ||| 2 ^ m) ms

theorem chainOk_append : ∀ (xs ys : List ℕ) (a b M : ℕ),
    chainOk a b M (xs ++ ys) =
      (chainOk a b M xs && chainOk (stF a b M xs).1 (stF a b M xs).2.1 (stF a b M xs).2.2 ys)
  | [], ys, a, b, M => by simp [chainOk, stF]
  | m :: xs, ys, a, b, M => by
    simp only [List.cons_append, chainOk, stF, Bool.and_assoc]
    rw [chainOk_append xs ys m a (M ||| 2 ^ m)]

/-- What is known after `j` steps: the terms, their mask, the newest two. -/
def St (j a b M : ℕ) (l : List ℕ) : Prop :=
  terms j = l ∧ Enc l M ∧ l.getD 0 0 = a ∧ l.getD 1 0 = b

theorem chain_sound : ∀ (ms : List ℕ) (j a b M : ℕ) (l : List ℕ), St j a b M l → chainOk a b M ms = true →
    St (j + ms.length) (stF a b M ms).1 (stF a b M ms).2.1 (stF a b M ms).2.2 (ms.reverse ++ l)
  | [], j, a, b, M, l, hs, _ => by simpa [stF] using hs
  | m :: ms, j, a, b, M, l, ⟨ht, hM, ha, hb⟩, h => by
    simp only [chainOk, Bool.and_eq_true] at h
    have hn : next l = m := stepOk_sound hM (by rw [ha, hb]; exact h.1)
    have hs : St (j + 1) m a (M ||| 2 ^ m) (m :: l) :=
      ⟨by show next (terms j) :: terms j = m :: l; rw [ht, hn], enc_cons hM m, rfl, ha⟩
    have := chain_sound ms (j + 1) m a (M ||| 2 ^ m) (m :: l) hs h.2
    simp only [stF, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show j + (ms.length + 1) = j + 1 + ms.length by omega]
    exact this
def c0 : List ℕ := [4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22, 39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40, 69, 50, 23, 48, 115]
def c1 : List ℕ := [52, 75, 46, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105, 37, 70, 111, 76, 117, 80, 123, 86, 41, 43, 82, 129, 88, 135, 92, 125, 78, 145, 84, 155, 94, 165, 47, 90, 329]
def c2 : List ℕ := [96, 203, 100, 147, 104, 141, 98, 153, 106, 171, 53, 102, 265, 108, 185, 112, 195, 116, 143, 114, 121, 118, 187, 59, 110, 177, 122, 159, 61, 120, 427, 124, 183, 128, 189, 130, 201, 136, 67, 126, 335, 132, 205, 134, 215, 138, 235, 142, 225, 71]
def c3 : List ℕ := [140, 213, 146, 207, 73, 144, 365, 148, 219, 152, 231, 158, 209, 79, 154, 237, 160, 243, 164, 249, 170, 83, 150, 581, 156, 217, 162, 245, 166, 255, 172, 221, 168, 169, 174, 247, 176, 273, 178, 259, 89, 182, 267, 184, 261, 188, 279, 190, 291, 196]
def c4 : List ℕ := [97, 180, 679, 186, 287, 192, 301, 194, 315, 202, 275, 101, 198, 505, 204, 295, 206, 285, 103, 200, 309, 208, 297, 212, 253, 210, 299, 214, 325, 107, 220, 321, 218, 303, 109, 216, 545, 222, 305, 224, 345, 226, 327, 113, 228, 565, 232, 339, 230, 333]
def c5 : List ℕ := [236, 351, 238, 363, 244, 319, 234, 341, 240, 403, 242, 377, 246, 455, 248, 343, 250, 357, 254, 289, 127, 272, 381, 256, 369, 260, 387, 262, 375, 131, 252, 655, 258, 355, 264, 395, 266, 405, 268, 385, 274, 371, 137, 280, 411, 278, 393, 139, 270, 973]
def c6 : List ℕ := [276, 413, 282, 469, 284, 399, 286, 323, 288, 361, 290, 437, 292, 391, 294, 425, 296, 415, 298, 435, 149, 300, 1043, 302, 441, 151, 306, 755, 304, 445, 308, 465, 314, 417, 157, 312, 785, 316, 471, 310, 423, 320, 429, 322, 407, 318, 451, 324, 473, 326]
def c7 : List ℕ := [495, 163, 330, 1141, 328, 483, 332, 447, 334, 453, 167, 336, 835, 338, 475, 344, 485, 342, 515, 346, 525, 173, 340, 519, 350, 459, 352, 477, 356, 489, 358, 501, 179, 348, 895, 354, 535, 362, 555, 181, 360, 1267, 366, 497, 368, 511, 370, 539, 372, 517]
def c8 : List ℕ := [364, 561, 376, 493, 378, 527, 380, 629, 382, 481, 191, 390, 1337, 374, 553, 384, 595, 386, 567, 193, 392, 579, 388, 507, 394, 513, 197, 396, 985, 398, 575, 199, 400, 597, 404, 531, 406, 537, 410, 543, 412, 549, 416, 573, 418, 585, 422, 533, 211, 442]
def c9 : List ℕ := [633, 424, 591, 428, 603, 430, 609, 436, 551, 402, 589, 408, 665, 414, 605, 426, 583, 420, 649, 432, 671, 434, 627, 446, 615, 223, 438, 1115, 444, 625, 448, 635, 452, 645, 454, 559, 227, 468, 1135, 456, 685, 458, 675, 229, 440, 687, 460, 639, 464, 621]
def c10 : List ℕ := [466, 529, 233, 506, 699, 470, 651, 472, 623, 450, 637, 474, 611, 462, 689, 476, 715, 478, 663, 239, 480, 1673, 482, 693, 241, 484, 723, 488, 657, 490, 669, 494, 681, 496, 705, 502, 695, 251, 500, 753, 508, 711, 512, 717, 514, 729, 257, 486, 1285, 492]
def c11 : List ℕ := [725, 498, 667, 504, 713, 510, 851, 516, 703, 520, 777, 524, 707, 522, 721, 526, 735, 263, 518, 789, 530, 741, 536, 747, 532, 759, 538, 737, 269, 528, 1345, 534, 745, 542, 765, 271, 540, 1897, 544, 749, 548, 763, 550, 791, 552, 833, 554, 697, 277, 574]
def c12 : List ℕ := [831, 556, 771, 560, 783, 562, 795, 281, 546, 1405, 558, 805, 564, 775, 566, 815, 283, 570, 1981, 568, 819, 578, 767, 576, 793, 580, 871, 582, 845, 584, 825, 586, 781, 293, 572, 879, 590, 801, 592, 807, 596, 813, 598, 837, 602, 843, 604, 849, 608, 861]
def c13 : List ℕ := [610, 779, 588, 817, 594, 731, 600, 799, 606, 893, 612, 931, 614, 847, 307, 616, 921, 620, 867, 622, 855, 311, 618, 1555, 624, 865, 626, 875, 313, 630, 3443, 628, 803, 632, 891, 634, 869, 317, 638, 951, 640]

theorem k0 : chainOk 3 2 14 c0 = true := by decide +kernel
theorem k1 : chainOk (stF 3 2 14 (c0)).1 (stF 3 2 14 (c0)).2.1 (stF 3 2 14 (c0)).2.2 c1 = true := by decide +kernel
theorem k2 : chainOk (stF 3 2 14 (c0 ++ c1)).1 (stF 3 2 14 (c0 ++ c1)).2.1 (stF 3 2 14 (c0 ++ c1)).2.2 c2 = true := by decide +kernel
theorem k3 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2)).1 (stF 3 2 14 (c0 ++ c1 ++ c2)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2)).2.2 c3 = true := by decide +kernel
theorem k4 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3)).1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3)).2.2 c4 = true := by decide +kernel
theorem k5 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4)).1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4)).2.2 c5 = true := by decide +kernel
theorem k6 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5)).1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5)).2.2 c6 = true := by decide +kernel
theorem k7 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6)).1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6)).2.2 c7 = true := by decide +kernel
theorem k8 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7)).1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7)).2.2 c8 = true := by decide +kernel
theorem k9 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8)).1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8)).2.2 c9 = true := by decide +kernel
theorem k10 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9)).1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9)).2.2 c10 = true := by decide +kernel
theorem k11 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10)).1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10)).2.2 c11 = true := by decide +kernel
theorem k12 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11)).1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11)).2.2 c12 = true := by decide +kernel
theorem k13 : chainOk (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12)).1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12)).2.1 (stF 3 2 14 (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12)).2.2 c13 = true := by decide +kernel

def allSteps : List ℕ := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13

theorem chain_all : chainOk 3 2 14 allSteps = true := by
  unfold allSteps
  rw [chainOk_append, k13, Bool.and_true, chainOk_append, k12, Bool.and_true, chainOk_append, k11, Bool.and_true, chainOk_append, k10, Bool.and_true, chainOk_append, k9, Bool.and_true, chainOk_append, k8, Bool.and_true, chainOk_append, k7, Bool.and_true, chainOk_append, k6, Bool.and_true, chainOk_append, k5, Bool.and_true, chainOk_append, k4, Bool.and_true, chainOk_append, k3, Bool.and_true, chainOk_append, k2, Bool.and_true, chainOk_append, k1, Bool.and_true]
  exact k0

theorem allSteps_length : allSteps.length = 691 := by decide +kernel

theorem terms_N : terms 691 = allSteps.reverse ++ [3, 2, 1] := by
  have h := (chain_sound allSteps 0 3 2 14 [3, 2, 1] ⟨rfl, enc_base, rfl, rfl⟩ chain_all).1
  rwa [allSteps_length, Nat.zero_add] at h

theorem terms_length (j : ℕ) : (terms j).length = j + 3 := by
  induction j with
  | zero => rfl
  | succ j ih => show (next (terms j) :: terms j).length = j + 1 + 3; rw [List.length_cons, ih]

theorem terms_rev (j d : ℕ) : ∃ t, (terms (j + d)).reverse = (terms j).reverse ++ t := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [next (terms (j + d))], ?_⟩
    show (next (terms (j + d)) :: terms (j + d)).reverse = _
    rw [List.reverse_cons, ht, List.append_assoc]

theorem y_eq {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 691) : y i = ([1, 2, 3] ++ allSteps).getD (i - 1) 0 := by
  have e : [1, 2, 3] ++ allSteps = (terms 691).reverse := by
    rw [terms_N, List.reverse_append, List.reverse_reverse]; rfl
  obtain ⟨t, ht⟩ := terms_rev i (691 - i)
  rw [Nat.add_sub_cancel' h2] at ht
  unfold y
  rw [if_neg (by omega), e, ht,
    List.getD_append (terms i).reverse t 0 (i - 1) (by rw [List.length_reverse, terms_length]; omega)]

/-- No prime factor up to 17. -/
def rough (p : ℕ) : Bool :=
  p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0 && p % 17 != 0

theorem rough_of_prime {p : ℕ} (hp : p.Prime) (h : 17 < p) : rough p = true := by
  have key : ∀ q, 1 < q → q ≤ 17 → p % q ≠ 0 := fun q h1 h2 h0 => by
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  simp only [rough, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> exact key _ (by norm_num) (by norm_num)

/-- `p` (if rough) sits at index `t + 1 ≤ 691` of the Yellowstone list, with `19 (t + 1) ≤ 43 p`. -/
def goodP (p : ℕ) : Bool :=
  !rough p || (Nat.blt (([1, 2, 3] ++ allSteps).idxOf p) 691 &&
    Nat.beq (([1, 2, 3] ++ allSteps).getD (([1, 2, 3] ++ allSteps).idxOf p) 0) p &&
    Nat.ble (19 * (([1, 2, 3] ++ allSteps).idxOf p + 1)) (43 * p))

theorem targets : allR goodP 320 8 170 = true := by decide +kernel

theorem solve : OMA.R_oeis_a249943_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro p h1 h2 hp
  have h8 : (2 : ℕ) ^ 8 = 256 := by norm_num
  have hg := allR_sound goodP 320 8 170 targets p (by omega) (by omega) (by omega)
  simp only [goodP, rough_of_prime hp (by omega), Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq,
    Nat.beq_eq, Nat.ble_eq] at hg
  obtain ⟨⟨ht, hget⟩, hle⟩ := hg
  refine ⟨([1, 2, 3] ++ allSteps).idxOf p + 1, by omega, hle, ?_⟩
  rw [y_eq (by omega) (by omega), Nat.add_sub_cancel]
  exact hget

end OMA.P_oeis_a249943_ys_h2

theorem OMA.solution : OMA.R_oeis_a249943_R1_H2_R1_H3_R1_H1_R1.H2 := OMA.P_oeis_a249943_ys_h2.solve
