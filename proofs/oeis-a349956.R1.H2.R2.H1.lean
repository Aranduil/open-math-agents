import OMAReductions.R_oeis_a349956_R1_H2_R2

/-!
# Proof of oeis-a349956.R1.H2.R2.H1

Proves that for each `m ∈ {5, 65, 85}` and every integer `n` with `150 < n ≤ 1000000`,
there exist `x y z w : ℕ` with `m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4`.

We construct a kernel-verified bitmask of all sums `x ^ 2 + 2 * y ^ 2 ≤ 1000000` using
balanced binary shift-OR trees of depth 10, then shift-OR by at most 40 verified triples
`(s, z, w)` satisfying `m * s = z ^ 4 + 4 * w ^ 4` for each `m`, and verify that all bits
in `[151, 1000000]` are set.
-/

namespace OMA.P_oeis_a349956_R1_H2_R2_H1

private def capMask : ℕ := (1 <<< 1000001) - 1

private def targetMask : ℕ := (1 <<< 999850) - 1

private def sqMaskPow (lo : ℕ) : ℕ → ℕ
  | 0 => if lo * lo ≤ 1000000 then 1 <<< (lo * lo) else 0
  | d + 1 => sqMaskPow lo d ||| sqMaskPow (lo + 2 ^ d) d

private def formMaskPow (base : ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => if 2 * lo * lo ≤ 1000000 then (base <<< (2 * lo * lo)) &&& capMask else 0
  | d + 1 => formMaskPow base lo d ||| formMaskPow base (lo + 2 ^ d) d

private def checkShifts (m : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (s, z, w) :: rest => (m * s == z ^ 4 + 4 * w ^ 4) && checkShifts m rest

private def coverMask (B : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (s, _, _) :: rest => coverMask B rest ||| ((B <<< s) &&& capMask)

private def shifts5 : List (ℕ × ℕ × ℕ) :=
  [(205, 1, 4), (1, 1, 1), (1088, 4, 6), (4, 2, 1), (272, 6, 2), (4212, 12, 3),
   (22301, 13, 12), (17425, 13, 11), (14144, 16, 6), (493, 7, 2), (7633, 13, 7),
   (55357, 11, 16), (16, 2, 2), (2349, 9, 6), (545, 7, 3), (10960, 14, 8), (13, 1, 2),
   (40817, 21, 7), (4352, 12, 4), (33661, 11, 14), (884, 8, 3), (125, 5, 0), (64, 4, 2),
   (68, 2, 3), (0, 0, 0), (221, 3, 4), (17, 3, 1), (1856, 8, 6), (8989, 13, 8),
   (5917, 13, 4), (16848, 6, 12), (26269, 19, 4), (2401, 7, 7), (24161, 9, 13),
   (122944, 28, 2), (91408, 26, 2), (11972, 6, 11), (29, 3, 2)]

private def shifts65 : List (ℕ × ℕ × ℕ) :=
  [(149, 3, 7), (81, 3, 6), (148, 2, 7), (320, 12, 2), (101, 9, 1), (18497, 33, 8),
   (964, 8, 11), (47888, 42, 4), (20, 6, 1), (2197, 13, 13), (14209, 31, 2),
   (9125, 25, 15), (11972, 4, 21), (4321, 23, 4), (4453, 23, 7), (17476, 28, 19),
   (592, 14, 2), (8181, 27, 3), (8788, 26, 13), (353, 9, 8), (5, 1, 3), (64, 8, 2),
   (4, 4, 1), (16, 2, 4), (373, 11, 7), (1220, 12, 11), (37, 7, 1), (2516, 18, 11),
   (2465, 9, 14), (629, 11, 9), (1377, 9, 12), (55892, 42, 19), (33989, 17, 27),
   (53012, 42, 17), (34709, 19, 27), (6625, 25, 10), (8020, 2, 19), (9077, 27, 11),
   (272, 6, 8)]

private def shifts85 : List (ℕ × ℕ × ℕ) :=
  [(173, 11, 2), (337, 7, 9), (256, 12, 4), (884, 16, 7), (16400, 26, 22),
   (1796, 14, 13), (24797, 23, 26), (1025, 13, 11), (15805, 31, 18), (7184, 26, 14),
   (23393, 37, 13), (29, 7, 2), (3328, 12, 16), (4941, 3, 18), (66673, 31, 33),
   (7232, 28, 2), (1460, 16, 11), (6253, 27, 2), (16, 6, 2), (1, 3, 1), (61, 1, 6),
   (4, 2, 3), (0, 0, 0), (52, 8, 3), (221, 7, 8), (324, 6, 9), (64, 4, 6), (208, 6, 8),
   (365, 11, 8), (3904, 24, 2), (11405, 29, 16), (25009, 1, 27), (5392, 14, 18),
   (26989, 37, 18), (8321, 29, 1), (15616, 4, 24), (14013, 33, 6), (4096, 24, 8),
   (81, 9, 3), (1053, 9, 12)]

private def allCovered : Bool :=
  let S := sqMaskPow 0 10
  let B := formMaskPow S 0 10
  let ok (m : ℕ) (L : List (ℕ × ℕ × ℕ)) : Bool :=
    checkShifts m L &&
    ((((coverMask B L) >>> 151) &&& targetMask) == targetMask)
  ok 5 shifts5 && ok 65 shifts65 && ok 85 shifts85

private theorem allCovered_eq : allCovered = true := by
  decide +kernel

private lemma testBit_one_eq_zero {n : ℕ} (h : (1 : ℕ).testBit n = true) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [Nat.testBit_succ] at h
    simp at h

private lemma sqMaskPow_sound (d lo n : ℕ) (h : (sqMaskPow lo d).testBit n = true) :
    ∃ x : ℕ, x ^ 2 = n := by
  induction d generalizing lo with
  | zero =>
    unfold sqMaskPow at h
    split_ifs at h with hle
    · rw [Nat.testBit_shiftLeft] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hz := testBit_one_eq_zero h.2
      exact ⟨lo, by rw [sq]; omega⟩
    · simp at h
  | succ d ih =>
    unfold sqMaskPow at h
    rw [Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih lo h1
    · exact ih (lo + 2 ^ d) h2

private lemma formMaskPow_sound {base : ℕ} (hbase : ∀ n, base.testBit n = true → ∃ x : ℕ, x ^ 2 = n)
    (d lo n : ℕ) (h : (formMaskPow base lo d).testBit n = true) :
    ∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = n := by
  induction d generalizing lo with
  | zero =>
    unfold formMaskPow at h
    split_ifs at h with hle
    · rw [Nat.testBit_land, Bool.and_eq_true] at h
      have h1 := h.1
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨x, hx⟩ := hbase (n - 2 * lo * lo) h1.2
      exact ⟨x, lo, by rw [hx, sq, ← mul_assoc]; exact Nat.sub_add_cancel h1.1⟩
    · simp at h
  | succ d ih =>
    unfold formMaskPow at h
    rw [Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih lo h1
    · exact ih (lo + 2 ^ d) h2

private lemma coverMask_sound {B m : ℕ}
    (hB : ∀ n, B.testBit n = true → ∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = n)
    (L : List (ℕ × ℕ × ℕ)) (hchk : checkShifts m L = true)
    (n : ℕ) (h : (coverMask B L).testBit n = true) :
    ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  induction L with
  | nil =>
    simp [coverMask] at h
  | cons hd rest ih =>
    rcases hd with ⟨s, z, w⟩
    simp only [checkShifts, Bool.and_eq_true, beq_iff_eq] at hchk
    simp only [coverMask, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih hchk.2 h1
    · rw [Nat.testBit_land, Bool.and_eq_true] at h2
      have h3 := h2.1
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨x, y, hxy⟩ := hB (n - s) h3.2
      refine ⟨x, y, z, w, ?_⟩
      have hadd : n = (n - s) + s := (Nat.sub_add_cancel h3.1).symm
      have hmul : m * n = m * ((n - s) + s) := congrArg (m * ·) hadd
      calc
        m * n = m * ((n - s) + s) := hmul
        _ = m * (n - s) + m * s := Nat.mul_add m (n - s) s
        _ = m * (x ^ 2 + 2 * y ^ 2) + (z ^ 4 + 4 * w ^ 4) := by rw [hxy, hchk.1]
        _ = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by ring

private lemma bit_of_range_mask {C lo len n : ℕ}
    (h : ((C >>> lo) &&& ((1 <<< len) - 1)) = (1 <<< len) - 1)
    (hlo : lo ≤ n) (hhi : n < lo + len) :
    C.testBit n = true := by
  have hlt : n - lo < len := by omega
  have hmask : ((1 <<< len) - 1).testBit (n - lo) = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  have hbit := congrArg (fun x => x.testBit (n - lo)) h
  rw [Nat.testBit_land, hmask, Bool.and_true, Nat.testBit_shiftRight] at hbit
  rw [show lo + (n - lo) = n by omega] at hbit
  exact hbit

private lemma solve_one {B m : ℕ}
    (hB : ∀ n, B.testBit n = true → ∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = n)
    (L : List (ℕ × ℕ × ℕ))
    (hchk : checkShifts m L = true)
    (hcov : (((coverMask B L) >>> 151) &&& targetMask) = targetMask)
    (n : ℕ) (hlo : 150 < n) (hhi : n ≤ 1000000) :
    ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  have hbit : (coverMask B L).testBit n = true :=
    bit_of_range_mask (lo := 151) (len := 999850) hcov (by omega) (by omega)
  exact coverMask_sound hB L hchk n hbit

end OMA.P_oeis_a349956_R1_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a349956_R1_H2_R2.H1 := by
  intro m hm n hlo hhi
  have hall := OMA.P_oeis_a349956_R1_H2_R2_H1.allCovered_eq
  dsimp only [OMA.P_oeis_a349956_R1_H2_R2_H1.allCovered] at hall
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  have hB : ∀ k, (OMA.P_oeis_a349956_R1_H2_R2_H1.formMaskPow
      (OMA.P_oeis_a349956_R1_H2_R2_H1.sqMaskPow 0 10) 0 10).testBit k = true →
      ∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = k :=
    OMA.P_oeis_a349956_R1_H2_R2_H1.formMaskPow_sound
      (OMA.P_oeis_a349956_R1_H2_R2_H1.sqMaskPow_sound 10 0) 10 0
  rcases hm with rfl | rfl | rfl
  · exact OMA.P_oeis_a349956_R1_H2_R2_H1.solve_one hB
      OMA.P_oeis_a349956_R1_H2_R2_H1.shifts5 hall.1.1.1 hall.1.1.2 n hlo hhi
  · exact OMA.P_oeis_a349956_R1_H2_R2_H1.solve_one hB
      OMA.P_oeis_a349956_R1_H2_R2_H1.shifts65 hall.1.2.1 hall.1.2.2 n hlo hhi
  · exact OMA.P_oeis_a349956_R1_H2_R2_H1.solve_one hB
      OMA.P_oeis_a349956_R1_H2_R2_H1.shifts85 hall.2.1 hall.2.2 n hlo hhi
