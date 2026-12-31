import OMAReductions.R_oeis_a373443_R3_H2_R1_H1_R1_H2_R1

-- Step oeis-a373443.R3.H2.R1.H1.R1.H2.R1.H1
-- Credit: @BAIPIAOKER
-- Source: https://oeis.org/A373443
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/774cab646f1874115f2cf1a914c0226b41feda96/reductions/oeis-a373443.R3.H2.R1.H1.R1.H2.R1.lean
-- Source: https://github.com/openai/math/blob/0364b3e06d1c/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L228-L245

/-!
# A simultaneous product cover in the first fixed binary band

Use the binary residue y from the upstream reduction and set j = y + 4096*i.
The change in the hexagonal number is 4096 times offsets y i. For i < 32
the offset is strictly below the whole v window. A divisor b from 46 to
8192 of the positive difference v - offsets y i gives both factor bounds.

We certify a stronger rectangle, common to all y. Think of the v positions
as labels of a diagonal tensor, with one leg per i. Each leg keeps the
failures for its own translated product set. The common support counts
the surviving labels (the diagonal case of the spectral functional in
Arithmetic tensor geometry, Theorem 1.1). We check directly that it is empty
by taking the union of the complementary bit sets. Thus no spectral
theorem or external computation is needed as a Lean assumption.

All rows share a single union of binary repunits, one per chosen divisor.
The factors list only needs to be sufficient. The kernel checks the range
of every entry and the coverage of every bit.
-/

namespace HexRows

def stride (b : ℕ) : ℕ :=
  ((1 <<< (b * (16777216 / b + 1))) - 1) / ((1 <<< b) - 1)

def factors : List ℕ :=
  [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60,
   61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75,
   76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90,
   91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119,
   121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 143, 145, 149, 151, 155,
   157, 161, 163, 167, 169, 173, 175, 179, 181, 185, 187, 191, 193, 197, 199,
   203, 205, 209, 211, 215, 217, 221, 223, 227, 229, 233, 239, 241, 247, 251,
   253, 257, 259, 263, 269, 271, 277, 281, 283, 287, 289, 293, 299, 301, 307,
   311, 313, 317, 319, 323, 331, 337, 341, 347, 349, 353, 359, 361, 367, 373,
   377, 379, 383, 389, 391, 397, 401, 403, 407, 409, 419, 421, 431, 433, 437,
   439, 443, 449, 451, 457, 461, 463, 467, 473, 479, 481, 487, 491, 493, 499,
   503, 701]

def combine : List ℕ → ℕ
  | [] => 0
  | b :: bs => stride b ||| combine bs

def offsets (y i : ℕ) : ℕ := i * (8192*i + 4*y - 1)

def rows (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (combine factors >>> (8380416 - offsets y i)) ||| rows y i

def full (y : ℕ) : Bool := (rows y 32 &&& ((1 <<< 8396801) - 1)) == ((1 <<< 8396801) - 1)

def pass (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => full (start+k) && pass start k

/-- The binary repunit with spacing b, using one exact division. -/
def rep (b n : ℕ) : ℕ := (2 ^ (b*n) - 1) / (2^b - 1)

lemma rep_succ {b : ℕ} (hb : 0 < b) (n : ℕ) :
    rep b (n+1) = 1 + 2^b * rep b n := by
  have ht : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  have hp := Nat.two_pow_pos (b*n)
  have h : rep b n * (2^b - 1) = 2^(b*n) - 1 :=
    Nat.div_mul_cancel (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right b n))
  unfold rep at *
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [add_mul, one_mul, mul_assoc, h, Nat.mul_sub, mul_one, Nat.mul_succ, pow_add,
      mul_comm (2^(b*n))]
  have m := Nat.mul_le_mul_left (2^b) (show 1 ≤ 2^(b*n) by omega)
  rw [mul_one] at m
  omega

lemma rep_bit {b : ℕ} (hb : 0 < b) (n t : ℕ)
    (h : (rep b n).testBit t = true) : b ∣ t := by
  induction n generalizing t with
  | zero => simp [rep] at h
  | succ n ih =>
    rw [rep_succ hb] at h
    have ht : 1 < 2^b := Nat.one_lt_two_pow (by omega)
    by_cases l : t < b
    · have hsmall := Nat.testBit_mod_two_pow (1 + 2^b * rep b n) b t
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht, h, decide_eq_true l] at hsmall
      by_cases tz : t = 0
      · simp [tz]
      · have hf := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow tz)
        simp [hf] at hsmall
    · have hh := Nat.testBit_div_two_pow (n := b) (1 + 2^b * rep b n) (t-b)
      rw [Nat.sub_add_cancel (by omega : b ≤ t), h, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt ht, zero_add] at hh
      simpa only [Nat.sub_add_cancel (by omega : b ≤ t)] using dvd_add (ih _ hh) (dvd_refl b)

lemma combine_bit {bs : List ℕ}
    (bounds : ∀ b ∈ bs, 46 ≤ b ∧ b ≤ 8192)
    {t : ℕ} (h : (combine bs).testBit t = true) :
    ∃ b : ℕ, 46 ≤ b ∧ b ≤ 8192 ∧ b ∣ t := by
  induction bs with
  | nil => simp [combine] at h
  | cons b bs ih =>
    rw [combine, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hb | hs
    · obtain ⟨bl,bu⟩ := bounds b (by simp)
      unfold stride at hb
      rw [Nat.one_shiftLeft, Nat.one_shiftLeft] at hb
      exact ⟨b, bl, bu, rep_bit (by omega) (16777216 / b + 1) t hb⟩
    · exact ih (fun b' h' => bounds b' (by simp [h'])) hs

lemma bounds : ∀ b ∈ factors, 46 ≤ b ∧ b ≤ 8192 := by
  have h : factors.all (fun b => decide (46 ≤ b ∧ b ≤ 8192)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

lemma rows_bit {y m k : ℕ} (h : (rows y m).testBit k = true) :
    ∃ i < m, (combine factors).testBit (8380416 - offsets y i + k) = true := by
  induction m with
  | zero => simp [rows] at h
  | succ m ih =>
    rw [rows, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨m, Nat.lt_succ_self m, h⟩
    · obtain ⟨i, hi, hit⟩ := ih h
      exact ⟨i, by omega, hit⟩

lemma window_bit {x n k : ℕ} (ok : x &&& ((1 <<< n) - 1) = ((1 <<< n) - 1))
    (hk : k < n) : x.testBit k = true := by
  have h := congrArg (fun a : ℕ => a.testBit k) ok
  rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      decide_eq_true hk, Bool.and_true] at h
  exact h

lemma from_row {y v : ℕ} (ok : full y = true) (hy : y < 4096)
    (vl : 8380416 ≤ v) (vu : v ≤ 16777216) :
    ∃ i b c : ℕ, 0 < b ∧ b ≤ 8192 ∧ 0 < c ∧ c ≤ 8192*b ∧
      v = offsets y i + b*c := by
  have hw : v - 8380416 < 8396801 := by omega
  have h := window_bit (x := rows y 32) (eq_of_beq ok) hw
  obtain ⟨i, hi, hit⟩ := rows_bit h
  have hd : offsets y i < 8380416 := by
    have m := Nat.mul_le_mul (show i ≤ 31 by omega)
      (show 8192*i + 4*y - 1 ≤ 8192*31 + 4*4095 - 1 by omega)
    unfold offsets
    omega
  rw [show 8380416 - offsets y i + (v - 8380416) = v - offsets y i by omega] at hit
  obtain ⟨b, bl, bu, c, hc⟩ := combine_bit bounds hit
  refine ⟨i, b, c, by omega, bu, ?_, ?_, by omega⟩
  · by_contra! hzero
    rw [show c = 0 by omega, mul_zero] at hc
    omega
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    have m := Nat.mul_le_mul bl (Nat.mul_le_mul_left 8192 bl)
    omega

lemma translate (y i : ℕ) :
    y*(2*y-1) + 4096 * offsets y i =
      (y+4096*i)*(2*(y+4096*i)-1) := by
  by_cases hi : i = 0
  · simp [hi, offsets]
  have hz : 1 ≤ 8192*i + 4*y := by omega
  have ht : 1 ≤ 2*(y+4096*i) := by omega
  have e : y*(2*y-1) + y = y*(2*y) := by
    by_cases hy : y = 0
    · simp [hy]
    · rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right _ (by omega)
  have u : offsets y i + i = i*(8192*i+4*y) := by
    unfold offsets
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_right _ hz
  have q : (y+4096*i)*(2*(y+4096*i)-1) + (y+4096*i) =
      (y+4096*i)*(2*(y+4096*i)) := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_right _ ht
  apply Nat.add_right_cancel (m := y+4096*i)
  rw [q, add_add_add_comm, e, ← mul_add, u]
  ring

lemma section_ok {a n y : ℕ} (ok : pass a n = true) (lo : a ≤ y) (hi : y < a+n) :
    full y = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pass, Bool.and_eq_true] at ok
    by_cases h : y = a+n
    · exact h.symm ▸ ok.1
    · exact ih ok.2 (by omega)

lemma extend (a : ℕ) (prev : ∀ y < a, full y = true) (h : pass a 32 = true) :
    ∀ y < a + 32, full y = true := by
  intro y hy
  rcases lt_or_ge y a with h' | h'
  · exact prev _ h'
  · exact section_ok h h' hy

lemma solve {y v : ℕ} (h : full y = true) (hy : y < 4096)
    (lo : 2048*4096^2 ≤ y*(2*y-1)+4096*v)
    (hi : y*(2*y-1)+4096*v ≤ 4096*4096^2) :
    ∃ j b c : ℕ, j ≡ y [MOD 4096] ∧ 0 < b ∧ b ≤ 2*4096 ∧ 0 < c ∧ c ≤ 2*4096*b ∧
      y*(2*y-1)+4096*v = j*(2*j-1)+4096*(b*c) := by
  have hm := Nat.mul_le_mul (show y ≤ 4096 by omega) (show 2*y-1 ≤ 8192 by omega)
  obtain ⟨i,b,c,bp,bu,cp,cu,hv⟩ := from_row h hy (by omega : 8380416 ≤ v) (by omega)
  refine ⟨y+4096*i, b, c, ?_, bp, bu, cp, cu, ?_⟩
  · exact Nat.add_mul_mod_self_left y 4096 i
  · rw [hv, mul_add, ← add_assoc, translate]

/- Each kernel decision certifies 32 consecutive rows. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem covered : ∀ y < 4096, full y = true := by
  refine extend 4064 ?_ (by decide +kernel)
  refine extend 4032 ?_ (by decide +kernel)
  refine extend 4000 ?_ (by decide +kernel)
  refine extend 3968 ?_ (by decide +kernel)
  refine extend 3936 ?_ (by decide +kernel)
  refine extend 3904 ?_ (by decide +kernel)
  refine extend 3872 ?_ (by decide +kernel)
  refine extend 3840 ?_ (by decide +kernel)
  refine extend 3808 ?_ (by decide +kernel)
  refine extend 3776 ?_ (by decide +kernel)
  refine extend 3744 ?_ (by decide +kernel)
  refine extend 3712 ?_ (by decide +kernel)
  refine extend 3680 ?_ (by decide +kernel)
  refine extend 3648 ?_ (by decide +kernel)
  refine extend 3616 ?_ (by decide +kernel)
  refine extend 3584 ?_ (by decide +kernel)
  refine extend 3552 ?_ (by decide +kernel)
  refine extend 3520 ?_ (by decide +kernel)
  refine extend 3488 ?_ (by decide +kernel)
  refine extend 3456 ?_ (by decide +kernel)
  refine extend 3424 ?_ (by decide +kernel)
  refine extend 3392 ?_ (by decide +kernel)
  refine extend 3360 ?_ (by decide +kernel)
  refine extend 3328 ?_ (by decide +kernel)
  refine extend 3296 ?_ (by decide +kernel)
  refine extend 3264 ?_ (by decide +kernel)
  refine extend 3232 ?_ (by decide +kernel)
  refine extend 3200 ?_ (by decide +kernel)
  refine extend 3168 ?_ (by decide +kernel)
  refine extend 3136 ?_ (by decide +kernel)
  refine extend 3104 ?_ (by decide +kernel)
  refine extend 3072 ?_ (by decide +kernel)
  refine extend 3040 ?_ (by decide +kernel)
  refine extend 3008 ?_ (by decide +kernel)
  refine extend 2976 ?_ (by decide +kernel)
  refine extend 2944 ?_ (by decide +kernel)
  refine extend 2912 ?_ (by decide +kernel)
  refine extend 2880 ?_ (by decide +kernel)
  refine extend 2848 ?_ (by decide +kernel)
  refine extend 2816 ?_ (by decide +kernel)
  refine extend 2784 ?_ (by decide +kernel)
  refine extend 2752 ?_ (by decide +kernel)
  refine extend 2720 ?_ (by decide +kernel)
  refine extend 2688 ?_ (by decide +kernel)
  refine extend 2656 ?_ (by decide +kernel)
  refine extend 2624 ?_ (by decide +kernel)
  refine extend 2592 ?_ (by decide +kernel)
  refine extend 2560 ?_ (by decide +kernel)
  refine extend 2528 ?_ (by decide +kernel)
  refine extend 2496 ?_ (by decide +kernel)
  refine extend 2464 ?_ (by decide +kernel)
  refine extend 2432 ?_ (by decide +kernel)
  refine extend 2400 ?_ (by decide +kernel)
  refine extend 2368 ?_ (by decide +kernel)
  refine extend 2336 ?_ (by decide +kernel)
  refine extend 2304 ?_ (by decide +kernel)
  refine extend 2272 ?_ (by decide +kernel)
  refine extend 2240 ?_ (by decide +kernel)
  refine extend 2208 ?_ (by decide +kernel)
  refine extend 2176 ?_ (by decide +kernel)
  refine extend 2144 ?_ (by decide +kernel)
  refine extend 2112 ?_ (by decide +kernel)
  refine extend 2080 ?_ (by decide +kernel)
  refine extend 2048 ?_ (by decide +kernel)
  refine extend 2016 ?_ (by decide +kernel)
  refine extend 1984 ?_ (by decide +kernel)
  refine extend 1952 ?_ (by decide +kernel)
  refine extend 1920 ?_ (by decide +kernel)
  refine extend 1888 ?_ (by decide +kernel)
  refine extend 1856 ?_ (by decide +kernel)
  refine extend 1824 ?_ (by decide +kernel)
  refine extend 1792 ?_ (by decide +kernel)
  refine extend 1760 ?_ (by decide +kernel)
  refine extend 1728 ?_ (by decide +kernel)
  refine extend 1696 ?_ (by decide +kernel)
  refine extend 1664 ?_ (by decide +kernel)
  refine extend 1632 ?_ (by decide +kernel)
  refine extend 1600 ?_ (by decide +kernel)
  refine extend 1568 ?_ (by decide +kernel)
  refine extend 1536 ?_ (by decide +kernel)
  refine extend 1504 ?_ (by decide +kernel)
  refine extend 1472 ?_ (by decide +kernel)
  refine extend 1440 ?_ (by decide +kernel)
  refine extend 1408 ?_ (by decide +kernel)
  refine extend 1376 ?_ (by decide +kernel)
  refine extend 1344 ?_ (by decide +kernel)
  refine extend 1312 ?_ (by decide +kernel)
  refine extend 1280 ?_ (by decide +kernel)
  refine extend 1248 ?_ (by decide +kernel)
  refine extend 1216 ?_ (by decide +kernel)
  refine extend 1184 ?_ (by decide +kernel)
  refine extend 1152 ?_ (by decide +kernel)
  refine extend 1120 ?_ (by decide +kernel)
  refine extend 1088 ?_ (by decide +kernel)
  refine extend 1056 ?_ (by decide +kernel)
  refine extend 1024 ?_ (by decide +kernel)
  refine extend 992 ?_ (by decide +kernel)
  refine extend 960 ?_ (by decide +kernel)
  refine extend 928 ?_ (by decide +kernel)
  refine extend 896 ?_ (by decide +kernel)
  refine extend 864 ?_ (by decide +kernel)
  refine extend 832 ?_ (by decide +kernel)
  refine extend 800 ?_ (by decide +kernel)
  refine extend 768 ?_ (by decide +kernel)
  refine extend 736 ?_ (by decide +kernel)
  refine extend 704 ?_ (by decide +kernel)
  refine extend 672 ?_ (by decide +kernel)
  refine extend 640 ?_ (by decide +kernel)
  refine extend 608 ?_ (by decide +kernel)
  refine extend 576 ?_ (by decide +kernel)
  refine extend 544 ?_ (by decide +kernel)
  refine extend 512 ?_ (by decide +kernel)
  refine extend 480 ?_ (by decide +kernel)
  refine extend 448 ?_ (by decide +kernel)
  refine extend 416 ?_ (by decide +kernel)
  refine extend 384 ?_ (by decide +kernel)
  refine extend 352 ?_ (by decide +kernel)
  refine extend 320 ?_ (by decide +kernel)
  refine extend 288 ?_ (by decide +kernel)
  refine extend 256 ?_ (by decide +kernel)
  refine extend 224 ?_ (by decide +kernel)
  refine extend 192 ?_ (by decide +kernel)
  refine extend 160 ?_ (by decide +kernel)
  refine extend 128 ?_ (by decide +kernel)
  refine extend 96 ?_ (by decide +kernel)
  refine extend 64 ?_ (by decide +kernel)
  refine extend 32 ?_ (by decide +kernel)
  refine extend 0 ?_ (by decide +kernel)
  exact fun _ h => False.elim (Nat.not_lt_zero _ h)

end HexRows

theorem OMA.solution : OMA.R_oeis_a373443_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro D y v hd hy lo hi
  have hd' : D = 4096 := hd
  subst D
  exact HexRows.solve (HexRows.covered y hy) hy lo hi
