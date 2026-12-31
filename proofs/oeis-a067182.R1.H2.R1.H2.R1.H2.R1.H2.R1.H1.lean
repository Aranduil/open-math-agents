import OMAReductions.R_oeis_a067182_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1bbedee57bfc20c8f0083c78ed34a1b229bd0b76/proofs/oeis-a067182.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Adapted from the preceding interval (Apache-2.0). The carry, suffix and block
-- induction arguments below use that file, with the original credits retained.
-- Credit: @yi908478-oss
-- Adapted from @StarrySky123123, PR 373147 (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373147
-- The suffix and digit-peeling arguments are due to @thatoneguy006 in PR 128751.
-- Source: https://oeis.org/A067182

/-!
# Sharp gaps on the Fibonacci interval from 180300 through 360299

The minimum of n minus the digit sum of F_n on the full interval is 8804,
at 182673 alone. With the specified last-two-digits filter the minimum is
8938, at 183530 alone.

Use just five bits per decimal digit. Add the complement 22 to distinguish
carries by the top bit of each field. To sum the digits exactly, separate
four lanes with a mask of period 20 bits, add them and reduce modulo
2^20 - 1. This modulus exceeds even the sum of 76000 nines. The conversion
to packed decimal stops its binary splitting at blocks of 16 digits.
-/

namespace FibGap360300
open OMA.S_oeis_a067182

private def code (m : ℕ) : ℕ := Nat.ofDigits 32 (Nat.digits 10 m)

private def leaf (m : ℕ) :=
  m +
    22 * (m / 10) + 704 * (m / 100) +
    22528 * (m / 1000) + 720896 * (m / 10000) +
    23068672 * (m / 100000) + 738197504 * (m / 1000000) +
    23622320128 * (m / 10000000) + 755914244096 * (m / 100000000) +
    24189255811072 * (m / 1000000000) + 774056185954304 * (m / 10000000000) +
    24769797950537728 * (m / 100000000000) + 792633534417207296 * (m / 1000000000000) +
    25364273101350633472 * (m / 10000000000000) + 811656739243220271104 * (m / 100000000000000) +
    25973015655783048675328 * (m / 1000000000000000)

private def enc : ℕ → ℕ → ℕ
  | 0, m => leaf m
  | d+1, m =>
    if m = 0 then 0 else
    let e := 16 * 2 ^ d
    enc d (m % 10^e) + 32^e * enc d (m / 10^e)

private def units (l : ℕ) : ℕ := (32^l - 1) / 31

private def addDigits (l x y : ℕ) : ℕ :=
  let t := x + y + units l * 22
  t - (t / 16 &&& units l) * 22

private def laneMask (g : ℕ) : ℕ := ((1048576^g - 1) / 1048575) * 31

private def lane (g x : ℕ) := x &&& laneMask g

private def sumFour (g x : ℕ) :=
  lane g x + lane g (x/32) + lane g (x/32/32) + lane g (x/32/32/32)

private def testGap (n v : ℕ) : Bool :=
  if n = 182673 then decide (v + 8804 = n)
  else if n = 183530 then decide (v + 8938 = n)
  else decide (v + 8938 < n)

private def checkRows (g : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, n, x, y =>
    testGap n (sumFour g x % 1048575) &&
      checkRows g k (n+1) y (addDigits (4*g) x y)

private def rows (g d n k : ℕ) : Bool :=
  decide (g ≤ 19000 ∧ 4*g ≤ 16*2^d ∧ Nat.fastFib (n+k+1) < 10^(4*g)) &&
    checkRows g k n (enc d (Nat.fastFib n)) (enc d (Nat.fastFib (n+1)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6a00f18b3b0a3bef5dab435e92af5e6357ddcc1/reductions/oeis-a067182.R1.lean (via LTS Wiki)
private theorem peel (x : ℕ) : digitSum x = x % 10 + digitSum (x / 10) := by
  cases x with
  | zero => simp [digitSum]
  | succ x => unfold digitSum; rw [Nat.digits_add_two_add_one 8 x, List.sum_cons]

private theorem code_step (m : ℕ) : code m = m%10 + 32 * code (m/10) := by
  cases m with
  | zero => simp [code]
  | succ m => unfold code; rw [Nat.digits_add_two_add_one 8 m, Nat.ofDigits_cons]

private theorem split_code (k m : ℕ) :
    code m = code (m % 10^k) + 32^k * code (m / 10^k) := by
  induction k generalizing m with
  | zero => simp [code, Nat.mod_one]
  | succ k ih =>
    rw [code_step m, code_step (m % 10^(k+1)), pow_succ' 10, pow_succ' 32,
      Nat.mod_mod_of_dvd m (dvd_mul_right 10 _), Nat.mod_mul_right_div_self,
      ← Nat.div_div_eq_div_mul, ih (m / 10)]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

-- Conversion of a short decimal block by weighted quotients.
set_option maxHeartbeats 1500000 in
private theorem leaf_eq (m : ℕ) (hm : m < 10^16) : leaf m = code m := by
  have prev (x : ℕ) {b : ℕ} (h : code (x/10) = x/10 + b) :
      code x = x + (22 * (x/10) + 32 * b) := by
    rw [code_step x]
    omega
  have base : code (m/10/10/10/10/10/10/10/10/10/10/10/10/10/10/10) =
      m/10/10/10/10/10/10/10/10/10/10/10/10/10/10/10 + 0 := by
    norm_num [Nat.div_div_eq_div_mul]
    have h : m / 1000000000000000 < 10 :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr hm
    rw [code_step, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    simp [code]
  have result := prev (m)
    (prev (m/10)
    (prev (m/10/10)
    (prev (m/10/10/10)
    (prev (m/10/10/10/10)
    (prev (m/10/10/10/10/10)
    (prev (m/10/10/10/10/10/10)
    (prev (m/10/10/10/10/10/10/10)
    (prev (m/10/10/10/10/10/10/10/10)
    (prev (m/10/10/10/10/10/10/10/10/10)
    (prev (m/10/10/10/10/10/10/10/10/10/10)
    (prev (m/10/10/10/10/10/10/10/10/10/10/10)
    (prev (m/10/10/10/10/10/10/10/10/10/10/10/10)
    (prev (m/10/10/10/10/10/10/10/10/10/10/10/10/10)
    (prev (m/10/10/10/10/10/10/10/10/10/10/10/10/10/10)
    (base)))))))))))))))
  norm_num [Nat.div_div_eq_div_mul] at result
  rw [result]
  unfold leaf
  ring

private theorem enc_eq (d m : ℕ) (hm : m < 10^(16 * 2^d)) : enc d m = code m := by
  induction d generalizing m with
  | zero => exact leaf_eq _ (by simpa using hm)
  | succ d ih =>
    rw [pow_succ 2, ← Nat.mul_assoc, Nat.mul_two, pow_add] at hm
    have h₀ : m % 10^(16*2^d) < 10^(16*2^d) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have h₁ : m / 10^(16*2^d) < 10^(16*2^d) :=
      (Nat.div_lt_iff_lt_mul (by exact Nat.pow_pos (by decide))).mpr hm
    by_cases h : m = 0
    · simp [enc, h, code]
    · rw [enc, if_neg h]
      dsimp only
      rw [ih _ h₀, ih _ h₁, ← split_code]

private def repunit (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => 1 + (b+1) * repunit b l

private theorem repunit_power (b l : ℕ) : (b+1)^l = 1 + b * repunit b l := by
  induction l with
  | zero => simp [repunit]
  | succ l ih =>
    rw [pow_succ', ih, repunit, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
      ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (b+1) b, Nat.add_comm b 1, Nat.add_assoc]

private theorem units_eq (l : ℕ) : units l = repunit 31 l := by
  change ((31 + 1)^l - 1) / 31 = _
  rw [repunit_power, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

private theorem units_step (l : ℕ) : units (l+1) = 1 + 32 * units l := by
  rw [units_eq, units_eq, repunit]

-- Separate the low mask bit from the mask on the remaining digits.
private theorem mask_step (l t : ℕ) :
    t / 16 &&& units (l+1) =
      t / 16 % 2 + 32 * (t / 32 / 16 &&& units l) := by
  have r : (t / 16 &&& units (l+1)) % 32 =
      t / 16 % 32 &&& units (l+1) % 32 := Nat.and_mod_two_pow (n := 5)
  have q : (t / 16 &&& units (l+1)) / 32 =
      t / 16 / 32 &&& units (l+1) / 32 := Nat.and_div_two_pow (n := 5)
  have u := units_step l
  rw [show units (l+1) % 32 = 1 by omega, Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 32)] at r
  rw [show units (l+1) / 32 = units l by omega,
      Nat.div_div_eq_div_mul, Nat.mul_comm 16, ← Nat.div_div_eq_div_mul] at q
  rw [← r, ← q, Nat.mod_add_div]

-- Induct on the number of digits and keep the incoming decimal carry explicit.
private theorem carry_step (l x y c : ℕ) (hc : c ≤ 1) (h : x+y+c < 10^l) :
    let t := code x + code y + c + units l * 22
    t - (t / 16 &&& units l) * 22 = code (x+y+c) := by
  induction l generalizing x y c with
  | zero =>
    rw [Nat.pow_zero] at h
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    have hz : c = 0 := by omega
    subst x y c
    decide
  | succ l ih =>
    let d := x % 10 + y % 10 + c
    let t := code x + code y + c + units (l+1) * 22
    let u := code (x/10) + code (y/10) + d/10 + units l * 22
    have hd : d < 20 := by dsimp [d]; omega
    have hi : x/10 + y/10 + d/10 = (x+y+c)/10 := by dsimp [d]; omega
    have h' : x/10 + y/10 + d/10 < 10^l := by
      rw [hi]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
    have step : u - (u / 16 &&& units l) * 22 = code ((x+y+c)/10) := by
      rw [← hi]
      exact ih (x/10) (y/10) (d/10) (by omega) h'
    have ht : t = 32 * (code (x/10) + code (y/10) + units l * 22) + d + 22 := by
      dsimp [t, d]
      rw [code_step x, code_step y, units_step l]
      omega
    have hu : t / 32 = u := by dsimp [u]; omega
    have hr : t % 32 = (x+y+c) % 10 + (t / 16 % 2) * 22 := by
      have : (x+y+c) % 10 = d % 10 := by dsimp [d]; omega
      rw [this]
      by_cases h₁ : d < 10 <;> omega
    have hle : (u / 16 &&& units l) * 22 ≤ u :=
      (Nat.mul_le_mul_right _ Nat.and_le_right).trans (by dsimp [u]; omega)
    change t - (t / 16 &&& units (l+1)) * 22 = code (x+y+c)
    rw [mask_step, hu, code_step (x+y+c)]
    omega


private theorem laneMask_step (g : ℕ) :
    laneMask (g+1) = 31 + 1048576 * laneMask g := by
  have formula (k : ℕ) : laneMask k = repunit 1048575 k * 31 := by
    change (((1048575+1)^k-1)/1048575)*31 = _
    rw [repunit_power, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]
  rw [formula, formula, repunit]
  omega

private theorem lane_step (g x : ℕ) :
    lane (g+1) x = x % 32 + 1048576 * lane g (x / 1048576) := by
  have low : (x &&& laneMask (g+1)) % 1048576 =
      x % 1048576 &&& laneMask (g+1) % 1048576 := Nat.and_mod_two_pow (n := 20)
  have high : (x &&& laneMask (g+1)) / 1048576 =
      x / 1048576 &&& laneMask (g+1) / 1048576 := Nat.and_div_two_pow (n := 20)
  have h := laneMask_step g
  have hm (n : ℕ) : n &&& 31 = n % 32 := Nat.and_two_pow_sub_one_eq_mod n 5
  rw [show laneMask (g+1) % 1048576 = 31 by omega, hm,
    Nat.mod_mod_of_dvd _ (show 32 ∣ 1048576 by decide)] at low
  rw [show laneMask (g+1) / 1048576 = laneMask g by omega] at high
  unfold lane
  rw [← low, ← high, Nat.mod_add_div]

private theorem code_div (m : ℕ) : code m / 32 = code (m / 10) := by
  rw [code_step m]
  omega

private theorem lane_code (g m : ℕ) :
    lane (g+1) (code m) = m % 10 + 1048576 * lane g (code (m / 10000)) := by
  have he : code m % 32 = m % 10 := by rw [code_step m]; omega
  have hq : code m / 1048576 = code (m / 10000) := by
    have hh : code m / 32 / 32 / 32 / 32 = code (m / 10 / 10 / 10 / 10) := by
      rw [code_div, code_div, code_div, code_div]
    simpa only [Nat.div_div_eq_div_mul] using hh
  rw [lane_step, he, hq]

private theorem sumFour_step (g m : ℕ) :
    sumFour (g+1) (code m) =
      (m%10 + m/10%10 + m/100%10 + m/1000%10) +
        1048576 * sumFour g (code (m / 10000)) := by
  simp only [sumFour, code_div, lane_code]
  norm_num [Nat.div_div_eq_div_mul]
  omega

private theorem sum_code {g m : ℕ} (hm : m < 10^(4*g)) (hg : g ≤ 19000) :
    digitSum m ≤ 36*g ∧ digitSum m = sumFour g (code m) % 1048575 := by
  induction g generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this, digitSum, code, sumFour, lane, laneMask]
  | succ g ih =>
    rw [Nat.mul_succ, pow_add] at hm
    have hh : m / 10000 < 10^(4*g) := (Nat.div_lt_iff_lt_mul (by decide)).mpr hm
    obtain ⟨hl, he⟩ := ih hh (by omega)
    have digit_step : digitSum m =
        m%10 + m/10%10 + m/100%10 + m/1000%10 + digitSum (m/10000) := by
      rw [peel m, peel (m/10), peel (m/10/10), peel (m/10/10/10)]
      norm_num [Nat.div_div_eq_div_mul]
      omega
    rw [digit_step, sumFour_step, Nat.add_mod, Nat.mul_mod, ← he,
      show 1048576 % 1048575 = 1 by decide, one_mul]
    omega

private def Good (n : ℕ) : Prop := testGap n (digitSum (Nat.fib n)) = true

private theorem bounds {n v : ℕ} (h : testGap n v = true) :
    (v + 8804 ≤ n ∧ (v + 8804 = n ↔ n = 182673)) ∧
      (n ≠ 182673 → v + 8938 ≤ n ∧ (v + 8938 = n ↔ n = 183530)) := by
  unfold testGap at h
  split_ifs at h <;> rw [decide_eq_true_eq] at h <;> omega

-- A verified block controls every Fibonacci index in its half-open interval.
private theorem scan_sound {g n k : ℕ} (hg : g ≤ 19000)
    (hsize : Nat.fib (n+k+1) < 10^(4*g))
    (h : checkRows g k n (code (Nat.fib n)) (code (Nat.fib (n+1))) = true) :
    ∀ i, n ≤ i → i < n+k → Good i := by
  induction k generalizing n with
  | zero => intro i lo hi; omega
  | succ k ih =>
    have bound (j : ℕ) (hj : j ≤ n+(k+1)+1) : Nat.fib j < 10^(4*g) :=
      (Nat.fib_mono hj).trans_lt hsize
    rw [checkRows, Bool.and_eq_true] at h
    intro i lo hi
    by_cases e : n = i
    · subst i
      have verdict := h.1
      have hs := (sum_code (bound n (by omega)) hg).2
      unfold Good
      rw [hs]
      exact verdict
    · have hadd : addDigits (4*g) (code (Nat.fib n)) (code (Nat.fib (n+1))) = code (Nat.fib (n+2)) := by
        have small := bound (n+2) (by omega)
        rw [Nat.fib_add_two] at small ⊢
        exact carry_step (4*g) _ _ 0 (by decide) small
      have step := h.2
      rw [hadd] at step
      exact ih (n := n+1) (bound _ (by omega)) step i (by omega) (by omega)

private theorem rows_sound {g d n k : ℕ} (h : rows g d n k = true) :
    ∀ i, n ≤ i → i < n+k → Good i := by
  rw [rows, Bool.and_eq_true, decide_eq_true_eq, Nat.fastFib_eq, Nat.fastFib_eq, Nat.fastFib_eq] at h
  obtain ⟨⟨hg,hd,hs⟩,check⟩ := h
  have h₀ : Nat.fib n < 10^(16 * 2^d) :=
    (Nat.fib_mono (by omega : n ≤ n+k+1)).trans_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) hd))
  have h₁ : Nat.fib (n+1) < 10^(16 * 2^d) :=
    (Nat.fib_mono (by omega : n+1 ≤ n+k+1)).trans_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) hd))
  rw [enc_eq _ _ h₀, enc_eq _ _ h₁] at check
  exact scan_sound hg hs check

private theorem join {l m n : ℕ}
    (a : ∀ i, l ≤ i → i < m → Good i)
    (b : ∀ i, m ≤ i → i < n → Good i) : ∀ i, l ≤ i → i < n → Good i := by
  intro i h₁ h₂
  exact (lt_or_ge i m).elim (a i h₁) (fun h => b i h h₂)


-- Evaluate the blocks one at a time, keeping the live set of large integers small.
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem allRows : ∀ i, 180300 ≤ i → i < 360300 → Good i := by
  have part180300 : ∀ i, 180300 ≤ i → i < 182100 → Good i :=
    rows_sound (g := 9521) (d := 12) (n := 180300) (k := 1800) (by decide +kernel)
  have part182100 : ∀ i, 182100 ≤ i → i < 183900 → Good i :=
    rows_sound (g := 9615) (d := 12) (n := 182100) (k := 1800) (by decide +kernel)
  have part183900 : ∀ i, 183900 ≤ i → i < 185700 → Good i :=
    rows_sound (g := 9709) (d := 12) (n := 183900) (k := 1800) (by decide +kernel)
  have part185700 : ∀ i, 185700 ≤ i → i < 187500 → Good i :=
    rows_sound (g := 9803) (d := 12) (n := 185700) (k := 1800) (by decide +kernel)
  have part187500 : ∀ i, 187500 ≤ i → i < 189300 → Good i :=
    rows_sound (g := 9897) (d := 12) (n := 187500) (k := 1800) (by decide +kernel)
  have part189300 : ∀ i, 189300 ≤ i → i < 191100 → Good i :=
    rows_sound (g := 9991) (d := 12) (n := 189300) (k := 1800) (by decide +kernel)
  have part191100 : ∀ i, 191100 ≤ i → i < 192900 → Good i :=
    rows_sound (g := 10085) (d := 12) (n := 191100) (k := 1800) (by decide +kernel)
  have part192900 : ∀ i, 192900 ≤ i → i < 194700 → Good i :=
    rows_sound (g := 10179) (d := 12) (n := 192900) (k := 1800) (by decide +kernel)
  have part194700 : ∀ i, 194700 ≤ i → i < 196500 → Good i :=
    rows_sound (g := 10274) (d := 12) (n := 194700) (k := 1800) (by decide +kernel)
  have part196500 : ∀ i, 196500 ≤ i → i < 198300 → Good i :=
    rows_sound (g := 10368) (d := 12) (n := 196500) (k := 1800) (by decide +kernel)
  have part198300 : ∀ i, 198300 ≤ i → i < 200100 → Good i :=
    rows_sound (g := 10462) (d := 12) (n := 198300) (k := 1800) (by decide +kernel)
  have part200100 : ∀ i, 200100 ≤ i → i < 201900 → Good i :=
    rows_sound (g := 10556) (d := 12) (n := 200100) (k := 1800) (by decide +kernel)
  have part201900 : ∀ i, 201900 ≤ i → i < 203700 → Good i :=
    rows_sound (g := 10650) (d := 12) (n := 201900) (k := 1800) (by decide +kernel)
  have part203700 : ∀ i, 203700 ≤ i → i < 205500 → Good i :=
    rows_sound (g := 10744) (d := 12) (n := 203700) (k := 1800) (by decide +kernel)
  have part205500 : ∀ i, 205500 ≤ i → i < 207300 → Good i :=
    rows_sound (g := 10838) (d := 12) (n := 205500) (k := 1800) (by decide +kernel)
  have part207300 : ∀ i, 207300 ≤ i → i < 209100 → Good i :=
    rows_sound (g := 10932) (d := 12) (n := 207300) (k := 1800) (by decide +kernel)
  have part209100 : ∀ i, 209100 ≤ i → i < 210900 → Good i :=
    rows_sound (g := 11026) (d := 12) (n := 209100) (k := 1800) (by decide +kernel)
  have part210900 : ∀ i, 210900 ≤ i → i < 212700 → Good i :=
    rows_sound (g := 11120) (d := 12) (n := 210900) (k := 1800) (by decide +kernel)
  have part212700 : ∀ i, 212700 ≤ i → i < 214500 → Good i :=
    rows_sound (g := 11215) (d := 12) (n := 212700) (k := 1800) (by decide +kernel)
  have part214500 : ∀ i, 214500 ≤ i → i < 216300 → Good i :=
    rows_sound (g := 11309) (d := 12) (n := 214500) (k := 1800) (by decide +kernel)
  have part216300 : ∀ i, 216300 ≤ i → i < 218100 → Good i :=
    rows_sound (g := 11403) (d := 12) (n := 216300) (k := 1800) (by decide +kernel)
  have part218100 : ∀ i, 218100 ≤ i → i < 219900 → Good i :=
    rows_sound (g := 11497) (d := 12) (n := 218100) (k := 1800) (by decide +kernel)
  have part219900 : ∀ i, 219900 ≤ i → i < 221700 → Good i :=
    rows_sound (g := 11591) (d := 12) (n := 219900) (k := 1800) (by decide +kernel)
  have part221700 : ∀ i, 221700 ≤ i → i < 223500 → Good i :=
    rows_sound (g := 11685) (d := 12) (n := 221700) (k := 1800) (by decide +kernel)
  have part223500 : ∀ i, 223500 ≤ i → i < 225300 → Good i :=
    rows_sound (g := 11779) (d := 12) (n := 223500) (k := 1800) (by decide +kernel)
  have part225300 : ∀ i, 225300 ≤ i → i < 227100 → Good i :=
    rows_sound (g := 11873) (d := 12) (n := 225300) (k := 1800) (by decide +kernel)
  have part227100 : ∀ i, 227100 ≤ i → i < 228900 → Good i :=
    rows_sound (g := 11967) (d := 12) (n := 227100) (k := 1800) (by decide +kernel)
  have part228900 : ∀ i, 228900 ≤ i → i < 230700 → Good i :=
    rows_sound (g := 12061) (d := 12) (n := 228900) (k := 1800) (by decide +kernel)
  have part230700 : ∀ i, 230700 ≤ i → i < 232500 → Good i :=
    rows_sound (g := 12155) (d := 12) (n := 230700) (k := 1800) (by decide +kernel)
  have part232500 : ∀ i, 232500 ≤ i → i < 234300 → Good i :=
    rows_sound (g := 12250) (d := 12) (n := 232500) (k := 1800) (by decide +kernel)
  have part234300 : ∀ i, 234300 ≤ i → i < 236100 → Good i :=
    rows_sound (g := 12344) (d := 12) (n := 234300) (k := 1800) (by decide +kernel)
  have part236100 : ∀ i, 236100 ≤ i → i < 237900 → Good i :=
    rows_sound (g := 12438) (d := 12) (n := 236100) (k := 1800) (by decide +kernel)
  have part237900 : ∀ i, 237900 ≤ i → i < 239700 → Good i :=
    rows_sound (g := 12532) (d := 12) (n := 237900) (k := 1800) (by decide +kernel)
  have part239700 : ∀ i, 239700 ≤ i → i < 241500 → Good i :=
    rows_sound (g := 12626) (d := 12) (n := 239700) (k := 1800) (by decide +kernel)
  have part241500 : ∀ i, 241500 ≤ i → i < 243300 → Good i :=
    rows_sound (g := 12720) (d := 12) (n := 241500) (k := 1800) (by decide +kernel)
  have part243300 : ∀ i, 243300 ≤ i → i < 245100 → Good i :=
    rows_sound (g := 12814) (d := 12) (n := 243300) (k := 1800) (by decide +kernel)
  have part245100 : ∀ i, 245100 ≤ i → i < 246900 → Good i :=
    rows_sound (g := 12908) (d := 12) (n := 245100) (k := 1800) (by decide +kernel)
  have part246900 : ∀ i, 246900 ≤ i → i < 248700 → Good i :=
    rows_sound (g := 13002) (d := 12) (n := 246900) (k := 1800) (by decide +kernel)
  have part248700 : ∀ i, 248700 ≤ i → i < 250500 → Good i :=
    rows_sound (g := 13096) (d := 12) (n := 248700) (k := 1800) (by decide +kernel)
  have part250500 : ∀ i, 250500 ≤ i → i < 252300 → Good i :=
    rows_sound (g := 13191) (d := 12) (n := 250500) (k := 1800) (by decide +kernel)
  have part252300 : ∀ i, 252300 ≤ i → i < 254100 → Good i :=
    rows_sound (g := 13285) (d := 12) (n := 252300) (k := 1800) (by decide +kernel)
  have part254100 : ∀ i, 254100 ≤ i → i < 255900 → Good i :=
    rows_sound (g := 13379) (d := 12) (n := 254100) (k := 1800) (by decide +kernel)
  have part255900 : ∀ i, 255900 ≤ i → i < 257700 → Good i :=
    rows_sound (g := 13473) (d := 12) (n := 255900) (k := 1800) (by decide +kernel)
  have part257700 : ∀ i, 257700 ≤ i → i < 259500 → Good i :=
    rows_sound (g := 13567) (d := 12) (n := 257700) (k := 1800) (by decide +kernel)
  have part259500 : ∀ i, 259500 ≤ i → i < 261300 → Good i :=
    rows_sound (g := 13661) (d := 12) (n := 259500) (k := 1800) (by decide +kernel)
  have part261300 : ∀ i, 261300 ≤ i → i < 263100 → Good i :=
    rows_sound (g := 13755) (d := 12) (n := 261300) (k := 1800) (by decide +kernel)
  have part263100 : ∀ i, 263100 ≤ i → i < 264900 → Good i :=
    rows_sound (g := 13849) (d := 12) (n := 263100) (k := 1800) (by decide +kernel)
  have part264900 : ∀ i, 264900 ≤ i → i < 266700 → Good i :=
    rows_sound (g := 13943) (d := 12) (n := 264900) (k := 1800) (by decide +kernel)
  have part266700 : ∀ i, 266700 ≤ i → i < 268500 → Good i :=
    rows_sound (g := 14037) (d := 12) (n := 266700) (k := 1800) (by decide +kernel)
  have part268500 : ∀ i, 268500 ≤ i → i < 270300 → Good i :=
    rows_sound (g := 14131) (d := 12) (n := 268500) (k := 1800) (by decide +kernel)
  have part270300 : ∀ i, 270300 ≤ i → i < 272100 → Good i :=
    rows_sound (g := 14226) (d := 12) (n := 270300) (k := 1800) (by decide +kernel)
  have part272100 : ∀ i, 272100 ≤ i → i < 273900 → Good i :=
    rows_sound (g := 14320) (d := 12) (n := 272100) (k := 1800) (by decide +kernel)
  have part273900 : ∀ i, 273900 ≤ i → i < 275700 → Good i :=
    rows_sound (g := 14414) (d := 12) (n := 273900) (k := 1800) (by decide +kernel)
  have part275700 : ∀ i, 275700 ≤ i → i < 277500 → Good i :=
    rows_sound (g := 14508) (d := 12) (n := 275700) (k := 1800) (by decide +kernel)
  have part277500 : ∀ i, 277500 ≤ i → i < 279300 → Good i :=
    rows_sound (g := 14602) (d := 12) (n := 277500) (k := 1800) (by decide +kernel)
  have part279300 : ∀ i, 279300 ≤ i → i < 281100 → Good i :=
    rows_sound (g := 14696) (d := 12) (n := 279300) (k := 1800) (by decide +kernel)
  have part281100 : ∀ i, 281100 ≤ i → i < 282900 → Good i :=
    rows_sound (g := 14790) (d := 12) (n := 281100) (k := 1800) (by decide +kernel)
  have part282900 : ∀ i, 282900 ≤ i → i < 284700 → Good i :=
    rows_sound (g := 14884) (d := 12) (n := 282900) (k := 1800) (by decide +kernel)
  have part284700 : ∀ i, 284700 ≤ i → i < 286500 → Good i :=
    rows_sound (g := 14978) (d := 12) (n := 284700) (k := 1800) (by decide +kernel)
  have part286500 : ∀ i, 286500 ≤ i → i < 288300 → Good i :=
    rows_sound (g := 15072) (d := 12) (n := 286500) (k := 1800) (by decide +kernel)
  have part288300 : ∀ i, 288300 ≤ i → i < 290100 → Good i :=
    rows_sound (g := 15167) (d := 12) (n := 288300) (k := 1800) (by decide +kernel)
  have part290100 : ∀ i, 290100 ≤ i → i < 291900 → Good i :=
    rows_sound (g := 15261) (d := 12) (n := 290100) (k := 1800) (by decide +kernel)
  have part291900 : ∀ i, 291900 ≤ i → i < 293700 → Good i :=
    rows_sound (g := 15355) (d := 12) (n := 291900) (k := 1800) (by decide +kernel)
  have part293700 : ∀ i, 293700 ≤ i → i < 295500 → Good i :=
    rows_sound (g := 15449) (d := 12) (n := 293700) (k := 1800) (by decide +kernel)
  have part295500 : ∀ i, 295500 ≤ i → i < 297300 → Good i :=
    rows_sound (g := 15543) (d := 12) (n := 295500) (k := 1800) (by decide +kernel)
  have part297300 : ∀ i, 297300 ≤ i → i < 299100 → Good i :=
    rows_sound (g := 15637) (d := 12) (n := 297300) (k := 1800) (by decide +kernel)
  have part299100 : ∀ i, 299100 ≤ i → i < 300900 → Good i :=
    rows_sound (g := 15731) (d := 12) (n := 299100) (k := 1800) (by decide +kernel)
  have part300900 : ∀ i, 300900 ≤ i → i < 302700 → Good i :=
    rows_sound (g := 15825) (d := 12) (n := 300900) (k := 1800) (by decide +kernel)
  have part302700 : ∀ i, 302700 ≤ i → i < 304500 → Good i :=
    rows_sound (g := 15919) (d := 12) (n := 302700) (k := 1800) (by decide +kernel)
  have part304500 : ∀ i, 304500 ≤ i → i < 306300 → Good i :=
    rows_sound (g := 16013) (d := 12) (n := 304500) (k := 1800) (by decide +kernel)
  have part306300 : ∀ i, 306300 ≤ i → i < 308100 → Good i :=
    rows_sound (g := 16107) (d := 12) (n := 306300) (k := 1800) (by decide +kernel)
  have part308100 : ∀ i, 308100 ≤ i → i < 309900 → Good i :=
    rows_sound (g := 16202) (d := 12) (n := 308100) (k := 1800) (by decide +kernel)
  have part309900 : ∀ i, 309900 ≤ i → i < 311700 → Good i :=
    rows_sound (g := 16296) (d := 12) (n := 309900) (k := 1800) (by decide +kernel)
  have part311700 : ∀ i, 311700 ≤ i → i < 313500 → Good i :=
    rows_sound (g := 16390) (d := 13) (n := 311700) (k := 1800) (by decide +kernel)
  have part313500 : ∀ i, 313500 ≤ i → i < 315300 → Good i :=
    rows_sound (g := 16484) (d := 13) (n := 313500) (k := 1800) (by decide +kernel)
  have part315300 : ∀ i, 315300 ≤ i → i < 317100 → Good i :=
    rows_sound (g := 16578) (d := 13) (n := 315300) (k := 1800) (by decide +kernel)
  have part317100 : ∀ i, 317100 ≤ i → i < 318900 → Good i :=
    rows_sound (g := 16672) (d := 13) (n := 317100) (k := 1800) (by decide +kernel)
  have part318900 : ∀ i, 318900 ≤ i → i < 320700 → Good i :=
    rows_sound (g := 16766) (d := 13) (n := 318900) (k := 1800) (by decide +kernel)
  have part320700 : ∀ i, 320700 ≤ i → i < 322500 → Good i :=
    rows_sound (g := 16860) (d := 13) (n := 320700) (k := 1800) (by decide +kernel)
  have part322500 : ∀ i, 322500 ≤ i → i < 324300 → Good i :=
    rows_sound (g := 16954) (d := 13) (n := 322500) (k := 1800) (by decide +kernel)
  have part324300 : ∀ i, 324300 ≤ i → i < 326100 → Good i :=
    rows_sound (g := 17048) (d := 13) (n := 324300) (k := 1800) (by decide +kernel)
  have part326100 : ∀ i, 326100 ≤ i → i < 327900 → Good i :=
    rows_sound (g := 17143) (d := 13) (n := 326100) (k := 1800) (by decide +kernel)
  have part327900 : ∀ i, 327900 ≤ i → i < 329700 → Good i :=
    rows_sound (g := 17237) (d := 13) (n := 327900) (k := 1800) (by decide +kernel)
  have part329700 : ∀ i, 329700 ≤ i → i < 331500 → Good i :=
    rows_sound (g := 17331) (d := 13) (n := 329700) (k := 1800) (by decide +kernel)
  have part331500 : ∀ i, 331500 ≤ i → i < 333300 → Good i :=
    rows_sound (g := 17425) (d := 13) (n := 331500) (k := 1800) (by decide +kernel)
  have part333300 : ∀ i, 333300 ≤ i → i < 335100 → Good i :=
    rows_sound (g := 17519) (d := 13) (n := 333300) (k := 1800) (by decide +kernel)
  have part335100 : ∀ i, 335100 ≤ i → i < 336900 → Good i :=
    rows_sound (g := 17613) (d := 13) (n := 335100) (k := 1800) (by decide +kernel)
  have part336900 : ∀ i, 336900 ≤ i → i < 338700 → Good i :=
    rows_sound (g := 17707) (d := 13) (n := 336900) (k := 1800) (by decide +kernel)
  have part338700 : ∀ i, 338700 ≤ i → i < 340500 → Good i :=
    rows_sound (g := 17801) (d := 13) (n := 338700) (k := 1800) (by decide +kernel)
  have part340500 : ∀ i, 340500 ≤ i → i < 342300 → Good i :=
    rows_sound (g := 17895) (d := 13) (n := 340500) (k := 1800) (by decide +kernel)
  have part342300 : ∀ i, 342300 ≤ i → i < 344100 → Good i :=
    rows_sound (g := 17989) (d := 13) (n := 342300) (k := 1800) (by decide +kernel)
  have part344100 : ∀ i, 344100 ≤ i → i < 345900 → Good i :=
    rows_sound (g := 18083) (d := 13) (n := 344100) (k := 1800) (by decide +kernel)
  have part345900 : ∀ i, 345900 ≤ i → i < 347700 → Good i :=
    rows_sound (g := 18178) (d := 13) (n := 345900) (k := 1800) (by decide +kernel)
  have part347700 : ∀ i, 347700 ≤ i → i < 349500 → Good i :=
    rows_sound (g := 18272) (d := 13) (n := 347700) (k := 1800) (by decide +kernel)
  have part349500 : ∀ i, 349500 ≤ i → i < 351300 → Good i :=
    rows_sound (g := 18366) (d := 13) (n := 349500) (k := 1800) (by decide +kernel)
  have part351300 : ∀ i, 351300 ≤ i → i < 353100 → Good i :=
    rows_sound (g := 18460) (d := 13) (n := 351300) (k := 1800) (by decide +kernel)
  have part353100 : ∀ i, 353100 ≤ i → i < 354900 → Good i :=
    rows_sound (g := 18554) (d := 13) (n := 353100) (k := 1800) (by decide +kernel)
  have part354900 : ∀ i, 354900 ≤ i → i < 356700 → Good i :=
    rows_sound (g := 18648) (d := 13) (n := 354900) (k := 1800) (by decide +kernel)
  have part356700 : ∀ i, 356700 ≤ i → i < 358500 → Good i :=
    rows_sound (g := 18742) (d := 13) (n := 356700) (k := 1800) (by decide +kernel)
  have part358500 : ∀ i, 358500 ≤ i → i < 360300 → Good i :=
    rows_sound (g := 18836) (d := 13) (n := 358500) (k := 1800) (by decide +kernel)
  exact join (join (join (join (join (join part180300 (join part182100 part183900))
    (join part185700 (join part187500 part189300)))
    (join (join part191100 (join part192900 part194700))
    (join part196500 (join part198300 part200100))))
    (join (join (join part201900 (join part203700 part205500))
    (join part207300 (join part209100 part210900)))
    (join (join part212700 (join part214500 part216300))
    (join (join part218100 part219900)
    (join part221700 part223500)))))
    (join (join (join (join part225300 (join part227100 part228900))
    (join part230700 (join part232500 part234300)))
    (join (join part236100 (join part237900 part239700))
    (join part241500 (join part243300 part245100))))
    (join (join (join part246900 (join part248700 part250500))
    (join part252300 (join part254100 part255900)))
    (join (join part257700 (join part259500 part261300))
    (join (join part263100 part264900)
    (join part266700 part268500))))))
    (join (join (join (join (join part270300 (join part272100 part273900))
    (join part275700 (join part277500 part279300)))
    (join (join part281100 (join part282900 part284700))
    (join part286500 (join part288300 part290100))))
    (join (join (join part291900 (join part293700 part295500))
    (join part297300 (join part299100 part300900)))
    (join (join part302700 (join part304500 part306300))
    (join (join part308100 part309900)
    (join part311700 part313500)))))
    (join (join (join (join part315300 (join part317100 part318900))
    (join part320700 (join part322500 part324300)))
    (join (join part326100 (join part327900 part329700))
    (join part331500 (join part333300 part335100))))
    (join (join (join part336900 (join part338700 part340500))
    (join part342300 (join part344100 part345900)))
    (join (join part347700 (join part349500 part351300))
    (join (join part353100 part354900)
    (join part356700 part358500))))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6a00f18b3b0a3bef5dab435e92af5e6357ddcc1/reductions/oeis-a067182.R1.lean (via LTS Wiki)
private theorem suffix (q r : ℕ) :
    Nat.fib (r + 300*q) % 100 = Nat.fib r % 100 := by
  have step (n : ℕ) : Nat.fib (n+300) % 100 = Nat.fib n % 100 ∧
      Nat.fib (n+300+1) % 100 = Nat.fib (n+1) % 100 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change Nat.fib ((n+300)+2) % 100 = Nat.fib (n+2) % 100
      rw [Nat.fib_add_two, Nat.fib_add_two (n := n), Nat.add_mod, ih.1, ih.2, ← Nat.add_mod]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, (step _).1, ih]

/-- The gap bound over the full interval is sharp, attained at a unique index. -/
theorem interval {n : ℕ} (hn : 180300 ≤ n) (ht : n < 360300) :
    digitSum (Nat.fib n) + 8804 ≤ n ∧
      (digitSum (Nat.fib n) + 8804 = n ↔ n = 182673) :=
  (bounds (n := n) (v := digitSum (Nat.fib n)) (allRows n hn ht)).1

/-- Only one smaller gap occurs on the full interval, and its residue is 18. -/
theorem filtered {q r : ℕ} (h : 600 < q) (hq : q ≤ 1200) (hr : r < 300)
    (hh : 50 ≤ Nat.fib r % 100) :
    digitSum (Nat.fib (r + 300*q)) + 8938 ≤ r + 300*q ∧
      (digitSum (Nat.fib (r + 300*q)) + 8938 = r + 300*q ↔ r + 300*q = 183530) := by
  have he : r + 300*q ≠ 182673 := by
    intro ht
    have hr' : r = 273 := by omega
    subst r
    have h₀ : Nat.fib 273 % 100 = 18 := by rw [← Nat.fastFib_eq]; decide +kernel
    omega
  exact (bounds (n := r + 300*q) (v := digitSum (Nat.fib (r + 300*q)))
    (allRows _ (by omega) (by omega))).2 he

theorem admissible : 600 < 611 ∧ 611 ≤ 1200 ∧ 230 < 300 ∧
    50 ≤ Nat.fib 230 % 100 ∧ 230 + 300 * 611 = 183530 := by
  rw [← Nat.fastFib_eq]
  decide +kernel

private theorem solve : OMA.R_oeis_a067182_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q r h hq _ hr _ hh
  have bound := (filtered h hq hr hh).1
  have period := suffix q r
  rw [peel (Nat.fib (r+300*q)), peel (Nat.fib (r+300*q) / 10), Nat.div_div_eq_div_mul] at bound
  change Nat.fib (r+300*q) % 10 +
    (Nat.fib (r+300*q) / 10 % 10 + digitSum (Nat.fib (r+300*q) / 100)) + 8938 ≤ r+300*q at bound
  have ones := congrArg (fun x : ℕ => x % 10) period
  change Nat.fib (r+300*q) % 100 % 10 = Nat.fib r % 100 % 10 at ones
  simp only [Nat.mod_mod_of_dvd _ (show 10 ∣ 100 by decide)] at ones
  have tens := congrArg (fun x : ℕ => x / 10) period
  change Nat.fib (r+300*q) % (10*10) / 10 = Nat.fib r % 100 / 10 at tens
  rw [Nat.mod_mul_right_div_self] at tens
  omega

end FibGap360300

theorem OMA.solution : OMA.R_oeis_a067182_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact FibGap360300.solve

