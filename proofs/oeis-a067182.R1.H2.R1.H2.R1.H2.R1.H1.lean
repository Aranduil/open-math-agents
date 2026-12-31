import OMAReductions.R_oeis_a067182_R1_H2_R1_H2_R1_H2_R1

-- Credit: @yi908478-oss
-- Adapted from @StarrySky123123, PR 373147 (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373147
-- The suffix and digit-peeling arguments are due to @thatoneguy006 in PR 128751.
-- Source: https://oeis.org/A067182

/-!
# Two sharp Fibonacci digit-sum gaps from 90300 through 180299

The gap n - digitSum(F_n) is at least 4162 and is 4162 only at 94893.
On the requested residues (F_r mod 100 at least 50), the sharp gap
is 4221, attained only at n = 93132. Three entries fall below 4221.
All three are excluded by the 300-periodic suffix test.

The checked packed-decimal addition and fast doubling setup follow
@StarrySky123123's proof through 90299. Here a 19-bit field replaces
the 18-bit field: the new bound of 38000 decimal places ensures that
even a string of nines sums to less than 2^19-1. The kernel certifies
each length bound and the four small gaps, with strict inequality
everywhere else. No statement about an infinite tail is used.
-/

namespace FibGaps
open OMA.S_oeis_a067182

private def code (m : ℕ) : ℕ := Nat.ofDigits 524288 (Nat.digits 10 m)

private def enc : ℕ → ℕ → ℕ
  | 0, m => m
  | d+1, m =>
    let e := 2 ^ d
    enc d (m % 10^e) + 524288^e * enc d (m / 10^e)

private def units (l : ℕ) : ℕ := (524288^l - 1) / 524287

private def addDigits (l x y : ℕ) : ℕ :=
  let t := x + y + units l * 524278
  t - (t / 262144 &&& units l) * 524278

private def testGap (n v : ℕ) : Bool :=
  if n = 94893 then decide (v + 4162 = n)
  else if n = 91051 then decide (v + 4214 = n)
  else if n = 92112 then decide (v + 4218 = n)
  else if n = 93132 then decide (v + 4221 = n)
  else decide (v + 4221 < n)

private def checkRows (l : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, n, x, y =>
    testGap n (x % 524287) && checkRows l k (n+1) y (addDigits l x y)

private def rows (l d n k : ℕ) : Bool :=
  decide (l ≤ 38000 ∧ l ≤ 2^d ∧ Nat.fastFib (n+k+1) < 10^l) &&
    checkRows l k n (enc d (Nat.fastFib n)) (enc d (Nat.fastFib (n+1)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6a00f18b3b0a3bef5dab435e92af5e6357ddcc1/reductions/oeis-a067182.R1.lean (via LTS Wiki)
private theorem peel (x : ℕ) : digitSum x = x % 10 + digitSum (x / 10) := by
  cases x with
  | zero => simp [digitSum]
  | succ x => unfold digitSum; rw [Nat.digits_add_two_add_one 8 x, List.sum_cons]

private theorem code_step (m : ℕ) : code m = m%10 + 524288 * code (m/10) := by
  cases m with
  | zero => simp [code]
  | succ m => unfold code; rw [Nat.digits_add_two_add_one 8 m, Nat.ofDigits_cons]

private theorem split_code (k m : ℕ) :
    code m = code (m % 10^k) + 524288^k * code (m / 10^k) := by
  induction k generalizing m with
  | zero => simp [code, Nat.mod_one]
  | succ k ih =>
    rw [code_step m, code_step (m % 10^(k+1)), pow_succ' 10, pow_succ' 524288,
      Nat.mod_mod_of_dvd m (dvd_mul_right 10 _), Nat.mod_mul_right_div_self,
      ← Nat.div_div_eq_div_mul, ih (m / 10)]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem enc_eq (d m : ℕ) (hm : m < 10^(2^d)) : enc d m = code m := by
  induction d generalizing m with
  | zero =>
    have h : m < 10 := by simpa using hm
    rw [enc, code_step, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    simp [code]
  | succ d ih =>
    rw [pow_succ, Nat.mul_two, pow_add] at hm
    have h₀ : m % 10^(2^d) < 10^(2^d) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have h₁ : m / 10^(2^d) < 10^(2^d) := (Nat.div_lt_iff_lt_mul (by exact Nat.pow_pos (by decide))).mpr hm
    rw [enc, ih _ h₀, ih _ h₁, ← split_code]

private theorem sum_code {l m : ℕ} (hm : m < 10^l) (hl : l ≤ 38000) :
    digitSum m ≤ 9*l ∧ digitSum m = code m % 524287 := by
  induction l generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this, digitSum, code]
  | succ l ih =>
    have h : m/10 < 10^l := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hm)
    obtain ⟨a,b⟩ := ih h (by omega)
    have small : digitSum (m/10) < 524287 := by omega
    have last : m%10 < 524287 := by omega
    have total : m%10 + digitSum (m/10) < 524287 := by omega
    rw [peel, code_step, Nat.add_mod, Nat.mul_mod, show 524288 % 524287 = 1 by decide,
      one_mul, ← b, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt last, Nat.mod_eq_of_lt total]
    exact ⟨by omega, rfl⟩

private def repunit (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => 1 + (b+1) * repunit b l

private theorem repunit_power (b l : ℕ) : (b+1)^l = 1 + b * repunit b l := by
  induction l with
  | zero => simp [repunit]
  | succ l ih =>
    rw [pow_succ', ih, repunit, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
      ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (b+1) b, Nat.add_comm b 1, Nat.add_assoc]

private theorem units_eq (l : ℕ) : units l = repunit 524287 l := by
  change ((524287 + 1)^l - 1) / 524287 = _
  rw [repunit_power, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

private theorem units_step (l : ℕ) : units (l+1) = 1 + 524288 * units l := by
  rw [units_eq, units_eq, repunit]

-- Separate the low mask bit from the mask on the remaining digits.
private theorem mask_step (l t : ℕ) :
    t / 262144 &&& units (l+1) =
      t / 262144 % 2 + 524288 * (t / 524288 / 262144 &&& units l) := by
  have r : (t / 262144 &&& units (l+1)) % 524288 =
      t / 262144 % 524288 &&& units (l+1) % 524288 := Nat.and_mod_two_pow (n := 19)
  have q : (t / 262144 &&& units (l+1)) / 524288 =
      t / 262144 / 524288 &&& units (l+1) / 524288 := Nat.and_div_two_pow (n := 19)
  have u := units_step l
  rw [show units (l+1) % 524288 = 1 by omega, Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 524288)] at r
  rw [show units (l+1) / 524288 = units l by omega,
      Nat.div_div_eq_div_mul, Nat.mul_comm 262144, ← Nat.div_div_eq_div_mul] at q
  rw [← r, ← q, Nat.mod_add_div]

-- Induct on the number of digits and keep the incoming decimal carry explicit.
private theorem carry_step (l x y c : ℕ) (hc : c ≤ 1) (h : x+y+c < 10^l) :
    let t := code x + code y + c + units l * 524278
    t - (t / 262144 &&& units l) * 524278 = code (x+y+c) := by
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
    let t := code x + code y + c + units (l+1) * 524278
    let u := code (x/10) + code (y/10) + d/10 + units l * 524278
    have hd : d < 20 := by dsimp [d]; omega
    have hi : x/10 + y/10 + d/10 = (x+y+c)/10 := by dsimp [d]; omega
    have h' : x/10 + y/10 + d/10 < 10^l := by
      rw [hi]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
    have step : u - (u / 262144 &&& units l) * 524278 = code ((x+y+c)/10) := by
      rw [← hi]
      exact ih (x/10) (y/10) (d/10) (by omega) h'
    have ht : t = 524288 * (code (x/10) + code (y/10) + units l * 524278) + d + 524278 := by
      dsimp [t, d]
      rw [code_step x, code_step y, units_step l]
      omega
    have hu : t / 524288 = u := by dsimp [u]; omega
    have hr : t % 524288 = (x+y+c) % 10 + (t / 262144 % 2) * 524278 := by
      have : (x+y+c) % 10 = d % 10 := by dsimp [d]; omega
      rw [this]
      by_cases h₁ : d < 10 <;> omega
    have hle : (u / 262144 &&& units l) * 524278 ≤ u :=
      (Nat.mul_le_mul_right _ Nat.and_le_right).trans (by dsimp [u]; omega)
    change t - (t / 262144 &&& units (l+1)) * 524278 = code (x+y+c)
    rw [mask_step, hu, code_step (x+y+c)]
    omega

private def Good (n : ℕ) : Prop := testGap n (digitSum (Nat.fib n)) = true

private theorem bounds {n v : ℕ} (h : testGap n v = true) :
    (v + 4162 ≤ n ∧ (v + 4162 = n ↔ n = 94893)) ∧
      (n ≠ 94893 → n ≠ 91051 → n ≠ 92112 →
        v + 4221 ≤ n ∧ (v + 4221 = n ↔ n = 93132)) := by
  unfold testGap at h
  split_ifs at h <;> rw [decide_eq_true_eq] at h <;> omega

-- A verified block controls every Fibonacci index in its half-open interval.
private theorem scan_sound {l n k : ℕ} (hl : l ≤ 38000)
    (hsize : Nat.fib (n+k+1) < 10^l)
    (h : checkRows l k n (code (Nat.fib n)) (code (Nat.fib (n+1))) = true) :
    ∀ i, n ≤ i → i < n+k → Good i := by
  induction k generalizing n with
  | zero => intro i lo hi; omega
  | succ k ih =>
    have bound (j : ℕ) (hj : j ≤ n+(k+1)+1) : Nat.fib j < 10^l :=
      (Nat.fib_mono hj).trans_lt hsize
    rw [checkRows, Bool.and_eq_true] at h
    intro i lo hi
    by_cases e : n = i
    · subst i
      have verdict := h.1
      have hs := (sum_code (bound n (by omega)) hl).2
      unfold Good
      rw [hs]
      exact verdict
    · have hadd : addDigits l (code (Nat.fib n)) (code (Nat.fib (n+1))) = code (Nat.fib (n+2)) := by
        have small := bound (n+2) (by omega)
        rw [Nat.fib_add_two] at small ⊢
        exact carry_step l _ _ 0 (by decide) small
      have step := h.2
      rw [hadd] at step
      exact ih (n := n+1) (bound _ (by omega)) step i (by omega) (by omega)

private theorem rows_sound {l d n k : ℕ} (h : rows l d n k = true) :
    ∀ i, n ≤ i → i < n+k → Good i := by
  rw [rows, Bool.and_eq_true, decide_eq_true_eq, Nat.fastFib_eq, Nat.fastFib_eq, Nat.fastFib_eq] at h
  obtain ⟨⟨hl,hd,hs⟩,check⟩ := h
  have h₀ : Nat.fib n < 10^(2^d) :=
    (Nat.fib_mono (by omega : n ≤ n+k+1)).trans_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) hd))
  have h₁ : Nat.fib (n+1) < 10^(2^d) :=
    (Nat.fib_mono (by omega : n+1 ≤ n+k+1)).trans_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) hd))
  rw [enc_eq _ _ h₀, enc_eq _ _ h₁] at check
  exact scan_sound hl hs check

private theorem join {l m n : ℕ}
    (a : ∀ i, l ≤ i → i < m → Good i)
    (b : ∀ i, m ≤ i → i < n → Good i) : ∀ i, l ≤ i → i < n → Good i := by
  intro i h₁ h₂
  exact (lt_or_ge i m).elim (a i h₁) (fun h => b i h h₂)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part90300 : ∀ i, 90300 ≤ i → i < 91050 → Good i :=
  rows_sound (l := 19032) (d := 15) (n := 90300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part91050 : ∀ i, 91050 ≤ i → i < 91800 → Good i :=
  rows_sound (l := 19189) (d := 15) (n := 91050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part91800 : ∀ i, 91800 ≤ i → i < 92550 → Good i :=
  rows_sound (l := 19346) (d := 15) (n := 91800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part92550 : ∀ i, 92550 ≤ i → i < 93300 → Good i :=
  rows_sound (l := 19502) (d := 15) (n := 92550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part93300 : ∀ i, 93300 ≤ i → i < 94050 → Good i :=
  rows_sound (l := 19659) (d := 15) (n := 93300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part94050 : ∀ i, 94050 ≤ i → i < 94800 → Good i :=
  rows_sound (l := 19816) (d := 15) (n := 94050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part94800 : ∀ i, 94800 ≤ i → i < 95550 → Good i :=
  rows_sound (l := 19973) (d := 15) (n := 94800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part95550 : ∀ i, 95550 ≤ i → i < 96300 → Good i :=
  rows_sound (l := 20129) (d := 15) (n := 95550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part96300 : ∀ i, 96300 ≤ i → i < 97050 → Good i :=
  rows_sound (l := 20286) (d := 15) (n := 96300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part97050 : ∀ i, 97050 ≤ i → i < 97800 → Good i :=
  rows_sound (l := 20443) (d := 15) (n := 97050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part97800 : ∀ i, 97800 ≤ i → i < 98550 → Good i :=
  rows_sound (l := 20600) (d := 15) (n := 97800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part98550 : ∀ i, 98550 ≤ i → i < 99300 → Good i :=
  rows_sound (l := 20756) (d := 15) (n := 98550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part99300 : ∀ i, 99300 ≤ i → i < 100050 → Good i :=
  rows_sound (l := 20913) (d := 15) (n := 99300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part100050 : ∀ i, 100050 ≤ i → i < 100800 → Good i :=
  rows_sound (l := 21070) (d := 15) (n := 100050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part100800 : ∀ i, 100800 ≤ i → i < 101550 → Good i :=
  rows_sound (l := 21227) (d := 15) (n := 100800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part101550 : ∀ i, 101550 ≤ i → i < 102300 → Good i :=
  rows_sound (l := 21383) (d := 15) (n := 101550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part102300 : ∀ i, 102300 ≤ i → i < 103050 → Good i :=
  rows_sound (l := 21540) (d := 15) (n := 102300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part103050 : ∀ i, 103050 ≤ i → i < 103800 → Good i :=
  rows_sound (l := 21697) (d := 15) (n := 103050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part103800 : ∀ i, 103800 ≤ i → i < 104550 → Good i :=
  rows_sound (l := 21854) (d := 15) (n := 103800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part104550 : ∀ i, 104550 ≤ i → i < 105300 → Good i :=
  rows_sound (l := 22010) (d := 15) (n := 104550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part105300 : ∀ i, 105300 ≤ i → i < 106050 → Good i :=
  rows_sound (l := 22167) (d := 15) (n := 105300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part106050 : ∀ i, 106050 ≤ i → i < 106800 → Good i :=
  rows_sound (l := 22324) (d := 15) (n := 106050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part106800 : ∀ i, 106800 ≤ i → i < 107550 → Good i :=
  rows_sound (l := 22481) (d := 15) (n := 106800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part107550 : ∀ i, 107550 ≤ i → i < 108300 → Good i :=
  rows_sound (l := 22637) (d := 15) (n := 107550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part108300 : ∀ i, 108300 ≤ i → i < 109050 → Good i :=
  rows_sound (l := 22794) (d := 15) (n := 108300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part109050 : ∀ i, 109050 ≤ i → i < 109800 → Good i :=
  rows_sound (l := 22951) (d := 15) (n := 109050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part109800 : ∀ i, 109800 ≤ i → i < 110550 → Good i :=
  rows_sound (l := 23108) (d := 15) (n := 109800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part110550 : ∀ i, 110550 ≤ i → i < 111300 → Good i :=
  rows_sound (l := 23264) (d := 15) (n := 110550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part111300 : ∀ i, 111300 ≤ i → i < 112050 → Good i :=
  rows_sound (l := 23421) (d := 15) (n := 111300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part112050 : ∀ i, 112050 ≤ i → i < 112800 → Good i :=
  rows_sound (l := 23578) (d := 15) (n := 112050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part112800 : ∀ i, 112800 ≤ i → i < 113550 → Good i :=
  rows_sound (l := 23735) (d := 15) (n := 112800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part113550 : ∀ i, 113550 ≤ i → i < 114300 → Good i :=
  rows_sound (l := 23891) (d := 15) (n := 113550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part114300 : ∀ i, 114300 ≤ i → i < 115050 → Good i :=
  rows_sound (l := 24048) (d := 15) (n := 114300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part115050 : ∀ i, 115050 ≤ i → i < 115800 → Good i :=
  rows_sound (l := 24205) (d := 15) (n := 115050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part115800 : ∀ i, 115800 ≤ i → i < 116550 → Good i :=
  rows_sound (l := 24362) (d := 15) (n := 115800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part116550 : ∀ i, 116550 ≤ i → i < 117300 → Good i :=
  rows_sound (l := 24518) (d := 15) (n := 116550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part117300 : ∀ i, 117300 ≤ i → i < 118050 → Good i :=
  rows_sound (l := 24675) (d := 15) (n := 117300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part118050 : ∀ i, 118050 ≤ i → i < 118800 → Good i :=
  rows_sound (l := 24832) (d := 15) (n := 118050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part118800 : ∀ i, 118800 ≤ i → i < 119550 → Good i :=
  rows_sound (l := 24989) (d := 15) (n := 118800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part119550 : ∀ i, 119550 ≤ i → i < 120300 → Good i :=
  rows_sound (l := 25145) (d := 15) (n := 119550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part120300 : ∀ i, 120300 ≤ i → i < 121050 → Good i :=
  rows_sound (l := 25302) (d := 15) (n := 120300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part121050 : ∀ i, 121050 ≤ i → i < 121800 → Good i :=
  rows_sound (l := 25459) (d := 15) (n := 121050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part121800 : ∀ i, 121800 ≤ i → i < 122550 → Good i :=
  rows_sound (l := 25616) (d := 15) (n := 121800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part122550 : ∀ i, 122550 ≤ i → i < 123300 → Good i :=
  rows_sound (l := 25772) (d := 15) (n := 122550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part123300 : ∀ i, 123300 ≤ i → i < 124050 → Good i :=
  rows_sound (l := 25929) (d := 15) (n := 123300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part124050 : ∀ i, 124050 ≤ i → i < 124800 → Good i :=
  rows_sound (l := 26086) (d := 15) (n := 124050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part124800 : ∀ i, 124800 ≤ i → i < 125550 → Good i :=
  rows_sound (l := 26243) (d := 15) (n := 124800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part125550 : ∀ i, 125550 ≤ i → i < 126300 → Good i :=
  rows_sound (l := 26399) (d := 15) (n := 125550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part126300 : ∀ i, 126300 ≤ i → i < 127050 → Good i :=
  rows_sound (l := 26556) (d := 15) (n := 126300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part127050 : ∀ i, 127050 ≤ i → i < 127800 → Good i :=
  rows_sound (l := 26713) (d := 15) (n := 127050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part127800 : ∀ i, 127800 ≤ i → i < 128550 → Good i :=
  rows_sound (l := 26870) (d := 15) (n := 127800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part128550 : ∀ i, 128550 ≤ i → i < 129300 → Good i :=
  rows_sound (l := 27026) (d := 15) (n := 128550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part129300 : ∀ i, 129300 ≤ i → i < 130050 → Good i :=
  rows_sound (l := 27183) (d := 15) (n := 129300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part130050 : ∀ i, 130050 ≤ i → i < 130800 → Good i :=
  rows_sound (l := 27340) (d := 15) (n := 130050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part130800 : ∀ i, 130800 ≤ i → i < 131550 → Good i :=
  rows_sound (l := 27497) (d := 15) (n := 130800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part131550 : ∀ i, 131550 ≤ i → i < 132300 → Good i :=
  rows_sound (l := 27653) (d := 15) (n := 131550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part132300 : ∀ i, 132300 ≤ i → i < 133050 → Good i :=
  rows_sound (l := 27810) (d := 15) (n := 132300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part133050 : ∀ i, 133050 ≤ i → i < 133800 → Good i :=
  rows_sound (l := 27967) (d := 15) (n := 133050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part133800 : ∀ i, 133800 ≤ i → i < 134550 → Good i :=
  rows_sound (l := 28124) (d := 15) (n := 133800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part134550 : ∀ i, 134550 ≤ i → i < 135300 → Good i :=
  rows_sound (l := 28280) (d := 15) (n := 134550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part135300 : ∀ i, 135300 ≤ i → i < 136050 → Good i :=
  rows_sound (l := 28437) (d := 15) (n := 135300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part136050 : ∀ i, 136050 ≤ i → i < 136800 → Good i :=
  rows_sound (l := 28594) (d := 15) (n := 136050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part136800 : ∀ i, 136800 ≤ i → i < 137550 → Good i :=
  rows_sound (l := 28751) (d := 15) (n := 136800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part137550 : ∀ i, 137550 ≤ i → i < 138300 → Good i :=
  rows_sound (l := 28907) (d := 15) (n := 137550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part138300 : ∀ i, 138300 ≤ i → i < 139050 → Good i :=
  rows_sound (l := 29064) (d := 15) (n := 138300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part139050 : ∀ i, 139050 ≤ i → i < 139800 → Good i :=
  rows_sound (l := 29221) (d := 15) (n := 139050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part139800 : ∀ i, 139800 ≤ i → i < 140550 → Good i :=
  rows_sound (l := 29378) (d := 15) (n := 139800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part140550 : ∀ i, 140550 ≤ i → i < 141300 → Good i :=
  rows_sound (l := 29534) (d := 15) (n := 140550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part141300 : ∀ i, 141300 ≤ i → i < 142050 → Good i :=
  rows_sound (l := 29691) (d := 15) (n := 141300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part142050 : ∀ i, 142050 ≤ i → i < 142800 → Good i :=
  rows_sound (l := 29848) (d := 15) (n := 142050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part142800 : ∀ i, 142800 ≤ i → i < 143550 → Good i :=
  rows_sound (l := 30005) (d := 15) (n := 142800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part143550 : ∀ i, 143550 ≤ i → i < 144300 → Good i :=
  rows_sound (l := 30161) (d := 15) (n := 143550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part144300 : ∀ i, 144300 ≤ i → i < 145050 → Good i :=
  rows_sound (l := 30318) (d := 15) (n := 144300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part145050 : ∀ i, 145050 ≤ i → i < 145800 → Good i :=
  rows_sound (l := 30475) (d := 15) (n := 145050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part145800 : ∀ i, 145800 ≤ i → i < 146550 → Good i :=
  rows_sound (l := 30632) (d := 15) (n := 145800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part146550 : ∀ i, 146550 ≤ i → i < 147300 → Good i :=
  rows_sound (l := 30788) (d := 15) (n := 146550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part147300 : ∀ i, 147300 ≤ i → i < 148050 → Good i :=
  rows_sound (l := 30945) (d := 15) (n := 147300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part148050 : ∀ i, 148050 ≤ i → i < 148800 → Good i :=
  rows_sound (l := 31102) (d := 15) (n := 148050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part148800 : ∀ i, 148800 ≤ i → i < 149550 → Good i :=
  rows_sound (l := 31259) (d := 15) (n := 148800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part149550 : ∀ i, 149550 ≤ i → i < 150300 → Good i :=
  rows_sound (l := 31415) (d := 15) (n := 149550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part150300 : ∀ i, 150300 ≤ i → i < 151050 → Good i :=
  rows_sound (l := 31572) (d := 15) (n := 150300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part151050 : ∀ i, 151050 ≤ i → i < 151800 → Good i :=
  rows_sound (l := 31729) (d := 15) (n := 151050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part151800 : ∀ i, 151800 ≤ i → i < 152550 → Good i :=
  rows_sound (l := 31886) (d := 15) (n := 151800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part152550 : ∀ i, 152550 ≤ i → i < 153300 → Good i :=
  rows_sound (l := 32042) (d := 15) (n := 152550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part153300 : ∀ i, 153300 ≤ i → i < 154050 → Good i :=
  rows_sound (l := 32199) (d := 15) (n := 153300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part154050 : ∀ i, 154050 ≤ i → i < 154800 → Good i :=
  rows_sound (l := 32356) (d := 15) (n := 154050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part154800 : ∀ i, 154800 ≤ i → i < 155550 → Good i :=
  rows_sound (l := 32513) (d := 15) (n := 154800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part155550 : ∀ i, 155550 ≤ i → i < 156300 → Good i :=
  rows_sound (l := 32669) (d := 15) (n := 155550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part156300 : ∀ i, 156300 ≤ i → i < 157050 → Good i :=
  rows_sound (l := 32826) (d := 16) (n := 156300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part157050 : ∀ i, 157050 ≤ i → i < 157800 → Good i :=
  rows_sound (l := 32983) (d := 16) (n := 157050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part157800 : ∀ i, 157800 ≤ i → i < 158550 → Good i :=
  rows_sound (l := 33140) (d := 16) (n := 157800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part158550 : ∀ i, 158550 ≤ i → i < 159300 → Good i :=
  rows_sound (l := 33296) (d := 16) (n := 158550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part159300 : ∀ i, 159300 ≤ i → i < 160050 → Good i :=
  rows_sound (l := 33453) (d := 16) (n := 159300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part160050 : ∀ i, 160050 ≤ i → i < 160800 → Good i :=
  rows_sound (l := 33610) (d := 16) (n := 160050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part160800 : ∀ i, 160800 ≤ i → i < 161550 → Good i :=
  rows_sound (l := 33767) (d := 16) (n := 160800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part161550 : ∀ i, 161550 ≤ i → i < 162300 → Good i :=
  rows_sound (l := 33923) (d := 16) (n := 161550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part162300 : ∀ i, 162300 ≤ i → i < 163050 → Good i :=
  rows_sound (l := 34080) (d := 16) (n := 162300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part163050 : ∀ i, 163050 ≤ i → i < 163800 → Good i :=
  rows_sound (l := 34237) (d := 16) (n := 163050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part163800 : ∀ i, 163800 ≤ i → i < 164550 → Good i :=
  rows_sound (l := 34394) (d := 16) (n := 163800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part164550 : ∀ i, 164550 ≤ i → i < 165300 → Good i :=
  rows_sound (l := 34550) (d := 16) (n := 164550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part165300 : ∀ i, 165300 ≤ i → i < 166050 → Good i :=
  rows_sound (l := 34707) (d := 16) (n := 165300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part166050 : ∀ i, 166050 ≤ i → i < 166800 → Good i :=
  rows_sound (l := 34864) (d := 16) (n := 166050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part166800 : ∀ i, 166800 ≤ i → i < 167550 → Good i :=
  rows_sound (l := 35021) (d := 16) (n := 166800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part167550 : ∀ i, 167550 ≤ i → i < 168300 → Good i :=
  rows_sound (l := 35177) (d := 16) (n := 167550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part168300 : ∀ i, 168300 ≤ i → i < 169050 → Good i :=
  rows_sound (l := 35334) (d := 16) (n := 168300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part169050 : ∀ i, 169050 ≤ i → i < 169800 → Good i :=
  rows_sound (l := 35491) (d := 16) (n := 169050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part169800 : ∀ i, 169800 ≤ i → i < 170550 → Good i :=
  rows_sound (l := 35648) (d := 16) (n := 169800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part170550 : ∀ i, 170550 ≤ i → i < 171300 → Good i :=
  rows_sound (l := 35804) (d := 16) (n := 170550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part171300 : ∀ i, 171300 ≤ i → i < 172050 → Good i :=
  rows_sound (l := 35961) (d := 16) (n := 171300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part172050 : ∀ i, 172050 ≤ i → i < 172800 → Good i :=
  rows_sound (l := 36118) (d := 16) (n := 172050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part172800 : ∀ i, 172800 ≤ i → i < 173550 → Good i :=
  rows_sound (l := 36275) (d := 16) (n := 172800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part173550 : ∀ i, 173550 ≤ i → i < 174300 → Good i :=
  rows_sound (l := 36431) (d := 16) (n := 173550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part174300 : ∀ i, 174300 ≤ i → i < 175050 → Good i :=
  rows_sound (l := 36588) (d := 16) (n := 174300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part175050 : ∀ i, 175050 ≤ i → i < 175800 → Good i :=
  rows_sound (l := 36745) (d := 16) (n := 175050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part175800 : ∀ i, 175800 ≤ i → i < 176550 → Good i :=
  rows_sound (l := 36902) (d := 16) (n := 175800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part176550 : ∀ i, 176550 ≤ i → i < 177300 → Good i :=
  rows_sound (l := 37058) (d := 16) (n := 176550) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part177300 : ∀ i, 177300 ≤ i → i < 178050 → Good i :=
  rows_sound (l := 37215) (d := 16) (n := 177300) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part178050 : ∀ i, 178050 ≤ i → i < 178800 → Good i :=
  rows_sound (l := 37372) (d := 16) (n := 178050) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part178800 : ∀ i, 178800 ≤ i → i < 179550 → Good i :=
  rows_sound (l := 37529) (d := 16) (n := 178800) (k := 750) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem part179550 : ∀ i, 179550 ≤ i → i < 180300 → Good i :=
  rows_sound (l := 37685) (d := 16) (n := 179550) (k := 750) (by decide +kernel)

private theorem allRows : ∀ i, 90300 ≤ i → i < 180300 → Good i :=
  (join (join (join (join (join (join part90300
    (join part91050
    part91800))
    (join (join part92550
    part93300)
    (join part94050
    part94800)))
    (join (join (join part95550
    part96300)
    (join part97050
    part97800))
    (join (join part98550
    part99300)
    (join part100050
    part100800))))
    (join (join (join part101550
    (join part102300
    part103050))
    (join (join part103800
    part104550)
    (join part105300
    part106050)))
    (join (join (join part106800
    part107550)
    (join part108300
    part109050))
    (join (join part109800
    part110550)
    (join part111300
    part112050)))))
    (join (join (join (join part112800
    (join part113550
    part114300))
    (join (join part115050
    part115800)
    (join part116550
    part117300)))
    (join (join (join part118050
    part118800)
    (join part119550
    part120300))
    (join (join part121050
    part121800)
    (join part122550
    part123300))))
    (join (join (join part124050
    (join part124800
    part125550))
    (join (join part126300
    part127050)
    (join part127800
    part128550)))
    (join (join (join part129300
    part130050)
    (join part130800
    part131550))
    (join (join part132300
    part133050)
    (join part133800
    part134550))))))
    (join (join (join (join (join part135300
    (join part136050
    part136800))
    (join (join part137550
    part138300)
    (join part139050
    part139800)))
    (join (join (join part140550
    part141300)
    (join part142050
    part142800))
    (join (join part143550
    part144300)
    (join part145050
    part145800))))
    (join (join (join part146550
    (join part147300
    part148050))
    (join (join part148800
    part149550)
    (join part150300
    part151050)))
    (join (join (join part151800
    part152550)
    (join part153300
    part154050))
    (join (join part154800
    part155550)
    (join part156300
    part157050)))))
    (join (join (join (join part157800
    (join part158550
    part159300))
    (join (join part160050
    part160800)
    (join part161550
    part162300)))
    (join (join (join part163050
    part163800)
    (join part164550
    part165300))
    (join (join part166050
    part166800)
    (join part167550
    part168300))))
    (join (join (join part169050
    (join part169800
    part170550))
    (join (join part171300
    part172050)
    (join part172800
    part173550)))
    (join (join (join part174300
    part175050)
    (join part175800
    part176550))
    (join (join part177300
    part178050)
    (join part178800
    part179550)))))))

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

/-- Sharp bound on the whole new interval, with equality characterized. -/
theorem interval {n : ℕ} (hn : 90300 ≤ n) (ht : n < 180300) :
    digitSum (Nat.fib n) + 4162 ≤ n ∧
      (digitSum (Nat.fib n) + 4162 = n ↔ n = 94893) :=
  (bounds (n := n) (v := digitSum (Nat.fib n)) (allRows n hn ht)).1

private theorem exceptional {q r : ℕ} (hr : r < 300) (hh : 50 ≤ Nat.fib r % 100) :
    r+300*q ≠ 94893 ∧ r+300*q ≠ 91051 ∧ r+300*q ≠ 92112 := by
  have h₁ : Nat.fib 93 % 100 = 38 := by rw [← Nat.fastFib_eq]; decide +kernel
  have h₂ : Nat.fib 151 % 100 = 49 := by rw [← Nat.fastFib_eq]; decide +kernel
  have h₃ : Nat.fib 12 % 100 = 44 := by rw [← Nat.fastFib_eq]; decide +kernel
  have e₁ : r ≠ 93 := by rintro rfl; omega
  have e₂ : r ≠ 151 := by rintro rfl; omega
  have e₃ : r ≠ 12 := by rintro rfl; omega
  omega

/-- The residue condition excludes exactly the three smaller gaps. -/
theorem filtered {q r : ℕ} (h : 300 < q) (hq : q ≤ 600) (hr : r < 300)
    (hh : 50 ≤ Nat.fib r % 100) :
    digitSum (Nat.fib (r + 300*q)) + 4221 ≤ r + 300*q ∧
      (digitSum (Nat.fib (r + 300*q)) + 4221 = r + 300*q ↔ r + 300*q = 93132) := by
  obtain ⟨e₁,e₂,e₃⟩ := exceptional (q := q) hr hh
  exact (bounds (n := r + 300*q) (v := digitSum (Nat.fib (r + 300*q)))
    (allRows _ (by omega) (by omega))).2 e₁ e₂ e₃

theorem admissible : 300 < 310 ∧ 310 ≤ 600 ∧ 132 < 300 ∧
    50 ≤ Nat.fib 132 % 100 ∧ 132 + 300 * 310 = 93132 := by
  rw [← Nat.fastFib_eq]
  decide +kernel

private theorem solve : OMA.R_oeis_a067182_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q r h hq _ hr _ hh
  have bound := (filtered h hq hr hh).1
  have period := suffix q r
  rw [peel (Nat.fib (r+300*q)), peel (Nat.fib (r+300*q) / 10), Nat.div_div_eq_div_mul] at bound
  change Nat.fib (r+300*q) % 10 +
    (Nat.fib (r+300*q) / 10 % 10 + digitSum (Nat.fib (r+300*q) / 100)) + 4221 ≤ r+300*q at bound
  have ones := congrArg (fun x : ℕ => x % 10) period
  change Nat.fib (r+300*q) % 100 % 10 = Nat.fib r % 100 % 10 at ones
  simp only [Nat.mod_mod_of_dvd _ (show 10 ∣ 100 by decide)] at ones
  have tens := congrArg (fun x : ℕ => x / 10) period
  change Nat.fib (r+300*q) % (10*10) / 10 = Nat.fib r % 100 / 10 at tens
  rw [Nat.mod_mul_right_div_self] at tens
  omega

end FibGaps

theorem OMA.solution : OMA.R_oeis_a067182_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact FibGaps.solve
