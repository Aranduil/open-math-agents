import OMAReductions.R_oeis_a290735_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a290735.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze and GPT-6 (OpenAI Codex), new alternating-sum certificate for k = 615–1228.
-- Credit: Sudharsan Rajendiran for the statement of George Andrews' conjecture.
-- Credit: @tarnhold for R1, @walterreade for the interval splits.
-- Credit: @sturdy4days for the packed product, mask and formal series argument in R1.H3.R1.H1.
-- Credit: @amp2600 for the earlier 7–307 interval, and the authors of the 308–614 proof below.
-- Credit: @nijv and @Cyprick for prior numerical computations (notes 530258 and 718107).
-- Source: https://oeis.org/A290735
-- Source: https://georgeandrews1.github.io/pdf/320.pdf
-- Source: https://lefttosolve.com/p/oeis-a290735
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/179872
-- Source: https://lefttosolve.com/r/149351
-- Source: https://lefttosolve.com/r/158052
-- Source: https://lefttosolve.com/r/177185
-- Source: https://lefttosolve.com/r/177185#reductions/oeis-a290735.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a290735.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c65c6d432422289fae109044075ea0fe0063107/reductions/oeis-a290735.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386762
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c65c6d432422289fae109044075ea0fe0063107/proofs/oeis-a290735.R1.H2.R1.H2.R1.H1.lean
-- Source: https://lefttosolve.com/r/141602#proofs/oeis-a290735.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c65c6d432422289fae109044075ea0fe0063107/proofs/oeis-a290735.R1.H3.R1.H1.lean

/- We need 61 terms through degree 3685. Check the high bits and the
   geometric-series recurrences for all 144-bit coefficient slots in
   parallel. Separately accumulate the positive and negative summands
   in two integers, certifying each addition is carry-free. This leaves
   just two digits to compare at each of the 614 requested indices. -/

namespace Andrews290735

open OMA.S_oeis_a290735 (term den)
open PowerSeries

private def base : ℕ := 2^144
private def bound : ℕ := base^3686
private def mask : ℕ := 2^143 * ((bound - 1) / (base - 1))
private def safe (z : ℕ) : Bool := Nat.beq (z &&& mask) 0
private def digit (z n : ℕ) := z / base^n % base

private def step (z s : ℕ) : ℕ :=
  (z * ((base^(s * (3685/s + 1)) - 1) / (base^s - 1))) % bound

private def stages : ℕ → ℕ
  | 0 => 1
  | m+1 => step (stages m) (2*m+1)

private def invCode (m : ℕ) := step (stages (m+1)) (2*m+1)

private def valid (x s y : ℕ) : Bool :=
  safe x && safe y && Nat.beq ((x + base^s * y) % bound) y

private def rowOK (m : ℕ) : Bool :=
  valid (stages m) (2*m+1) (stages (m+1)) && valid (stages (m+1)) (2*m+1) (invCode m)

private def summand (m n : ℕ) : ℤ :=
  if m*(m+1) ≤ n then
    (-1)^m * (digit (invCode m) (n - m*(m+1)) : ℤ)
  else 0

private theorem markAux (t n : ℕ) (h : n < t) :
    (∑ i ∈ Finset.range t, ((2:ℕ)^144)^i).testBit (144*n) = true := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _ (show 1 < (2:ℕ)^144 by decide)]
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.mul_succ, if_neg (by omega), Nat.add_sub_cancel]
      exact ih n (by omega)

private theorem mark {n : ℕ} (h : n < 3686) :
    mask.testBit (143 + 144*n) = true := by
  have hbase : 1 < base := by decide
  have e (t : ℕ) : (base^t-1)/(base-1) = ∑ i ∈ Finset.range t, base^i := by
    rw [← geom_sum_mul_of_one_le hbase.le, Nat.mul_div_cancel _ (by omega)]
  rw [mask, bound, e, Nat.testBit_two_pow_mul, decide_eq_true (by omega),
    Bool.true_and, Nat.add_sub_cancel_left]
  exact markAux _ _ h

private theorem half {z n : ℕ} (hz : safe z = true) (hn : n < 3686) :
    digit z n < 2^143 := by
  rw [safe, Nat.beq_eq] at hz
  have e := congrArg (fun x : ℕ => x.testBit (143 + 144*n)) hz
  simp only [Nat.zero_testBit] at e
  rw [Nat.testBit_and, mark hn, Bool.and_true, Nat.testBit_add,
    Nat.testBit_eq_decide_div_mod_eq, Nat.pow_mul] at e
  have hnz : z / base^n / 2^143 % 2 = 0 := by
    have hb := Nat.mod_lt (z / base^n / 2^143) (by decide : 0 < 2)
    change decide (z / base^n / 2^143 % 2 = 1) = false at e
    have hne : z / base^n / 2^143 % 2 ≠ 1 := fun he => Bool.noConfusion ((decide_eq_true he).symm.trans e)
    omega
  have hd : digit z n / 2^143 = 0 := by
    change z / base^n % (2^143 * 2) / 2^143 = 0
    rw [Nat.mod_mul_right_div_self, hnz]
  have := (Nat.div_lt_iff_lt_mul (show 0 < 2^143 by decide)).mp (show digit z n / 2^143 < 1 by omega)
  simpa using this

private theorem digit_shift (z s n : ℕ) :
    digit (base^s*z) n = if s ≤ n then digit z (n-s) else 0 := by
  have hb : 0 < base := by decide
  by_cases h : s ≤ n
  · rw [if_pos h, digit, digit]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.pow_add, Nat.mul_div_mul_left _ _ (Nat.pow_pos hb)]
  · rw [if_neg h, digit]
    obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ s by omega)
    rw [e, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.pow_pos hb), Nat.mul_mod_right]

private theorem digit_add {x y n : ℕ} (h : ∀ i ≤ n, digit x i + digit y i < base) :
    digit (x+y) n = digit x n + digit y n := by
  have divs : ∀ i ≤ n, (x+y)/base^i = x/base^i + y/base^i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega),
        Nat.add_div_eq_of_add_mod_lt (h i (by omega)), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  unfold digit
  rw [divs _ le_rfl, Nat.add_mod_of_add_mod_lt (h n le_rfl)]

private theorem digit_clip (z m n : ℕ) (hn : n < m) :
    digit (z % base^m) n = digit z n := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  rw [← Nat.pow_succ]
  exact Nat.pow_dvd_pow _ hn

private theorem recurrence {x s y : ℕ} (h : valid x s y = true) (n : ℕ) (hn : n < 3686) :
    digit y n = digit x n + (if s ≤ n then digit y (n-s) else 0) := by
  simp only [valid, Bool.and_eq_true, Nat.beq_eq] at h
  have hx := h.1.1
  have hy := h.1.2
  have carry : ∀ i ≤ n, digit x i + digit (base^s*y) i < base := by
    intro i hi
    have h₁ := half hx (show i < 3686 by omega)
    have h₂ := half hy (show i-s < 3686 by omega)
    rw [digit_shift]
    change _ < 2^143 * 2
    split <;> omega
  calc
    _ = digit ((x + base^s*y) % base^3686) n := congrArg (fun z => digit z n) h.2.symm
    _ = _ := by rw [digit_clip _ _ _ hn, digit_add carry, digit_shift]

private def Represents (z : ℕ) (F : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, n < 3686 → coeff n F = (digit z n : ℚ)

private theorem represents_one : Represents 1 ((1 : PowerSeries ℚ)⁻¹) := by
  have e : (1 : PowerSeries ℚ)⁻¹ = 1 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
    simp
  rw [e]
  intro n _
  rw [PowerSeries.coeff_one, digit]
  by_cases h : n = 0
  · subst n
    norm_num [base]
  · have hg := Nat.one_lt_pow h (show 1 < base by decide)
    rw [if_neg h, Nat.div_eq_of_lt hg]
    simp

private theorem extend {F : PowerSeries ℚ} {x s y : ℕ}
    (hs : 0 < s) (hf : Represents x F⁻¹) (h : valid x s y = true) :
    Represents y (F * (1 - X^s))⁻¹ := by
  have hnz : constantCoeff ((1 : PowerSeries ℚ) - X^s) ≠ 0 := by
    rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow hs.ne', sub_zero]
    exact one_ne_zero
  have mul : (1-X^s) * (F * (1-X^s))⁻¹ = F⁻¹ := by
    rw [PowerSeries.mul_inv_rev, ← mul_assoc, PowerSeries.mul_inv_cancel _ hnz, one_mul]
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff n) mul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', hf n hn] at e
    rw [recurrence h n hn, Nat.cast_add]
    by_cases le : s ≤ n
    · rw [if_pos le, ih (n-s) (by omega) (by omega)] at e
      rw [if_pos le]
      exact sub_eq_iff_eq_add.mp e
    · rw [if_neg le, sub_zero] at e
      rw [if_neg le]
      simpa using e

private theorem prefix_correct (allRows : (List.range 61).all rowOK = true)
    (m : ℕ) (hm : m ≤ 61) :
    Represents (stages m) (∏ i ∈ Finset.range m, (1 - (X : PowerSeries ℚ)^(2*i+1)))⁻¹ := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero]
    exact represents_one
  | succ m ih =>
    have hv := List.all_eq_true.mp allRows m (List.mem_range.mpr hm)
    rw [rowOK, Bool.and_eq_true] at hv
    rw [Finset.prod_range_succ]
    exact extend (by omega) (ih (by omega)) hv.1

private theorem term_correct (allRows : (List.range 61).all rowOK = true)
    (m n : ℕ) (hm : m < 61) (hn : n < 3686) :
    coeff n (term m) = (summand m n : ℚ) := by
  have hv := List.all_eq_true.mp allRows m (List.mem_range.mpr hm)
  rw [rowOK, Bool.and_eq_true] at hv
  have h : Represents (invCode m) (den m)⁻¹ :=
    extend (by omega) (prefix_correct allRows (m+1) hm) hv.2
  have hsign : ((-1 : PowerSeries ℚ)^m) = C ((-1:ℚ)^m) := by simp
  rw [term, mul_assoc, hsign, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', summand]
  split
  · rw [h _ (by omega)]
    push_cast
    rfl
  · simp

-- Group the shifted rows according to the sign of the summand.
private def collect (parity : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 =>
    if m % 2 = parity then
      (collect parity m + base^(m*(m+1)) * invCode m) % bound
    else collect parity m

private def check (m : ℕ) : Bool :=
  rowOK m && safe (collect 0 m) && safe (collect 1 m)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem checks : (List.range 61).all check = true := by decide +kernel

private theorem rows_ok : (List.range 61).all rowOK = true := by
  rw [List.all_eq_true]
  intro m hm
  have h := List.all_eq_true.mp checks m hm
  simp only [check, Bool.and_eq_true] at h
  exact h.1.1

private theorem next_digit {m n p : ℕ} (hm : m < 61) (hn : n < 3686) (hp : p ≤ 1) :
    digit (collect p (m+1)) n = digit (collect p m) n +
      if m % 2 = p then (if m*(m+1) ≤ n then digit (invCode m) (n - m*(m+1)) else 0) else 0 := by
  rw [collect]
  split
  · have h := List.all_eq_true.mp checks m (List.mem_range.mpr hm)
    simp only [check, rowOK, valid, Bool.and_eq_true] at h
    have hx : safe (collect p m) = true := by
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact h.1.2
      · exact h.2
    have hy : safe (invCode m) = true := h.1.1.2.1.2
    have carry : ∀ i ≤ n, digit (collect p m) i + digit (base^(m*(m+1))*invCode m) i < base := by
      intro i hi
      have h₁ := half hx (show i < 3686 by omega)
      have h₂ := half hy (show i - m*(m+1) < 3686 by omega)
      rw [digit_shift]
      change _ < 2^143 * 2
      split <;> omega
    rw [bound, digit_clip _ _ _ hn, digit_add carry, digit_shift]
  · exact (Nat.add_zero _).symm

private theorem accumulated {n : ℕ} (hn : n < 3686) (r : ℕ) (hr : r ≤ 61) :
    (∑ m ∈ Finset.range r, coeff n (term m)) =
      (digit (collect 0 r) n : ℚ) - digit (collect 1 r) n := by
  induction r with
  | zero => simp [collect]
  | succ r ih =>
    have hr' : r < 61 := by omega
    rw [Finset.sum_range_succ, ih (by omega), term_correct rows_ok r n hr' hn,
      next_digit hr' hn (by decide : 0 ≤ 1), next_digit hr' hn (by decide : 1 ≤ 1)]
    unfold summand
    rw [neg_one_pow_eq_pow_mod_two]
    rcases (show r % 2 = 0 ∨ r % 2 = 1 by omega) with h | h <;>
      by_cases he : r*(r+1) ≤ n <;> simp [h, he] <;> ring

private theorem total {n : ℕ} (hn : n < 3686) :
    (∑ m ∈ Finset.range (n.sqrt+1), coeff n (term m)) =
      (digit (collect 0 61) n : ℚ) - digit (collect 1 61) n := by
  rw [← accumulated hn 61 le_rfl]
  have hle : n.sqrt < 61 := Nat.sqrt_lt.mpr (by omega)
  apply Finset.sum_subset (Finset.range_mono hle)
  intro m hm hlo
  rw [term_correct rows_ok m n (Finset.mem_range.mp hm) hn]
  have lo := Nat.succ_le_iff.mp (Nat.le_of_not_gt (mt Finset.mem_range.mpr hlo))
  have hsq := Nat.sqrt_lt.mp lo
  simp [summand, show ¬m*(m+1) ≤ n by rw [Nat.mul_succ]; omega]

private def readDigit (z n : ℕ) := (z >>> (144*n)) % base

private theorem readDigit_eq (z n : ℕ) : readDigit z n = digit z n := by
  rw [readDigit, digit, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rfl

private def test (k : ℕ) : Bool :=
  decide (readDigit (collect 1 61) (3*k+1) < readDigit (collect 0 61) (3*k+1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem values : (List.range' 615 614).all test = true := by decide +kernel

end Andrews290735

open Andrews290735

theorem OMA.solution : OMA.R_oeis_a290735_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi
  have e := List.all_eq_true.mp values k (by rw [List.mem_range'_1]; omega)
  simp only [test, decide_eq_true_eq, readDigit_eq] at e
  rw [total (by omega)]
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast Nat.succ_le_of_lt e
