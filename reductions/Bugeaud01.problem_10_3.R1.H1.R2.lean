import OMAReductions.R_Bugeaud01_problem_10_3_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.Ring.Abs

/-!
# One integer base per dyadic block for Waldschmidt's bound

At block j and width w = k*j, use M = 12*2^j + w bits of precision to
approximate e by A / 2^M. The same A works for all n in the block.
The two tests ask for a one and a zero in the w bits immediately below
position M*n of A^n (bits numbered from zero). They use only naturals.
The reverse implication lets the width increase without a stability
assumption on carries as the base changes.

Compare the Taylor approximations to exp(n) in Bugeaud01.waldschmidt.R2
and .R1.H1.R3. Here only exp(1) is approximated, before taking powers.
-/

-- Reduction Bugeaud01.problem_10_3.R1.H1.R2 of step Bugeaud01.problem_10_3.R1.H1
-- Credit: @kumagi

namespace OMA.R_Bugeaud01_problem_10_3_R1_H1_R2

open Finset

def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ, 1 ≤ j →
    let M := 12 * 2^j + k*j
    let A := (2^M * ∑ i ∈ range M, M.factorial / i.factorial) / M.factorial
    ∀ n : ℕ, 2^j ≤ n → n < 2^(j+1) →
      ∃ i : ℕ, M*n - k*j ≤ i ∧ i < M*n ∧ (A^n).testBit i = true

def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ, 1 ≤ j →
    let M := 12 * 2^j + k*j
    let A := (2^M * ∑ i ∈ range M, M.factorial / i.factorial) / M.factorial
    ∀ n : ℕ, 2^j ≤ n → n < 2^(j+1) →
      ∃ i : ℕ, M*n - k*j ≤ i ∧ i < M*n ∧ (A^n).testBit i = false

lemma high_bit (x r L : ℕ) (h : x < 2^L) :
    (∃ i : ℕ, r ≤ i ∧ i < L ∧ x.testBit i = true) ↔ 2^r ≤ x := by
  constructor
  · rintro ⟨i,hr,_,hi⟩
    by_contra! hx
    have hz := Nat.testBit_eq_false_of_lt (hx.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hr))
    simp [hz] at hi
  · intro hx
    have hn : x ≠ 0 := (lt_of_lt_of_le (by positivity) hx).ne'
    exact ⟨x.log2, (Nat.le_log2 hn).mpr hx, (Nat.log2_lt hn).mpr h, Nat.testBit_log2 hn⟩

lemma bits (x r L : ℕ) :
    ((∃ i : ℕ, r ≤ i ∧ i < L ∧ x.testBit i = true) ∧
     (∃ i : ℕ, r ≤ i ∧ i < L ∧ x.testBit i = false)) ↔
    2^r ≤ min (x % 2^L) (2^L - (x % 2^L + 1)) := by
  have hr := Nat.mod_lt x (by positivity : 0 < 2^L)
  rw [le_min_iff, ← high_bit _ _ _ hr,
    ← high_bit _ _ L (by omega : 2^L - (x % 2^L + 1) < 2^L)]
  constructor
  · rintro ⟨⟨i,hi,hil,hb⟩,⟨j,hj,hjl,hc⟩⟩
    exact ⟨⟨i,hi,hil,by simp [Nat.testBit_mod_two_pow,hil,hb]⟩,
      ⟨j,hj,hjl,by rw [Nat.testBit_two_pow_sub_succ hr]; simp [hjl,hc]⟩⟩
  · rintro ⟨⟨i,hi,hil,hb⟩,⟨j,hj,hjl,hc⟩⟩
    rw [Nat.testBit_two_pow_sub_succ hr] at hc
    exact ⟨⟨i,hi,hil,by simpa [hil] using hb⟩, ⟨j,hj,hjl,by simpa [hjl] using hc⟩⟩

-- Adapted from @bravehon8690's Bugeaud01.waldschmidt.R1.H1.R3.
lemma residue_dist (A D : ℕ) (h : 0 < D) :
    distToNearestInt ((A:ℝ)/D) =
      (↑(min (A%D) (D-A%D)) : ℝ)/D := by
  unfold distToNearestInt
  have dp : 0 < (D:ℝ) := by exact_mod_cast h
  have rd := Nat.mod_lt A h
  let x : ℝ := (A:ℝ)/D
  let z : ℤ := ↑(A/D)
  have eq : (D:ℝ)*(z:ℝ) + ↑(A%D) = A := by
    unfold z
    rw [Int.cast_natCast,←Nat.cast_mul,←Nat.cast_add,Nat.div_add_mod]
  have lo : x - z = (↑(A%D):ℝ)/D := by
    unfold x
    field_simp
    nlinarith
  have hi : ↑(z+1 : ℤ) - x = (↑(D-A%D):ℝ)/D := by
    rw [Nat.cast_sub rd.le]
    push_cast
    field_simp at lo ⊢
    linarith
  rw [Nat.cast_min, ← min_div_div_right dp.le, ← lo, ← hi]
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact (round_le x z).trans (le_of_eq (abs_of_nonneg (by rw [lo]; positivity)))
    · refine (round_le x (z+1)).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (by rw [hi]; positivity)]
  · rcases le_or_gt (round x) z with left|right
    · apply le_trans (min_le_left _ _)
      exact le_trans (sub_le_sub_left (Int.cast_mono left) x) (le_abs_self _)
    · have ge : (↑(z+1 : ℤ) : ℝ) ≤ (round x : ℝ) :=
        Int.cast_mono (Int.add_one_le_iff.mpr right)
      apply le_trans (min_le_right _ _)
      change _ ≤ |x - (round x : ℝ)|
      exact le_trans (by linarith : (↑(z+1 : ℤ) : ℝ) - x ≤ -(x-(round x:ℝ))) (neg_le_abs _)

lemma dist_lipschitz (x y : ℝ) :
    |distToNearestInt x - distToNearestInt y| ≤ |x-y| := by
  unfold distToNearestInt
  rw [abs_le]
  have a := (round_le x (round y)).trans (abs_sub_le x y (round y : ℝ))
  have b := (round_le y (round x)).trans (abs_sub_le y x (round x : ℝ))
  rw [abs_sub_comm y x] at b
  constructor <;> linarith

/-- Approximate e with an integer obtained entirely by natural arithmetic.
The error is at most ten units of the last place. -/
lemma approx (M : ℕ) :
    let A := (2^M * ∑ i ∈ range M, M.factorial / i.factorial) / M.factorial
    (A : ℝ) / 2^M ≤ Real.exp 1 ∧
      |Real.exp 1 - (A : ℝ) / 2^M| ≤ 10 / 2^M := by
  intro A
  let F := M.factorial
  let B := ∑ i ∈ range M, F / i.factorial
  have hf : 0 < F := Nat.factorial_pos _
  have hf' : 0 < (F : ℝ) := by exact_mod_cast hf
  have eq : (B : ℝ) / F = ∑ i ∈ range M, (1 : ℝ)^i / i.factorial := by
    unfold B
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun i hi => ?_
    have dv : i.factorial ∣ F := Nat.factorial_dvd_factorial (mem_range.mp hi).le
    rw [Nat.cast_div_charZero dv, one_pow]
    field_simp
  have lo : (B : ℝ) / F ≤ Real.exp 1 := eq ▸ Real.sum_le_exp_of_nonneg (by norm_num) _
  have tail : (2 : ℝ)^M * (Real.exp 1 - (B : ℝ) / F) ≤ 9 := by
    rw [eq]
    have ser (x : ℝ) : HasSum (fun i : ℕ => x^i / i.factorial) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    have a := (hasSum_nat_add_iff' M).mpr (ser 1)
    have b := (hasSum_nat_add_iff' M).mpr (ser 2)
    have cmp := hasSum_le (fun i => show (2 : ℝ)^M * (1^(i+M) / (i+M).factorial)
        ≤ 2^(i+M) / (i+M).factorial by
      rw [one_pow, ← mul_div_assoc, mul_one]
      gcongr <;> norm_num) (a.mul_left ((2:ℝ)^M)) b
    have he : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
    exact cmp.trans ((sub_le_self _ (sum_nonneg fun _ _ => by positivity)).trans he)
  have rem : (2:ℝ)^M * (B : ℝ) / F = A + (((2^M * B % F : ℕ) : ℝ) / F) := by
    have h : F * A + (2^M * B % F) = 2^M * B := Nat.div_add_mod _ _
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    rw [← h']
    field_simp
  have hr : ((2^M * B % F : ℕ) : ℝ) / F < 1 :=
    (div_lt_one hf').mpr (by exact_mod_cast Nat.mod_lt _ hf)
  have hx : (A : ℝ) / 2^M ≤ Real.exp 1 := by
    refine le_trans ((div_le_iff₀ (by positivity)).mpr ?_) lo
    rw [mul_comm, ← mul_div_assoc, rem]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨hx,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hx), le_div_iff₀ (by positivity), sub_mul,
    div_mul_cancel₀ _ (by positivity)]
  rw [mul_sub, ← mul_div_assoc, rem] at tail
  linarith

lemma block_error (N w n : ℕ) (_hN : 1 ≤ N) (hn : n < 2*N) :
    let M := 12*N + w
    let A := (2^M * ∑ i ∈ range M, M.factorial / i.factorial) / M.factorial
    4 * 2^w * |distToNearestInt (Real.exp n) -
      distToNearestInt ((A^n : ℕ) / ((2^(M*n) : ℕ) : ℝ))| ≤ 1 := by
  intro M A
  have hx := (approx M).1
  let x : ℝ := A / (2:ℝ)^M
  have hy : |Real.exp 1 - x| ≤ 10 / (2:ℝ)^M := (approx M).2
  have hu : max |Real.exp 1| |x| ≤ (2:ℝ)^2 := by
    have hx0 : 0 ≤ x := by unfold x; positivity
    rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg hx0]
    exact max_le (by linarith [Real.exp_one_lt_three])
      ((show x ≤ Real.exp 1 from hx).trans (by linarith [Real.exp_one_lt_three]))
  have hp : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hb : max |Real.exp 1| |x| ^ (n-1) ≤ (2:ℝ)^(2*n) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hu _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast
  rw [pow_mul, ← div_pow, show Real.exp n = Real.exp 1 ^ n by simp]
  change 4 * 2^w * |distToNearestInt (Real.exp 1 ^ n) - distToNearestInt (x^n)| ≤ 1
  refine (mul_le_mul_of_nonneg_left
    ((dist_lipschitz _ _).trans (abs_pow_sub_pow_le _ _ _)) (by positivity)).trans ?_
  calc
    _ ≤ 4 * 2^w * (10 / (2:ℝ)^M * 2^n * 2^(2*n)) := by gcongr
    _ = 40 * 2^(w+n+2*n) / (2:ℝ)^M := by rw [pow_add,pow_add]; ring
    _ ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc
        _ ≤ (2:ℝ)^6 * 2^(w+n+2*n) := by gcongr; norm_num
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold M; omega)

lemma digit_test (x L w : ℕ) (hw : w ≤ L) :
    let y := distToNearestInt ((x : ℝ) / ((2^L : ℕ) : ℝ))
    let P := (∃ i : ℕ, L-w ≤ i ∧ i < L ∧ x.testBit i = true) ∧
      (∃ i : ℕ, L-w ≤ i ∧ i < L ∧ x.testBit i = false)
    (P → 1 ≤ 2^w * y) ∧ (1 < 2^w * y → P) := by
  dsimp only
  rw [bits, residue_dist _ _ (by positivity)]
  have hp : (0:ℝ) < ((2^L : ℕ) : ℝ) := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hp, lt_div_iff₀ hp, one_mul]
  have hpow : (2:ℝ)^L = 2^w * 2^(L-w) := by rw [← pow_add, Nat.add_sub_of_le hw]
  rw [Nat.cast_pow, Nat.cast_ofNat, hpow, mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^w),
    mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 2^w)]
  norm_cast
  have := Nat.mod_lt x (by positivity : 0 < 2^L)
  omega

lemma block (j k n : ℕ) (hl : 2^j ≤ n) (hu : n < 2^(j+1)) :
    let M := 12 * 2^j + k*j
    let A := (2^M * ∑ i ∈ range M, M.factorial / i.factorial) / M.factorial
    let P := (∃ i : ℕ, M*n-k*j ≤ i ∧ i < M*n ∧ (A^n).testBit i = true) ∧
      (∃ i : ℕ, M*n-k*j ≤ i ∧ i < M*n ∧ (A^n).testBit i = false)
    let y := (2:ℝ)^(k*j) * distToNearestInt (Real.exp n)
    (P → 1/2 < y) ∧ (2 ≤ y → P) := by
  intro M A P y
  have hj : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  have hw : k*j ≤ M*n := le_trans (show k*j ≤ M by unfold M; omega)
    (Nat.le_mul_of_pos_right _ (by omega))
  rw [pow_succ'] at hu
  have herr := block_error (2^j) (k*j) n hj hu
  dsimp only at herr
  have htest := digit_test (A^n) (M*n) (k*j) hw
  let z := distToNearestInt ((A^n : ℕ) / ((2^(M*n) : ℕ) : ℝ))
  change 4 * 2^(k*j) * |distToNearestInt (Real.exp n) - z| ≤ 1 at herr
  have e : |y - 2^(k*j)*z| ≤ 1/4 := by
    unfold y
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(k*j))]
    linarith
  obtain ⟨lo,hi⟩ := abs_le.mp e
  constructor
  · intro h
    have h' : 1 ≤ (2:ℝ)^(k*j)*z := htest.1 h
    linarith
  · intro h
    apply htest.2
    change 1 < (2:ℝ)^(k*j)*z
    linarith

/-- Already a single common width multiplier suffices for the entire bound. -/
lemma sufficient (k : ℕ) (h : ∀ j : ℕ, 1 ≤ j →
    let M := 12 * 2^j + k*j
    let A := (2^M * ∑ i ∈ range M, M.factorial / i.factorial) / M.factorial
    ∀ n : ℕ, 2^j ≤ n → n < 2^(j+1) →
      (∃ i : ℕ, M*n-k*j ≤ i ∧ i < M*n ∧ (A^n).testBit i = true) ∧
      (∃ i : ℕ, M*n-k*j ≤ i ∧ i < M*n ∧ (A^n).testBit i = false)) :
    OMA.R_Bugeaud01_problem_10_3_R1.H1 := by
  refine ⟨((k+1 : ℕ) : ℝ), by positivity, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  let j := Nat.log 2 n
  have hj : 1 ≤ j := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0).mpr (by simpa)
  have hl : 2^j ≤ n := Nat.pow_log_le_self _ hn0
  have hu : n < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have low : 1/2 < (2:ℝ)^(k*j) * distToNearestInt (Real.exp n) :=
    (block j k n hl hu).1 (h j hj n hl hu)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_lt_iff_one_lt_mul₀ (by positivity)]
  have hpow : 2 * (2:ℝ)^(k*j) ≤ (n:ℝ)^(k+1) := by
    rw [mul_comm k j, pow_mul, pow_succ']
    gcongr
    exact_mod_cast hl
  have hd : 0 ≤ distToNearestInt (Real.exp n) := abs_nonneg _
  have hx := mul_le_mul_of_nonneg_right hpow hd
  nlinarith only [hx,low]

/-- The converse uses k ≥ 2r+1, where r is any natural number exceeding
the real exponent. It holds for all such k, even though A depends on k. -/
lemma necessary (h : OMA.R_Bugeaud01_problem_10_3_R1.H1) : H1 ∧ H2 := by
  obtain ⟨c,hc,hc'⟩ := h
  obtain ⟨r,hr⟩ := exists_nat_gt c
  have large (k : ℕ) (hk : 2*r+1 ≤ k) (j : ℕ) (hj : 1 ≤ j) (n : ℕ)
      (hl : 2^j ≤ n) (hu : n < 2^(j+1)) :
      2 ≤ (2:ℝ)^(k*j) * distToNearestInt (Real.exp n) := by
    have hn : 2 ≤ n := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hj) hl
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hh := (Real.rpow_le_rpow_of_exponent_le hn' (neg_le_neg hr.le)).trans_lt (hc' n hn)
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_lt_iff_one_lt_mul₀ (by positivity)] at hh
    have hex : 1 + (j+1)*r ≤ k*j := by
      nlinarith [Nat.mul_le_mul_right j hk, Nat.mul_le_mul_right r hj]
    have hpow : 2 * (n:ℝ)^r ≤ (2:ℝ)^(k*j) := by
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hex)
      rw [pow_add,pow_one,pow_mul]
      gcongr
      exact_mod_cast hu.le
    have hd : 0 ≤ distToNearestInt (Real.exp n) := abs_nonneg _
    have hx := mul_le_mul_of_nonneg_right hpow hd
    nlinarith only [hx,hh]
  constructor
  · refine ⟨2*r+1, ?_⟩
    intro k hk j hj M A n hl hu
    exact ((block j k n hl hu).2 (large k hk j hj n hl hu)).1
  · refine ⟨2*r+1, ?_⟩
    intro k hk j hj M A n hl hu
    exact ((block j k n hl hu).2 (large k hk j hj n hl hu)).2

/-- A width of three already misses the one digit at n = 3.
In particular the threshold K in H1 must be at least four. -/
lemma width_three_fails :
    let M : ℕ := 12 * 2^1 + 3*1
    let A := (2^M * ∑ i ∈ range M, M.factorial / i.factorial) / M.factorial
    ¬ ∃ i : ℕ, M*3-3*1 ≤ i ∧ i < M*3 ∧ (A^3).testBit i = true := by
  intro M A
  have hA : A = 364841611 := by
    change (2^27 * ∑ i ∈ range 27, (27 : ℕ).factorial / i.factorial) / (27 : ℕ).factorial = _
    norm_num [sum_range_succ, Nat.factorial]
  rw [hA]
  change ¬ ∃ i : ℕ, 78 ≤ i ∧ i < 81 ∧ (364841611^3 : ℕ).testBit i = true
  rintro ⟨i,hi,hj,hb⟩
  have : i = 78 ∨ i = 79 ∨ i = 80 := by omega
  rcases this with rfl | rfl | rfl <;> revert hb <;> decide

/-- For the first possible common multiplier, the two smallest inputs can
be discharged, leaving only blocks starting at four. -/
lemma width_four (h : ∀ j : ℕ, 2 ≤ j →
    let M := 12 * 2^j + 4*j
    let A := (2^M * ∑ i ∈ range M, M.factorial / i.factorial) / M.factorial
    ∀ n : ℕ, 2^j ≤ n → n < 2^(j+1) →
      (∃ i : ℕ, M*n-4*j ≤ i ∧ i < M*n ∧ (A^n).testBit i = true) ∧
      (∃ i : ℕ, M*n-4*j ≤ i ∧ i < M*n ∧ (A^n).testBit i = false)) :
    OMA.R_Bugeaud01_problem_10_3_R1.H1 := by
  apply sufficient 4
  intro j hj M A n hl hu
  by_cases hj2 : 2 ≤ j
  · exact h j hj2 n hl hu
  have hj1 : j = 1 := by omega
  subst j
  have hA : A = 729683222 := by
    change (2^28 * ∑ i ∈ range 28, (28 : ℕ).factorial / i.factorial) / (28 : ℕ).factorial = _
    norm_num [sum_range_succ, Nat.factorial]
  rw [hA]
  have : n = 2 ∨ n = 3 := by omega
  rcases this with rfl | rfl
  · exact ⟨⟨53,by decide⟩, ⟨52,by decide⟩⟩
  · exact ⟨⟨80,by decide⟩, ⟨81,by decide⟩⟩

theorem main : H1 → H2 → OMA.R_Bugeaud01_problem_10_3_R1.H1 := by
  rintro ⟨K,hK⟩ ⟨L,hL⟩
  refine sufficient (max K L) ?_
  intro j hj M A n hl hu
  exact ⟨hK _ (le_max_left _ _) j hj n hl hu, hL _ (le_max_right _ _) j hj n hl hu⟩

end OMA.R_Bugeaud01_problem_10_3_R1_H1_R2
