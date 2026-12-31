import OMAStatements.S_mo_441860_c2
import Mathlib

namespace OMA.P_mo_441860_c2
open OMA.S_mo_441860_c2

lemma rs_zero : rs 0 = 1 := by simp [rs, rsCount]

lemma rs_bit (n b : ℕ) (hb : b < 2) :
    rs (2 * n + b) = rs n * (if b = 1 ∧ n % 2 = 1 then -1 else 1) := by
  by_cases h0 : 2 * n + b = 0
  · have hn : n = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hn hb0; simp [rs_zero]
  have hd : Nat.digits 2 (2 * n + b) = b :: Nat.digits 2 n := by
    rw [Nat.digits_def' (by norm_num) (by omega)]
    rw [show (2 * n + b) % 2 = b by omega, show (2 * n + b) / 2 = n by omega]
  by_cases hn : n = 0
  · subst hn
    have hb1 : b = 1 := by omega
    subst hb1
    simp [rs, rsCount]
  have hd2 : Nat.digits 2 n = n % 2 :: Nat.digits 2 (n / 2) :=
    Nat.digits_def' (by norm_num) (by omega)
  have hc : rsCount (2 * n + b) = rsCount n + (if b = 1 ∧ n % 2 = 1 then 1 else 0) := by
    unfold rsCount
    rw [hd, hd2]
    simp only [List.tail_cons, List.zip_cons_cons, List.count_cons]
    congr 1
    by_cases h : b = 1 ∧ n % 2 = 1
    · rw [if_pos h]; simp [h.1, h.2]
    · rw [if_neg h]
      simp only [beq_iff_eq, Prod.mk.injEq, ite_eq_right_iff, one_ne_zero, imp_false]
      exact h
  unfold rs
  rw [hc, pow_add]
  split_ifs <;> simp

lemma rs_one : rs 1 = 1 := by
  have := rs_bit 0 1 (by norm_num); simpa [rs_zero] using this

lemma rs_two : rs 2 = 1 := by
  have := rs_bit 1 0 (by norm_num); simpa [rs_one] using this

lemma rs_three : rs 3 = -1 := by
  have := rs_bit 1 1 (by norm_num); simpa [rs_one] using this

/-- Block lemma: the digits of `a` above position `j` and of `m < 2^j` interact only through the
lowest digit of `a`. -/
lemma blk (j : ℕ) : ∀ a m : ℕ, m < 2 ^ j → rs (2 ^ j * a + m) = rs a * rs (2 ^ j * (a % 2) + m) := by
  induction j with
  | zero =>
    intro a m hm
    have : m = 0 := by simpa using hm
    subst this
    simp only [pow_zero, one_mul, add_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
    · rw [rs_zero, mul_one]
    · rw [rs_one, mul_one]
  | succ j ih =>
    intro a m hm
    have hm2 : m / 2 < 2 ^ j := by rw [pow_succ] at hm; omega
    have e1 : 2 ^ (j + 1) * a + m = 2 * (2 ^ j * a + m / 2) + m % 2 := by
      rw [pow_succ]; have := Nat.div_add_mod m 2; nlinarith
    have e2 : 2 ^ (j + 1) * (a % 2) + m = 2 * (2 ^ j * (a % 2) + m / 2) + m % 2 := by
      rw [pow_succ]; have := Nat.div_add_mod m 2; nlinarith
    have hpar : (2 ^ j * a) % 2 = (2 ^ j * (a % 2)) % 2 := by
      rw [Nat.mul_mod, Nat.mul_mod (2 ^ j) (a % 2), Nat.mod_mod]
    have hX : (2 ^ j * a + m / 2) % 2 = (2 ^ j * (a % 2) + m / 2) % 2 := by omega
    rw [e1, e2, rs_bit _ _ (Nat.mod_lt _ (by norm_num)), rs_bit _ _ (Nat.mod_lt _ (by norm_num)),
      ih a (m / 2) hm2, hX]
    ring

lemma rs_hi (j m : ℕ) (hm : m < 2 ^ j) : rs (2 ^ (j + 1) + m) = rs m := by
  have := blk j 2 m hm
  rw [show 2 ^ j * 2 = 2 ^ (j + 1) by rw [pow_succ]] at this
  rw [this, rs_two]; simp

lemma rs_hi3 (j m : ℕ) (hm : m < 2 ^ j) : rs (2 ^ (j + 1) + 2 ^ j + m) = - rs (2 ^ j + m) := by
  have := blk j 3 m hm
  rw [show 2 ^ j * 3 = 2 ^ (j + 1) + 2 ^ j by rw [pow_succ]; ring] at this
  rw [this, rs_three]; simp


open Finset

/-- Partial sums of the Rudin-Shapiro series at `z`. -/
noncomputable def S (z : ℂ) (N : ℕ) : ℂ := ∑ n ∈ range N, (rs n : ℂ) * z ^ n

/-- Partial sums of the companion series starting at `2^j`. -/
noncomputable def Bf (z : ℂ) (j R : ℕ) : ℂ := ∑ m ∈ range R, (rs (2 ^ j + m) : ℂ) * z ^ m

lemma S_split (z : ℂ) (j R : ℕ) : S z (2 ^ j + R) = S z (2 ^ j) + z ^ (2 ^ j) * Bf z j R := by
  unfold S Bf
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl (fun x _ => ?_)
  rw [pow_add]; ring

lemma Bf_low (z : ℂ) (j R : ℕ) (hR : R ≤ 2 ^ j) : Bf z (j + 1) R = S z R := by
  unfold S Bf
  refine sum_congr rfl (fun x hx => ?_)
  rw [rs_hi j x (lt_of_lt_of_le (mem_range.1 hx) hR)]

lemma Bf_split (z : ℂ) (j R : ℕ) (hR : R ≤ 2 ^ j) :
    Bf z (j + 1) (2 ^ j + R) = S z (2 ^ j) - z ^ (2 ^ j) * Bf z j R := by
  have h1 := Bf_low z j (2 ^ j) le_rfl
  unfold Bf at h1 ⊢
  rw [sum_range_add, h1, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl (fun x hx => ?_)
  rw [← add_assoc, rs_hi3 j x (lt_of_lt_of_le (mem_range.1 hx) hR), pow_add]
  push_cast; ring

lemma par (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    ‖S z (2 ^ j)‖ ^ 2 + ‖Bf z j (2 ^ j)‖ ^ 2 = 2 ^ (j + 1) := by
  induction j with
  | zero => simp [S, Bf, rs_zero, rs_one]; norm_num
  | succ j ih =>
    have e : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    rw [e, S_split, Bf_split z j _ le_rfl]
    have hw : ‖z ^ (2 ^ j)‖ = 1 := by rw [norm_pow, hz, one_pow]
    have := parallelogram_law_with_norm ℝ (S z (2 ^ j)) (z ^ (2 ^ j) * Bf z j (2 ^ j))
    rw [this, norm_mul, hw, one_mul, ih]
    ring

lemma bnd (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) : ∀ R ≤ 2 ^ j,
    ‖S z R‖ ≤ (2 + Real.sqrt 2) * Real.sqrt 2 ^ j ∧
      ‖Bf z j R‖ ≤ (2 + Real.sqrt 2) * Real.sqrt 2 ^ j := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  induction j with
  | zero =>
    intro R hR
    simp only [pow_zero, mul_one]
    have hc : (1 : ℝ) ≤ 2 + Real.sqrt 2 := by linarith
    interval_cases R
    · simp [S, Bf]; linarith
    · simp [S, Bf, rs_zero, rs_one]; linarith
  | succ j ih =>
    intro R hR
    have hsj : 0 ≤ Real.sqrt 2 ^ j := pow_nonneg hs0 j
    have hmono : (2 + Real.sqrt 2) * Real.sqrt 2 ^ j ≤ (2 + Real.sqrt 2) * Real.sqrt 2 ^ (j + 1) := by
      rw [pow_succ]; nlinarith
    -- the full block
    have hA : ‖S z (2 ^ j)‖ ≤ Real.sqrt 2 ^ (j + 1) := by
      have h := par z hz j
      have h2 : ‖S z (2 ^ j)‖ ^ 2 ≤ (Real.sqrt 2 ^ (j + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul, hs2]
        nlinarith [sq_nonneg ‖Bf z j (2 ^ j)‖]
      exact pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg hs0 _) (by norm_num) |>.1 h2
    have key : Real.sqrt 2 ^ (j + 1) + (2 + Real.sqrt 2) * Real.sqrt 2 ^ j =
        (2 + Real.sqrt 2) * Real.sqrt 2 ^ (j + 1) := by
      rw [pow_succ]; linear_combination (-(Real.sqrt 2 ^ j)) * hs2
    have hw : ‖z ^ (2 ^ j)‖ = 1 := by rw [norm_pow, hz, one_pow]
    by_cases hRj : R ≤ 2 ^ j
    · obtain ⟨h1, -⟩ := ih R hRj
      rw [Bf_low z j R hRj]
      exact ⟨h1.trans hmono, h1.trans hmono⟩
    · obtain ⟨R', rfl⟩ : ∃ R', R = 2 ^ j + R' := ⟨R - 2 ^ j, by omega⟩
      have hR' : R' ≤ 2 ^ j := by rw [pow_succ] at hR; omega
      obtain ⟨-, h2⟩ := ih R' hR'
      rw [S_split, Bf_split z j R' hR']
      constructor
      · calc ‖S z (2 ^ j) + z ^ (2 ^ j) * Bf z j R'‖
            ≤ ‖S z (2 ^ j)‖ + ‖z ^ (2 ^ j) * Bf z j R'‖ := norm_add_le _ _
          _ ≤ Real.sqrt 2 ^ (j + 1) + (2 + Real.sqrt 2) * Real.sqrt 2 ^ j := by
            rw [norm_mul, hw, one_mul]; exact add_le_add hA h2
          _ = _ := key
      · calc ‖S z (2 ^ j) - z ^ (2 ^ j) * Bf z j R'‖
            ≤ ‖S z (2 ^ j)‖ + ‖z ^ (2 ^ j) * Bf z j R'‖ := norm_sub_le _ _
          _ ≤ Real.sqrt 2 ^ (j + 1) + (2 + Real.sqrt 2) * Real.sqrt 2 ^ j := by
            rw [norm_mul, hw, one_mul]; exact add_le_add hA h2
          _ = _ := key

lemma S_bound (z : ℂ) (hz : ‖z‖ = 1) (N : ℕ) :
    ‖S z N‖ ≤ (2 + 2 * Real.sqrt 2) * Real.sqrt (N : ℝ) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp [S]
  set L := Nat.log 2 N with hL
  have hlt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hle : 2 ^ L ≤ N := Nat.pow_log_le_self 2 hN.ne'
  obtain ⟨h, -⟩ := bnd z hz (L + 1) N hlt.le
  have hsL : Real.sqrt 2 ^ L ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (pow_nonneg hs0 _) (by positivity), ← pow_mul, mul_comm, pow_mul, hs2]
    exact_mod_cast hle
  calc ‖S z N‖ ≤ (2 + Real.sqrt 2) * Real.sqrt 2 ^ (L + 1) := h
    _ = (2 + 2 * Real.sqrt 2) * Real.sqrt 2 ^ L := by
      rw [pow_succ]; linear_combination (Real.sqrt 2 ^ L) * hs2
    _ ≤ (2 + 2 * Real.sqrt 2) * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_left hsL (by positivity)

lemma fourier (N : ℕ) [NeZero N] (ξ : ZMod N) :
    (∑ x : ZMod N, (fRS N x : ℂ) * ZMod.stdAddChar (-(ξ * x))) =
      S (ZMod.stdAddChar (-ξ)) N := by
  unfold S
  refine Finset.sum_nbij' (fun x => x.val) (fun n => (n : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro n _; exact mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro n hn; exact ZMod.val_cast_of_lt (mem_range.1 hn)
  · intro x _
    simp only [fRS]
    congr 1
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    congr 1; ring

theorem sol : type_of% @OMA.S_mo_441860_c2.main := by
  refine ⟨fun N x => ?_, fun p _ k ξ => ?_⟩
  · unfold fRS rs; exact neg_one_pow_eq_or ℤ _
  · rw [fourier]
    apply S_bound
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]

end OMA.P_mo_441860_c2

theorem OMA.solution : type_of% @OMA.S_mo_441860_c2.main := OMA.P_mo_441860_c2.sol
