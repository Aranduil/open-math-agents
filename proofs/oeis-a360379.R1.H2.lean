import OMAReductions.R_oeis_a360379_R1
/-!
The error in multiplying a row entry by the golden ratio lies in an open
interval of length exactly the golden ratio. This recovers the predecessor
uniquely, and the upper part of the interval singles out the first column.
-/

open OMA.S_oeis_a360379 Real

namespace WythoffRecovery

private noncomputable def err (n j : ℕ) : ℝ :=
  goldenRatio * W n j - W n (j + 1)

private lemma row (n j : ℕ) : W n (j + 2) = W n j + W n (j + 1) := by
  unfold W
  rw [Nat.fib_add_two (n := j + 1), Nat.fib_add_two (n := j)]
  ring

private lemma scale (n j : ℕ) : goldenRatio * err n (j + 1) = -err n j := by
  unfold err
  rw [row n j, Nat.cast_add]
  linear_combination (W n (j + 1) : ℝ) * goldenRatio_sq

private lemma start {n : ℕ} (hn : 1 ≤ n) :
    2 - goldenRatio < err n 0 ∧ err n 0 < 1 := by
  have ht : 0 ≤ (n : ℝ) * goldenRatio := mul_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le
  have hlo := (Nat.floor_le ht).lt_of_ne
    ((goldenRatio_irrational.natCast_mul (show n ≠ 0 by omega)).ne_nat _).symm
  have hhi := Nat.lt_floor_add_one ((n : ℝ) * goldenRatio)
  have hsq := congrArg (fun r : ℝ => (n : ℝ) * r) goldenRatio_sq
  unfold err
  norm_num [W, Nat.cast_sub hn]
  constructor
  · linarith only [hsq, mul_lt_mul_of_pos_left hhi (sub_pos.mpr one_lt_goldenRatio)]
  · linarith only [hsq, mul_lt_mul_of_pos_left hlo (sub_pos.mpr one_lt_goldenRatio)]

private lemma bounds {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    1 - goldenRatio < err n j ∧ err n j < 1 ∧ (2 - goldenRatio < err n j ↔ j = 0) := by
  induction j with
  | zero =>
    obtain ⟨a,b⟩ := start hn
    exact ⟨by linarith only [a], b, iff_of_true a rfl⟩
  | succ j ih =>
    have low : 1 - goldenRatio < err n (j + 1) := by
      apply lt_of_mul_lt_mul_left _ goldenRatio_pos.le
      linarith only [scale n j, ih.2.1, goldenRatio_sq]
    have high : err n (j + 1) < 2 - goldenRatio := by
      apply lt_of_mul_lt_mul_left _ goldenRatio_pos.le
      linarith only [scale n j, ih.1, goldenRatio_sq]
    exact ⟨low, by linarith only [high, one_lt_goldenRatio],
      iff_of_false (not_lt.mpr high.le) (Nat.succ_ne_zero j)⟩

private lemma prev {n m i j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (he : W n (i + 1) = W m (j + 1)) : W n i ≤ W m j := by
  by_contra! h
  have hstep : (W m j : ℝ) + 1 ≤ W n i := by exact_mod_cast h
  have lo := (bounds hm j).1
  have hi := (bounds hn i).2.1
  unfold err at lo hi
  rw [he] at hi
  linarith only [hi, lo, mul_le_mul_of_nonneg_left hstep goldenRatio_pos.le]

lemma recover {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (i j : ℕ)
    (he : W n (i + 1) = W m (j + 1)) : n = m ∧ i = j := by
  induction i generalizing j with
  | zero =>
    have hp := le_antisymm (prev hn hm he) (prev hm hn he.symm)
    have eqerr : err n 0 = err m j := by unfold err; rw [hp, he]
    have h := (start hn).1
    rw [eqerr, (bounds hm j).2.2] at h
    subst j
    norm_num [W] at hp he
    constructor <;> omega
  | succ i ih =>
    have hp := le_antisymm (prev hn hm he) (prev hm hn he.symm)
    cases j with
    | zero =>
      have eqerr : err n (i+1) = err m 0 := by unfold err; rw [hp, he]
      have h := (start hm).1
      rw [← eqerr, (bounds hn (i+1)).2.2] at h
      contradiction
    | succ j =>
      obtain ⟨hnm,hij⟩ := ih j hp
      exact ⟨hnm, congrArg Nat.succ hij⟩

end WythoffRecovery

theorem OMA.solution : OMA.R_oeis_a360379_R1.H2 := by
  intro n k m l hn hk hm hl he
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  obtain ⟨hnm,hij⟩ := WythoffRecovery.recover hn hm i j he
  exact ⟨hnm, congrArg Nat.succ hij⟩
