import OMAStatements.S_oeis_a186232
import Mathlib

-- Credit: @Qwert-ly

namespace A186232
open Finset Filter Topology Real OMA.S_oeis_a186232

noncomputable section

-- Both triangles have the same strict interior after shifting one index.
def w (m d : ℕ) := log ((m : ℝ) / d + 1)

lemma nonneg (m d) : 0 ≤ w m d :=
  log_nonneg (le_add_of_nonneg_left (by positivity))

def area (m k : ℕ) := ∑ j ∈ range k, ∑ i ∈ range j, w m (i + j + 2)

lemma sumBound {f : ℕ → ℝ} {n : ℕ} {c : ℝ} (h : ∀ i ∈ range n, f i ≤ c) :
    ∑ i ∈ range n, f i ≤ n * c := by
  simpa using sum_le_card_nsmul _ _ _ h

lemma areaBound (m k : ℕ) : area m k ≤ (k : ℝ) * m := by
  apply sumBound
  intro j _
  calc
    _ ≤ (j : ℝ) * (m / ((j : ℝ) + 2)) := by
      apply sumBound
      intro i _
      unfold w
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_sub_cancel_right]
      push_cast
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ ≤ m := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]

-- Each old index accounts for a block of t new indices.
lemma blocks {f g : ℕ → ℝ} {t k K : ℕ} (hk : t * k ≤ K) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i r, r < t → f i ≤ g (t * i + r)) :
    t * (∑ i ∈ range k, f i) ≤ ∑ i ∈ range K, g i := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => hg i))
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, Nat.mul_succ, sum_range_add]
    refine add_le_add ih ?_
    simpa using sum_le_sum (s := range t) (fun r hr => h k r (mem_range.mp hr))

lemma scale (m k t K : ℕ) (hk : t * k ≤ K) :
    (t : ℝ) ^ 2 * area m k ≤ area (t * m) K := by
  unfold area
  rw [sq, mul_assoc, mul_sum]
  refine blocks hk (fun _ => sum_nonneg fun _ _ => nonneg ..) ?_
  intro j s hs
  refine blocks (Nat.le_add_right (t * j) s) (fun _ => nonneg ..) ?_
  intro i r hr
  have hd : (↑(t * i + r + (t * j + s) + 2) : ℝ) ≤ (t : ℝ) * ↑(i + j + 2) := by
    exact_mod_cast show t * i + r + (t * j + s) + 2 ≤ t * (i + j + 2) by
      simp only [mul_add, mul_two]
      omega
  unfold w
  apply log_le_log (by positivity)
  apply add_le_add_left
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_mul]
  nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) m)]

lemma columns (f : ℕ → ℕ → ℝ) (k : ℕ) :
    (∏ i ∈ Icc 1 k, ∏ j ∈ Icc i k, f i j) =
      ∏ j ∈ range k, ∏ i ∈ range (j + 1), f (i + 1) (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ∀ i ∈ Icc 1 (k + 1), ∏ j ∈ Icc i (k + 1), f i j =
        (∏ j ∈ Icc i k, f i j) * f i (k + 1) :=
      fun _ hi => prod_Icc_succ_top (mem_Icc.mp hi).2 _
    rw [prod_congr rfl h, prod_mul_distrib, prod_range_succ, ← ih,
      prod_Icc_succ_top (by omega) (fun i => ∏ j ∈ Icc i k, f i j)]
    simp only [Icc_eq_empty_of_lt (Nat.lt_succ_self k), prod_empty, mul_one]
    congr 1
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    simp [add_comm]

def term (m k : ℕ) (d : ℕ → ℕ) :=
  exp (area m k + ∑ j ∈ range k, w m (d j))

lemma termBounds (m k : ℕ) (d : ℕ → ℕ) (hd : ∀ j, 0 < d j) :
    exp (area m k) ≤ term m k d ∧
    term m k d ≤ exp (area m k + k * log ((m : ℝ) + 1)) := by
  unfold term
  constructor
  · exact exp_le_exp.mpr (le_add_of_nonneg_right (sum_nonneg fun _ _ => nonneg ..))
  apply exp_le_exp.mpr
  apply add_le_add_right
  apply sumBound
  intro j _
  unfold w
  exact log_le_log (by positivity) (add_le_add_left
    (div_le_self (by positivity) (by exact_mod_cast hd j)) _)

lemma factor (m d : ℕ) (x y : ℝ) (h : x = m + y) (e : y = d) (hd : 0 < d) :
    x / y = exp (w m d) := by
  rw [h, e, add_div, div_self (by positivity : (d : ℝ) ≠ 0), w, exp_log (by positivity)]

lemma castA (n k : ℕ) : (T n k : ℝ) =
    if (n - k) % 2 = 0 then term (n - k) k (fun j => j + j + 2) else 0 := by
  unfold T
  split_ifs
  · push_cast
    rw [columns, term, area, ← sum_add_distrib, exp_sum]
    apply prod_congr rfl
    intro j _
    rw [← sum_range_succ (fun i => w (n - k) (i + j + 2)), exp_sum]
    apply prod_congr rfl
    intro i _
    apply factor <;> first | positivity | (push_cast; ring)
  · simp

lemma castB (n : ℕ) : (b n : ℝ) =
    ∑ k ∈ range (n + 1), term (n - k) k (fun j => j + 1) := by
  unfold b
  push_cast
  apply sum_congr rfl
  intro k _
  rw [columns, term, area, ← sum_add_distrib, exp_sum]
  apply prod_congr rfl
  intro j _
  rw [prod_range_succ', exp_add, exp_sum]
  congr 1
  · apply prod_congr rfl
    intro i _
    apply factor <;> first | positivity | (push_cast; ring)
  · apply factor <;> first | positivity | (push_cast; ring)

-- The limiting logarithm is the supremum of the normalized interior sums.
def scores := Set.range fun p : ℕ × ℕ =>
  area p.1 p.2 / ((p.1 : ℝ) + p.2) ^ 2

lemma upper (m k : ℕ) : area m k ≤ sSup scores * ((m : ℝ) + k) ^ 2 := by
  have hb : BddAbove scores := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change area a b / ((a : ℝ) + b) ^ 2 ≤ 1
    apply div_le_one_of_le₀ _ (sq_nonneg _)
    refine (areaBound a b).trans ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  by_cases h : m = 0 ∧ k = 0
  · simp [h.1, h.2, area]
  have hp : 0 < (m : ℝ) + k := by exact_mod_cast show 0 < m + k by omega
  exact (div_le_iff₀ (by positivity)).mp (le_csSup hb ⟨(m, k), rfl⟩)

lemma errorLimit : Tendsto (fun n : ℕ =>
    ((n : ℝ) + 1) * log ((n : ℝ) + 1) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  have g := (tendsto_const_nhds (x := (1 : ℝ)) |>.add tendsto_one_div_atTop_nhds_zero_nat).mul h
  rw [mul_zero] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

def Fits (u : ℕ → ℕ → ℝ) : Prop := ∀ m k,
  0 ≤ u m k ∧
  (m % 2 = 0 → exp (area m k) ≤ u m k) ∧
  u m k ≤ exp (area m k + k * log ((m : ℝ) + 1))

lemma rowLimit (u : ℕ → ℕ → ℝ) (hu : Fits u) :
    Tendsto (fun n : ℕ => (∑ k ∈ range (n + 1), u (n - k) k) ^ ((1 : ℝ) / (n : ℝ) ^ 2))
      atTop (𝓝 (exp (sSup scores))) := by
  let R (n : ℕ) := ∑ k ∈ range (n + 1), u (n - k) k
  have lower (n m : ℕ) (hm : m ≤ n) (he : m % 2 = 0) :
      exp (area m (n - m)) ≤ R n := by
    refine ((hu m _).2.1 he).trans ?_
    have h := single_le_sum (f := fun k => u (n - k) k)
      (fun i _ => (hu _ _).1) (mem_range.mpr (show n - m < n + 1 by omega))
    rwa [Nat.sub_sub_self hm] at h
  have pos (n : ℕ) : 0 < R n := (exp_pos _).trans_le (lower n 0 (by omega) rfl)
  suffices h : Tendsto (fun n : ℕ => log (R n) / (n : ℝ) ^ 2) atTop (𝓝 (sSup scores)) by
    apply h.rexp.congr'
    filter_upwards with n
    change exp _ = R n ^ _
    rw [rpow_def_of_pos (pos n), mul_one_div]
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨_, ⟨⟨m, k⟩, rfl⟩, hx'⟩ := exists_lt_of_lt_csSup (s := scores) (Set.range_nonempty _) hx
    -- Use an even block size so that every dilated term survives the parity test.
    let t (n : ℕ) := 2 * (n / (2 * (m + k)))
    have ht : Tendsto (fun n : ℕ => (t n : ℝ) / n) atTop (𝓝 (((m : ℝ) + k)⁻¹)) := by
      have hf := (tendsto_nat_floor_mul_div_atTop
        (show 0 ≤ (↑(2 * (m + k)) : ℝ)⁻¹ by positivity)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
      simp only [Function.comp_def, inv_mul_eq_div, Nat.floor_div_eq_div] at hf
      convert (hf.const_mul 2) using 1
      · ext n
        simp [t, mul_div_assoc]
      · push_cast
        rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by norm_num), mul_one]
    have hl := (ht.pow 2).mul_const (area m k)
    rw [inv_pow, inv_mul_eq_div] at hl
    filter_upwards [hl.eventually (lt_mem_nhds hx')] with n hn
    have h : t n * m + t n * k ≤ n := by
      rw [← mul_add, show t n * (m + k) = n / (2 * (m + k)) * (2 * (m + k)) by unfold t; ring]
      exact Nat.div_mul_le_self _ _
    have e := lower n (t n * m) (by omega) (by unfold t; rw [mul_assoc]; omega)
    refine lt_of_lt_of_le hn ?_
    rw [div_pow, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (scale m k (t n) _ (by omega)).trans ((le_log_iff_exp_le (pos n)).mpr e)
  · intro x hx
    have H := (tendsto_const_nhds (x := sSup scores)).add errorLimit
    rw [add_zero] at H
    filter_upwards [H.eventually (gt_mem_nhds hx), eventually_gt_atTop 0] with n hn hn0
    refine lt_of_le_of_lt ?_ hn
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    rw [log_le_iff_le_exp (pos n)]
    let c := log ((n : ℝ) + 1)
    have hc : 0 ≤ c := log_nonneg (by simp)
    rw [show ((n : ℝ) + 1) * log ((n : ℝ) + 1) = n * c + c by ring,
      ← add_assoc, exp_add, show exp c = (n : ℝ) + 1 from exp_log (by positivity), mul_comm,
      ← Nat.cast_succ n]
    apply sumBound
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    refine (hu _ _).2.2.trans (exp_le_exp.mpr (add_le_add ?_ ?_))
    · simpa [Nat.cast_sub hkn] using upper (n - k) k
    · exact mul_le_mul (by exact_mod_cast hkn)
        (log_le_log (by positivity) (by gcongr; exact Nat.sub_le ..))
        (log_nonneg (by simp)) (by positivity)

end
end A186232

open A186232 OMA.S_oeis_a186232 Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a186232.main := by
  refine ⟨exp (sSup scores), ?_, ?_⟩
  · simp only [a, Rat.cast_sum, castA]
    apply rowLimit (fun m k => if m % 2 = 0 then term m k (fun j => j + j + 2) else 0)
    intro m k
    obtain ⟨hl, hu⟩ := termBounds m k (fun j => j + j + 2) (by intros; omega)
    simp only
    split_ifs with h
    · exact ⟨(exp_pos _).le.trans hl, fun _ => hl, hu⟩
    · exact ⟨le_rfl, fun he => (h he).elim, (exp_pos _).le⟩
  · simp only [castB]
    apply rowLimit (fun m k => term m k (fun j => j + 1))
    intro m k
    obtain ⟨hl, hu⟩ := termBounds m k (fun j => j + 1) (by intros; omega)
    exact ⟨(exp_pos _).le.trans hl, fun _ => hl, hu⟩
