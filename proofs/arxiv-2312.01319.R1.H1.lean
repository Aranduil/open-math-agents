import OMAReductions.R_arxiv_2312_01319_R1
import Mathlib.Analysis.SpecificLimits.Basic

-- Proof of step arxiv-2312.01319.R1.H1 (Falconer 1984 / Eigen 1985):
-- Every set of reals containing a sub-exponential convergent sequence fails to
-- embed affinely into a positive-measure periodic-excision subset of [0, 1].
-- Credit: @dynamicwebpaige

open MeasureTheory Set Filter in
theorem OMA.solution : OMA.R_arxiv_2312_01319_R1.H1 := by
  intro A ⟨L, x, hxA, hxne, hxtend, hratio⟩
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  have hε1 (k) : (ε k : ℝ) ≤ 1 := by
    exact_mod_cast (ENNReal.coe_lt_one_iff.1 ((ENNReal.le_tsum k).trans_lt hsum)).le
  have hdist (n) : 0 < |x n - L| := abs_pos.2 (sub_ne_zero.2 (hxne n))
  have hN (k) : ∃ N, ∀ n ≥ N, |x (n + 1) - x n| ≤ ε k / 8 * |x n - L| :=
    eventually_atTop.1 <| (hratio.eventually_le_const (div_pos (NNReal.coe_pos.2 (hε k)) (by norm_num : (0 : ℝ) < 8))).mono
      fun n h => (div_le_iff₀ (hdist n)).1 h
  choose N hN using hN
  choose M hM using fun k : ℕ => exists_nat_gt (((k : ℝ) + 1) / |x (N k) - L|)
  have hm (k) : (0 : ℝ) < M k := lt_trans (by have := hdist (N k); positivity) (hM k)
  let U : ℕ → Set ℝ := fun k => ⋃ j : ℤ, Ioo ((j : ℝ) / M k) ((j + ε k) / M k)
  have hvol (k) : volume (Icc (0 : ℝ) 1 ∩ U k) ≤ ε k := by
    refine (measure_mono (t := ⋃ j ∈ Finset.range (M k), Ioo ((j : ℝ) / M k) (((j : ℝ) + ε k) / M k)) ?_).trans
      ((measure_biUnion_finset_le _ _).trans_eq ?_)
    · rintro z ⟨⟨hz0, hz1⟩, hz⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      have h := hj
      rw [mem_Ioo, div_lt_iff₀ (hm k), lt_div_iff₀ (hm k)] at h
      have h0 : (-1 : ℤ) < j := by exact_mod_cast (show (-1 : ℝ) < j by nlinarith [hε1 k, hm k])
      have h1 : j < M k := by exact_mod_cast (show (j : ℝ) < M k by nlinarith [hm k])
      lift j to ℕ using by omega
      exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), by simpa using hj⟩
    · simp only [Real.volume_Ioo, ← sub_div, add_sub_cancel_left]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ (hm k).ne', ENNReal.ofReal_coe_nnreal]
  refine ⟨Icc 0 1 \ ⋃ k, U k, measurableSet_Icc.diff (.iUnion fun _ => .iUnion fun _ => measurableSet_Ioo), ?_,
    fun c d hd hsub => ?_⟩
  · rw [← sdiff_self_inter, inter_iUnion]
    exact (tsub_pos_of_lt (((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hvol)).trans_lt
      (by simpa using hsum))).trans_le le_measure_sdiff
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / |d|)
  have key (w t : ℝ) (h0 : 0 < t + ε k) (h3 : t ≤ 3) (h4 : 4 ≤ w * (x (N k) - L)) :
      ∃ n, t < w * (x n - L) ∧ w * (x n - L) < t + ε k := by
    by_contra h
    have H : ∀ n ≥ N k, t + ε k ≤ w * (x n - L) := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => linarith [hε1 k]
      | succ n hn ih =>
        refine not_lt.1 fun h' => h ⟨n + 1, ?_, h'⟩
        have hstep := mul_le_mul_of_nonneg_left (hN k n hn) (abs_nonneg w)
        rw [mul_left_comm, ← abs_mul, ← abs_mul, abs_of_pos (h0.trans_le ih)] at hstep
        nlinarith [neg_le_of_abs_le hstep, hε1 k,
          mul_nonneg (sub_nonneg.2 ih) (show (0 : ℝ) ≤ 8 - ε k by linarith [hε1 k]),
          mul_pos (NNReal.coe_pos.2 (hε k)) (show (0 : ℝ) < 8 - t - ε k by linarith [hε1 k])]
    have hlim : Tendsto (fun n => w * (x n - L)) atTop (nhds 0) := by
      simpa using (hxtend.sub_const L).const_mul w
    linarith [ge_of_tendsto hlim (eventually_atTop.2 ⟨_, H⟩)]
  suffices ∃ (n : ℕ) (j : ℤ), (j : ℝ) < M k * (c + d * x n) ∧ M k * (c + d * x n) < j + ε k by
    obtain ⟨n, j, h1, h2⟩ := this
    exact ((hsub ⟨x n, hxA n, rfl⟩).2
      (mem_iUnion₂.2 ⟨k, j, (div_lt_iff₀' (hm k)).2 h1, (lt_div_iff₀' (hm k)).2 h2⟩)).elim
  have h4 : 4 ≤ |M k * d * (x (N k) - L)| := by
    have h1 := (div_lt_iff₀ (hdist _)).1 (hM k)
    have h2 := (div_lt_iff₀ (abs_pos.2 hd)).1 hk
    rw [abs_mul, abs_mul, Nat.abs_cast]
    nlinarith [mul_le_mul_of_nonneg_right h1.le (abs_nonneg d), abs_nonneg d]
  have := Int.floor_le (M k * (c + d * L))
  have := Int.lt_floor_add_one (M k * (c + d * L))
  rcases le_abs.1 h4 with h | h
  · obtain ⟨n, h1, h2⟩ := key (M k * d) (⌊M k * (c + d * L)⌋ + 2 - M k * (c + d * L))
      (by linarith [(ε k).coe_nonneg]) (by linarith) h
    exact ⟨n, ⌊M k * (c + d * L)⌋ + 2, by push_cast; linarith, by push_cast; linarith⟩
  · obtain ⟨n, h1, h2⟩ := key (-(M k * d)) (M k * (c + d * L) - (⌊M k * (c + d * L)⌋ - 2) - ε k)
      (by linarith) (by linarith [(ε k).coe_nonneg]) (by linarith)
    exact ⟨n, ⌊M k * (c + d * L)⌋ - 2, by push_cast; linarith, by push_cast; linarith⟩
