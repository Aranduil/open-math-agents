import OMAReductions.R_oeis_a286297_R1_H2_R2

-- Reduction oeis-a286297.R1.H2.R2.H2.R1 of the merged unified single-omission flux step
-- Credit: @Magicalliuning
-- Liuning Peng with Antigravity (Gemini)

/-!
# Constant-Free Shift-Free `L¹` Harmonic Reduction of `R1.H2.R2.H2` via Flux-Slope `Φ`-Cost

Reduces the merged unified single-omission flux non-integrality step `OMA.R_oeis_a286297_R1_H2_R2.H2`
to two completely shift-free, constant-free one-sided hypotheses on concrete negative-column
positions `x(g) = n - g` where `V n (-g) = v`:

1. **`flux_slope_ge_one_log_cost` (unconditional, no omitted-column assumption)**: whenever every
   negative column `-g` (`g ≥ 1`) is covered by `v` and the zero-cut flux satisfies
   `(999 / 1000) * n ≤ F(n)` for all `n ≥ H₁` (in particular whenever `F(n)/n → q ≥ 1`),
   exact piecewise-linear interpolation of `Hsum` + FTC integration against `dt / t²` yields
   `(499 / 1000) * log N ≤ (μ / √2) * A + ∑_{i ∈ Active₀(N), 1 ≤ i} Φ(z_cut(i, N)) + K`.
2. **Since `μ / √2 < 490 / 1000 < 499 / 1000`**, `flux_slope_ge_one_shift_free_l1_refuted`
   refutes `F(n)/n → q ≥ 1` directly from:
   * `H1`: shift-free one-sided early bound `√2 * g - (n - g) ≤ log g + C` (`a = 1`, >8x weaker
     than `LRC07`);
   * `H2`: constant-free shift-free `L¹` harmonic bound `(∃ B, liminf ∑ (x g - √2 g)_+ / g / log M ≤ B)`
     together with asymptotic upper slope `∀ δ > 0, eventually x g ≤ (1 + δ) * √2 * g`.
3. When `c < 0` is omitted, `least_omission_shift_free_l1_refuted` refutes it directly; otherwise
   all negative columns are covered and `flux_slope_ge_one_shift_free_l1_refuted` refutes `F(n)/n → q`.

No pending file is imported.
-/

namespace OMA.R_oeis_a286297_R1_H2_R2_H2_R1
open Finset MeasureTheory intervalIntegral
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1 OMA.R_oeis_a286297_R1_H2_R2
open OMA.R_oeis_a286297_R1_H2_R2.Diag
open scoped Classical

section Sec_TriangleSlackCore
open Diag

section Sec_Elem

private noncomputable def s2 : ℝ := Real.sqrt 2
private noncomputable def u0 : ℝ := s2 - 1
private noncomputable def v0 : ℝ := 2 - s2

private lemma s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma s2_pos : 0 < s2 := by unfold s2; positivity
private lemma s2_gt : (7 : ℝ) / 5 < s2 := sqrt_bounds_Q.1
private lemma s2_lt : s2 < 3 / 2 := sqrt_bounds_Q.2
private lemma u0_pos : 0 < u0 := by unfold u0; linarith [s2_gt]
private lemma v0_pos : 0 < v0 := by unfold v0; linarith [s2_lt]
private lemma u0_lt_one : u0 < 1 := by unfold u0; linarith [s2_lt]
private lemma v0_lt_one : v0 < 1 := by unfold v0; linarith [s2_gt]
private lemma u0_add_v0 : u0 + v0 = 1 := by unfold u0 v0; ring
private lemma v0_eq_s2_mul_u0 : v0 = s2 * u0 := by
  unfold u0 v0; nlinarith [s2_sq]
private lemma u0_sq_eq : u0 ^ 2 = 3 - 2 * s2 := by
  unfold u0; linear_combination s2_sq
private lemma v0_sq_eq : v0 ^ 2 = 6 - 4 * s2 := by
  unfold v0; linear_combination s2_sq
private lemma future_coeff_eq : u0 + u0 ^ 2 + 2 * v0 - v0 ^ 2 = s2 := by
  unfold u0 v0; ring
private lemma quad_cancel_1 : (v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4 = 0 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold u0 v0
  nlinarith [s2_sq]
private lemma quad_cancel_2 : u0 ^ 2 / (2 * s2) + v0 ^ 2 / 4 - v0 / 4 = 0 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold u0 v0
  nlinarith [s2_sq]
private lemma quad_cancel_3 : 1 / (2 * s2) + v0 / 4 = 1 / 2 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold v0
  nlinarith [s2_sq]

/-- Nonnegative triangle slack `Δ(a, b) = max 0 a + max 0 b - max 0 (a + b)`. -/
private def tri (a b : ℝ) : ℝ := max 0 a + max 0 b - max 0 (a + b)

private lemma tri_nonneg (a b : ℝ) : 0 ≤ tri a b := by
  unfold tri
  rcases le_total 0 (a + b) with h | h
  · rw [max_eq_right h]; linarith [le_max_right (0 : ℝ) a, le_max_right (0 : ℝ) b]
  · rw [max_eq_left h]; linarith [le_max_left (0 : ℝ) a, le_max_left (0 : ℝ) b]

private lemma tri_zero_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : tri a b = 0 := by
  unfold tri
  have hab : a + b ≤ 0 := by linarith
  simp [max_eq_left ha, max_eq_left hb, max_eq_left hab]

private lemma tri_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : tri a b = 0 := by
  unfold tri
  have hab : 0 ≤ a + b := by linarith
  simp [max_eq_right ha, max_eq_right hb, max_eq_right hab]

private lemma tri_eq_of_neg_pos {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a + b ≤ 0) :
    tri a b = b := by
  unfold tri
  simp [max_eq_left ha, max_eq_right hb, max_eq_left hab]

private lemma tri_le_height (a b x y t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    tri (a * t - x) (b * t - y) ≤ |b * x - a * y| / (a + b) := by
  have hab : 0 < a + b := by linarith
  rw [le_div_iff₀ hab]
  unfold tri
  rcases le_total 0 (a * t - x) with h1 | h1 <;>
    rcases le_total 0 (b * t - y) with h2 | h2 <;>
    rcases le_total 0 ((a * t - x) + (b * t - y)) with h3 | h3
  · rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; linarith
  · rw [max_eq_right h1, max_eq_right h2, max_eq_left h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; nlinarith
  · rw [max_eq_right h1, max_eq_left h2, max_eq_right h3]
    have h4 : (a + b) * (-(b * t - y)) ≤ a * y - b * x := by nlinarith
    have h5 : a * y - b * x ≤ |b * x - a * y| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    linarith
  · rw [max_eq_right h1, max_eq_left h2, max_eq_left h3]
    have h4 : (a + b) * (a * t - x) ≤ a * y - b * x := by nlinarith
    have h5 : a * y - b * x ≤ |b * x - a * y| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    linarith
  · rw [max_eq_left h1, max_eq_right h2, max_eq_right h3]
    have h4 : (a + b) * (-(a * t - x)) ≤ b * x - a * y := by nlinarith
    linarith [le_abs_self (b * x - a * y)]
  · rw [max_eq_left h1, max_eq_right h2, max_eq_left h3]
    have h4 : (a + b) * (b * t - y) ≤ b * x - a * y := by nlinarith
    linarith [le_abs_self (b * x - a * y)]
  · rw [max_eq_left h1, max_eq_left h2, max_eq_right h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; nlinarith
  · rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; linarith

private lemma tri_support_zero {a b x y t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : t ≤ min (x / a) (y / b) ∨ max (x / a) (y / b) ≤ t) :
    tri (a * t - x) (b * t - y) = 0 := by
  rcases h with hle | hge
  · have h1 : a * t ≤ x := (le_div_iff₀ ha).mp (hle.trans (min_le_left _ _)) |> fun h => by linarith
    have h2 : b * t ≤ y := (le_div_iff₀ hb).mp (hle.trans (min_le_right _ _)) |> fun h => by linarith
    exact tri_zero_of_nonpos (by linarith) (by linarith)
  · have h1 : x ≤ a * t := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hge) |> fun h => by linarith
    have h2 : y ≤ b * t := (div_le_iff₀ hb).mp ((le_max_right _ _).trans hge) |> fun h => by linarith
    exact tri_zero_of_nonneg (by linarith) (by linarith)

/-- Exact grid-sum upper bound for a single triangle on `k * δ` (`k ∈ range M`). -/
private lemma grid_sum_tri_le (a b x y δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ k ∈ range M, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
  let L := min (x / a) (y / b)
  let R := max (x / a) (y / b)
  have hRL : R - L = |b * x - a * y| / (a * b) := by
    dsimp [L, R]
    rw [max_sub_min_eq_abs, abs_sub_comm]
    have h1 : x / a - y / b = (b * x - a * y) / (a * b) := by field_simp [ha.ne', hb.ne']
    rw [h1, abs_div, abs_of_pos (mul_pos ha hb)]
  let P (k : ℕ) : Prop := L < (k : ℝ) * δ ∧ (k : ℝ) * δ < R
  let S := (range M).filter P
  have hsum_eq : ∑ k ∈ range M, tri (a * (k * δ) - x) (b * (k * δ) - y) =
      ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) := by
    rw [← sum_subset (filter_subset P (range M))]
    intro k hk hnot
    have hout : (k : ℝ) * δ ≤ L ∨ R ≤ (k : ℝ) * δ := by
      have hnp : ¬ (L < (k : ℝ) * δ ∧ (k : ℝ) * δ < R) := fun hp => hnot (mem_filter.mpr ⟨hk, hp⟩)
      push Not at hnp
      rcases le_or_gt ((k : ℝ) * δ) L with hle | hgt
      · exact Or.inl hle
      · exact Or.inr (hnp hgt)
    exact tri_support_zero ha hb hout
  have hcard : (S.card : ℝ) ≤ (R - L) / δ + 1 := by
    by_cases hne : S.Nonempty
    · let kmin := S.min' hne
      let kmax := S.max' hne
      have hmin_mem : kmin ∈ S := min'_mem S hne
      have hmax_mem : kmax ∈ S := max'_mem S hne
      have hsub : S ⊆ Icc kmin kmax := fun k hk =>
        mem_Icc.mpr ⟨min'_le S k hk, le_max' S k hk⟩
      have hcle : S.card ≤ kmax - kmin + 1 := by
        have := card_le_card hsub
        rw [Nat.card_Icc] at this
        have : kmin ≤ kmax := min'_le S kmax hmax_mem
        omega
      have hmin_p := (mem_filter.mp hmin_mem).2
      have hmax_p := (mem_filter.mp hmax_mem).2
      have hdiff : ((kmax - kmin : ℕ) : ℝ) * δ < R - L := by
        have hk : kmin ≤ kmax := min'_le S kmax hmax_mem
        rw [Nat.cast_sub hk]
        linarith [hmin_p.1, hmax_p.2]
      have hdiv : ((kmax - kmin : ℕ) : ℝ) ≤ (R - L) / δ :=
        le_of_lt ((lt_div_iff₀ hδ).mpr hdiff)
      have hcR : (S.card : ℝ) ≤ ((kmax - kmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcle
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      have : 0 ≤ (R - L) / δ := div_nonneg (by rw [hRL]; positivity) hδ.le
      linarith
  have hbound : ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      (S.card : ℝ) * (|b * x - a * y| / (a + b)) := by
    calc ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y)
        ≤ ∑ _k ∈ S, (|b * x - a * y| / (a + b)) :=
          sum_le_sum (fun k _ => tri_le_height a b x y (k * δ) ha hb)
      _ = (S.card : ℝ) * (|b * x - a * y| / (a + b)) := by
          rw [sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have hH_nn : 0 ≤ |b * x - a * y| / (a + b) := by positivity
  have h1 : δ * ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      δ * ((R - L) / δ + 1) * (|b * x - a * y| / (a + b)) := by
    have := mul_le_mul_of_nonneg_right hcard hH_nn
    have := hbound.trans this
    have := mul_le_mul_of_nonneg_left this hδ.le
    linarith
  have h2 : δ * ((R - L) / δ + 1) * (|b * x - a * y| / (a + b)) =
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
    rw [hRL]
    have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
    have hsum : a + b ≠ 0 := (by linarith : 0 < a + b).ne'
    have hsq : |b * x - a * y| * |b * x - a * y| = (b * x - a * y) ^ 2 := by
      rw [← sq, sq_abs]
    field_simp [hδ.ne', hab, hsum]
    nlinarith [hsq]
  linarith

/-- Norm lower bound in `ℤ[√2]` away from any strict half-integer multiple of `√2`. -/
private lemma norm_sqrt2_half_int (a b E : ℤ) :
    (1 : ℝ) / (2 * |2 * (a : ℝ) - (2 * b - 2 * E + 1) * s2|) ≤
      |((a : ℝ) + (b : ℝ) * s2) - ((E : ℝ) - 1 / 2) * s2| := by
  let p : ℤ := 2 * a
  let q : ℤ := 2 * b - 2 * E + 1
  have hnorm_int : 2 ≤ |p ^ 2 - 2 * q ^ 2| := by
    have hp4 : p ^ 2 % 4 = 0 := by
      have : p ^ 2 = 4 * a ^ 2 := by dsimp [p]; ring
      omega
    have hq4 : (2 * q ^ 2) % 4 = 2 := by
      have : 2 * q ^ 2 = 4 * (2 * (b - E) ^ 2 + 2 * (b - E)) + 2 := by dsimp [q]; ring
      omega
    have hmod : (p ^ 2 - 2 * q ^ 2) % 4 = 2 := by omega
    by_contra! hlt
    have h1 : p ^ 2 - 2 * q ^ 2 = -1 ∨ p ^ 2 - 2 * q ^ 2 = 0 ∨ p ^ 2 - 2 * q ^ 2 = 1 := by
      have := abs_lt.mp hlt; omega
    rcases h1 with h | h | h <;> omega
  have hnorm_real : (2 : ℝ) ≤ |((p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2)| := by
    exact_mod_cast hnorm_int
  have hfac : ((p : ℝ) + (q : ℝ) * s2) * ((p : ℝ) - (q : ℝ) * s2) =
      (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 := by
    linear_combination -(q : ℝ) ^ 2 * s2_sq
  have habs_prod : |(p : ℝ) + (q : ℝ) * s2| * |(p : ℝ) - (q : ℝ) * s2| =
      |(p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2| := by
    rw [← abs_mul, hfac]
  have hconj_pos : 0 < |(p : ℝ) - (q : ℝ) * s2| := by
    by_contra! hle
    have h0 : |(p : ℝ) - (q : ℝ) * s2| = 0 := le_antisymm hle (abs_nonneg _)
    rw [h0, mul_zero] at habs_prod
    linarith
  have hrew : ((a : ℝ) + (b : ℝ) * s2) - ((E : ℝ) - 1 / 2) * s2 =
      ((p : ℝ) + (q : ℝ) * s2) / 2 := by
    dsimp [p, q]; push_cast; ring
  have hconj_eq : 2 * (a : ℝ) - (2 * (b : ℝ) - 2 * (E : ℝ) + 1) * s2 =
      (p : ℝ) - (q : ℝ) * s2 := by
    dsimp [p, q]; push_cast; ring
  rw [hrew, hconj_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  nlinarith [habs_prod, hnorm_real]

/-- Exact bound for the complete-distance hinge sum `FJ(z) = ∑_{k=1}^{⌊z⌋} (z - k)`. -/
private noncomputable def FJ (z : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊z⌋₊, (z - (k : ℝ))

private lemma FJ_approx {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ FJ z - (z ^ 2 / 2 - z / 2) ∧ FJ z - (z ^ 2 / 2 - z / 2) ≤ 1 / 8 := by
  let m := ⌊z⌋₊
  let f := z - (m : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le hz)
  have hf1 : f < 1 := by
    have := Nat.lt_floor_add_one z
    dsimp [f, m]; linarith
  have hsum : FJ z = (m : ℝ) * z - (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    unfold FJ
    change ∑ k ∈ Icc 1 m, (z - (k : ℝ)) = _
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have htri : ∑ k ∈ Icc 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      clear hf0 hf1
      induction m with
      | zero => simp
      | succ n ih =>
        have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp), ih]
        push_cast; ring
    rw [htri]
  have hdiff : FJ z - (z ^ 2 / 2 - z / 2) = f * (1 - f) / 2 := by
    rw [hsum]
    have hz' : z = (m : ℝ) + f := by dsimp [f]; ring
    rw [hz']; ring
  rw [hdiff]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (f - 1 / 2)]

private lemma FJ_eq_sum_range {z : ℝ} (hz : 0 ≤ z) {N : ℕ} (hN : ⌊z⌋₊ < N) :
    FJ z = ∑ k ∈ Ico 1 N, max 0 (z - (k : ℝ)) := by
  unfold FJ
  have hsub : Icc 1 ⌊z⌋₊ ⊆ Ico 1 N := by
    intro k hk; simp only [mem_Icc, mem_Ico] at hk ⊢; omega
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro k hk
    have hkle : (k : ℝ) ≤ z := by
      have h1 : (k : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.mp hk).2
      exact h1.trans (Nat.floor_le hz)
    exact (max_eq_right (sub_nonneg.mpr hkle)).symm
  · intro k hk hnot
    have hkgt : ⌊z⌋₊ < k := by
      simp only [mem_Ico, mem_Icc] at hk hnot; omega
    have hkz : z < (k : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkgt
      linarith [Nat.lt_floor_add_one z]
    exact max_eq_left (sub_nonpos.mpr hkz.le)

/-- Future-mark contribution upper bound `f(j) ≤ √2 * t` (exact because `u₀² = v₀²/2`). -/
private lemma future_tri_le (t j : ℝ) (ht : 0 ≤ t) (hj : 0 ≤ j) :
    max 0 (u0 * t - j) + max 0 (u0 ^ 2 * t - j) +
      2 * max 0 (v0 * t - 2 * j) - max 0 (v0 ^ 2 * t - 2 * j) ≤ s2 * t := by
  have huv2 : v0 ^ 2 * t - 2 * j = 2 * (u0 ^ 2 * t - j) := by
    rw [u0_sq_eq, v0_sq_eq]; ring
  have h2max : max 0 (v0 ^ 2 * t - 2 * j) = 2 * max 0 (u0 ^ 2 * t - j) := by
    rw [huv2, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
  rw [h2max]
  have hsum : u0 + 2 * v0 - u0 ^ 2 = s2 := by
    rw [u0_sq_eq]; unfold u0 v0; ring
  have hu2_nn : 0 ≤ u0 ^ 2 * t := mul_nonneg (sq_nonneg u0) ht
  rcases le_total j (u0 ^ 2 * t) with h1 | h1
  · have ha : 0 ≤ u0 * t - j := by
      have : u0 ^ 2 ≤ u0 := by nlinarith [u0_pos, u0_lt_one]
      nlinarith
    have hb : 0 ≤ v0 * t - 2 * j := by
      have : 2 * u0 ^ 2 ≤ v0 := by rw [u0_sq_eq]; unfold v0; linarith [s2_gt, s2_lt]
      nlinarith
    have hc : 0 ≤ u0 ^ 2 * t - j := by linarith
    rw [max_eq_right ha, max_eq_right hb, max_eq_right hc]
    nlinarith [hsum]
  · have hc : u0 ^ 2 * t - j ≤ 0 := by linarith
    rw [max_eq_left hc]
    rcases le_total (2 * j) (v0 * t) with h2 | h2
    · have hb : 0 ≤ v0 * t - 2 * j := by linarith
      have ha : max 0 (u0 * t - j) ≤ u0 * t - j := by
        have h' : 0 ≤ u0 * t - j := by
          have : v0 ≤ 2 * u0 := by unfold u0 v0; linarith [s2_gt]
          nlinarith
        rw [max_eq_right h']
      rw [max_eq_right hb]
      nlinarith [hsum, h1, ha]
    · have hb : v0 * t - 2 * j ≤ 0 := by linarith
      rw [max_eq_left hb]
      have ha : max 0 (u0 * t - j) ≤ u0 * t := by
        rcases le_total 0 (u0 * t - j) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; exact mul_nonneg u0_pos.le ht
      have hus : u0 ≤ s2 := by unfold u0; linarith
      nlinarith

end Sec_Elem

section Sec_Hsum

/-- Real-valued hinge sum of a subset `P ⊆ ℕ` evaluated at `t ≥ 0`. -/
private noncomputable def Hsum (P : ℕ → Prop) (t : ℝ) : ℝ :=
  ∑ x ∈ (range (⌊t⌋₊ + 1)).filter P, (t - (x : ℝ))

private lemma filter_congr_dec {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    @Finset.filter α P (Classical.decPred P) s = s.filter P := by
  ext x; simp

private lemma Hsum_eq_sum_range_max (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : ⌊t⌋₊ < N) :
    Hsum P t = ∑ x ∈ (range N).filter P, max 0 (t - (x : ℝ)) := by
  unfold Hsum
  rw [filter_congr_dec]
  have hsub : (range (⌊t⌋₊ + 1)).filter P ⊆ (range N).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro x hx
    have hxle : (x : ℝ) ≤ t := by
      have h1 : x ≤ ⌊t⌋₊ := by have := mem_range.mp (mem_filter.mp hx).1; omega
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le ht)
    exact (max_eq_right (sub_nonneg.mpr hxle)).symm
  · intro x hx hnot
    have hxgt : ⌊t⌋₊ < x := by
      have hxP := (mem_filter.mp hx).2
      simp only [mem_filter, mem_range, hxP, and_true] at hnot
      omega
    have hxt : t < (x : ℝ) := by
      have h1 : (⌊t⌋₊ : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hxgt
      linarith [Nat.lt_floor_add_one t]
    exact max_eq_left (sub_nonpos.mpr hxt.le)

private lemma Hsum_nat (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P (n : ℝ) = ∑ x ∈ (range n).filter P, ((n - x : ℕ) : ℝ) := by
  unfold Hsum
  rw [Nat.floor_natCast, filter_congr_dec]
  have hsub : (range n).filter P ⊆ (range (n + 1)).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro x hx
    have hxn : x < n := mem_range.mp (mem_filter.mp hx).1
    rw [Nat.cast_sub hxn.le]
  · intro x hx hnot
    have hxn : x = n := by
      have h1 := mem_range.mp (mem_filter.mp hx).1
      have h2 := (mem_filter.mp hx).2
      simp only [mem_filter, mem_range, h2, and_true] at hnot
      omega
    subst hxn; simp

private lemma Hsum_interp (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (_ht : 0 ≤ t) :
    Hsum P t = Hsum P (⌊t⌋₊ : ℝ) + (t - (⌊t⌋₊ : ℝ)) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) := by
  unfold Hsum
  rw [Nat.floor_natCast, filter_congr_dec]
  have hsplit : ∀ x ∈ (range (⌊t⌋₊ + 1)).filter P,
      (t - (x : ℝ)) = ((⌊t⌋₊ : ℝ) - (x : ℝ)) + (t - (⌊t⌋₊ : ℝ)) := fun x _ => by ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]

private lemma Hsum_subgradient (P : ℕ → Prop) [DecidablePred P] {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    Hsum P t + (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * (x - t) ≤ Hsum P x := by
  let N := max ⌊t⌋₊ ⌊x⌋₊ + 1
  rw [Hsum_eq_sum_range_max P ht (N := N) (by dsimp [N]; omega),
      Hsum_eq_sum_range_max P hx (N := N) (by dsimp [N]; omega)]
  have hcard : (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * (x - t) =
      ∑ k ∈ (range N).filter P, if k ≤ ⌊t⌋₊ then (x - t) else 0 := by
    rw [← sum_filter]
    have heq : ((range N).filter P).filter (fun k => k ≤ ⌊t⌋₊) = (range (⌊t⌋₊ + 1)).filter P := by
      ext k; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hP⟩, hk⟩; exact ⟨by omega, hP⟩
      · rintro ⟨hk, hP⟩; exact ⟨⟨by omega, hP⟩, by omega⟩
    rw [heq, sum_const, nsmul_eq_mul]
  rw [hcard, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases hk : k ≤ ⌊t⌋₊
  · rw [if_pos hk]
    have hkt : (k : ℝ) ≤ t := (Nat.cast_le.mpr hk).trans (Nat.floor_le ht)
    rw [max_eq_right (sub_nonneg.mpr hkt)]
    linarith [le_max_right (0 : ℝ) (x - (k : ℝ))]
  · rw [if_neg hk, add_zero]
    have htk : t < (k : ℝ) := by
      have : (⌊t⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show ⌊t⌋₊ + 1 ≤ k by omega)
      linarith [Nat.lt_floor_add_one t]
    rw [max_eq_left (sub_nonpos.mpr htk.le)]
    exact le_max_left 0 _

private lemma Hsum_shift_diff (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) ≤ Hsum P (t + (d : ℝ)) - Hsum P t ∧
    Hsum P (t + (d : ℝ)) - Hsum P t ≤
      (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) ^ 2 := by
  have htd : 0 ≤ t + (d : ℝ) := by positivity
  have hlo : (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) ≤ Hsum P (t + (d : ℝ)) - Hsum P t := by
    have := Hsum_subgradient P ht htd
    linarith
  have hhi : Hsum P (t + (d : ℝ)) - Hsum P t ≤
      (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) ^ 2 := by
    have hsub := Hsum_subgradient P htd ht
    have hfl : ⌊t + (d : ℝ)⌋₊ = ⌊t⌋₊ + d := Nat.floor_add_natCast ht d
    have hcard_diff : ((range (⌊t⌋₊ + d + 1)).filter P).card ≤
        ((range (⌊t⌋₊ + 1)).filter P).card + d := by
      have hss : (range (⌊t⌋₊ + d + 1)).filter P ⊆
          (range (⌊t⌋₊ + 1)).filter P ∪ Ico (⌊t⌋₊ + 1) (⌊t⌋₊ + d + 1) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
        have hklt := mem_range.mp hk1
        by_cases hle : k < ⌊t⌋₊ + 1
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hle, hk2⟩)
        · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hklt⟩)
      have hc := (card_le_card hss).trans (card_union_le _ _)
      rw [Nat.card_Ico] at hc; omega
    have hcR : (((range (⌊t + (d : ℝ)⌋₊ + 1)).filter P).card : ℝ) ≤
        (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) := by
      rw [hfl]; exact_mod_cast hcard_diff
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  exact ⟨hlo, hhi⟩

private lemma Hsum_nonneg (P : ℕ → Prop) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Hsum P t := by
  unfold Hsum
  apply sum_nonneg
  intro x hx
  have h1 : x ≤ ⌊t⌋₊ := by have := mem_range.mp (mem_filter.mp hx).1; omega
  linarith [(Nat.cast_le.mpr h1).trans (Nat.floor_le ht)]

private lemma Hsum_le_sq (P : ℕ → Prop) {t : ℝ} (ht : 0 ≤ t) : Hsum P t ≤ t * (t + 1) := by
  unfold Hsum
  calc ∑ x ∈ (range (⌊t⌋₊ + 1)).filter P, (t - (x : ℝ))
      ≤ ∑ _x ∈ (range (⌊t⌋₊ + 1)).filter P, t :=
        sum_le_sum (fun x _ => by linarith [Nat.cast_nonneg (α := ℝ) x])
    _ = (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        exact_mod_cast (card_filter_le _ _).trans (by rw [card_range])
    _ ≤ (t + 1) * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        push_cast; linarith [Nat.floor_le ht]
    _ = t * (t + 1) := by ring

private lemma Hsum_nat_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P ((n + 1 : ℕ) : ℝ) = Hsum P (n : ℝ) + (((range (n + 1)).filter P).card : ℝ) := by
  rw [Hsum_nat, Hsum_nat]
  have h1 : ∑ x ∈ (range (n + 1)).filter P, ((n + 1 - x : ℕ) : ℝ) =
      ∑ x ∈ (range (n + 1)).filter P, (((n - x : ℕ) : ℝ) + 1) := by
    apply sum_congr rfl
    intro x hx
    have hxn : x ≤ n := by have := mem_range.mp (mem_filter.mp hx).1; omega
    have hsub : n + 1 - x = (n - x) + 1 := by omega
    rw [hsub]; push_cast; ring
  rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hsub : (range n).filter P ⊆ (range (n + 1)).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  intro x hx hnot
  have hxn : x = n := by
    have h1 := mem_range.mp (mem_filter.mp hx).1
    have h2 := (mem_filter.mp hx).2
    simp only [mem_filter, mem_range, h2, and_true] at hnot; omega
  subst hxn; simp

end Sec_Hsum

private lemma Hsum_image_eq (U P : ℕ → Prop) [DecidablePred U] [DecidablePred P] (f : ℕ → ℕ)
    (hge : ∀ i, U i → i ≤ f i)
    (hinj : ∀ i1 i2, U i1 → U i2 → f i1 = f i2 → i1 = i2)
    (hiff : ∀ x, P x ↔ ∃ i, U i ∧ f i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : ⌊t⌋₊ < N) :
    Hsum P t = ∑ i ∈ (range N).filter U, max 0 (t - (f i : ℝ)) := by
  rw [Hsum_eq_sum_range_max P ht hN]
  let Q (i : ℕ) : Prop := f i < N
  let S1 := ((range N).filter U).filter Q
  have hsplit : ∑ i ∈ (range N).filter U, max 0 (t - (f i : ℝ)) =
      ∑ i ∈ S1, max 0 (t - (f i : ℝ)) := by
    rw [← sum_subset (filter_subset Q ((range N).filter U))]
    intro i hi hnot
    have hfi : N ≤ f i := by
      have : ¬ Q i := fun hq => hnot (mem_filter.mpr ⟨hi, hq⟩)
      dsimp [Q] at this; omega
    have htlt : t < (f i : ℝ) := by
      have h1 : (⌊t⌋₊ : ℝ) + 1 ≤ (f i : ℝ) := by exact_mod_cast (show ⌊t⌋₊ + 1 ≤ f i by omega)
      linarith [Nat.lt_floor_add_one t]
    exact max_eq_left (sub_nonpos.mpr htlt.le)
  rw [hsplit]
  symm
  refine sum_nbij f ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hiU, hfi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr hfi, (hiff (f i)).mpr ⟨i, (mem_filter.mp hiU).2, rfl⟩⟩
  · intro i1 hi1 i2 hi2 he
    exact hinj i1 i2 (mem_filter.mp (mem_filter.mp hi1).1).2 (mem_filter.mp (mem_filter.mp hi2).1).2 he
  · intro x hx
    obtain ⟨hxr, hPx⟩ := mem_filter.mp hx
    obtain ⟨i, hiU, hfi⟩ := (hiff x).mp hPx
    have hxN := mem_range.mp hxr
    have hfiN : f i < N := by rw [hfi]; exact hxN
    have hiN : i < N := lt_of_le_of_lt (hge i hiU) hfiN
    exact ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hiN, hiU⟩, hfiN⟩, hfi⟩
  · intro i _; rfl

/-- Reindex `FJ z` as a sum over `(range N).filter U` via a bijection `j : U → ℕ₊` with inverse `invJ`. -/
private lemma FJ_eq_sum_U (U : ℕ → Prop) [DecidablePred U] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    {t z : ℝ} (hz : 0 ≤ z) (hzt : z ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    FJ z = ∑ i ∈ (range N).filter U, max 0 (z - (j i : ℝ)) := by
  have hfl : ⌊z⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hzt
  rw [FJ_eq_sum_range hz (N := ⌊t⌋₊ + 2) (by omega)]
  let Q (i : ℕ) : Prop := j i < ⌊t⌋₊ + 2
  let S1 := ((range N).filter U).filter Q
  have hsplit : ∑ i ∈ (range N).filter U, max 0 (z - (j i : ℝ)) =
      ∑ i ∈ S1, max 0 (z - (j i : ℝ)) := by
    rw [← sum_subset (filter_subset Q ((range N).filter U))]
    intro i hi hnot
    have hge : ⌊t⌋₊ + 2 ≤ j i := by
      have : ¬ Q i := fun hq => hnot (mem_filter.mpr ⟨hi, hq⟩)
      dsimp [Q] at this; omega
    have hzlt : z < (j i : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (j i : ℝ) := by exact_mod_cast (show ⌊z⌋₊ + 1 ≤ j i by omega)
      linarith [Nat.lt_floor_add_one z]
    exact max_eq_left (sub_nonpos.mpr hzlt.le)
  rw [hsplit]
  refine sum_nbij invJ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
    have hi := hinv k hk1
    have hsup : invJ k ≤ (Icc 1 (⌊t⌋₊ + 1)).sup invJ :=
      le_sup (f := invJ) (mem_Icc.mpr ⟨hk1, by omega⟩)
    have hNlt : invJ k < N := by omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hNlt, hi.1⟩, by dsimp [Q]; omega⟩
  · intro k1 hk1 k2 hk2 he
    have h1 := hinv k1 (mem_Ico.mp hk1).1
    have h2 := hinv k2 (mem_Ico.mp hk2).1
    rw [← h1.2, ← h2.2, he]
  · intro i hi
    obtain ⟨hiU, hilt⟩ := mem_filter.mp hi
    have hUi := (mem_filter.mp hiU).2
    have hj1 : 1 ≤ j i := hj_pos i hUi
    have hi' := hinv (j i) hj1
    exact ⟨j i, mem_Ico.mpr ⟨hj1, hilt⟩, hj_inj _ _ hi'.1 hUi hi'.2⟩
  · intro k hk
    rw [(hinv k (mem_Ico.mp hk).1).2]

/-- Exact `CA` and `CB` identities for opaque predicates `U, M, Y` and bijection `j : U → ℕ₊`. -/
private lemma CA_sum_identity (U M : ℕ → Prop) [DecidablePred U] [DecidablePred M] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    (hM_inj : ∀ i1 i2, U i1 → U i2 → i1 + j i1 = i2 + j i2 → i1 = i2)
    (hM_iff : ∀ x, M x ↔ ∃ i, U i ∧ i + j i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    ∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ)) =
      Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t := by
  have hvt : v0 * t ≤ t := by nlinarith [v0_lt_one]
  have hut : u0 * t ≤ t := by nlinarith [u0_lt_one]
  have hN1 : ⌊v0 * t⌋₊ < N := lt_of_le_of_lt (Nat.floor_mono hvt) (by omega)
  have hN2 : ⌊t⌋₊ < N := by omega
  rw [Hsum_eq_sum_range_max U (mul_nonneg v0_pos.le ht) hN1,
      FJ_eq_sum_U U j invJ hj_pos hj_inj hinv (mul_nonneg u0_pos.le ht) hut hN,
      Hsum_image_eq U M (fun i => i + j i) (fun _ _ => by omega) hM_inj hM_iff ht hN2,
      ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  unfold tri
  have hsum : (v0 * t - (i : ℝ)) + (u0 * t - (j i : ℝ)) = t - ((i + j i : ℕ) : ℝ) := by
    push_cast; linear_combination t * u0_add_v0
  rw [hsum]

private lemma CB_sum_identity (U Y : ℕ → Prop) [DecidablePred U] [DecidablePred Y] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    (hY_inj : ∀ i1 i2, U i1 → U i2 → i1 + 2 * j i1 = i2 + 2 * j i2 → i1 = i2)
    (hY_iff : ∀ x, Y x ↔ ∃ i, U i ∧ i + 2 * j i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    ∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ)) =
      Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t := by
  have hvt : v0 * t ≤ t := by nlinarith [v0_lt_one]
  have hut : u0 * t ≤ t := by nlinarith [u0_lt_one]
  have hN1 : ⌊u0 * t⌋₊ < N := lt_of_le_of_lt (Nat.floor_mono hut) (by omega)
  have hN2 : ⌊t⌋₊ < N := by omega
  have h2 : 2 * FJ (v0 * t / 2) = ∑ i ∈ (range N).filter U, max 0 (v0 * t - 2 * (j i : ℝ)) := by
    rw [FJ_eq_sum_U U j invJ hj_pos hj_inj hinv (div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num))
        (by linarith) hN, mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]; congr 1; ring
  rw [Hsum_eq_sum_range_max U (mul_nonneg u0_pos.le ht) hN1, h2,
      Hsum_image_eq U Y (fun i => i + 2 * j i) (fun _ _ => by omega) hY_inj hY_iff ht hN2,
      ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  unfold tri
  have hsum : (u0 * t - (i : ℝ)) + (v0 * t - 2 * (j i : ℝ)) = t - ((i + 2 * j i : ℕ) : ℝ) := by
    push_cast; linear_combination t * u0_add_v0
  rw [hsum]


end Sec_TriangleSlackCore

section Sec_LogCostAll
open Diag MeasureTheory intervalIntegral

section Sec_LogCostElem

/-- Exact logarithmic triangle cost `Φ(z) = log(1 + u0 * v0 * (z - 1)² / z)`. -/
private noncomputable def Phi (z : ℝ) : ℝ :=
  Real.log (1 + u0 * v0 * (z - 1) ^ 2 / z)

/-- Entropy constant `μ = - u0 * log u0 - v0 * log v0 ≈ 0.67836`. -/
private noncomputable def muLog : ℝ :=
  - u0 * Real.log u0 - v0 * Real.log v0

private lemma Phi_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ Phi z := by
  unfold Phi
  apply Real.log_nonneg
  have h1 : 0 ≤ u0 * v0 * (z - 1) ^ 2 / z := by
    have := u0_pos; have := v0_pos; positivity
  linarith

private lemma s2_gt_1414 : (1414 / 1000 : ℝ) < s2 := by
  have hsq : ((1414 / 1000 : ℝ)) ^ 2 < s2 ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

private lemma s2_lt_1415 : s2 < (1415 / 1000 : ℝ) := by
  have hsq : s2 ^ 2 < ((1415 / 1000 : ℝ)) ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

private lemma neg_log_u0_lt : - Real.log u0 < 89 / 100 := by
  have h1 : - Real.log u0 = Real.log (1 / u0) := by rw [one_div, Real.log_inv]
  rw [h1, Real.log_lt_iff_lt_exp (one_div_pos.mpr u0_pos)]
  have hinv : 1 / u0 = s2 + 1 := by
    rw [div_eq_iff u0_pos.ne']; unfold u0; nlinarith [s2_sq]
  rw [hinv]
  have hexp : ∑ i ∈ range 5, ((89 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (89 / 100) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have hnum : (2415 / 1000 : ℝ) < ∑ i ∈ range 5, ((89 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [s2_lt_1415]

private lemma neg_log_v0_lt : - Real.log v0 < 54 / 100 := by
  have h1 : - Real.log v0 = Real.log (1 / v0) := by rw [one_div, Real.log_inv]
  rw [h1, Real.log_lt_iff_lt_exp (one_div_pos.mpr v0_pos)]
  have hinv : 1 / v0 = 1 + s2 / 2 := by
    rw [div_eq_iff v0_pos.ne']; unfold v0; nlinarith [s2_sq]
  rw [hinv]
  have hexp : ∑ i ∈ range 4, ((54 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (54 / 100) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hnum : (1708 / 1000 : ℝ) < ∑ i ∈ range 4, ((54 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [s2_lt_1415]

private lemma muLog_pos : 0 < muLog := by
  unfold muLog
  have hu : Real.log u0 < 0 := Real.log_neg u0_pos u0_lt_one
  have hv : Real.log v0 < 0 := Real.log_neg v0_pos v0_lt_one
  have := u0_pos; have := v0_pos
  nlinarith

private lemma muLog_div_s2_lt : muLog / s2 < 49 / 100 := by
  rw [div_lt_iff₀ s2_pos]
  have hu_ub : u0 < 415 / 1000 := by unfold u0; linarith [s2_lt_1415]
  have hv_ub : v0 < 586 / 1000 := by unfold v0; linarith [s2_gt_1414]
  have hu_log_pos : 0 < - Real.log u0 := by linarith [Real.log_neg u0_pos u0_lt_one]
  have hv_log_pos : 0 < - Real.log v0 := by linarith [Real.log_neg v0_pos v0_lt_one]
  have hmu : muLog < (415 / 1000 : ℝ) * (89 / 100) + (586 / 1000 : ℝ) * (54 / 100) := by
    unfold muLog
    have h1 : u0 * (- Real.log u0) < (415 / 1000 : ℝ) * (89 / 100) :=
      mul_lt_mul'' hu_ub neg_log_u0_lt u0_pos.le hu_log_pos.le
    have h2 : v0 * (- Real.log v0) < (586 / 1000 : ℝ) * (54 / 100) :=
      mul_lt_mul'' hv_ub neg_log_v0_lt v0_pos.le hv_log_pos.le
    linarith
  nlinarith [s2_gt_1414]

/-- Exact integral of a single triangle `(tri (a t - x) (b t - y)) / t²` over its support
`[x/a, y/b]` when `x/a ≤ y/b`. -/
private lemma tri_div_sq_integral_ordered {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hxy : x / a ≤ y / b) :
    ∫ t in (x / a)..(y / b), tri (a * t - x) (b * t - y) / t ^ 2 =
      Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
  have hp_pos : 0 < x / a := div_pos hx ha
  have hq_pos : 0 < y / b := div_pos hy hb
  have hm_pos : 0 < x + y := by linarith
  have hpm : x / a ≤ x + y := by
    rw [div_le_iff₀ ha]
    have h1 : x * b ≤ y * a := by
      have := (div_le_div_iff₀ ha hb).mp hxy
      linarith
    nlinarith [hab]
  have hmq : x + y ≤ y / b := by
    rw [le_div_iff₀ hb]
    have h1 : x * b ≤ y * a := by
      have := (div_le_div_iff₀ ha hb).mp hxy
      linarith
    nlinarith [hab]
  have hcont : ContinuousOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
      (Set.uIcc (x / a) (y / b)) := by
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · unfold tri
      fun_prop
    · intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hp_pos ht.1
      positivity
  have hint1 : IntervalIntegrable (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2) volume (x / a) (x + y) :=
    (hcont.mono (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le hxy]; exact ⟨hpm, hmq⟩))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2) volume (x + y) (y / b) :=
    (hcont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hxy]; exact ⟨hpm, hmq⟩) (Set.right_mem_uIcc))).intervalIntegrable
  rw [← integral_add_adjacent_intervals hint1 hint2]
  -- Part 1: on `[x/a, x+y]`, `tri (a t - x) (b t - y) = a t - x`.
  have hpart1 : ∫ t in (x / a)..(x + y), tri (a * t - x) (b * t - y) / t ^ 2 =
      (a * Real.log (x + y) + x / (x + y)) - (a * Real.log (x / a) + a) := by
    have heq1 : Set.EqOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
        (fun t : ℝ => (a * t - x) / t ^ 2) (Set.uIcc (x / a) (x + y)) := by
      intro t ht
      rw [Set.uIcc_of_le hpm] at ht
      have h1 : 0 ≤ a * t - x := by
        have := (div_le_iff₀ ha).mp ht.1; linarith
      have h2 : b * t - y ≤ 0 := by
        have := (le_div_iff₀ hb).mp (ht.2.trans hmq); linarith
      have h3 : (a * t - x) + (b * t - y) ≤ 0 := by
        have : (a * t - x) + (b * t - y) = t - (x + y) := by linear_combination t * hab
        linarith [ht.2]
      dsimp only
      unfold tri
      rw [max_eq_right h1, max_eq_left h2, max_eq_left h3]; ring
    rw [integral_congr heq1]
    have hftc := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => a * Real.log t + x / t)
      (f' := fun t : ℝ => (a * t - x) / t ^ 2) (a := x / a) (b := x + y)
      (fun t ht => by
        rw [Set.uIcc_of_le hpm] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hp_pos ht.1).ne'
        have hd1 : HasDerivAt (fun s : ℝ => a * Real.log s) (a * t⁻¹) t :=
          (Real.hasDerivAt_log ht0).const_mul a
        have hd2 : HasDerivAt (fun s : ℝ => x / s) (x * (-(t ^ 2)⁻¹)) t := by
          simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul x
        exact (hd1.add hd2).congr_deriv (by field_simp [ht0]; ring))
      (by
        apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
        intro t ht; rw [Set.uIcc_of_le hpm] at ht
        have := lt_of_lt_of_le hp_pos ht.1; positivity)
    rw [hftc]
    have hxa : x / (x / a) = a := by field_simp [ha.ne', hx.ne']
    rw [hxa]
  -- Part 2: on `[x+y, y/b]`, `tri (a t - x) (b t - y) = y - b t`.
  have hpart2 : ∫ t in (x + y)..(y / b), tri (a * t - x) (b * t - y) / t ^ 2 =
      (- b - b * Real.log (y / b)) - (- y / (x + y) - b * Real.log (x + y)) := by
    have heq2 : Set.EqOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
        (fun t : ℝ => (y - b * t) / t ^ 2) (Set.uIcc (x + y) (y / b)) := by
      intro t ht
      rw [Set.uIcc_of_le hmq] at ht
      have h1 : 0 ≤ a * t - x := by
        have := (div_le_iff₀ ha).mp (hpm.trans ht.1); linarith
      have h2 : b * t - y ≤ 0 := by
        have := (le_div_iff₀ hb).mp ht.2; linarith
      have h3 : 0 ≤ (a * t - x) + (b * t - y) := by
        have : (a * t - x) + (b * t - y) = t - (x + y) := by linear_combination t * hab
        linarith [ht.1]
      dsimp only
      unfold tri
      rw [max_eq_right h1, max_eq_left h2, max_eq_right h3]; ring
    rw [integral_congr heq2]
    have hftc := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => - y / t - b * Real.log t)
      (f' := fun t : ℝ => (y - b * t) / t ^ 2) (a := x + y) (b := y / b)
      (fun t ht => by
        rw [Set.uIcc_of_le hmq] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hm_pos ht.1).ne'
        have hd1 : HasDerivAt (fun s : ℝ => - y / s) ((-y) * (-(t ^ 2)⁻¹)) t := by
          simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul (-y)
        have hd2 : HasDerivAt (fun s : ℝ => b * Real.log s) (b * t⁻¹) t :=
          (Real.hasDerivAt_log ht0).const_mul b
        exact (hd1.sub hd2).congr_deriv (by field_simp [ht0]))
      (by
        apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
        intro t ht; rw [Set.uIcc_of_le hmq] at ht
        have := lt_of_lt_of_le hm_pos ht.1; positivity)
    rw [hftc]
    have hyb : - y / (y / b) = - b := by field_simp [hb.ne', hy.ne']
    rw [hyb]
  rw [hpart1, hpart2]
  have hxy_cancel : x / (x + y) - a + (-b - (- y / (x + y))) = 0 := by
    have hdiv : x / (x + y) - (-y / (x + y)) = 1 := by field_simp [hm_pos.ne']; ring
    linarith [hab, hdiv]
  have hlog_lhs : (a * Real.log (x + y) + x / (x + y)) - (a * Real.log (x / a) + a) +
      ((-b - b * Real.log (y / b)) - (-y / (x + y) - b * Real.log (x + y))) =
      Real.log (x + y) - a * Real.log (x / a) - b * Real.log (y / b) := by
    have h1 : a * Real.log (x + y) + b * Real.log (x + y) = Real.log (x + y) := by
      linear_combination Real.log (x + y) * hab
    linarith
  rw [hlog_lhs]
  have hz_pos : 0 < b * x / (a * y) := by positivity
  have harg : a * (b * x / (a * y)) + b = b * (x + y) / y := by
    field_simp [ha.ne', hy.ne']
  rw [harg, Real.log_div (by positivity) hy.ne', Real.log_mul hb.ne' hm_pos.ne',
      Real.log_div hx.ne' ha.ne', Real.log_div hy.ne' hb.ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_mul hb.ne' hx.ne', Real.log_mul ha.ne' hy.ne']
  linear_combination (Real.log b - Real.log y) * hab

/-- Exact upper bound on `∫_L^R tri(a t - x, b t - y) / t² dt` for ANY `0 < L ≤ R` and
ANY `x, y > 0` (`a + b = 1`). -/
private lemma tri_div_sq_integral_le {a b x y L R : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hL : 0 < L) (hLR : L ≤ R) :
    ∫ t in L..R, tri (a * t - x) (b * t - y) / t ^ 2 ≤
      Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
  let p := min (x / a) (y / b)
  let q := max (x / a) (y / b)
  let L' := min L p
  let R' := max R q
  have hp_pos : 0 < p := lt_min (div_pos hx ha) (div_pos hy hb)
  have hL'_pos : 0 < L' := lt_min hL hp_pos
  have hpq : p ≤ q := min_le_max
  have hL'p : L' ≤ p := min_le_right _ _
  have hqR' : q ≤ R' := le_max_right _ _
  have hL'L : L' ≤ L := min_le_left _ _
  have hRR' : R ≤ R' := le_max_left _ _
  let f : ℝ → ℝ := fun t => tri (a * t - x) (b * t - y) / t ^ 2
  have hf_nn (t : ℝ) : 0 ≤ f t := div_nonneg (tri_nonneg _ _) (sq_nonneg _)
  have hf_cont : ContinuousOn f (Set.uIcc L' R') := by
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · unfold tri; fun_prop
    · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
      have := lt_of_lt_of_le hL'_pos ht.1; positivity
  have hint_full : IntervalIntegrable f volume L' R' := hf_cont.intervalIntegrable
  have hsub_int : ∫ t in L..R, f t ≤ ∫ t in L'..R', f t :=
    integral_mono_interval hL'L hLR hRR' (Filter.Eventually.of_forall hf_nn) hint_full
  have hf_zero_lo : ∀ t ∈ Set.uIcc L' p, f t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hL'p] at ht
    have h1 : a * t - x ≤ 0 := by
      have : t ≤ x / a := ht.2.trans (min_le_left _ _)
      linarith [(le_div_iff₀ ha).mp this]
    have h2 : b * t - y ≤ 0 := by
      have : t ≤ y / b := ht.2.trans (min_le_right _ _)
      linarith [(le_div_iff₀ hb).mp this]
    dsimp [f]; unfold tri
    rw [max_eq_left h1, max_eq_left h2, max_eq_left (by linarith)]; ring
  have hf_zero_hi : ∀ t ∈ Set.uIcc q R', f t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hqR'] at ht
    have h1 : 0 ≤ a * t - x := by
      have : x / a ≤ t := (le_max_left _ _).trans ht.1
      linarith [(div_le_iff₀ ha).mp this]
    have h2 : 0 ≤ b * t - y := by
      have : y / b ≤ t := (le_max_right _ _).trans ht.1
      linarith [(div_le_iff₀ hb).mp this]
    dsimp [f]; unfold tri
    rw [max_eq_right h1, max_eq_right h2, max_eq_right (by linarith)]; ring
  have hint1 : IntervalIntegrable f volume L' p :=
    (hf_cont.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p, hpq.trans hqR'⟩))).intervalIntegrable
  have hint2 : IntervalIntegrable f volume p q :=
    (hf_cont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p, hpq.trans hqR'⟩)
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p.trans hpq, hqR'⟩))).intervalIntegrable
  have hint3 : IntervalIntegrable f volume q R' :=
    (hf_cont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p.trans hpq, hqR'⟩) Set.right_mem_uIcc)).intervalIntegrable
  have hfull_eq : ∫ t in L'..R', f t = ∫ t in p..q, f t := by
    rw [← integral_add_adjacent_intervals (hint1.trans hint2) hint3,
        ← integral_add_adjacent_intervals hint1 hint2]
    have h01 : ∫ t in L'..p, f t = 0 := by rw [integral_congr hf_zero_lo]; simp
    have h03 : ∫ t in q..R', f t = 0 := by rw [integral_congr hf_zero_hi]; simp
    linarith
  have hpq_eq : ∫ t in p..q, f t = Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
    rcases le_total (x / a) (y / b) with hle | hle
    · have hp : p = x / a := min_eq_left hle
      have hq : q = y / b := max_eq_right hle
      rw [hp, hq]
      exact tri_div_sq_integral_ordered ha hb hab hx hy hle
    · have hp : p = y / b := min_eq_right hle
      have hq : q = x / a := max_eq_left hle
      rw [hp, hq]
      have hswap : (fun t : ℝ => f t) = (fun t : ℝ => tri (b * t - y) (a * t - x) / t ^ 2) := by
        funext t; dsimp [f]; unfold tri; ring_nf
      rw [hswap, tri_div_sq_integral_ordered hb ha (by linarith) hy hx hle]
      have hz_pos : 0 < b * x / (a * y) := by positivity
      have hrec : a * y / (b * x) = (b * x / (a * y))⁻¹ := by field_simp
      rw [hrec, Real.log_inv]
      have harg : b * (b * x / (a * y))⁻¹ + a = (a * (b * x / (a * y)) + b) / (b * x / (a * y)) := by
        field_simp [hz_pos.ne']; ring
      rw [harg, Real.log_div (by positivity) hz_pos.ne']
      linear_combination Real.log (b * x / (a * y)) * hab
  exact hsub_int.trans (by rw [hfull_eq, hpq_eq])

/-- Combined exact `Φ`-cost integral bound for the two triangles of a mark `(x, h)`. -/
private lemma two_tri_div_sq_integral_le {x h L R : ℝ} (hx : 0 < x) (hh : 0 < h) (hL : 0 < L) (hLR : L ≤ R) :
    ∫ t in L..R, (tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h)) / t ^ 2 ≤
      Phi (x / (s2 * h)) := by
  have hint1 : IntervalIntegrable (fun t : ℝ => tri (v0 * t - x) (u0 * t - h) / t ^ 2) volume L R := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; rw [Set.uIcc_of_le hLR] at ht; have := lt_of_lt_of_le hL ht.1; positivity
  have hint2 : IntervalIntegrable (fun t : ℝ => tri (u0 * t - x) (v0 * t - 2 * h) / t ^ 2) volume L R := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; rw [Set.uIcc_of_le hLR] at ht; have := lt_of_lt_of_le hL ht.1; positivity
  have hadd : (fun t : ℝ => (tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h)) / t ^ 2) =
      (fun t : ℝ => tri (v0 * t - x) (u0 * t - h) / t ^ 2 + tri (u0 * t - x) (v0 * t - 2 * h) / t ^ 2) := by
    funext t; ring
  rw [hadd, integral_add hint1 hint2]
  have hb1 := tri_div_sq_integral_le v0_pos u0_pos (by linarith [u0_add_v0]) hx hh hL hLR
  have hb2 := tri_div_sq_integral_le u0_pos v0_pos u0_add_v0 hx (show 0 < 2 * h by linarith) hL hLR
  have hz1 : u0 * x / (v0 * h) = x / (s2 * h) := by
    rw [v0_eq_s2_mul_u0]; field_simp [u0_pos.ne', s2_pos.ne', hh.ne']
  have hz2 : v0 * x / (u0 * (2 * h)) = x / (s2 * h) := by
    rw [v0_eq_s2_mul_u0]; field_simp [u0_pos.ne', s2_pos.ne', hh.ne']; nlinarith [s2_sq]
  rw [hz1] at hb1; rw [hz2] at hb2
  let z := x / (s2 * h)
  have hz_pos : 0 < z := by dsimp [z]; have := s2_pos; positivity
  have hprod : (v0 * z + u0) * (u0 * z + v0) / z = 1 + u0 * v0 * (z - 1) ^ 2 / z := by
    have huv : u0 ^ 2 + v0 ^ 2 = 1 - 2 * u0 * v0 := by linear_combination (u0 + v0 + 1) * u0_add_v0
    field_simp [hz_pos.ne']
    nlinarith [huv]
  have hcomb : (Real.log (v0 * z + u0) - v0 * Real.log z) + (Real.log (u0 * z + v0) - u0 * Real.log z) = Phi z := by
    unfold Phi
    rw [← hprod, Real.log_div (by have := u0_pos; have := v0_pos; positivity) hz_pos.ne',
        Real.log_mul (by have := u0_pos; have := v0_pos; positivity) (by have := u0_pos; have := v0_pos; positivity)]
    linear_combination - Real.log z * u0_add_v0
  dsimp [z] at hcomb
  linarith

/-- Replacing a late label `x ≥ R` by `max R (s2 * h)` leaves both triangles unchanged on `[0, R]`. -/
private lemma two_tri_trunc_eq {x h t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hh : 0 ≤ h) (hxR : R ≤ x) :
    tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h) =
      tri (v0 * t - max R (s2 * h)) (u0 * t - h) + tri (u0 * t - max R (s2 * h)) (v0 * t - 2 * h) := by
  have hx' : R ≤ max R (s2 * h) := le_max_left _ _
  have hv1 : v0 * t - x ≤ 0 := by nlinarith [v0_lt_one]
  have hv2 : v0 * t - max R (s2 * h) ≤ 0 := by nlinarith [v0_lt_one]
  have hu1 : u0 * t - x ≤ 0 := by nlinarith [u0_lt_one]
  have hu2 : u0 * t - max R (s2 * h) ≤ 0 := by nlinarith [u0_lt_one]
  have hs1 : (v0 * t - x) + (u0 * t - h) ≤ 0 := by
    have : (v0 * t - x) + (u0 * t - h) = t - x - h := by linear_combination t * u0_add_v0
    linarith
  have hs2 : (v0 * t - max R (s2 * h)) + (u0 * t - h) ≤ 0 := by
    have : (v0 * t - max R (s2 * h)) + (u0 * t - h) = t - max R (s2 * h) - h := by linear_combination t * u0_add_v0
    linarith
  have hs3 : (u0 * t - x) + (v0 * t - 2 * h) ≤ 0 := by
    have : (u0 * t - x) + (v0 * t - 2 * h) = t - x - 2 * h := by linear_combination t * u0_add_v0
    linarith
  have hs4 : (u0 * t - max R (s2 * h)) + (v0 * t - 2 * h) ≤ 0 := by
    have : (u0 * t - max R (s2 * h)) + (v0 * t - 2 * h) = t - max R (s2 * h) - 2 * h := by linear_combination t * u0_add_v0
    linarith
  unfold tri
  rw [max_eq_left hv1, max_eq_left hv2, max_eq_left hu1, max_eq_left hu2,
      max_eq_left hs1, max_eq_left hs2, max_eq_left hs3, max_eq_left hs4]

/-- Marks with BOTH `x ≥ R` and `h ≥ R` contribute identically zero to both triangles on `[0, R]`. -/
private lemma two_tri_zero_of_ge {x h t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hx : R ≤ x) (hh : R ≤ h) :
    tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h) = 0 := by
  have h1 : v0 * t - x ≤ 0 := by nlinarith [v0_lt_one]
  have h2 : u0 * t - h ≤ 0 := by nlinarith [u0_lt_one]
  have h3 : u0 * t - x ≤ 0 := by nlinarith [u0_lt_one]
  have h4 : v0 * t - 2 * h ≤ 0 := by nlinarith [v0_lt_one]
  unfold tri
  rw [max_eq_left h1, max_eq_left h2, max_eq_left (by linarith),
      max_eq_left h3, max_eq_left h4, max_eq_left (by linarith)]; ring

/-- `Hsum U` is continuous on `[0, R]` for any `R ≥ 0`. -/
private lemma Hsum_continuousOn (U : ℕ → Prop) [DecidablePred U] (R : ℝ) (_hR : 0 ≤ R) :
    ContinuousOn (Hsum U) (Set.Icc 0 R) := by
  have hcont : ContinuousOn (fun t : ℝ => ∑ x ∈ (range (⌊R⌋₊ + 1)).filter U, max 0 (t - (x : ℝ))) (Set.Icc 0 R) := by
    apply Continuous.continuousOn
    apply continuous_finsetSum; intro x _
    exact continuous_const.max (continuous_id.sub continuous_const)
  refine hcont.congr ?_
  intro t ht
  exact Hsum_eq_sum_range_max U ht.1 (Nat.lt_succ_of_le (Nat.floor_mono ht.2))

/-- Upper bound on `Hsum U s - s² / (2 √2)` from an early-count upper bound on `[0, N]`. -/
private lemma D_upper_of_cnt (U : ℕ → Prop) [DecidablePred U] (N A : ℝ) (_hN : 0 ≤ N) (_hA : 0 ≤ A)
    (hcnt : ∀ s : ℝ, 0 ≤ s → s ≤ N → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hsN : s ≤ N) :
    Hsum U s - s ^ 2 / (2 * s2) ≤ (A / s2 + 2) * s := by
  let m : ℕ := ⌊s⌋₊
  have hm_le : (m : ℝ) ≤ s := Nat.floor_le hs0
  have hnat_ub (k : ℕ) (hk : (k : ℝ) ≤ N) :
      Hsum U (k : ℝ) ≤ (k : ℝ) ^ 2 / (2 * s2) + (A / s2 + 1) * (k : ℝ) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      have h0 : Hsum U 0 = 0 := by
        simpa using Hsum_nat U 0
      rw [h0]; norm_num
    | succ k ih =>
      have hk1 : (k : ℝ) ≤ N := by push_cast at hk; linarith
      have hih := ih hk1
      rw [Hsum_nat_succ]
      have hc := hcnt (k : ℝ) (Nat.cast_nonneg k) hk1
      rw [Nat.floor_natCast] at hc
      have hstep : (k : ℝ) ^ 2 / (2 * s2) + (k : ℝ) / s2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (2 * s2) := by
        push_cast
        have : ((k : ℝ) + 1) ^ 2 / (2 * s2) - ((k : ℝ) ^ 2 / (2 * s2) + (k : ℝ) / s2) = 1 / (2 * s2) := by
          field_simp [s2_pos.ne']; ring
        have : 0 ≤ 1 / (2 * s2) := by have := s2_pos; positivity
        linarith
      push_cast at hstep ⊢
      linarith
  have hm_ub := hnat_ub m (hm_le.trans hsN)
  have hdiff : Hsum U s = Hsum U (m : ℝ) + (s - (m : ℝ)) * (((range (m + 1)).filter U).card : ℝ) := by
    rw [Hsum_eq_sum_range_max U hs0 (N := m + 1) (by dsimp [m]; omega),
        Hsum_eq_sum_range_max U (Nat.cast_nonneg m) (N := m + 1) (by rw [Nat.floor_natCast]; omega)]
    have h1 : ∑ x ∈ (range (m + 1)).filter U, max 0 (s - (x : ℝ)) =
        ∑ x ∈ (range (m + 1)).filter U, (max 0 ((m : ℝ) - (x : ℝ)) + (s - (m : ℝ))) := by
      apply sum_congr rfl; intro x hx
      have hxm : (x : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx).1))
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have hcm : (((range (m + 1)).filter U).card : ℝ) ≤ (m : ℝ) / s2 + A / s2 + 1 := by
    simpa [Nat.floor_natCast] using hcnt (m : ℝ) (Nat.cast_nonneg m) (hm_le.trans hsN)
  have hfm_nn : 0 ≤ s - (m : ℝ) := sub_nonneg.mpr hm_le
  have hfm_lt : s - (m : ℝ) < 1 := by linarith [Nat.lt_floor_add_one s]
  have hmul : (s - (m : ℝ)) * (((range (m + 1)).filter U).card : ℝ) ≤
      (s - (m : ℝ)) * ((m : ℝ) / s2 + A / s2 + 1) :=
    mul_le_mul_of_nonneg_left hcm hfm_nn
  have hquad : (m : ℝ) ^ 2 / (2 * s2) + (s - (m : ℝ)) * ((m : ℝ) / s2) ≤ s ^ 2 / (2 * s2) := by
    have : s ^ 2 / (2 * s2) - ((m : ℝ) ^ 2 / (2 * s2) + (s - (m : ℝ)) * ((m : ℝ) / s2)) =
        (s - (m : ℝ)) ^ 2 / (2 * s2) := by field_simp [s2_pos.ne']; ring
    have : 0 ≤ (s - (m : ℝ)) ^ 2 / (2 * s2) := by have := s2_pos; positivity
    linarith
  have hlin : (A / s2 + 1) * (m : ℝ) + (s - (m : ℝ)) * (A / s2 + 1) = (A / s2 + 1) * s := by ring
  nlinarith [hdiff, hm_ub, hmul, hquad, hlin, hs0]

/-- Exact change-of-variables telescoping bound for `∫_{H₁}^N (D(t) - D(u0 t) - D(v0 t)) / t² dt`. -/
private lemma D_integral_tel (U : ℕ → Prop) [DecidablePred U] (H₁ N : ℝ) (hH₁ : 1 ≤ H₁) (hHN : H₁ ≤ N)
    (A : ℝ) (hA : 0 ≤ A)
    (hcnt : ∀ s : ℝ, 0 ≤ s → s ≤ N → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1) :
    let D (t : ℝ) := Hsum U t - t ^ 2 / (2 * s2)
    ∫ t in H₁..N, (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 ≤
      (muLog / s2) * A + 2 * muLog + (2 * H₁ + 4) := by
  intro D
  have hN_nn : 0 ≤ N := by linarith
  have hD_cont : ContinuousOn D (Set.Icc 0 N) :=
    (Hsum_continuousOn U N hN_nn).sub ((continuous_pow 2).div_const _).continuousOn
  have hg_cont : ContinuousOn (fun s : ℝ => D s / s ^ 2) (Set.Icc (u0 * H₁) N) := by
    refine ContinuousOn.div (hD_cont.mono (fun s hs => ⟨by nlinarith [u0_pos, hs.1], hs.2⟩))
      (continuous_pow 2).continuousOn ?_
    intro s hs; have : 0 < s := lt_of_lt_of_le (by nlinarith [u0_pos]) hs.1; positivity
  have hint_g {a b : ℝ} (ha : u0 * H₁ ≤ a) (hb : b ≤ N) (hab : a ≤ b) :
      IntervalIntegrable (fun s : ℝ => D s / s ^ 2) volume a b :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hab]; exact fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩)).intervalIntegrable
  have hscale (c : ℝ) (hc : 0 < c) :
      ∫ t in H₁..N, D (c * t) / t ^ 2 = c * ∫ s in (c * H₁)..(c * N), D s / s ^ 2 := by
    have heq : (fun t : ℝ => D (c * t) / t ^ 2) = (fun t : ℝ => c ^ 2 * (D (c * t) / (c * t) ^ 2)) := by
      funext t; field_simp [hc.ne']
    rw [heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun s : ℝ => D s / s ^ 2) hc.ne', smul_eq_mul]
    field_simp [hc.ne']
  have hiu := hscale u0 u0_pos
  have hiv := hscale v0 v0_pos
  have hint0 : IntervalIntegrable (fun t : ℝ => D t / t ^ 2) volume H₁ N :=
    hint_g (by nlinarith [u0_lt_one]) le_rfl hHN
  have hintu : IntervalIntegrable (fun t : ℝ => D (u0 * t) / t ^ 2) volume H₁ N := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (hD_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith [u0_pos, ht.1, hH₁], by nlinarith [u0_lt_one, ht.1, ht.2, hH₁]⟩))
      (continuous_pow 2).continuousOn (fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1, hH₁]
        exact pow_ne_zero 2 ht0.ne')
  have hintv : IntervalIntegrable (fun t : ℝ => D (v0 * t) / t ^ 2) volume H₁ N := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (hD_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith [v0_pos, ht.1, hH₁], by nlinarith [v0_lt_one, ht.1, ht.2, hH₁]⟩))
      (continuous_pow 2).continuousOn (fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1, hH₁]
        exact pow_ne_zero 2 ht0.ne')
  have hrew : (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) =
      (fun t : ℝ => D t / t ^ 2 - D (u0 * t) / t ^ 2 - D (v0 * t) / t ^ 2) := by
    funext t; ring
  rw [hrew, integral_sub (hint0.sub hintu) hintv, integral_sub hint0 hintu, hiu, hiv]
  -- Split `∫_{c H₁}^{c N} = ∫_{c H₁}^{H₁} + ∫_{H₁}^{N} - ∫_{c N}^{N}` via `integral_add_adjacent_intervals`!
  have hsplit_c (c : ℝ) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      ∫ s in (c * H₁)..(c * N), D s / s ^ 2 =
        (∫ s in (c * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) -
          (∫ s in (c * N)..N, D s / s ^ 2) := by
    have h1 := integral_add_adjacent_intervals (a := c * H₁) (b := H₁) (c := N)
      (hint_g (by nlinarith) (by linarith) (by nlinarith))
      (hint_g (by nlinarith [u0_lt_one]) le_rfl hHN)
    have h2 := integral_add_adjacent_intervals (a := c * H₁) (b := c * N) (c := N)
      (hint_g (by nlinarith) (by nlinarith [hc_le]) (by nlinarith [u0_pos, hc_ge]))
      (hint_g (by nlinarith [u0_pos, hc_ge, hHN]) le_rfl (by nlinarith [hc_le]))
    linarith
  rw [hsplit_c u0 le_rfl u0_lt_one.le,
      hsplit_c v0 (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le]
  have hcancel : (∫ s in H₁..N, D s / s ^ 2) -
      u0 * ((∫ s in (u0 * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) - (∫ s in (u0 * N)..N, D s / s ^ 2)) -
      v0 * ((∫ s in (v0 * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) - (∫ s in (v0 * N)..N, D s / s ^ 2)) =
      u0 * (∫ s in (u0 * N)..N, D s / s ^ 2) + v0 * (∫ s in (v0 * N)..N, D s / s ^ 2) -
      u0 * (∫ s in (u0 * H₁)..H₁, D s / s ^ 2) - v0 * (∫ s in (v0 * H₁)..H₁, D s / s ^ 2) := by
    linear_combination - (∫ s in H₁..N, D s / s ^ 2) * u0_add_v0
  rw [hcancel]
  -- Bound the two upper integrals `[c N, N]` using `D s ≤ (A / s2 + 2) * s`!
  have hup_c (c : ℝ) (hc : 0 < c) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      c * (∫ s in (c * N)..N, D s / s ^ 2) ≤ (A / s2 + 2) * (- c * Real.log c) := by
    have hle : ∫ s in (c * N)..N, D s / s ^ 2 ≤ ∫ s in (c * N)..N, (A / s2 + 2) * s⁻¹ := by
      refine integral_mono_on (by nlinarith)
        (hint_g (by nlinarith [hc_ge, hHN]) le_rfl (by nlinarith))
        (by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (by nlinarith)]
          exact continuousOn_const.mul (continuousOn_inv₀.mono (fun s hs => (lt_of_lt_of_le (by nlinarith) hs.1).ne')))
        (fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le (by nlinarith) hs.1
      have hDu := D_upper_of_cnt U N A hN_nn hA hcnt hs_pos.le hs.2
      have h1 : D s / s ^ 2 ≤ ((A / s2 + 2) * s) / s ^ 2 :=
        div_le_div_of_nonneg_right hDu (sq_nonneg s)
      have h2 : ((A / s2 + 2) * s) / s ^ 2 = (A / s2 + 2) * s⁻¹ := by field_simp [hs_pos.ne']
      linarith
    rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by nlinarith : 0 < c * N) (by linarith : 0 < N)] at hle
    have hlog : Real.log (N / (c * N)) = - Real.log c := by
      have hNpos : 0 < N := by linarith
      have : N / (c * N) = c⁻¹ := by field_simp [hc.ne', hNpos.ne']
      rw [this, Real.log_inv]
    rw [hlog] at hle
    have := mul_le_mul_of_nonneg_left hle hc.le
    linarith
  -- Bound the two lower integrals `[c H₁, H₁]` using `- s² / (2 s2) ≤ D s` (since `Hsum U s ≥ 0`!)!
  have hlo_c (c : ℝ) (hc : 0 < c) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      - (c * ∫ s in (c * H₁)..H₁, D s / s ^ 2) ≤ H₁ := by
    have hge : ∫ s in (c * H₁)..H₁, (- (1 / (2 * s2)) : ℝ) ≤ ∫ s in (c * H₁)..H₁, D s / s ^ 2 := by
      refine integral_mono_on (by nlinarith)
        intervalIntegrable_const
        (hint_g (by nlinarith) (by linarith) (by nlinarith))
        (fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le (by nlinarith) hs.1
      have hH_nn : 0 ≤ Hsum U s := Hsum_nonneg U hs_pos.le
      have hD_ge : - (s ^ 2 / (2 * s2)) ≤ D s := by dsimp [D]; linarith
      have h1 : (- (s ^ 2 / (2 * s2))) / s ^ 2 ≤ D s / s ^ 2 :=
        div_le_div_of_nonneg_right hD_ge (sq_nonneg s)
      have h2 : (- (s ^ 2 / (2 * s2))) / s ^ 2 = - (1 / (2 * s2)) := by field_simp [hs_pos.ne']
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    have hmul := mul_le_mul_of_nonneg_left hge hc.le
    have h1 : c * ((H₁ - c * H₁) * (1 / (2 * s2))) ≤ H₁ := by
      have h12 : 1 / (2 * s2) ≤ 1 := by
        rw [div_le_one (by linarith [s2_pos])]; linarith [s2_gt]
      have hsub : 0 ≤ H₁ - c * H₁ := by nlinarith
      have hstep1 : (H₁ - c * H₁) * (1 / (2 * s2)) ≤ H₁ - c * H₁ := by nlinarith
      nlinarith
    linarith
  have hu_up := hup_c u0 u0_pos le_rfl u0_lt_one.le
  have hv_up := hup_c v0 v0_pos (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le
  have hu_lo := hlo_c u0 u0_pos le_rfl u0_lt_one.le
  have hv_lo := hlo_c v0 v0_pos (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le
  have hmu_eq : (A / s2 + 2) * (- u0 * Real.log u0) + (A / s2 + 2) * (- v0 * Real.log v0) =
      (muLog / s2) * A + 2 * muLog := by unfold muLog; ring
  linarith

end Sec_LogCostElem

section Sec_LogCostMain

/-- Real-valued exact-tail identity at ANY omitted column `c` for ALL real `t ≥ H₁`:
`Hsum U t - Hsum M t - Hsum Y t = q₀ * t + z₀`. -/
private lemma single_omission_real_line {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    ∃ (H₁ : ℕ) (q₀ z₀ : ℤ), 1 ≤ q₀ ∧ ∀ t : ℝ, (H₁ : ℝ) ≤ t →
      Hsum U t - Hsum M t - Hsum Y t = (q₀ : ℝ) * t + (z₀ : ℝ) := by
  intro J C U M Y
  have miss (i : ℕ) : r i + C ≠ i + J := fun e =>
    mc (occurs_at_Y r hr c i (by dsimp [J, C] at e; omega))
  obtain ⟨H₁, q₀, z₀, hq₀, hex1, hline, _⟩ := single_omission_props r hr J C miss
  refine ⟨H₁, q₀, z₀, hq₀, fun t ht => ?_⟩
  have hnat (n : ℕ) (hn : H₁ ≤ n) :
      Hsum U (n : ℝ) - Hsum M (n : ℝ) - Hsum Y (n : ℝ) = (q₀ : ℝ) * (n : ℝ) + (z₀ : ℝ) := by
    have hl := hline n hn
    have hU : Hsum U (n : ℝ) = ((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rfl
    have hM : Hsum M (n : ℝ) = ((∑ i ∈ range n, (if M i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rw [sum_filter]
    have hY : Hsum Y (n : ℝ) = ((∑ i ∈ range n, (if Y i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rw [sum_filter]
    have hl' : (∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ range n, if M i then ((n - i : ℕ) : ℤ) else 0) -
        (∑ i ∈ range n, if Y i then ((n - i : ℕ) : ℤ) else 0) = q₀ * n + z₀ := by
      have hl_cast : 2 * (∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
          2 * (∑ i ∈ range n, if M i then ((n - i : ℕ) : ℤ) else 0) -
          2 * (∑ i ∈ range n, if Y i then ((n - i : ℕ) : ℤ) else 0) = 2 * q₀ * n + 2 * z₀ := by
        simpa only [U, M, Y, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using hl
      linarith [hl_cast]
    have hlR : ((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ) : ℤ) : ℝ) -
        ((∑ i ∈ range n, (if M i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) -
        ((∑ i ∈ range n, (if Y i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) =
        (q₀ : ℝ) * (n : ℝ) + (z₀ : ℝ) := by exact_mod_cast hl'
    linarith
  let m : ℕ := ⌊t⌋₊
  have hm_ge : H₁ ≤ m := Nat.le_floor ht
  have hm_le : (m : ℝ) ≤ t := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) H₁])
  have hlin_P (P : ℕ → Prop) [DecidablePred P] :
      Hsum P t = Hsum P (m : ℝ) + (t - (m : ℝ)) * (((range (m + 1)).filter P).card : ℝ) := by
    rw [Hsum_eq_sum_range_max P (by linarith [Nat.cast_nonneg (α := ℝ) H₁]) (N := m + 1) (by dsimp [m]; omega),
        Hsum_eq_sum_range_max P (Nat.cast_nonneg m) (N := m + 1) (by rw [Nat.floor_natCast]; omega)]
    have h1 : ∑ x ∈ (range (m + 1)).filter P, max 0 (t - (x : ℝ)) =
        ∑ x ∈ (range (m + 1)).filter P, (max 0 ((m : ℝ) - (x : ℝ)) + (t - (m : ℝ))) := by
      apply sum_congr rfl; intro x hx
      have hxm : (x : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx).1))
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have hslope : (((range (m + 1)).filter U).card : ℝ) - (((range (m + 1)).filter M).card : ℝ) -
      (((range (m + 1)).filter Y).card : ℝ) = (q₀ : ℝ) := by
    have h0 := hnat m hm_ge
    have h1 := hnat (m + 1) (by omega)
    rw [Hsum_nat_succ, Hsum_nat_succ, Hsum_nat_succ] at h1
    push_cast at h1; linarith
  have h0 := hnat m hm_ge
  rw [hlin_P U, hlin_P M, hlin_P Y]
  nlinarith [h0, hslope]

/-- **UNCONDITIONAL LOGARITHMIC `Φ`-COST BOUND** at ANY least omitted column `c` for ANY value `v : ℕ`
(zero finite search, zero two-omission assumption, exact `O(1)` error!). -/
private theorem least_omission_log_cost {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let h (i : ℕ) := r i + C - (i + J)
    ∃ (invH : ℕ → ℕ) (K : ℝ) (H₀ : ℕ),
      (∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k) ∧
      ∀ (N : ℕ) (A : ℝ), H₀ ≤ N → 0 ≤ A →
        (∀ s : ℝ, 0 ≤ s → s ≤ (N : ℝ) → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1) →
        (1 / 2 : ℝ) * Real.log (N : ℝ) ≤
          (muLog / s2) * A +
          (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
            if 1 ≤ i then
              Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))
            else 0) + K := by
  intro J C U h
  have hsurj (k : ℕ) : ∃ i, 1 ≤ k → U i ∧ h i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hle, hV⟩ := hleft (c - (k : ℤ)) (by omega)
      have habs := abs_le.mp hle
      let i : ℕ := (n + (c - (k : ℤ))).toNat
      have hi_int : (i : ℤ) = (n : ℤ) + (c - (k : ℤ)) := by dsimp [i]; omega
      have hi_le : i ≤ 2 * n := by omega
      have hr_eq : r i = n := by
        have ha_eq : a (n * n + i) = v := by
          have hV' := hV; unfold V at hV'
          have heq : ((n : ℤ) ^ 2 + (n : ℤ) + (c - (k : ℤ))).toNat = n * n + i := by
            rw [sq]; omega
          rw [heq] at hV'; exact hV'
        exact actual_left_injective (hr i).1 hi_le ((hr i).2.trans ha_eq.symm)
      refine ⟨i, fun _ => ⟨?_, ?_⟩⟩
      · dsimp [U, J, C]; omega
      · dsimp [h, J, C]; omega
    · exact ⟨0, fun h1 => False.elim (hk h1)⟩
  choose invH hinvH using hsurj
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  let M (x : ℕ) : Prop := ∃ i, U i ∧ r i + C = x + J
  let Y (x : ℕ) : Prop := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
  have hM_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : i₁ + h i₁ = i₂ + h i₂) : i₁ = i₂ :=
    row_inj_Y r hr (by dsimp [U, h] at h1 h2 heq; omega)
  have hM_iff (x : ℕ) : M x ↔ ∃ i, U i ∧ i + h i = x := by
    constructor <;> (rintro ⟨i, hUi, he⟩; exact ⟨i, hUi, by dsimp [U, h] at hUi he ⊢; omega⟩)
  have hY_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : i₁ + 2 * h i₁ = i₂ + 2 * h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inr (by dsimp [U, h] at h1 h2 heq; omega))
  have hY_iff (x : ℕ) : Y x ↔ ∃ i, U i ∧ i + 2 * h i = x := by
    constructor <;> (rintro ⟨i, hUi, he⟩; exact ⟨i, hUi, by dsimp [U, h] at hUi he ⊢; omega⟩)
  obtain ⟨H₁, q₀, z₀, hq₀, hline⟩ := single_omission_real_line r hr c mc
  let H₀ : ℕ := max H₁ 2
  have hH₀_ge1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (show 1 ≤ H₀ by dsimp [H₀]; omega)
  let K0 : ℝ := (1 / 2 : ℝ) * Real.log (H₀ : ℝ) + |((z₀ : ℝ))| + (2 * muLog + 2 * (H₀ : ℝ) + 4) +
    (if U 0 then 3 * (h 0 : ℝ) else 0) + 1
  refine ⟨invH, K0, H₀, hinvH, fun N A hN hA hcnt => ?_⟩
  have hHN : (H₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let N_big : ℕ := max (N + 1) ((Icc 1 (N + 1)).sup invH + 1)
  let D (t : ℝ) : ℝ := Hsum U t - t ^ 2 / (2 * s2)
  -- Pointwise master inequality on `[H₀, N]`:
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
      ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2 ≤
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have ht_H1 : (H₁ : ℝ) ≤ t := le_trans (by exact_mod_cast le_max_left H₁ 2) ht.1
    have hfl_le : ⌊t⌋₊ ≤ N := by
      have : ⌊t⌋₊ ≤ ⌊(N : ℝ)⌋₊ := Nat.floor_mono ht.2
      rwa [Nat.floor_natCast] at this
    have hNbig : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invH + 1) ≤ N_big := by
      apply max_le
      · exact le_trans (by omega) (le_max_left _ _)
      · have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invH ≤ (Icc 1 (N + 1)).sup invH :=
          Finset.sup_mono (Icc_subset_Icc_right (by omega))
        exact le_trans (by omega) (le_max_right _ _)
    have hCA := CA_sum_identity U M h invH hh_pos hh_inj hinvH hM_inj hM_iff ht0 hNbig
    have hCB := CB_sum_identity U Y h invH hh_pos hh_inj hinvH hY_inj hY_iff ht0 hNbig
    have hL : Hsum U t - Hsum M t - Hsum Y t = (q₀ : ℝ) * t + (z₀ : ℝ) := hline t ht_H1
    have hFJ1 := (FJ_approx (mul_nonneg u0_pos.le ht0)).1
    have hFJ2 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht0) (by norm_num : (0 : ℝ) ≤ 2))).1
    have hsum_tri : (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) =
        (Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t) +
        (Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t) := by
      rw [sum_add_distrib, hCA, hCB]
    have hq1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    have hcore : (1 / 2 : ℝ) * t + (z₀ : ℝ) ≤
        (D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) := by
      rw [hsum_tri]; dsimp [D]
      have hquad : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
          (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) = 0 := by
        have hfac : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
            (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) =
            t ^ 2 * ((v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4) := by ring
        rw [hfac, quad_cancel_1, mul_zero]
      have hlin : (u0 * t) / 2 + 2 * (v0 * t / 2 / 2) = (1 / 2 : ℝ) * t := by linear_combination (t / 2) * u0_add_v0
      nlinarith [hL, hFJ1, hFJ2, hquad, hlin, hq1, ht0]
    have hdiv := div_le_div_of_nonneg_right hcore (sq_nonneg t)
    have hsplit_rhs : ((D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 =
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 := add_div _ _ _
    linarith
  -- Integrate `hpt` over `[H₀, N]`:
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_D : IntervalIntegrable (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    have hDc : ContinuousOn D (Set.Icc 0 (N : ℝ)) :=
      (Hsum_continuousOn U (N : ℝ) hN_pos.le).sub ((continuous_pow 2).div_const _).continuousOn
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · refine ((hDc.mono (fun t ht => ⟨by linarith [ht.1, hH₀_pos], ht.2⟩)).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg u0_pos.le ht0, (mul_le_of_le_one_left ht0 u0_lt_one.le).trans ht.2⟩))).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg v0_pos.le ht0, (mul_le_of_le_one_left ht0 v0_lt_one.le).trans ht.2⟩))
    · intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_tr (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
        tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_sum : IntervalIntegrable (fun t : ℝ =>
      (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (continuousOn_finsetSum _ (fun i _ => by unfold tri; fun_prop))
      (continuous_pow 2).continuousOn (fun t ht => by have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity)
  have hint_le := integral_mono_on hHN hint_lhs (hint_D.add hint_sum) hpt
  rw [integral_add hint_D hint_sum] at hint_le
  -- Compute LHS integral exactly: `(1/2) * log(N / H₀) + z₀ * (1/H₀ - 1/N)`
  have hlhs_eval : (1 / 2 : ℝ) * Real.log (N : ℝ) - (1 / 2 : ℝ) * Real.log (H₀ : ℝ) - |(z₀ : ℝ)| ≤
      ∫ t in (H₀ : ℝ)..(N : ℝ), ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2 := by
    have hrew : (fun t : ℝ => ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2) =
        (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹ + (z₀ : ℝ) * t ^ (-2 : ℤ)) := by
      funext t; by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [zpow_neg, zpow_two]; field_simp [ht0]
    rw [hrew]
    have hi1 : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹) volume (H₀ : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
      exact continuousOn_const.mul (continuousOn_inv₀.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
    have hi2 : IntervalIntegrable (fun t : ℝ => (z₀ : ℝ) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
      exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
    rw [integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hH₀_pos hN_pos,
        integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)]
    have hlog : Real.log ((N : ℝ) / (H₀ : ℝ)) = Real.log (N : ℝ) - Real.log (H₀ : ℝ) :=
      Real.log_div hN_pos.ne' hH₀_pos.ne'
    have hinv_bd : (0 : ℝ) ≤ (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ ∧ (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ ≤ 1 := by
      constructor
      · have := inv_anti₀ hH₀_pos hHN; linarith
      · have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
        have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
        linarith
    have hz_eval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
        (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      norm_num [zpow_neg_one]; ring
    rw [hlog, hz_eval]
    have hab := abs_le.mp (le_refl |(z₀ : ℝ)|)
    nlinarith [hinv_bd.1, hinv_bd.2, hab.1, hab.2]
  -- Bound the `D` integral by `D_integral_tel`:
  have hD_bd := D_integral_tel U (H₀ : ℝ) (N : ℝ) hH₀_ge1 hHN A hA hcnt
  -- Bound the triangle sum integral term-by-term!
  have htri_sum_bd : ∫ t in (H₀ : ℝ)..(N : ℝ),
      (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 ≤
      (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
        if 1 ≤ i then
          Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))
        else 0) + (if U 0 then 3 * (h 0 : ℝ) else 0) := by
    have hrew : (fun t : ℝ => (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2) =
        (fun t : ℝ => ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2) := by
      funext t; rw [sum_div]
    rw [hrew, intervalIntegral.integral_finsetSum (fun i _ => hint_tr i)]
    let Active := (range N).filter U ∪ (Icc 1 N).image invH
    have hAct_sub : Active ⊆ (range N_big).filter U := by
      intro i hi
      rcases mem_union.mp hi with hi1 | hi2
      · exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi1).1)
          (le_trans (by omega) (le_max_left _ _))), (mem_filter.mp hi1).2⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
        have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
        have hsup : invH k ≤ (Icc 1 (N + 1)).sup invH :=
          le_sup (f := invH) (mem_Icc.mpr ⟨hk1, by omega⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hsup (lt_of_lt_of_le (by omega) (le_max_right _ _))),
          (hinvH k hk1).1⟩
    -- Any `i ∈ (range N_big).filter U \ Active` has `i ≥ N` and `h i > N`, hence zero integral!
    have hsplit : ∑ i ∈ (range N_big).filter U,
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 =
        ∑ i ∈ Active, ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 := by
      rw [← sum_subset hAct_sub]
      intro i hi hnot
      have hUi : U i := (mem_filter.mp hi).2
      have hiN : N ≤ i := by
        by_contra! hlt
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, hUi⟩))
      have hhN : N < h i := by
        by_contra! hle
        have hh1 : 1 ≤ h i := hh_pos i hUi
        have hinv_eq : invH (h i) = i := hh_inj _ _ (hinvH (h i) hh1).1 hUi (hinvH (h i) hh1).2
        exact hnot (mem_union_right _ (mem_image.mpr ⟨h i, mem_Icc.mpr ⟨hh1, hle⟩, hinv_eq⟩))
      have hzero : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
          (fun _ => (0 : ℝ)) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
        intro t ht; rw [Set.uIcc_of_le hHN] at ht
        dsimp only
        rw [two_tri_zero_of_ge (by linarith [ht.1, hH₀_pos]) ht.2 (Nat.cast_le.mpr hiN) (Nat.cast_le.mpr hhN.le), zero_div]
      rw [integral_congr hzero]; simp
    rw [hsplit]
    have hterm (i : ℕ) (hi : i ∈ Active) :
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 ≤
        (if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) +
        (if i = 0 then (if U 0 then 3 * (h 0 : ℝ) else 0) else 0) := by
      have hUi : U i := (mem_filter.mp (hAct_sub hi)).2
      have hh_posR : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast (hh_pos i hUi)
      by_cases hi0 : i = 0
      · subst hi0
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, hUi]
        have htri0 (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
            (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) +
             tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))) / t ^ 2 ≤
            (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ) := by
          have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
          have htri_le (a b : ℝ) (ha : 0 ≤ a) : tri a b ≤ max 0 (-b) := by
            unfold tri
            rw [max_eq_right ha]
            have h1 : a + b ≤ max 0 (a + b) := le_max_right _ _
            rcases le_total 0 b with hb | hb
            · rw [max_eq_right hb, max_eq_right (by linarith)]
              linarith [le_max_left (0 : ℝ) (-b)]
            · rw [max_eq_left hb]
              linarith [le_max_right (0 : ℝ) (-b)]
          have h1 : tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) ≤ (h 0 : ℝ) := by
            have hv0t : 0 ≤ v0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg v0_pos.le ht_pos.le
            have hu0t : 0 ≤ u0 * t := mul_nonneg u0_pos.le ht_pos.le
            calc tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ))
                ≤ max 0 (-(u0 * t - (h 0 : ℝ))) := htri_le _ _ hv0t
              _ ≤ (h 0 : ℝ) := max_le hh_posR.le (by linarith)
          have h2 : tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ)) ≤ 2 * (h 0 : ℝ) := by
            have hu0t : 0 ≤ u0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg u0_pos.le ht_pos.le
            have hv0t : 0 ≤ v0 * t := mul_nonneg v0_pos.le ht_pos.le
            calc tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))
                ≤ max 0 (-(v0 * t - 2 * (h 0 : ℝ))) := htri_le _ _ hu0t
              _ ≤ 2 * (h 0 : ℝ) := max_le (by linarith) (by linarith)
          have h3 : (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) +
              tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))) / t ^ 2 ≤ (3 * (h 0 : ℝ)) / t ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
          have h4 : (3 * (h 0 : ℝ)) / t ^ 2 = (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two]; field_simp [ht_pos.ne']
          linarith
        have hint_r : IntervalIntegrable (fun t : ℝ => (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
          exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
        have hle := integral_mono_on hHN (hint_tr 0) hint_r htri0
        rw [intervalIntegral.integral_const_mul,
            integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)] at hle
        have heval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) ≤ 1 := by
          have : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
              (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by norm_num [zpow_neg_one]; ring
          rw [this]
          have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
          have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
          linarith
        nlinarith [hh_posR]
      · have hi1 : 1 ≤ i := by omega
        simp only [hi1, ↓reduceIte, hi0, add_zero]
        by_cases hleN : (i : ℝ) ≤ max (N : ℝ) (s2 * (h i : ℝ))
        · rw [min_eq_left hleN]
          exact two_tri_div_sq_integral_le (by exact_mod_cast hi1) hh_posR hH₀_pos hHN
        · push Not at hleN
          rw [min_eq_right hleN.le]
          have hiN : (N : ℝ) ≤ (i : ℝ) := le_trans (le_max_left _ _) hleN.le
          have hcongr : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
              tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
              (fun t : ℝ => (tri (v0 * t - max (N : ℝ) (s2 * (h i : ℝ))) (u0 * t - (h i : ℝ)) +
              tri (u0 * t - max (N : ℝ) (s2 * (h i : ℝ))) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
              (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
            intro t ht; rw [Set.uIcc_of_le hHN] at ht
            dsimp only
            rw [two_tri_trunc_eq (by linarith [ht.1, hH₀_pos]) ht.2 hh_posR.le hiN]
          rw [integral_congr hcongr]
          exact two_tri_div_sq_integral_le (lt_of_lt_of_le hN_pos (le_max_left _ _)) hh_posR hH₀_pos hHN
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib] at hsum
    have h0_le : (∑ i ∈ Active, if i = 0 then (if U 0 then 3 * (h 0 : ℝ) else 0) else 0) ≤
        if U 0 then 3 * (h 0 : ℝ) else 0 := by
      rw [sum_ite_eq']
      by_cases h0 : 0 ∈ Active
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hU0 : U 0
        · simp only [hU0, ↓reduceIte]; positivity
        · simp [hU0]
    linarith
  dsimp [K0]
  linarith [hlhs_eval, hint_le, hD_bd, htri_sum_bd]

/-- Immediate refutation corollary: if under a least omitted column `c` for value `v`,
early counts satisfy `A ≤ (1 / 2) log N` (which is >2× weaker than `WideOnes` and >4× weaker
than `LRC07`) AND along infinitely many scales `N` the truncated `Φ`-cost sum satisfies
`≤ (1 / 4) log N`, we reach a contradiction. -/
private theorem least_omission_refuted_by_log_cost {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (hsmall : ∀ N₁ : ℕ, ∃ N : ℕ, N₁ ≤ N ∧
      let J := (-c).toNat
      let C := c.toNat
      let U (i : ℕ) := i + J < r i + C
      let h (i : ℕ) := r i + C - (i + J)
      (∀ s : ℝ, 0 ≤ s → s ≤ (N : ℝ) →
        (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + ((1 / 2 : ℝ) * Real.log (N : ℝ)) / s2 + 1) ∧
      (∀ invH : ℕ → ℕ, (∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k) →
        (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
          if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
        (1 / 4 : ℝ) * Real.log (N : ℝ))) :
    False := by
  obtain ⟨invH, K, H₀, hinvH, hlog⟩ := least_omission_log_cost r hr c mc hleft
  let N₁ : ℕ := max H₀ (Nat.ceil (Real.exp (200 * (|K| + 1))) + 2)
  obtain ⟨N, hN, hcnt, hphi⟩ := hsmall N₁
  have hN_ge0 : H₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN_big : Real.exp (200 * (|K| + 1)) < (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (200 * (|K| + 1))) + 2 ≤ N := le_trans (le_max_right _ _) hN
    have h2 : Real.exp (200 * (|K| + 1)) ≤ (Nat.ceil (Real.exp (200 * (|K| + 1))) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp (200 * (|K| + 1))) : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hlog_big : 200 * (|K| + 1) < Real.log (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hN_big
    rw [← Real.log_exp (200 * (|K| + 1))]
    exact Real.log_lt_log (Real.exp_pos _) hN_big
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith [abs_nonneg K]
  have hA_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
  have hcost := hlog N ((1 / 2 : ℝ) * Real.log (N : ℝ)) hN_ge0 hA_nn hcnt
  have hphi' := hphi invH hinvH
  have hmu := muLog_div_s2_lt
  have hK_le : K ≤ |K| := le_abs_self K
  nlinarith

end Sec_LogCostMain

end Sec_LogCostAll

section Sec_ShiftFreeAll
open Diag

section Sec_ShiftFreeElem

private lemma u0_mul_v0_lt_quarter : u0 * v0 < 1 / 4 := by
  have h1 : u0 * v0 = 3 * s2 - 4 := by
    unfold u0 v0; nlinarith [s2_sq]
  linarith [s2_lt_1415]

/-- Elementary bound `Phi z ≤ u0 * v0 * (z - 1)² / z` for all `z > 0`. -/
private lemma Phi_le_quad {z : ℝ} (hz : 0 < z) :
    Phi z ≤ u0 * v0 * (z - 1) ^ 2 / z := by
  unfold Phi
  have hnn : 0 ≤ u0 * v0 * (z - 1) ^ 2 / z := by
    have := u0_pos; have := v0_pos; positivity
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + u0 * v0 * (z - 1) ^ 2 / z by linarith)
  linarith

/-- Elementary `log x ≤ 4 √(√x)` for all `x > 0` (avoids `rpow`). -/
private lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hsq1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsq1
  have hle := Real.log_le_sub_one_of_pos hsq2
  rw [Real.log_sqrt hsq1.le, Real.log_sqrt hx.le] at hle
  linarith

/-- Elementary `log² x ≤ 16 √x` for all `1 ≤ x`. -/
private lemma log_sq_le_16_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h4 := log_le_four_sqrt_sqrt hx0
  have hsq : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  nlinarith [Real.sqrt_nonneg (Real.sqrt x)]

/-- Elementary finite telescoping bound `∑_{k ∈ Icc 2 M} 1 / k² ≤ 1 - 1 / max 1 M` (hence `≤ 1`). -/
private lemma sum_inv_sq_le (M : ℕ) :
    ∑ k ∈ Icc 2 M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 - 1 / ((max 1 M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 2 m := by simp
      rw [hIcc, sum_insert hnot]
      have hmax1 : max 1 m = m := max_eq_right hm1
      have hmax2 : max 1 (m + 1) = m + 1 := max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos)
        push_cast; nlinarith
      linarith

/-- Elementary finite telescoping bound `∑_{k ∈ Icc 2 M} 1 / (k √k) ≤ 2 - 2 / √(max 1 M)` (hence `≤ 2`). -/
private lemma sum_inv_mul_sqrt_le (M : ℕ) :
    ∑ k ∈ Icc 2 M, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      2 - 2 / Real.sqrt ((max 1 M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 2 m := by simp
      rw [hIcc, sum_insert hnot]
      have hmax1 : max 1 m = m := max_eq_right hm1
      have hmax2 : max 1 (m + 1) = m + 1 := max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
      have hsm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hsq_diff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
        have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        push_cast at h1 ⊢; nlinarith
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
          2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by linarith
        have hnum : 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
            2 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
              (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by
          field_simp [hsm_pos.ne', hsm1_pos.ne', hsum_pos.ne']
          linarith [hsq_diff]
        rw [hnum]
        have hden_pos : 0 < Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by positivity
        have hden_le : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
            2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
            Real.mul_self_sqrt hm1_pos.le
          have h1 : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            nlinarith [hsm_le, hsm1_pos, hsq1]
          have h2 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
            linarith
          nlinarith [h1, h2, hsm_pos, hsm1_pos]
        rw [div_le_div_iff₀ (mul_pos hm1_pos hsm1_pos) hden_pos]
        linarith
      linarith

private lemma log_six_le_two : Real.log 6 ≤ 2 := by
  have h3 : Real.log 3 ≤ 6 / 5 := by
    have : (3 : ℝ) ≤ Real.exp (6 / 5) := by
      have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      linarith
    have := Real.log_le_log (by norm_num) this
    rwa [Real.log_exp] at this
  have h2 : Real.log 2 ≤ 4 / 5 := by
    have : (2 : ℝ) ≤ Real.exp (4 / 5) := by
      have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      linarith
    have := Real.log_le_log (by norm_num) this
    rwa [Real.log_exp] at this
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

end Sec_ShiftFreeElem

section Sec_ShiftFreeHelpers

/-- Helper 1: Uniform early-count bound on `[0, N]` from a one-sided logarithmic early bound
`s2 * k - invH k ≤ log k + C₁` and injectivity of `h` on `U`. -/
private lemma shift_free_early_cnt (U : ℕ → Prop) [DecidablePred U] (h invH : ℕ → ℕ)
    (hh_pos : ∀ i, U i → 1 ≤ h i)
    (hh_inj : ∀ i₁ i₂, U i₁ → U i₂ → h i₁ = h i₂ → i₁ = i₂)
    (hinv_eq : ∀ i, U i → invH (h i) = i)
    (C₁ : ℝ) (hC₁_nn : 0 ≤ C₁)
    (hearly_k : ∀ k : ℕ, 1 ≤ k → s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁)
    (N : ℕ) (hN : max (Nat.ceil C₁ + 2) 2 ≤ N)
    (s : ℝ) (hs0 : 0 ≤ s) (hsN : s ≤ (N : ℝ)) :
    (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤
      s / s2 + (Real.log (N : ℝ) + C₁ + 2) / s2 + 1 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hC1_le_N : C₁ ≤ (N : ℝ) := by
    have h1 : C₁ ≤ (Nat.ceil C₁ : ℝ) := Nat.le_ceil C₁
    have h2 : (Nat.ceil C₁ : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  let B : ℕ := ⌊(s + (Real.log (N : ℝ) + C₁ + 2)) / s2⌋₊
  have hinj : Set.InjOn h (((range (⌊s⌋₊ + 1)).filter U : Finset ℕ) : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    exact hh_inj i₁ i₂ (mem_filter.mp hi₁).2 (mem_filter.mp hi₂).2 heq
  have hmaps : (((range (⌊s⌋₊ + 1)).filter U).image h) ⊆ Icc 1 B := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hUi : U i := (mem_filter.mp hi).2
    have hk1 : 1 ≤ h i := hh_pos i hUi
    have hi_le_s : (i : ℝ) ≤ s := by
      have h1 : i ≤ ⌊s⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hi).1)
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le hs0)
    have he := hearly_k (h i) hk1
    rw [hinv_eq i hUi] at he
    have hk_pos : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast hk1
    have hlog_le_k : Real.log (h i : ℝ) ≤ (h i : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
    have hu0_ge : (1 / 3 : ℝ) ≤ u0 := by unfold u0; linarith [s2_gt]
    have hk_crude : (h i : ℝ) ≤ 6 * (N : ℝ) := by
      have h1 : u0 * (h i : ℝ) ≤ (i : ℝ) + C₁ := by unfold u0; linarith
      nlinarith [hi_le_s, hsN, hC1_le_N, hu0_ge]
    have hlog_hi : Real.log (h i : ℝ) ≤ Real.log (N : ℝ) + 2 := by
      have h1 : Real.log (h i : ℝ) ≤ Real.log (6 * (N : ℝ)) :=
        Real.log_le_log hk_pos hk_crude
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      linarith [log_six_le_two]
    have hk_le_frac : (h i : ℝ) ≤ (s + (Real.log (N : ℝ) + C₁ + 2)) / s2 := by
      rw [le_div_iff₀ s2_pos]; linarith
    exact mem_Icc.mpr ⟨hk1, Nat.le_floor hk_le_frac⟩
  have hcard : ((range (⌊s⌋₊ + 1)).filter U).card ≤ B := by
    calc ((range (⌊s⌋₊ + 1)).filter U).card
        = (((range (⌊s⌋₊ + 1)).filter U).image h).card := (card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 B).card := card_le_card hmaps
      _ = B := by rw [Nat.card_Icc]; omega
  have hB_le : (B : ℝ) ≤ (s + (Real.log (N : ℝ) + C₁ + 2)) / s2 :=
    Nat.floor_le (div_nonneg (by linarith) s2_pos.le)
  have hcardR : (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcard
  have hdiv_add : (s + (Real.log (N : ℝ) + C₁ + 2)) / s2 =
      s / s2 + (Real.log (N : ℝ) + C₁ + 2) / s2 := add_div _ _ _
  linarith

/-- Helper 2: Pointwise early-mark `Φ`-cost bound for `k > K_e`. -/
private lemma early_phi_pointwise {k i : ℕ} {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hk_gt : max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4 < k)
    (hi1 : 1 ≤ i) (hi_le : (i : ℝ) ≤ s2 * (k : ℝ))
    (he_i : s2 * (k : ℝ) - (i : ℝ) ≤ Real.log (k : ℝ) + C₁) :
    Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
      12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / (k : ℝ) ^ 2 := by
  have hk_ge4 : 4 ≤ k := by omega
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ge_sq : (2 * (4 + C₁)) ^ 2 ≤ (k : ℝ) := by
    have h1 : (2 * (4 + C₁)) ^ 2 ≤ (Nat.ceil ((2 * (4 + C₁)) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((2 * (4 + C₁)) ^ 2) : ℝ) + 4 ≤ (k : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hk_gt.le
    linarith
  have hsq_ge : 2 * (4 + C₁) ≤ Real.sqrt (k : ℝ) := by
    have hnn : 0 ≤ 2 * (4 + C₁) := by linarith
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hk_ge_sq
  have hsq4_le : Real.sqrt (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) := by
    have hge1 : 1 ≤ Real.sqrt (k : ℝ) := by nlinarith
    calc Real.sqrt (Real.sqrt (k : ℝ)) ≤ Real.sqrt (Real.sqrt (k : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (k : ℝ) := Real.sqrt_sq (by linarith)
  have hlog_le := log_le_four_sqrt_sqrt hk_pos
  have hdev_le : Real.log (k : ℝ) + C₁ ≤ (1 / 2 : ℝ) * (k : ℝ) := by
    have hsq_mul : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
      Real.mul_self_sqrt hk_pos.le
    have h1 : Real.log (k : ℝ) + C₁ ≤ (4 + C₁) * Real.sqrt (k : ℝ) := by
      have hge1 : 1 ≤ Real.sqrt (k : ℝ) := by nlinarith
      nlinarith [hlog_le, hsq4_le, hC₁_nn]
    nlinarith [hsq_ge, hsq_mul, h1]
  have hi_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ (i : ℝ) := by
    nlinarith [s2_gt, hk_pos, he_i, hdev_le]
  let z := (i : ℝ) / (s2 * (k : ℝ))
  have hz_ge : (1 / 3 : ℝ) ≤ z := by
    dsimp [z]; rw [div_le_div_iff₀ (by norm_num) (mul_pos s2_pos hk_pos)]
    nlinarith [s2_lt, hi_ge]
  have hz_pos : 0 < z := by linarith
  have hphi_q := Phi_le_quad hz_pos
  have h1mz : (z - 1) ^ 2 = (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2) := by
    dsimp [z]
    field_simp [s2_pos.ne', hk_pos.ne']
    nlinarith [s2_sq]
  have hdev_sq : (s2 * (k : ℝ) - (i : ℝ)) ^ 2 ≤ 2 * (Real.log (k : ℝ)) ^ 2 + 2 * C₁ ^ 2 := by
    have hnn : 0 ≤ s2 * (k : ℝ) - (i : ℝ) := by linarith
    have hsq : (s2 * (k : ℝ) - (i : ℝ)) ^ 2 ≤ (Real.log (k : ℝ) + C₁) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.log (k : ℝ) - C₁)]
  have hlog_sq := log_sq_le_16_sqrt (show (1 : ℝ) ≤ (k : ℝ) by linarith)
  have huv : u0 * v0 < 1 / 4 := u0_mul_v0_lt_quarter
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have hphi_bd1 : Phi z ≤ (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
    have hprod_nn : 0 ≤ u0 * v0 * (z - 1) ^ 2 := mul_nonneg huv_nn (sq_nonneg _)
    have hdiv_le : u0 * v0 * (z - 1) ^ 2 / z ≤ 3 * u0 * v0 * (z - 1) ^ 2 := by
      rw [div_le_iff₀ hz_pos]
      have h1 : u0 * v0 * (z - 1) ^ 2 * 1 ≤ u0 * v0 * (z - 1) ^ 2 * (3 * z) :=
        mul_le_mul_of_nonneg_left (by linarith) hprod_nn
      linarith
    have hdiv_le2 : u0 * v0 * (z - 1) ^ 2 / z ≤
        3 * u0 * v0 * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) := by
      rwa [← h1mz]
    have hsq_nn : 0 ≤ (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by positivity
    have hrew1 : 3 * u0 * v0 * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) =
        (3 / 2 * (u0 * v0)) * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2) := by ring
    have hrew2 : (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 =
        (3 / 8 : ℝ) * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2) := by ring
    have hfrac : 3 * u0 * v0 * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) ≤
        (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
      rw [hrew1, hrew2]; nlinarith only [huv, hsq_nn]
    exact hphi_q.trans (hdiv_le2.trans hfrac)
  have hnum : (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 ≤
      12 * Real.sqrt (k : ℝ) + C₁ ^ 2 := by nlinarith only [hdev_sq, hlog_sq]
  have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (k : ℝ))
  have hrhs : (12 * Real.sqrt (k : ℝ) + C₁ ^ 2) / (k : ℝ) ^ 2 =
      12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / (k : ℝ) ^ 2 := by
    have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsq_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    field_simp [hk_pos.ne', hsq_pos.ne']
    nlinarith only [hsq_sq]
  have _ := hi1
  linarith only [hphi_bd1, hdiv, hrhs]

/-- Helper 3: Entire early-mark `Φ`-cost sum is bounded by a fixed constant `K_early_tot` independent of `N`. -/
private lemma shift_free_early_phi_bd (U : ℕ → Prop) [DecidablePred U] (h invH : ℕ → ℕ)
    (hh_pos : ∀ i, U i → 1 ≤ h i)
    (hh_inj : ∀ i₁ i₂, U i₁ → U i₂ → h i₁ = h i₂ → i₁ = i₂)
    (hinv_eq : ∀ i, U i → invH (h i) = i)
    (C₁ : ℝ) (hC₁_nn : 0 ≤ C₁)
    (hearly_k : ∀ k : ℕ, 1 ≤ k → s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁)
    (N : ℕ) (Early : Finset ℕ)
    (hE_U : ∀ i ∈ Early, U i) (hE_le : ∀ i ∈ Early, (i : ℝ) ≤ s2 * (h i : ℝ)) :
    let K_e := max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4
    (∑ i ∈ Early,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) +
        24 + C₁ ^ 2 := by
  intro K_e
  have hinj_E : Set.InjOn h (Early : Set ℕ) := fun i₁ h1 i₂ h2 heq =>
    hh_inj i₁ i₂ (hE_U i₁ h1) (hE_U i₂ h2) heq
  let E_k := Early.image h
  have hrew_E : (∑ i ∈ Early,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      ∑ k ∈ E_k, (if k ≤ K_e then (if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0)
        else 12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2)) := by
    rw [sum_image hinj_E]
    apply sum_le_sum; intro i hi
    have hUi : U i := hE_U i hi
    have hi_le : (i : ℝ) ≤ s2 * (h i : ℝ) := hE_le i hi
    have hk1 : 1 ≤ h i := hh_pos i hUi
    have hmin_eq : min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) = (i : ℝ) :=
      min_eq_left (hi_le.trans (le_max_right _ _))
    rw [hmin_eq, hinv_eq i hUi]
    by_cases hks : h i ≤ K_e
    · simp only [hks, ↓reduceIte]; exact le_rfl
    · simp only [hks, ↓reduceIte]
      by_cases hi1 : 1 ≤ i
      · simp only [hi1, ↓reduceIte]
        have he_i := hearly_k (h i) hk1
        rw [hinv_eq i hUi] at he_i
        exact early_phi_pointwise hC₁_nn (by omega) hi1 hi_le he_i
      · simp only [hi1, ↓reduceIte]; positivity
  let M_max := E_k.sup id + 2
  have hEk_sub1 : E_k.filter (fun k => k ≤ K_e) ⊆ Icc 1 K_e := by
    intro k hk
    obtain ⟨hkE, hkle⟩ := mem_filter.mp hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hkE
    exact mem_Icc.mpr ⟨hh_pos i (hE_U i hi), hkle⟩
  have hEk_sub2 : E_k.filter (fun k => ¬ (k ≤ K_e)) ⊆ Icc 2 M_max := by
    intro k hk
    obtain ⟨hkE, hkgt⟩ := mem_filter.mp hk
    have hk2 : 2 ≤ k := by dsimp [K_e] at hkgt; omega
    have hkle : k ≤ M_max := le_trans (le_sup (f := id) hkE) (by dsimp [M_max]; omega)
    exact mem_Icc.mpr ⟨hk2, hkle⟩
  have hsplit_Ek : (∑ k ∈ E_k, (if k ≤ K_e then (if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0)
        else 12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) =
      (∑ k ∈ E_k.filter (fun k => k ≤ K_e), if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) +
      (∑ k ∈ E_k.filter (fun k => ¬ (k ≤ K_e)), (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) := by
    rw [← sum_filter_add_sum_filter_not E_k (fun k => k ≤ K_e)]
    congr 1
    · apply sum_congr rfl; intro k hk; simp [(mem_filter.mp hk).2]
    · apply sum_congr rfl; intro k hk; simp [(mem_filter.mp hk).2]
  have h1_le : (∑ k ∈ E_k.filter (fun k => k ≤ K_e), if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) ≤
      ∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0 := by
    apply sum_le_sum_of_subset_of_nonneg hEk_sub1
    intro k hk _
    split_ifs with h1
    · have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      have hi1 : (0 : ℝ) < (invH k : ℝ) := by exact_mod_cast h1
      exact Phi_nonneg (div_pos hi1 (mul_pos s2_pos hk1))
    · exact le_rfl
  have h2_le : (∑ k ∈ E_k.filter (fun k => ¬ (k ≤ K_e)),
        (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) ≤ 24 + C₁ ^ 2 := by
    have hsub : (∑ k ∈ E_k.filter (fun k => ¬ (k ≤ K_e)),
          (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) ≤
        ∑ k ∈ Icc 2 M_max, (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2)) :=
      sum_le_sum_of_subset_of_nonneg hEk_sub2 (fun k _ _ => by positivity)
    have hsum_rhs : ∑ k ∈ Icc 2 M_max, (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2)) =
        (∑ k ∈ Icc 2 M_max, 12 / ((k : ℝ) * Real.sqrt (k : ℝ))) +
        (∑ k ∈ Icc 2 M_max, C₁ ^ 2 / ((k : ℝ) ^ 2)) := sum_add_distrib
    have hA_eq : ∑ k ∈ Icc 2 M_max, 12 / ((k : ℝ) * Real.sqrt (k : ℝ)) =
        12 * ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    have hB_eq : ∑ k ∈ Icc 2 M_max, C₁ ^ 2 / ((k : ℝ) ^ 2) =
        C₁ ^ 2 * ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    have hA_bd := sum_inv_mul_sqrt_le M_max
    have hB_bd := sum_inv_sq_le M_max
    have hA_2 : ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
      have : 0 ≤ 2 / Real.sqrt ((max 1 M_max : ℕ) : ℝ) := by positivity
      linarith
    have hB_1 : ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 := by
      have : 0 ≤ 1 / ((max 1 M_max : ℕ) : ℝ) := by positivity
      linarith
    nlinarith only [hsub, hsum_rhs, hA_eq, hB_eq, hA_2, hB_1, sq_nonneg C₁]
  linarith [hrew_E, hsplit_Ek, h1_le, h2_le]


end Sec_ShiftFreeHelpers

section Sec_ShiftFreeL1Helpers

/-- Pointwise late-mark shift-removal `L¹` bound for `x g ≤ (1 + δ) √2 g`:
splits into small deviation (`≤ 10 √2 |c|`, quadratic `O(c² / k²)`) and large deviation
(`> 10 √2 |c|`, where `x g - √2 k ≤ (11/10)(x g - √2 g) ≤ 2 δ √2 k`, giving `≤ δ (x g - √2 g)_+ / g`). -/
private lemma late_phi_l1_pointwise {k g xg : ℕ} {c : ℤ} {δ : ℝ}
    (hδ : 0 < δ)
    (hk_pos_n : 0 < k) (hg_pos_n : 0 < g)
    (habs_le : 20 * c.natAbs ≤ k) (hg_int : (g : ℤ) = (k : ℤ) - c)
    (hk_late : s2 * (k : ℝ) < (xg : ℝ))
    (hupper : (xg : ℝ) ≤ (1 + δ) * s2 * (g : ℝ)) :
    u0 * v0 * ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
      δ * (max 0 ((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) +
        121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hgR : (g : ℝ) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_n
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_n
  have huv_lt : u0 * v0 < 1 / 4 := u0_mul_v0_lt_quarter
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have hg_le_k : (g : ℝ) ≤ (21 / 20 : ℝ) * (k : ℝ) := by
    have h1 : 20 * (c.natAbs : ℝ) ≤ (k : ℝ) := by exact_mod_cast habs_le
    have hc_ge : -(c.natAbs : ℝ) ≤ (c : ℝ) := by
      have : -(c.natAbs : ℤ) ≤ c := by omega
      exact_mod_cast this
    linarith
  have hsq_eq : ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 =
      ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2) := by
    field_simp [s2_pos.ne', hk_pos.ne']
    nlinarith [s2_sq]
  have hshift_eq : (xg : ℝ) - s2 * (k : ℝ) = ((xg : ℝ) - s2 * (g : ℝ)) - s2 * (c : ℝ) := by
    rw [hgR]; ring
  have hdiff_pos : 0 < (xg : ℝ) - s2 * (k : ℝ) := by linarith
  by_cases hsmall : max 0 ((xg : ℝ) - s2 * (g : ℝ)) ≤ 10 * s2 * |(c : ℝ)|
  · -- Small deviation: `0 < xg - s2 * k ≤ 11 * s2 * |c|`, hence `≤ 121 * u0 * v0 * c² / k²`!
    have hle11 : (xg : ℝ) - s2 * (k : ℝ) ≤ 11 * s2 * |(c : ℝ)| := by
      have h1 : (xg : ℝ) - s2 * (g : ℝ) ≤ max 0 ((xg : ℝ) - s2 * (g : ℝ)) := le_max_right _ _
      have h2 : -(c : ℝ) ≤ |(c : ℝ)| := neg_le_abs (c : ℝ)
      nlinarith [s2_pos]
    have hsq_le : ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ 242 * (c : ℝ) ^ 2 := by
      have h1 : ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (11 * s2 * |(c : ℝ)|) ^ 2 := by
        have hnn : 0 ≤ 11 * s2 * |(c : ℝ)| := mul_nonneg (mul_nonneg (by norm_num) s2_pos.le) (abs_nonneg _)
        nlinarith
      have h2 : (11 * s2 * |(c : ℝ)|) ^ 2 = 242 * (c : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, s2_sq, sq_abs]; ring
      linarith
    rw [hsq_eq]
    have h1 : u0 * v0 * (((xg : ℝ) - s2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) ≤
        121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hsq_le (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2)
      have hmul := mul_le_mul_of_nonneg_left hdiv huv_nn
      have hrew : u0 * v0 * (242 * (c : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2)) =
          121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
      linarith
    have hnn1 : 0 ≤ δ * (max 0 ((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) := by
      have : 0 ≤ max 0 ((xg : ℝ) - s2 * (g : ℝ)) := le_max_left _ _
      positivity
    linarith
  · -- Large deviation: `10 * s2 * |c| < xg - s2 * g ≤ δ * s2 * g`!
    push Not at hsmall
    have hdg_pos : 0 < (xg : ℝ) - s2 * (g : ℝ) := by
      have hnn : 0 ≤ 10 * s2 * |(c : ℝ)| := mul_nonneg (mul_nonneg (by norm_num) s2_pos.le) (abs_nonneg _)
      by_contra! hle
      rw [max_eq_left hle] at hsmall; linarith
    have hmax_eq : max 0 ((xg : ℝ) - s2 * (g : ℝ)) = (xg : ℝ) - s2 * (g : ℝ) := max_eq_right hdg_pos.le
    rw [hmax_eq] at hsmall ⊢
    have hle_11_10 : (xg : ℝ) - s2 * (k : ℝ) ≤ (11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ)) := by
      have h2 : -(c : ℝ) ≤ |(c : ℝ)| := neg_le_abs (c : ℝ)
      nlinarith only [hshift_eq, hsmall, h2, s2_pos]
    have hdg_le_delta : (xg : ℝ) - s2 * (g : ℝ) ≤ δ * s2 * (g : ℝ) := by linarith only [hupper]
    have hdk_le_2delta : (xg : ℝ) - s2 * (k : ℝ) ≤ 2 * δ * (s2 * (k : ℝ)) := by
      have h1 : (xg : ℝ) - s2 * (k : ℝ) ≤ (11 / 10 : ℝ) * (δ * s2 * (g : ℝ)) := by
        linarith only [hle_11_10, hdg_le_delta]
      have hδs : 0 < δ * s2 := mul_pos hδ s2_pos
      have h2 : (δ * s2) * (g : ℝ) ≤ (δ * s2) * ((21 / 20 : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hg_le_k hδs.le
      have h3 : 0 < (δ * s2) * (k : ℝ) := mul_pos hδs hk_pos
      linarith only [h1, h2, h3]
    have hratio_eq : (xg : ℝ) / (s2 * (k : ℝ)) - 1 = ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) := by
      field_simp [s2_pos.ne', hk_pos.ne']
    have hratio_le : (xg : ℝ) / (s2 * (k : ℝ)) - 1 ≤ 2 * δ := by
      rw [hratio_eq, div_le_iff₀ (mul_pos s2_pos hk_pos)]
      exact hdk_le_2delta
    have hratio_nn : 0 ≤ (xg : ℝ) / (s2 * (k : ℝ)) - 1 := by
      rw [hratio_eq]; exact div_nonneg hdiff_pos.le (mul_pos s2_pos hk_pos).le
    have hsq_lin : ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
        (2 * δ) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) := by
      have h1 : ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤ (2 * δ) * ((xg : ℝ) / (s2 * (k : ℝ)) - 1) := by
        nlinarith only [hratio_le, hratio_nn]
      rw [← hratio_eq]; exact h1
    have hstep1 : u0 * v0 * ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
        (1 / 2 : ℝ) * δ * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hsq_lin huv_nn
      have hq_nn : 0 ≤ ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) :=
        div_nonneg hdiff_pos.le (mul_pos s2_pos hk_pos).le
      have h2 : u0 * v0 * (2 * δ) ≤ (1 / 2 : ℝ) * δ := by nlinarith only [huv_lt, hδ]
      have h3 : (u0 * v0 * (2 * δ)) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) ≤
          ((1 / 2 : ℝ) * δ) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 hq_nn
      have hrew : u0 * v0 * ((2 * δ) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)))) =
          (u0 * v0 * (2 * δ)) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) := by ring
      linarith only [h1, h3, hrew]
    have hstep2 : (1 / 2 : ℝ) * δ * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) ≤
        δ * (((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) := by
      have h43 : (4 / 3 : ℝ) * (g : ℝ) ≤ s2 * (k : ℝ) := by
        have h1 : (20 / 21 : ℝ) * (g : ℝ) ≤ (k : ℝ) := by linarith only [hg_le_k]
        have h2 : (7 / 5 : ℝ) * ((20 / 21 : ℝ) * (g : ℝ)) ≤ s2 * (k : ℝ) := by
          nlinarith only [s2_gt, h1, hg_pos, hk_pos]
        linarith only [h2]
      have h43_pos : 0 < (4 / 3 : ℝ) * (g : ℝ) := mul_pos (by norm_num) hg_pos
      have hnum_le : ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) ≤
          (11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ)) / ((4 / 3 : ℝ) * (g : ℝ)) := by
        have h1 : ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) ≤
            ((xg : ℝ) - s2 * (k : ℝ)) / ((4 / 3 : ℝ) * (g : ℝ)) :=
          div_le_div_of_nonneg_left hdiff_pos.le h43_pos h43
        have h2 : ((xg : ℝ) - s2 * (k : ℝ)) / ((4 / 3 : ℝ) * (g : ℝ)) ≤
            ((11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ))) / ((4 / 3 : ℝ) * (g : ℝ)) :=
          div_le_div_of_nonneg_right hle_11_10 h43_pos.le
        exact h1.trans h2
      have hmul := mul_le_mul_of_nonneg_left hnum_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hδ.le)
      have hrew : (1 / 2 : ℝ) * δ * (((11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ))) / ((4 / 3 : ℝ) * (g : ℝ))) =
          (33 / 80 : ℝ) * (δ * (((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ))) := by ring
      have hpos_r : 0 ≤ δ * (((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) :=
        mul_nonneg hδ.le (div_nonneg hdg_pos.le hg_pos.le)
      linarith only [hmul, hrew, hpos_r]
    have hnn2 : 0 ≤ 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have h121 : 0 ≤ 121 * (u0 * v0) * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) huv_nn) (sq_nonneg _)) (sq_nonneg _)
      have h121_eq : 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 =
          121 * (u0 * v0) * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
      linarith only [h121, h121_eq]
    linarith only [hstep1, hstep2, hnn2]

/-- Late-mark `Φ`-cost sum bounded purely by `L¹` harmonic energy `δ * ∑ (x g - √2 g)_+ / g + O(1)`. -/
private lemma shift_free_late_l1_bd (U : ℕ → Prop) [DecidablePred U] (h invH x : ℕ → ℕ)
    (c : ℤ) (g₀ g₁ K_sh N : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hKsh_ge : max (max (max (g₀ + c.toNat + 2) (20 * c.natAbs + 2)) (g₁ + c.toNat + 2)) 2 ≤ K_sh)
    (hh_pos : ∀ i, U i → 1 ≤ h i)
    (hh_inj : ∀ i₁ i₂, U i₁ → U i₂ → h i₁ = h i₂ → i₁ = i₂)
    (hinv_eq : ∀ i, U i → invH (h i) = i)
    (hinvH : ∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k)
    (hshift_id : ∀ k, K_sh ≤ k →
      let g := ((k : ℤ) - c).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ g₁ ≤ g ∧ (g : ℤ) = (k : ℤ) - c ∧ invH k = x g)
    (hupper : ∀ g : ℕ, g₁ ≤ g → (x g : ℝ) ≤ (1 + δ) * s2 * (g : ℝ))
    (Late : Finset ℕ)
    (hL_sub : Late ⊆ (range N).filter U ∪ (Icc 1 N).image invH)
    (hL_U : ∀ i ∈ Late, U i) (hL_gt : ∀ i ∈ Late, s2 * (h i : ℝ) < (i : ℝ)) :
    (∑ i ∈ Late,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
        121 * u0 * v0 * (c : ℝ) ^ 2 +
        δ * ∑ g ∈ Icc g₀ (N + (-c).toNat),
          max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
  have hinj_L : Set.InjOn h (Late : Set ℕ) := fun i₁ h1 i₂ h2 heq =>
    hh_inj i₁ i₂ (hL_U i₁ h1) (hL_U i₂ h2) heq
  let L_k := Late.image h
  have hLk_sub : L_k ⊆ Icc 1 N := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hAct_i := hL_sub hi
    have hgt := hL_gt i hi
    have hk1 : 1 ≤ h i := hh_pos i (hL_U i hi)
    have hkN : h i ≤ N := by
      rcases mem_union.mp hAct_i with hi1 | hi2
      · have hiN : (i : ℝ) < (N : ℝ) := by exact_mod_cast mem_range.mp (mem_filter.mp hi1).1
        have : (h i : ℝ) < (N : ℝ) := by nlinarith [s2_gt, hgt, hiN]
        exact_mod_cast this.le
      · obtain ⟨k', hk', heq⟩ := mem_image.mp hi2
        have : h i = k' := by rw [← heq]; exact (hinvH k' (mem_Icc.mp hk').1).2
        rw [this]; exact (mem_Icc.mp hk').2
    exact mem_Icc.mpr ⟨hk1, hkN⟩
  have hrew_L : (∑ i ∈ Late,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      ∑ k ∈ L_k, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 := by
    rw [sum_image hinj_L]
    apply sum_le_sum; intro i hi
    have hUi := hL_U i hi
    have hgt := hL_gt i hi
    have hk1 : 1 ≤ h i := hh_pos i hUi
    have hk_pos : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast hk1
    rw [hinv_eq i hUi]
    split_ifs with hi1
    · let z := min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))
      have hz_ge1 : 1 ≤ z := by
        dsimp [z]; rw [one_le_div (mul_pos s2_pos hk_pos)]
        exact le_min hgt.le (le_max_right _ _)
      have hz_le : z ≤ (i : ℝ) / (s2 * (h i : ℝ)) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (mul_pos s2_pos hk_pos).le
      have hq := Phi_le_quad (show 0 < z by linarith)
      have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
      have hdiv_le : u0 * v0 * (z - 1) ^ 2 / z ≤ u0 * v0 * (z - 1) ^ 2 := by
        rw [div_le_iff₀ (show 0 < z by linarith)]
        have hprod_nn : 0 ≤ u0 * v0 * (z - 1) ^ 2 := mul_nonneg huv_nn (sq_nonneg _)
        have h1 := mul_le_mul_of_nonneg_left hz_ge1 hprod_nn
        linarith only [h1]
      have hsq_le : (z - 1) ^ 2 ≤ ((i : ℝ) / (s2 * (h i : ℝ)) - 1) ^ 2 := by
        nlinarith [hz_ge1, hz_le]
      exact hq.trans (hdiv_le.trans (mul_le_mul_of_nonneg_left hsq_le huv_nn))
    · have := u0_pos; have := v0_pos; positivity
  have hsplit_Lk : ∑ k ∈ L_k, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 =
      (∑ k ∈ L_k.filter (fun k => k ≤ K_sh), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
      (∑ k ∈ L_k.filter (fun k => ¬ (k ≤ K_sh)), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) :=
    (sum_filter_add_sum_filter_not L_k (fun k => k ≤ K_sh) _).symm
  have hL1 : ∑ k ∈ L_k.filter (fun k => k ≤ K_sh), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
      ∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hLk_sub (mem_filter.mp hk).1)).1, (mem_filter.mp hk).2⟩
    · intro k _ _; have := u0_pos; have := v0_pos; positivity
  let L_big := L_k.filter (fun k => ¬ (k ≤ K_sh))
  have hL2_sub : L_big ⊆ Icc K_sh N := by
    intro k hk
    exact mem_Icc.mpr ⟨by have := (mem_filter.mp hk).2; omega, (mem_Icc.mp (hLk_sub (mem_filter.mp hk).1)).2⟩
  let shiftG (k : ℕ) : ℕ := ((k : ℤ) - c).toNat
  have hL2_term (k : ℕ) (hk : k ∈ L_big) :
      u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
        δ * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ)) / (shiftG k : ℝ)) +
          121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    have hk_ge : K_sh ≤ k := (mem_Icc.mp (hL2_sub hk)).1
    have hk_late : s2 * (k : ℝ) < (invH k : ℝ) := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_filter.mp hk).1
      rw [hinv_eq i (hL_U i hi)]
      exact hL_gt i hi
    obtain ⟨_, hg2, hg1, hg_int, hinv_x⟩ := hshift_id k hk_ge
    rw [hinv_x] at hk_late ⊢
    have hk_pos_n : 0 < k := by
      have h2 : 2 ≤ K_sh := le_trans (le_max_right _ _) hKsh_ge
      omega
    have h20 : 20 * c.natAbs ≤ k := by
      have h1 : 20 * c.natAbs + 2 ≤ K_sh :=
        le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hKsh_ge
      omega
    exact late_phi_l1_pointwise hδ hk_pos_n (by dsimp [shiftG]; omega) h20 hg_int hk_late (hupper _ hg1)
  have hL2_sum := sum_le_sum hL2_term
  rw [sum_add_distrib] at hL2_sum
  have hinj_G : Set.InjOn shiftG (L_big : Set ℕ) := by
    intro k₁ h1 k₂ h2 heq
    have h1' := (hshift_id k₁ (mem_Icc.mp (hL2_sub h1)).1).2.2.2.1
    have h2' := (hshift_id k₂ (mem_Icc.mp (hL2_sub h2)).1).2.2.2.1
    dsimp [shiftG] at heq; omega
  have hG_sub : L_big.image shiftG ⊆ Icc g₀ (N + (-c).toNat) := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hg
    have hk_Icc := hL2_sub hk
    have hsh := hshift_id k (mem_Icc.mp hk_Icc).1
    have hkN : k ≤ N := (mem_Icc.mp hk_Icc).2
    refine mem_Icc.mpr ⟨hsh.1, ?_⟩
    dsimp [shiftG]; omega
  have hG_bd : (∑ k ∈ L_big, δ * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ)) / (shiftG k : ℝ))) ≤
      δ * ∑ g ∈ Icc g₀ (N + (-c).toNat), max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
    have h1 : (∑ k ∈ L_big, δ * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ)) / (shiftG k : ℝ))) =
        δ * ∑ g ∈ L_big.image shiftG, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
      rw [sum_image hinj_G, mul_sum]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    exact sum_le_sum_of_subset_of_nonneg hG_sub (fun g _ _ => div_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
  have hErr_sub : L_big ⊆ Icc 2 N := by
    intro k hk
    have hk_Icc := hL2_sub hk
    have h2 : 2 ≤ K_sh := le_trans (le_max_right _ _) hKsh_ge
    exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hk_Icc).1; omega, (mem_Icc.mp hk_Icc).2⟩
  have hErr_bd : (∑ k ∈ L_big, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤ 121 * u0 * v0 * (c : ℝ) ^ 2 := by
    have huv_nn : 0 ≤ 121 * u0 * v0 * (c : ℝ) ^ 2 := by
      have := u0_pos; have := v0_pos; positivity
    have hsub : (∑ k ∈ L_big, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤
        ∑ k ∈ Icc 2 N, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hErr_sub (fun k _ _ => by positivity)
    have hfac : ∑ k ∈ Icc 2 N, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 =
        (121 * u0 * v0 * (c : ℝ) ^ 2) * ∑ k ∈ Icc 2 N, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    have hsq1 := sum_inv_sq_le N
    have hpos : (0 : ℝ) ≤ 1 / ((max 1 N : ℕ) : ℝ) := by positivity
    nlinarith [hsub, hfac, hsq1, hpos, huv_nn]
  linarith [hrew_L, hsplit_Lk, hL1, hL2_sum, hG_bd, hErr_bd]

end Sec_ShiftFreeL1Helpers

section Sec_ShiftFreeL1Main

/-- Constant-free shift-free `L¹` refutation theorem:
Under a least omitted column `c` for value `v`, negative-column positions `x g = n - g`
(`V (x g + g) (-g) = v`, `g ≥ g₀`) CANNOT simultaneously satisfy:
1. the one-sided logarithmic early bound `√2 g - x g ≤ log g + C_e`,
2. an `L¹` harmonic late bound `∑_{g ∈ Icc g₀ M} max 0 (x g - √2 g) / g ≤ B * log M`
   along arbitrarily large `M` for ANY constant `B : ℝ` (no fixed threshold!), AND
3. asymptotic upper slope `∀ δ > 0, ∃ g₁, ∀ g ≥ g₁, x g ≤ (1 + δ) * √2 * g`! -/
private theorem least_omission_shift_free_l1_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (g₀ : ℕ) (x : ℕ → ℕ)
    (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (C_e : ℝ) (hCe_nn : 0 ≤ C_e)
    (hearly : ∀ g : ℕ, g₀ ≤ g → 2 ≤ g →
      s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e)
    (B_raw : ℝ)
    (hlate_l1 : ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) ≤
        B_raw * Real.log (M : ℝ))
    (hupper_all : ∀ δ : ℝ, 0 < δ → ∃ g₁ : ℕ, ∀ g : ℕ, g₁ ≤ g →
      (x g : ℝ) ≤ (1 + δ) * s2 * (g : ℝ)) :
    False := by
  let B : ℝ := max B_raw 1
  have hB_ge1 : 1 ≤ B := le_max_right _ _
  have hB_ge_raw : B_raw ≤ B := le_max_left _ _
  let δ : ℝ := 1 / (500 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g₁, hupper⟩ := hupper_all δ hδ
  let J := (-c).toNat
  let C := c.toNat
  let U (i : ℕ) := i + J < r i + C
  let h (i : ℕ) := r i + C - (i + J)
  obtain ⟨invH, K, H₀, hinvH, hlog⟩ := least_omission_log_cost r hr c mc hleft
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  have hinv_eq (i : ℕ) (hUi : U i) : invH (h i) = i :=
    hh_inj _ _ (hinvH (h i) (hh_pos i hUi)).1 hUi (hinvH (h i) (hh_pos i hUi)).2
  let K_sh : ℕ := max (max (max (g₀ + C + 2) (20 * c.natAbs + 2)) (g₁ + C + 2)) 2
  have hshift_id (k : ℕ) (hk : K_sh ≤ k) :
      let g := ((k : ℤ) - c).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ g₁ ≤ g ∧ (g : ℤ) = (k : ℤ) - c ∧ invH k = x g := by
    intro g
    have hk_ge1 : 1 ≤ k := by dsimp [K_sh] at hk; omega
    have hg_int : (g : ℤ) = (k : ℤ) - c := by dsimp [g, K_sh, C] at hk ⊢; omega
    have hg0 : g₀ ≤ g := by dsimp [K_sh, C] at hk; omega
    have hg2 : 2 ≤ g := by dsimp [K_sh, C] at hk; omega
    have hg1 : g₁ ≤ g := by dsimp [K_sh, C] at hk; omega
    have hV_eq := hx g hg0
    let n := x g + g
    have hi_le : x g ≤ 2 * n := by dsimp [n]; omega
    have ha_eq : a (n * n + x g) = v := by
      unfold V at hV_eq
      have heq_int : (n : ℤ) ^ 2 + (n : ℤ) + -(g : ℤ) = ((n * n + x g : ℕ) : ℤ) := by
        dsimp [n]; ring
      rw [heq_int, Int.toNat_natCast] at hV_eq
      exact hV_eq
    have hrx : r (x g) = n :=
      actual_left_injective (hr (x g)).1 hi_le ((hr (x g)).2.trans ha_eq.symm)
    have hUx : U (x g) := by dsimp [U, J, C]; omega
    have hhx : h (x g) = k := by dsimp [h, J, C]; omega
    have hinv_x : invH k = x g :=
      hh_inj _ _ (hinvH k hk_ge1).1 hUx ((hinvH k hk_ge1).2.trans hhx.symm)
    exact ⟨hg0, hg2, hg1, hg_int, hinv_x⟩
  let C₁ : ℝ := max (C_e + 1 + s2 * (c.natAbs : ℝ)) (s2 * (K_sh : ℝ))
  have hC₁_nn : 0 ≤ C₁ := le_trans (mul_nonneg s2_pos.le (Nat.cast_nonneg K_sh)) (le_max_right _ _)
  have hearly_k (k : ℕ) (hk : 1 ≤ k) :
      s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁ := by
    by_cases hbig : K_sh ≤ k
    · obtain ⟨hg0, hg2, _, hg_int, hinv_x⟩ := hshift_id k hbig
      have he := hearly ((k : ℤ) - c).toNat hg0 hg2
      rw [← hinv_x] at he
      have hgR : (((((k : ℤ) - c).toNat : ℕ) : ℝ)) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
      have hc_le : (c : ℝ) ≤ (c.natAbs : ℝ) := by
        have h1 : (c : ℝ) ≤ ((c.natAbs : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        simpa using h1
      have hg_le2k : ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : ((k : ℤ) - c).toNat ≤ 2 * k := by dsimp [K_sh] at hbig; omega
        exact_mod_cast this
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hg_pos : (0 : ℝ) < ((((k : ℤ) - c).toNat : ℕ) : ℝ) := by exact_mod_cast (show 0 < ((k : ℤ) - c).toNat by omega)
      have hlog_le : Real.log ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ Real.log (k : ℝ) + 1 := by
        have h1 : Real.log ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
          Real.log_le_log hg_pos hg_le2k
        rw [Real.log_mul (by norm_num) hk_pos.ne'] at h1
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith
      have hC_le : C_e + 1 + s2 * (c.natAbs : ℝ) ≤ C₁ := le_max_left _ _
      rw [hgR] at he hlog_le
      nlinarith [s2_pos]
    · have hk_lt : (k : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast (show k ≤ K_sh by omega)
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
      have hinv_nn : (0 : ℝ) ≤ (invH k : ℝ) := Nat.cast_nonneg _
      have hC_le : s2 * (K_sh : ℝ) ≤ C₁ := le_max_right _ _
      nlinarith [s2_pos]
  let N_cnt : ℕ := max (Nat.ceil C₁ + 2) 2
  let K_e : ℕ := max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4
  let K_early_tot : ℝ := (∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) + 24 + C₁ ^ 2
  let K_late_err : ℝ := (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) + 121 * u0 * v0 * (c : ℝ) ^ 2
  let K_tot : ℝ := (muLog / s2) * (C₁ + 2) + K_early_tot + K_late_err + K + 1 / 500
  let M_cut : ℕ := max (max (max (H₀ + J + 2) (N_cnt + J + 2)) (2 * J + 4))
    (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) + J + 2)
  obtain ⟨M, hM, hl1⟩ := hlate_l1 M_cut
  let N : ℕ := M - J
  have hN_ge_H0 : H₀ ≤ N := by dsimp [N, M_cut] at hM ⊢; omega
  have hN_ge_cnt : N_cnt ≤ N := by dsimp [N, M_cut] at hM ⊢; omega
  have hNJ_eq : N + J = M := by dsimp [N, M_cut] at hM ⊢; omega
  have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) := by
    have : M ≤ 2 * N := by dsimp [N, M_cut] at hM ⊢; omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N, M_cut] at hM ⊢; omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by dsimp [M_cut] at hM; omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by dsimp [N, M_cut] at hM ⊢; omega))
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have h1 : Real.log (M : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hM_pos hM_le_2N
    rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have hN_big : Real.exp (200 * (|K_tot| + 1)) < (N : ℝ) := by
    have h1 : Real.exp (200 * (|K_tot| + 1)) ≤ (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) + 2 ≤ (N : ℝ) := by
      have : Nat.ceil (Real.exp (200 * (|K_tot| + 1))) + 2 ≤ N := by dsimp [N, M_cut] at hM ⊢; omega
      exact_mod_cast this
    linarith
  have hlogN_gt : 200 * (|K_tot| + 1) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hN_big
    rwa [Real.log_exp] at this
  have hcnt := shift_free_early_cnt U h invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N hN_ge_cnt
  have hA_nn : 0 ≤ Real.log (N : ℝ) + C₁ + 2 := by linarith
  have hmain := hlog N (Real.log (N : ℝ) + C₁ + 2) hN_ge_H0 hA_nn hcnt
  let Active := (range N).filter U ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U i := by
    rcases mem_union.mp hi with hi1 | hi2
    · exact (mem_filter.mp hi1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let Early := Active.filter (fun i : ℕ => (i : ℝ) ≤ s2 * (h i : ℝ))
  let Late := Active.filter (fun i : ℕ => ¬ ((i : ℝ) ≤ s2 * (h i : ℝ)))
  have hpart : Active = Early ∪ Late := by
    ext i; simp only [Early, Late, mem_union, mem_filter]; tauto
  have hdisj : Disjoint Early Late := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hEarly_bd := shift_free_early_phi_bd U h invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N Early
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  have hLate_bd := shift_free_late_l1_bd U h invH x c g₀ g₁ K_sh N δ hδ le_rfl
    hh_pos hh_inj hinv_eq hinvH hshift_id hupper Late (filter_subset _ _)
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => not_le.mp (mem_filter.mp hi).2)
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      K_early_tot + K_late_err +
        δ * ∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
    rw [hpart, sum_union hdisj]
    have hNJ' : N + (-c).toNat = M := hNJ_eq
    rw [hNJ'] at hLate_bd
    dsimp [K_early_tot, K_late_err, K_e]
    linarith [hEarly_bd, hLate_bd]
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by dsimp [M_cut] at hM; omega))
  have hl1_B : δ * ∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
      (1 / 500 : ℝ) * (Real.log (N : ℝ) + 1) := by
    have h1 : B_raw * Real.log (M : ℝ) ≤ B * Real.log (M : ℝ) :=
      mul_le_mul_of_nonneg_right hB_ge_raw hlogM_nn
    have h2 : δ * ∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
        δ * (B * Real.log (M : ℝ)) :=
      mul_le_mul_of_nonneg_left (hl1.trans h1) hδ.le
    have hδB : δ * B = 1 / 500 := by
      dsimp [δ]; field_simp [(show (0 : ℝ) < B by linarith).ne']
    have h3 : δ * (B * Real.log (M : ℝ)) = (1 / 500 : ℝ) * Real.log (M : ℝ) := by
      rw [← mul_assoc, hδB]
    linarith [h2, h3, hlogM_le]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have hK_le : K_tot ≤ |K_tot| := le_abs_self K_tot
  have _ := hCe_nn
  dsimp [K_tot] at hlogN_gt hK_le ⊢
  linarith [hmain, hphi_tot, hl1_B, hmu_log, hlogN_gt, hK_le, abs_nonneg K_tot]

end Sec_ShiftFreeL1Main


end Sec_ShiftFreeAll


section Sec_FluxSlopeAll

section Sec_FluxSlopeHelpers

/-- `Hsum P (n : ℝ)` equals the exact finite sum over `x < n` with `P x`. -/
private lemma Hsum_natCast (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P (n : ℝ) = ∑ x ∈ (range n).filter P, ((n - x : ℕ) : ℝ) := by
  have h1 := Hsum_eq_sum_range_max P (Nat.cast_nonneg n) (N := n + 1) (by rw [Nat.floor_natCast]; omega)
  rw [h1]
  have hsplit : (range (n + 1)).filter P =
      if P n then insert n ((range n).filter P) else (range n).filter P := by
    rw [range_add_one, filter_insert]
  rw [hsplit]
  have hnotmem : n ∉ (range n).filter P := by simp
  have hsum_eq : ∑ x ∈ (range n).filter P, max 0 ((n : ℝ) - (x : ℝ)) =
      ∑ x ∈ (range n).filter P, ((n - x : ℕ) : ℝ) := by
    apply sum_congr rfl
    intro x hx
    have hxn : x < n := mem_range.mp (mem_filter.mp hx).1
    have hxr : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxn.le
    rw [max_eq_right (by linarith), Nat.cast_sub hxn.le]
  split_ifs
  · rw [sum_insert hnotmem, sub_self, max_self, zero_add, hsum_eq]
  · exact hsum_eq

/-- Exact piecewise-linear interpolation of `Hsum P t` between `⌊t⌋₊` and `⌊t⌋₊ + 1`. -/
private lemma Hsum_linear_interp (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) :
    let n := ⌊t⌋₊
    let θ := t - (n : ℝ)
    Hsum P t = (1 - θ) * Hsum P (n : ℝ) + θ * Hsum P ((n + 1 : ℕ) : ℝ) := by
  intro n θ
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hN1 : ⌊t⌋₊ < n + 2 := by dsimp [n]; omega
  have hN2 : ⌊(n : ℝ)⌋₊ < n + 2 := by rw [Nat.floor_natCast]; omega
  have hN3 : ⌊((n + 1 : ℕ) : ℝ)⌋₊ < n + 2 := by rw [Nat.floor_natCast]; omega
  rw [Hsum_eq_sum_range_max P ht hN1,
      Hsum_eq_sum_range_max P (Nat.cast_nonneg n) hN2,
      Hsum_eq_sum_range_max P (Nat.cast_nonneg (n + 1)) hN3,
      mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hx_lt : x < n + 2 := mem_range.mp (mem_filter.mp hx).1
  by_cases hxn : x ≤ n
  · have hxr : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxn
    have h1 : max 0 (t - (x : ℝ)) = t - (x : ℝ) := max_eq_right (by linarith)
    have h2 : max 0 ((n : ℝ) - (x : ℝ)) = (n : ℝ) - (x : ℝ) := max_eq_right (by linarith)
    have h3 : max 0 (((n + 1 : ℕ) : ℝ) - (x : ℝ)) = (n : ℝ) + 1 - (x : ℝ) := by
      push_cast; exact max_eq_right (by linarith)
    rw [h1, h2, h3]; dsimp [θ]; ring
  · have hxe : x = n + 1 := by omega
    subst hxe
    have h1 : max 0 (t - ((n + 1 : ℕ) : ℝ)) = 0 := by push_cast; exact max_eq_left (by linarith)
    have h2 : max 0 ((n : ℝ) - ((n + 1 : ℕ) : ℝ)) = 0 := by push_cast; exact max_eq_left (by linarith)
    have h3 : max 0 (((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = 0 := by simp
    rw [h1, h2, h3]; ring

/-- Exact identity connecting `Hsum U₀ n - Hsum M₀ n - Hsum Y₀ n` to the integer zero-cut flux `F n`. -/
private lemma flux_eq_Hsum_diff {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) (n : ℕ) :
    let U₀ (i : ℕ) := i < r i
    let M₀ (x : ℕ) := ∃ i, U₀ i ∧ r i = x
    let Y₀ (x : ℕ) := ∃ i, U₀ i ∧ 2 * r i = x + i
    Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ) =
      ((∑ i ∈ range n, if i < r i then
        ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ) := by
  intro U₀ M₀ Y₀
  have hU := Hsum_natCast U₀ n
  have hM : Hsum M₀ (n : ℝ) = ∑ i ∈ (range n).filter U₀, ((n - r i : ℕ) : ℝ) := by
    rw [Hsum_natCast M₀ n]
    let S := (range n).filter (fun i => U₀ i ∧ r i < n)
    have himg : S.image r = (range n).filter M₀ := by
      ext x; simp only [S, M₀, U₀, mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨i, ⟨_, hU, hlt⟩, rfl⟩; exact ⟨hlt, i, hU, rfl⟩
      · rintro ⟨hxn, i, hU, rfl⟩; exact ⟨i, ⟨by omega, hU, hxn⟩, rfl⟩
    rw [← himg, sum_image (fun i₁ _ i₂ _ h => row_inj_Y r hr h)]
    have hsub : S ⊆ (range n).filter U₀ := fun i hi => by
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1, h2⟩
    rw [sum_subset hsub]
    intro i hi hnot
    have h1 := mem_filter.mp hi
    have hge : n ≤ r i := by
      by_contra! hlt
      exact hnot (mem_filter.mpr ⟨h1.1, h1.2, hlt⟩)
    have : n - r i = 0 := by omega
    rw [this, Nat.cast_zero]
  have hY : Hsum Y₀ (n : ℝ) = ∑ i ∈ (range n).filter U₀, ((n - (2 * r i - i) : ℕ) : ℝ) := by
    rw [Hsum_natCast Y₀ n]
    let S := (range n).filter (fun i => U₀ i ∧ 2 * r i - i < n)
    have himg : S.image (fun i => 2 * r i - i) = (range n).filter Y₀ := by
      ext x; simp only [S, Y₀, U₀, mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨i, ⟨_, hU, hlt⟩, rfl⟩; exact ⟨hlt, i, hU, by omega⟩
      · rintro ⟨hxn, i, hU, heq⟩; exact ⟨i, ⟨by omega, hU, by omega⟩, by omega⟩
    rw [← himg, sum_image (fun i₁ hi₁ i₂ hi₂ h => by
      have h1 := (mem_filter.mp hi₁).2.1
      have h2 := (mem_filter.mp hi₂).2.1
      exact projection_inj_Y r hr i₁ i₂ (Or.inr (by omega)))]
    have hsub : S ⊆ (range n).filter U₀ := fun i hi => by
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1, h2⟩
    rw [sum_subset hsub]
    intro i hi hnot
    have h1 := mem_filter.mp hi
    have hge : n ≤ 2 * r i - i := by
      by_contra! hlt
      exact hnot (mem_filter.mpr ⟨h1.1, h1.2, hlt⟩)
    have : n - (2 * r i - i) = 0 := by omega
    rw [this, Nat.cast_zero]
  rw [hU, hM, hY, ← sum_sub_distrib, ← sum_sub_distrib]
  rw [Int.cast_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [Int.cast_sub, Int.cast_natCast]

end Sec_FluxSlopeHelpers

section Sec_FluxSlopeMain

/-- Unconditional logarithmic `Φ`-cost master bound from zero-cut flux slope `≥ 999 / 1000`
(no omitted column assumption required; only that all negative columns `-g`, `g ≥ 1`, are covered). -/
theorem flux_slope_ge_one_log_cost {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (hneg : ∀ g : ℕ, 1 ≤ g → ∃ n : ℕ, g ≤ n ∧ V n (-(g : ℤ)) = v)
    (H₁ : ℕ)
    (hF_ge : ∀ n : ℕ, H₁ ≤ n →
      (999 / 1000 : ℝ) * (n : ℝ) ≤
        ((∑ i ∈ range n, if i < r i then
          ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ)) :
    let U₀ (i : ℕ) := i < r i
    let h₀ (i : ℕ) := r i - i
    ∃ (invH : ℕ → ℕ) (K : ℝ) (H₀ : ℕ),
      (∀ k, 1 ≤ k → U₀ (invH k) ∧ h₀ (invH k) = k) ∧
      ∀ (N : ℕ) (A : ℝ), H₀ ≤ N → 0 ≤ A →
        (∀ s : ℝ, 0 ≤ s → s ≤ (N : ℝ) →
          (((range (⌊s⌋₊ + 1)).filter U₀).card : ℝ) ≤ s / s2 + A / s2 + 1) →
        (499 / 1000 : ℝ) * Real.log (N : ℝ) ≤
          (muLog / s2) * A +
          (∑ i ∈ (range N).filter U₀ ∪ (Icc 1 N).image invH,
            if 1 ≤ i then
              Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ)))
            else 0) + K := by
  intro U₀ h₀
  let M₀ (x : ℕ) := ∃ i, U₀ i ∧ r i = x
  let Y₀ (x : ℕ) := ∃ i, U₀ i ∧ 2 * r i = x + i
  have hh_pos (i : ℕ) (hi : U₀ i) : 1 ≤ h₀ i := by dsimp [U₀, h₀] at hi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : h₀ i₁ = h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact projection_inj_Y r hr i₁ i₂ (Or.inl (by omega))
  have hinv_ex (k : ℕ) : ∃ i, 1 ≤ k → U₀ i ∧ h₀ i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hkn, hV⟩ := hneg k hk
      let i := n - k
      have hi_le : i ≤ 2 * n := by dsimp [i]; omega
      have ha_eq : a (n * n + i) = v := by
        unfold V at hV
        have heq : ((n : ℤ) ^ 2 + (n : ℤ) + -(k : ℤ)).toNat = n * n + i := by
          dsimp [i]; rw [sq]; omega
        rwa [heq] at hV
      have hr_eq : r i = n := actual_left_injective (hr i).1 hi_le ((hr i).2.trans ha_eq.symm)
      exact ⟨i, fun _ => ⟨by dsimp [U₀]; omega, by dsimp [h₀]; omega⟩⟩
    · exact ⟨0, fun h => False.elim (hk h)⟩
  choose invH hinvH using hinv_ex
  have hM_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : i₁ + h₀ i₁ = i₂ + h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact row_inj_Y r hr (by omega)
  have hM_iff (x : ℕ) : M₀ x ↔ ∃ i, U₀ i ∧ i + h₀ i = x := by
    dsimp [M₀, U₀, h₀]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by omega⟩
  have hY_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : i₁ + 2 * h₀ i₁ = i₂ + 2 * h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact projection_inj_Y r hr i₁ i₂ (Or.inr (by omega))
  have hY_iff (x : ℕ) : Y₀ x ↔ ∃ i, U₀ i ∧ i + 2 * h₀ i = x := by
    dsimp [Y₀, U₀, h₀]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by omega⟩
  let H₀ : ℕ := max H₁ 2
  have hH₀_ge1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (show 1 ≤ H₀ by dsimp [H₀]; omega)
  have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by linarith
  have hline_real (t : ℝ) (ht : (H₀ : ℝ) ≤ t) :
      (999 / 1000 : ℝ) * t ≤ Hsum U₀ t - Hsum M₀ t - Hsum Y₀ t := by
    have ht0 : 0 ≤ t := le_trans hH₀_pos.le ht
    let n := ⌊t⌋₊
    let θ := t - (n : ℝ)
    have hn_ge : H₁ ≤ n := by
      have h1 : (H₁ : ℝ) ≤ t := le_trans (by exact_mod_cast le_max_left H₁ 2) ht
      exact Nat.le_floor h1
    have hθ0 : 0 ≤ θ := by dsimp [θ, n]; linarith [Nat.floor_le ht0]
    have hθ1 : 0 ≤ 1 - θ := by dsimp [θ, n]; linarith [Nat.lt_floor_add_one t]
    have hU := Hsum_linear_interp U₀ ht0
    have hM := Hsum_linear_interp M₀ ht0
    have hY := Hsum_linear_interp Y₀ ht0
    have hFn := hF_ge n hn_ge
    have hFn1 := hF_ge (n + 1) (by omega)
    have hEn := flux_eq_Hsum_diff r hr n
    have hEn1 := flux_eq_Hsum_diff r hr (n + 1)
    have h1 : (999 / 1000 : ℝ) * (n : ℝ) ≤ Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ) := by
      linarith [hFn, hEn]
    have h2 : (999 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
        Hsum U₀ ((n + 1 : ℕ) : ℝ) - Hsum M₀ ((n + 1 : ℕ) : ℝ) - Hsum Y₀ ((n + 1 : ℕ) : ℝ) := by
      linarith [hFn1, hEn1]
    have hm1 := mul_le_mul_of_nonneg_left h1 hθ1
    have hm2 := mul_le_mul_of_nonneg_left h2 hθ0
    have hcomb : (1 - θ) * ((999 / 1000 : ℝ) * (n : ℝ)) + θ * ((999 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        (999 / 1000 : ℝ) * t := by
      dsimp [θ]; push_cast; ring
    have hrhs : Hsum U₀ t - Hsum M₀ t - Hsum Y₀ t =
        (1 - θ) * (Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ)) +
        θ * (Hsum U₀ ((n + 1 : ℕ) : ℝ) - Hsum M₀ ((n + 1 : ℕ) : ℝ) - Hsum Y₀ ((n + 1 : ℕ) : ℝ)) := by
      rw [hU, hM, hY]; ring
    linarith [hm1, hm2, hcomb, hrhs]
  let K0 : ℝ := (499 / 1000 : ℝ) * Real.log (H₀ : ℝ) + (2 * muLog + 2 * (H₀ : ℝ) + 4) +
    (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) + 1
  refine ⟨invH, K0, H₀, hinvH, fun N A hHN_nat hA hcnt => ?_⟩
  have hHN : (H₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hHN_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hH₀_pos hHN
  let N_big : ℕ := max (N + 1) ((Icc 1 (N + 1)).sup invH + 1)
  let D (t : ℝ) : ℝ := Hsum U₀ t - t ^ 2 / (2 * s2)
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
      ((499 / 1000 : ℝ) * t) / t ^ 2 ≤
      (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
      (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 := by
    have ht0 : 0 ≤ t := le_trans hH₀_pos.le ht.1
    have hfl_le : ⌊t⌋₊ ≤ N := Nat.floor_le_of_le ht.2
    have hNbig : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invH + 1) ≤ N_big := by
      apply max_le
      · exact le_trans (by omega) (le_max_left _ _)
      · have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invH ≤ (Icc 1 (N + 1)).sup invH :=
          Finset.sup_mono (Icc_subset_Icc_right (by omega))
        exact le_trans (by omega) (le_max_right _ _)
    have hCA := CA_sum_identity U₀ M₀ h₀ invH hh_pos hh_inj hinvH hM_inj hM_iff ht0 hNbig
    have hCB := CB_sum_identity U₀ Y₀ h₀ invH hh_pos hh_inj hinvH hY_inj hY_iff ht0 hNbig
    have hL := hline_real t ht.1
    have hFJ1 := (FJ_approx (mul_nonneg u0_pos.le ht0)).1
    have hFJ2 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht0) (by norm_num : (0 : ℝ) ≤ 2))).1
    have hsum_tri : (∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) =
        (Hsum U₀ (v0 * t) + FJ (u0 * t) - Hsum M₀ t) +
        (Hsum U₀ (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y₀ t) := by
      rw [sum_add_distrib, hCA, hCB]
    have hcore : (499 / 1000 : ℝ) * t ≤
        (D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) := by
      rw [hsum_tri]; dsimp [D]
      have hquad : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
          (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) = 0 := by
        have hfac : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
            (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) =
            t ^ 2 * ((v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4) := by ring
        rw [hfac, quad_cancel_1, mul_zero]
      have hlin : (u0 * t) / 2 + 2 * (v0 * t / 2 / 2) = (1 / 2 : ℝ) * t := by linear_combination (t / 2) * u0_add_v0
      nlinarith [hL, hFJ1, hFJ2, hquad, hlin, ht0]
    have hdiv := div_le_div_of_nonneg_right hcore (sq_nonneg t)
    have hsplit_rhs : ((D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 =
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 := add_div _ _ _
    linarith
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ((499 / 1000 : ℝ) * t) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_D : IntervalIntegrable (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    have hDc : ContinuousOn D (Set.Icc 0 (N : ℝ)) :=
      (Hsum_continuousOn U₀ (N : ℝ) hN_pos.le).sub ((continuous_pow 2).div_const _).continuousOn
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · refine ((hDc.mono (fun t ht => ⟨by linarith [ht.1, hH₀_pos], ht.2⟩)).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg u0_pos.le ht0, (mul_le_of_le_one_left ht0 u0_lt_one.le).trans ht.2⟩))).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg v0_pos.le ht0, (mul_le_of_le_one_left ht0 v0_lt_one.le).trans ht.2⟩))
    · intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_tr (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
        tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_sum : IntervalIntegrable (fun t : ℝ =>
      (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (continuousOn_finsetSum _ (fun i _ => by unfold tri; fun_prop))
      (continuous_pow 2).continuousOn (fun t ht => by have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity)
  have hint_le := integral_mono_on hHN hint_lhs (hint_D.add hint_sum) hpt
  rw [integral_add hint_D hint_sum] at hint_le
  have hlhs_eval : (499 / 1000 : ℝ) * Real.log (N : ℝ) - (499 / 1000 : ℝ) * Real.log (H₀ : ℝ) =
      ∫ t in (H₀ : ℝ)..(N : ℝ), ((499 / 1000 : ℝ) * t) / t ^ 2 := by
    have hrew : Set.EqOn (fun t : ℝ => ((499 / 1000 : ℝ) * t) / t ^ 2)
        (fun t : ℝ => (499 / 1000 : ℝ) * t⁻¹) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
      intro t ht; rw [Set.uIcc_of_le hHN] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
      dsimp only; field_simp [ht_pos.ne']
    rw [integral_congr hrew, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hH₀_pos hN_pos, Real.log_div hN_pos.ne' hH₀_pos.ne']
    ring
  have hD_bd := D_integral_tel U₀ (H₀ : ℝ) (N : ℝ) hH₀_ge1 hHN A hA hcnt
  have htri_sum_bd : ∫ t in (H₀ : ℝ)..(N : ℝ),
      (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 ≤
      (∑ i ∈ (range N).filter U₀ ∪ (Icc 1 N).image invH,
        if 1 ≤ i then
          Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ)))
        else 0) + (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) := by
    have hrew : (fun t : ℝ => (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2) =
        (fun t : ℝ => ∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2) := by
      funext t; rw [sum_div]
    rw [hrew, intervalIntegral.integral_finsetSum (fun i _ => hint_tr i)]
    let Active := (range N).filter U₀ ∪ (Icc 1 N).image invH
    have hAct_sub : Active ⊆ (range N_big).filter U₀ := by
      intro i hi
      rcases mem_union.mp hi with hi1 | hi2
      · exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi1).1)
          (le_trans (by omega) (le_max_left _ _))), (mem_filter.mp hi1).2⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
        have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
        have hsup : invH k ≤ (Icc 1 (N + 1)).sup invH :=
          le_sup (f := invH) (mem_Icc.mpr ⟨hk1, by omega⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hsup (lt_of_lt_of_le (by omega) (le_max_right _ _))),
          (hinvH k hk1).1⟩
    have hsplit : ∑ i ∈ (range N_big).filter U₀,
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2 =
        ∑ i ∈ Active, ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2 := by
      rw [← sum_subset hAct_sub]
      intro i hi hnot
      have hUi : U₀ i := (mem_filter.mp hi).2
      have hiN : N ≤ i := by
        by_contra! hlt
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, hUi⟩))
      have hhN : N < h₀ i := by
        by_contra! hle
        have hh1 : 1 ≤ h₀ i := hh_pos i hUi
        have hinv_eq : invH (h₀ i) = i := hh_inj _ _ (hinvH (h₀ i) hh1).1 hUi (hinvH (h₀ i) hh1).2
        exact hnot (mem_union_right _ (mem_image.mpr ⟨h₀ i, mem_Icc.mpr ⟨hh1, hle⟩, hinv_eq⟩))
      have hzero : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2)
          (fun _ => (0 : ℝ)) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
        intro t ht; rw [Set.uIcc_of_le hHN] at ht
        dsimp only
        rw [two_tri_zero_of_ge (by linarith [ht.1, hH₀_pos]) ht.2 (Nat.cast_le.mpr hiN) (Nat.cast_le.mpr hhN.le), zero_div]
      rw [integral_congr hzero]; simp
    rw [hsplit]
    have hterm (i : ℕ) (hi : i ∈ Active) :
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2 ≤
        (if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ))) else 0) +
        (if i = 0 then (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) else 0) := by
      have hUi : U₀ i := (mem_filter.mp (hAct_sub hi)).2
      have hh_posR : (0 : ℝ) < (h₀ i : ℝ) := by exact_mod_cast (hh_pos i hUi)
      by_cases hi0 : i = 0
      · subst hi0
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, hUi]
        have htri0 (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
            (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ)) +
             tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ))) / t ^ 2 ≤
            (3 * (h₀ 0 : ℝ)) * t ^ (-2 : ℤ) := by
          have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
          have htri_le (a b : ℝ) (ha : 0 ≤ a) : tri a b ≤ max 0 (-b) := by
            unfold tri; rw [max_eq_right ha]
            rcases le_total 0 b with hb | hb
            · rw [max_eq_right hb, max_eq_right (by linarith)]
              linarith [le_max_left (0 : ℝ) (-b)]
            · rw [max_eq_left hb]
              linarith [le_max_right (0 : ℝ) (-b), le_max_right (0 : ℝ) (a + b)]
          have h1 : tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ)) ≤ (h₀ 0 : ℝ) := by
            have hv0t : 0 ≤ v0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg v0_pos.le ht_pos.le
            have hu0t : 0 ≤ u0 * t := mul_nonneg u0_pos.le ht_pos.le
            calc tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ))
                ≤ max 0 (-(u0 * t - (h₀ 0 : ℝ))) := htri_le _ _ hv0t
              _ ≤ (h₀ 0 : ℝ) := max_le hh_posR.le (by linarith)
          have h2 : tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ)) ≤ 2 * (h₀ 0 : ℝ) := by
            have hu0t : 0 ≤ u0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg u0_pos.le ht_pos.le
            have hv0t : 0 ≤ v0 * t := mul_nonneg v0_pos.le ht_pos.le
            calc tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ))
                ≤ max 0 (-(v0 * t - 2 * (h₀ 0 : ℝ))) := htri_le _ _ hu0t
              _ ≤ 2 * (h₀ 0 : ℝ) := max_le (by linarith) (by linarith)
          have h3 : (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ)) +
              tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ))) / t ^ 2 ≤ (3 * (h₀ 0 : ℝ)) / t ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
          have h4 : (3 * (h₀ 0 : ℝ)) / t ^ 2 = (3 * (h₀ 0 : ℝ)) * t ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two]; field_simp [ht_pos.ne']
          linarith
        have hint_r : IntervalIntegrable (fun t : ℝ => (3 * (h₀ 0 : ℝ)) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
          exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
        have hle := integral_mono_on hHN (hint_tr 0) hint_r htri0
        rw [intervalIntegral.integral_const_mul,
            integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)] at hle
        have heval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) ≤ 1 := by
          have : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
              (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by norm_num [zpow_neg_one]; ring
          rw [this]
          have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
          have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
          linarith
        nlinarith [hh_posR]
      · have hi1 : 1 ≤ i := by omega
        simp only [hi1, ↓reduceIte, hi0, add_zero]
        by_cases hleN : (i : ℝ) ≤ max (N : ℝ) (s2 * (h₀ i : ℝ))
        · rw [min_eq_left hleN]
          exact two_tri_div_sq_integral_le (by exact_mod_cast hi1) hh_posR hH₀_pos hHN
        · push Not at hleN
          rw [min_eq_right hleN.le]
          have hiN : (N : ℝ) ≤ (i : ℝ) := le_trans (le_max_left _ _) hleN.le
          have hcongr : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
              tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2)
              (fun t : ℝ => (tri (v0 * t - max (N : ℝ) (s2 * (h₀ i : ℝ))) (u0 * t - (h₀ i : ℝ)) +
              tri (u0 * t - max (N : ℝ) (s2 * (h₀ i : ℝ))) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2)
              (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
            intro t ht; rw [Set.uIcc_of_le hHN] at ht
            dsimp only
            rw [two_tri_trunc_eq (by linarith [ht.1, hH₀_pos]) ht.2 hh_posR.le hiN]
          rw [integral_congr hcongr]
          exact two_tri_div_sq_integral_le (lt_of_lt_of_le hN_pos (le_max_left _ _)) hh_posR hH₀_pos hHN
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib] at hsum
    have h0_le : (∑ i ∈ Active, if i = 0 then (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) else 0) ≤
        if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0 := by
      rw [sum_ite_eq']
      by_cases h0 : 0 ∈ Active
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hU0 : U₀ 0
        · simp only [hU0, ↓reduceIte]; positivity
        · simp [hU0]
    linarith
  dsimp [K0]
  linarith [hlhs_eval, hint_le, hD_bd, htri_sum_bd]

/-- Unconditional refutation of zero-cut flux slope `≥ 999 / 1000` (in particular `F(n)/n → q ≥ 1`)
from the constant-free shift-free `L¹` hypotheses `H1` and `H2`, with zero omitted-column assumption! -/
theorem flux_slope_ge_one_shift_free_l1_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (hneg : ∀ g : ℕ, 1 ≤ g → ∃ n : ℕ, g ≤ n ∧ V n (-(g : ℤ)) = v)
    (H₁ : ℕ)
    (hF_ge : ∀ n : ℕ, H₁ ≤ n →
      (999 / 1000 : ℝ) * (n : ℝ) ≤
        ((∑ i ∈ range n, if i < r i then
          ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ))
    (g₀ : ℕ) (x : ℕ → ℕ)
    (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (C_e : ℝ) (hCe_nn : 0 ≤ C_e)
    (hearly : ∀ g : ℕ, g₀ ≤ g → 2 ≤ g →
      s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e)
    (B_raw : ℝ)
    (hlate_l1 : ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) ≤
        B_raw * Real.log (M : ℝ))
    (hupper_all : ∀ δ : ℝ, 0 < δ → ∃ g₁ : ℕ, ∀ g : ℕ, g₁ ≤ g →
      (x g : ℝ) ≤ (1 + δ) * s2 * (g : ℝ)) :
    False := by
  let B : ℝ := max B_raw 1
  have hB_ge1 : 1 ≤ B := le_max_right _ _
  have hB_ge_raw : B_raw ≤ B := le_max_left _ _
  let δ : ℝ := 1 / (500 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g₁, hupper⟩ := hupper_all δ hδ
  let U₀ (i : ℕ) := i < r i
  let h₀ (i : ℕ) := r i - i
  obtain ⟨invH, K_log, H₀, hinvH, hlog⟩ := flux_slope_ge_one_log_cost r hr hneg H₁ hF_ge
  have hh_pos (i : ℕ) (hi : U₀ i) : 1 ≤ h₀ i := by dsimp [U₀, h₀] at hi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : h₀ i₁ = h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact projection_inj_Y r hr i₁ i₂ (Or.inl (by omega))
  have hinv_eq (i : ℕ) (hi : U₀ i) : invH (h₀ i) = i :=
    hh_inj _ _ (hinvH (h₀ i) (hh_pos i hi)).1 hi (hinvH (h₀ i) (hh_pos i hi)).2
  let K_sh : ℕ := max (max (max (g₀ + (0 : ℤ).toNat + 2) (20 * (0 : ℤ).natAbs + 2))
    (g₁ + (0 : ℤ).toNat + 2)) 2
  have hshift_id (k : ℕ) (hk : K_sh ≤ k) :
      let g := ((k : ℤ) - (0 : ℤ)).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ g₁ ≤ g ∧ (g : ℤ) = (k : ℤ) - (0 : ℤ) ∧ invH k = x g := by
    intro g
    have hg_eq : g = k := by dsimp [g]; omega
    have hg0 : g₀ ≤ g := by dsimp [K_sh] at hk; omega
    have hg2 : 2 ≤ g := by dsimp [K_sh] at hk; omega
    have hg1 : g₁ ≤ g := by dsimp [K_sh] at hk; omega
    refine ⟨hg0, hg2, hg1, by omega, ?_⟩
    have hV := hx g hg0
    have h1 : x g ≤ 2 * (x g + g) := by omega
    have h2 : a ((x g + g) * (x g + g) + x g) = v := by
      unfold V at hV
      have heq : (((x g + g : ℕ) : ℤ) ^ 2 + ((x g + g : ℕ) : ℤ) + -(g : ℤ)).toNat =
          (x g + g) * (x g + g) + x g := by
        have hZ : (((x g + g : ℕ) : ℤ) ^ 2 + ((x g + g : ℕ) : ℤ) + -(g : ℤ)) =
            (((x g + g) * (x g + g) + x g : ℕ) : ℤ) := by push_cast; ring
        rw [hZ, Int.toNat_natCast]
      rwa [heq] at hV
    have hr_x : r (x g) = x g + g :=
      actual_left_injective (hr (x g)).1 h1 ((hr (x g)).2.trans h2.symm)
    have hUx : U₀ (x g) := by dsimp [U₀]; omega
    have hhx : h₀ (x g) = k := by dsimp [h₀]; omega
    exact hh_inj _ _ (hinvH k (by omega)).1 hUx ((hinvH k (by omega)).2.trans hhx.symm)
  let C₁ : ℝ := C_e + s2 * (K_sh : ℝ) + 1
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; have := s2_pos; positivity
  have hearly_k (k : ℕ) (hk : 1 ≤ k) :
      s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁ := by
    by_cases hbig : K_sh ≤ k
    · obtain ⟨hg0, hg2, _, _, heq_x⟩ := hshift_id k hbig
      have hgk : ((k : ℤ) - (0 : ℤ)).toNat = k := by omega
      rw [hgk] at hg0 hg2 heq_x
      rw [heq_x]
      have he := hearly k hg0 hg2
      have hK_nn : 0 ≤ s2 * (K_sh : ℝ) + 1 := by have := s2_pos; positivity
      dsimp [C₁]; linarith
    · have hk_lt : (k : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast (show k ≤ K_sh by omega)
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      have hinv_nn : (0 : ℝ) ≤ (invH k : ℝ) := Nat.cast_nonneg _
      have hs2_mul : s2 * (k : ℝ) ≤ s2 * (K_sh : ℝ) := mul_le_mul_of_nonneg_left hk_lt s2_pos.le
      dsimp [C₁]; linarith
  let K_e : ℕ := max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4
  let K_early_tot : ℝ := (∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) + 24 + C₁ ^ 2
  let K_late_err : ℝ := (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
    121 * u0 * v0 * ((0 : ℤ) : ℝ) ^ 2
  let K_tot : ℝ := (muLog / s2) * (C₁ + 2) + K_early_tot + K_late_err + K_log
  let N_cut : ℕ := max (max H₀ (max (Nat.ceil C₁ + 2) 2))
    (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) + 2)
  obtain ⟨N, hN, hl1⟩ := hlate_l1 N_cut
  have hN_ge_H0 : H₀ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN_ge_cnt : max (Nat.ceil C₁ + 2) 2 ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N_cut] at hN; omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by dsimp [N_cut] at hN; omega))
  have hN_big : Real.exp (200 * (|K_tot| + 1)) < (N : ℝ) := by
    have h1 : Real.exp (200 * (|K_tot| + 1)) ≤ (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) + 2 ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hN
    linarith
  have hlogN_gt : 200 * (|K_tot| + 1) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hN_big
    rwa [Real.log_exp] at this
  have hcnt := shift_free_early_cnt U₀ h₀ invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N hN_ge_cnt
  have hA_nn : 0 ≤ Real.log (N : ℝ) + C₁ + 2 := by linarith
  have hmain := hlog N (Real.log (N : ℝ) + C₁ + 2) hN_ge_H0 hA_nn hcnt
  let Active := (range N).filter U₀ ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U₀ i := by
    rcases mem_union.mp hi with hi1 | hi2
    · exact (mem_filter.mp hi1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let Early := Active.filter (fun i : ℕ => (i : ℝ) ≤ s2 * (h₀ i : ℝ))
  let Late := Active.filter (fun i : ℕ => ¬ ((i : ℝ) ≤ s2 * (h₀ i : ℝ)))
  have hpart : Active = Early ∪ Late := by
    ext i; simp only [Early, Late, mem_union, mem_filter]; tauto
  have hdisj : Disjoint Early Late := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hEarly_bd := shift_free_early_phi_bd U₀ h₀ invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N Early
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  have hLate_bd := shift_free_late_l1_bd U₀ h₀ invH x (0 : ℤ) g₀ g₁ K_sh N δ hδ le_rfl
    hh_pos hh_inj hinv_eq hinvH hshift_id hupper Late (filter_subset _ _)
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => not_le.mp (mem_filter.mp hi).2)
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ))) else 0) ≤
      K_early_tot + K_late_err +
        δ * ∑ g ∈ Icc g₀ N, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
    rw [hpart, sum_union hdisj]
    have hNJ' : N + (-(0 : ℤ)).toNat = N := by simp
    rw [hNJ'] at hLate_bd
    dsimp [K_early_tot, K_late_err, K_e]
    linarith [hEarly_bd, hLate_bd]
  have hl1_B : δ * ∑ g ∈ Icc g₀ N, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
      (1 / 500 : ℝ) * Real.log (N : ℝ) := by
    have h1 : B_raw * Real.log (N : ℝ) ≤ B * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hB_ge_raw hlogN_nn
    have h2 : δ * ∑ g ∈ Icc g₀ N, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
        δ * (B * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hl1.trans h1) hδ.le
    have hδB : δ * B = 1 / 500 := by
      dsimp [δ]; field_simp [(show (0 : ℝ) < B by linarith).ne']
    have h3 : δ * (B * Real.log (N : ℝ)) = (1 / 500 : ℝ) * Real.log (N : ℝ) := by
      rw [← mul_assoc, hδB]
    linarith [h2, h3]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have hK_le : K_tot ≤ |K_tot| := le_abs_self K_tot
  have _ := hCe_nn
  dsimp [K_tot] at hlogN_gt hK_le ⊢
  linarith [hmain, hphi_tot, hl1_B, hmu_log, hlogN_gt, hK_le, abs_nonneg K_tot]

end Sec_FluxSlopeMain


end Sec_FluxSlopeAll


section Sec_H2R2H2Unified

/-- Hypothesis 1 (Shift-Free One-Sided Logarithmic Early Bound, `a = 1`, >8x weaker than `LRC07`):
For every `v >= 1` whose smaller values `w < v` cover every column, there exist `g₀ : ℕ` and
`C : ℝ` such that for every negative column `-g` with `g >= g₀` and `g >= 2`, whenever
`V n (-g) = v` (with `g <= n`), the left-diagonal coordinate `n - g` satisfies
`Real.sqrt 2 * g - (n - g) <= Real.log g + C`. -/
def H1 : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∃ (g₀ : ℕ) (C : ℝ), ∀ g : ℕ, g₀ ≤ g → 2 ≤ g → ∀ n : ℕ, g ≤ n → V n (-(g : ℤ)) = v →
    Real.sqrt 2 * (g : ℝ) - ((n - g : ℕ) : ℝ) ≤ Real.log (g : ℝ) + C

/-- Hypothesis 2 (Constant-Free Shift-Free Late `L¹` Harmonic Bound + Upper Slope `√2`):
For every `v >= 1` whose smaller values `w < v` cover every column, for every `g₀ : ℕ` and every
negative-column position sequence `x : ℕ → ℕ` with `V (x g + g) (-g) = v` for all `g >= g₀`:
1. there exists an arbitrary constant `B : ℝ` (no fixed numerical threshold) such that along
   arbitrarily large `M`, `∑_{g ∈ Icc g₀ M} max 0 (x g - √2 g) / g ≤ B * log M`, AND
2. asymptotically `∀ δ > 0, ∃ g₁, ∀ g ≥ g₁, x g ≤ (1 + δ) * √2 * g`. -/
def H2 : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ g₀ : ℕ, ∀ x : ℕ → ℕ, (∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v) →
  (∃ B : ℝ, ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
    (∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - Real.sqrt 2 * (g : ℝ)) / (g : ℝ)) ≤
      B * Real.log (M : ℝ)) ∧
  (∀ δ : ℝ, 0 < δ → ∃ g₁ : ℕ, ∀ g : ℕ, g₁ ≤ g →
    (x g : ℝ) ≤ (1 + δ) * Real.sqrt 2 * (g : ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R2.H2 := by
  intro h₁ h₂ v hv1 ih c hcov _hc1 r hr F q hq _hq2
  by_contra hno
  push Not at hno
  obtain ⟨g₁, C_raw, hearly_raw⟩ := h₁ v hv1 ih
  let C_e : ℝ := max 0 C_raw
  have hCe_nn : 0 ≤ C_e := le_max_left 0 C_raw
  by_cases hcm : c < 0 ∧ ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v
  · obtain ⟨hc_neg, mc⟩ := hcm
    have hleft (t : ℤ) (ht : t < c) : ∃ n : ℕ, |t| ≤ n ∧ V n t = v := hcov t ht.ne
    let g₀ : ℕ := max g₁ ((-c).toNat + 1)
    have hx_ex (g : ℕ) : ∃ x : ℕ, g₀ ≤ g → V (x + g) (-(g : ℤ)) = v := by
      by_cases hg : g₀ ≤ g
      · have hlt_c : -(g : ℤ) < c := by dsimp [g₀] at hg; omega
        obtain ⟨n, hle, hV⟩ := hleft (-(g : ℤ)) hlt_c
        have hg_le_n : g ≤ n := by have habs := abs_le.mp hle; omega
        refine ⟨n - g, fun _ => ?_⟩
        rwa [Nat.sub_add_cancel hg_le_n]
      · exact ⟨0, fun h => False.elim (hg h)⟩
    choose x hx using hx_ex
    have hearly_x (g : ℕ) (hg0 : g₀ ≤ g) (hg2 : 2 ≤ g) :
        s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e := by
      have hg1 : g₁ ≤ g := le_trans (le_max_left _ _) hg0
      have h1 := hearly_raw g hg1 hg2 (x g + g) (by omega) (hx g hg0)
      rw [Nat.add_sub_cancel] at h1
      have hCe : C_raw ≤ C_e := le_max_right 0 C_raw
      dsimp [s2]; linarith
    obtain ⟨⟨B, hlate_l1⟩, hupper_all⟩ := h₂ v hv1 ih g₀ x hx
    exact least_omission_shift_free_l1_refuted r hr c mc hleft g₀ x hx C_e hCe_nn
      hearly_x B hlate_l1 hupper_all
  · have hneg : ∀ g : ℕ, 1 ≤ g → ∃ n : ℕ, g ≤ n ∧ V n (-(g : ℤ)) = v := by
      intro g hg
      by_cases heq : -(g : ℤ) = c
      · have hc_neg : c < 0 := by omega
        have hex : ∃ n : ℕ, |c| ≤ n ∧ V n c = v := by
          by_contra hmiss; exact hcm ⟨hc_neg, hmiss⟩
        obtain ⟨n, hle, hV⟩ := hex
        rw [← heq] at hle hV
        have hgn : g ≤ n := by have := abs_le.mp hle; omega
        exact ⟨n, hgn, hV⟩
      · obtain ⟨n, hle, hV⟩ := hcov (-(g : ℤ)) heq
        have hgn : g ≤ n := by have := abs_le.mp hle; omega
        exact ⟨n, hgn, hV⟩
    obtain ⟨H₁, hclose⟩ := hno (1 / 1000 : ℝ) (by norm_num)
    have hF_ge (n : ℕ) (hn : H₁ ≤ n) :
        (999 / 1000 : ℝ) * (n : ℝ) ≤
          ((∑ i ∈ range n, if i < r i then
            ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ) := by
      have hc := hclose n hn; dsimp only [F] at hc
      have h1 := (abs_le.mp hc).1
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    let g₀ : ℕ := max g₁ 1
    have hx_ex (g : ℕ) : ∃ x : ℕ, g₀ ≤ g → V (x + g) (-(g : ℤ)) = v := by
      by_cases hg : g₀ ≤ g
      · obtain ⟨n, hgn, hV⟩ := hneg g (le_trans (le_max_right _ _) hg)
        refine ⟨n - g, fun _ => ?_⟩
        rwa [Nat.sub_add_cancel hgn]
      · exact ⟨0, fun h => False.elim (hg h)⟩
    choose x hx using hx_ex
    have hearly_x (g : ℕ) (hg0 : g₀ ≤ g) (hg2 : 2 ≤ g) :
        s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e := by
      have hg1 : g₁ ≤ g := le_trans (le_max_left _ _) hg0
      have h1 := hearly_raw g hg1 hg2 (x g + g) (by omega) (hx g hg0)
      rw [Nat.add_sub_cancel] at h1
      have hCe : C_raw ≤ C_e := le_max_right 0 C_raw
      dsimp [s2]; linarith
    obtain ⟨⟨B, hlate_l1⟩, hupper_all⟩ := h₂ v hv1 ih g₀ x hx
    exact flux_slope_ge_one_shift_free_l1_refuted r hr hneg H₁ hF_ge g₀ x hx C_e hCe_nn
      hearly_x B hlate_l1 hupper_all

end Sec_H2R2H2Unified

end OMA.R_oeis_a286297_R1_H2_R2_H2_R1
