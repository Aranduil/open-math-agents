import OMAReductions.R_oeis_a286297_R1_H2_R1_H2_R4

-- Reduction oeis-a286297.R1.H2.R1.H2.R4.H1.R1 of the higher-value two-omissions rigidity step
-- Credit: @Magicalliuning
-- Liuning Peng with Antigravity (Gemini)

/-!
# Cesàro-average early bound and upper-slope-free two-sided `Φ`-energy reduction of `R1.H2.R1.H2.R4.H1`

Directly reduces the **already-merged** higher-value two-omissions residue-rigidity step
`OMA.R_oeis_a286297_R1_H2_R1_H2_R4.H1` (`2 ≤ v`, `c < e`, cut-`c` rigidity bundle with
`|F_c(n) - q * n| ≤ K` and `1 ≤ q`) to:

* **`H1` (Pure Cesàro-average early bound, zero pointwise bound, `2 ≤ v`)**:
  `∃ C : ℝ, ∀ s ≥ 2, ∑_{i < s, i < r i} max 0 (√2 (r i - i) - i) ≤ (log s / √2 + C) * s`.
* **`H2` (Constant-free, shift-free, upper-slope-free two-sided logarithmic `Φ`-energy, `2 ≤ v`)**:
  `∀ ε > 0, ∀ M₁, ∃ M ≥ M₁, (∑_{i < M, 1 ≤ i < r i} log(1 + (i - √2 (r i - i))² / ((r i - i) * i))) +`
  `(∑_{g ∈ Icc g₀ M, 1 ≤ x g} log(1 + (x g - √2 g)² / (g * x g))) ≤ ε * log M`.

If any column `t < c` omits `v`, `all_but_two_Y` yields a least omitted column `c₀ ≤ t`, refuted
directly by `least_omission_cesaro_phi_refuted`. Otherwise every column `< c` is covered by `v`,
and `cut_flux_log_cost_cesaro` + `cut_flux_cesaro_phi_refuted` refute `|F_c(n) - q * n| ≤ K`
(`1 ≤ q`) directly at cut `c` with no cut shifting required.

Both hypotheses `H1` and `H2` remain OPEN. No pending file is imported.
-/

namespace OMA.R_oeis_a286297_R1_H2_R1_H2_R4_H1_R1
open Finset MeasureTheory intervalIntegral
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1 OMA.R_oeis_a286297_R1_H2_R1.Diag
open OMA.R_oeis_a286297_R1_H2_R1_H2_R4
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

section Sec_CesaroHelpers

/-- `Phi` is monotone increasing on `[1, ∞)`, by `(b - 1)²/b - (a - 1)²/a = (b - a)(a b - 1)/(a b) ≥ 0`. -/
private lemma Phi_mono_ge_one {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : Phi a ≤ Phi b := by
  unfold Phi
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have h1a : 0 < 1 + u0 * v0 * (a - 1) ^ 2 / a := by
    have : 0 ≤ u0 * v0 * (a - 1) ^ 2 / a := by positivity
    linarith
  apply Real.log_le_log h1a
  have hdiff : (b - 1) ^ 2 / b - (a - 1) ^ 2 / a = (b - a) * (a * b - 1) / (a * b) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have hnn : 0 ≤ (b - a) * (a * b - 1) / (a * b) := by
    have h1 : 0 ≤ b - a := by linarith
    have h2 : 0 ≤ a * b - 1 := by nlinarith
    positivity
  have hle : (a - 1) ^ 2 / a ≤ (b - 1) ^ 2 / b := by linarith
  have hmul : u0 * v0 * ((a - 1) ^ 2 / a) ≤ u0 * v0 * ((b - 1) ^ 2 / b) :=
    mul_le_mul_of_nonneg_left hle huv_nn
  have heq1 : u0 * v0 * (a - 1) ^ 2 / a = u0 * v0 * ((a - 1) ^ 2 / a) := by ring
  have heq2 : u0 * v0 * (b - 1) ^ 2 / b = u0 * v0 * ((b - 1) ^ 2 / b) := by ring
  linarith

/-- Truncation `z_cut(i, N)` never increases `Phi` relative to `i / (s2 * k)`. -/
private lemma Phi_zcut_le_Phi {i k : ℕ} {N : ℝ} (_hi : 1 ≤ i) (hk : 1 ≤ k) :
    Phi (min (i : ℝ) (max N (s2 * (k : ℝ))) / (s2 * (k : ℝ))) ≤
      Phi ((i : ℝ) / (s2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsk_pos : 0 < s2 * (k : ℝ) := mul_pos s2_pos hk_pos
  by_cases hle : (i : ℝ) ≤ s2 * (k : ℝ)
  · have hmin : min (i : ℝ) (max N (s2 * (k : ℝ))) = (i : ℝ) :=
      min_eq_left (hle.trans (le_max_right _ _))
    rw [hmin]
  · push Not at hle
    have hge1 : 1 ≤ min (i : ℝ) (max N (s2 * (k : ℝ))) / (s2 * (k : ℝ)) := by
      rw [one_le_div hsk_pos]
      exact le_min hle.le (le_max_right _ _)
    have hle2 : min (i : ℝ) (max N (s2 * (k : ℝ))) / (s2 * (k : ℝ)) ≤ (i : ℝ) / (s2 * (k : ℝ)) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hsk_pos.le
    exact Phi_mono_ge_one hge1 hle2

/-- Universal two-sided shift-free pointwise `Φ`-bound for ALL `1 ≤ i`, ALL `k ≥ 20 * |c|`
(both early `i < √2 k` AND late `i > √2 k`, with ZERO upper-slope or pointwise early assumption!). -/
private lemma phi_shift_free_two_sided {k g i : ℕ} {c : ℤ}
    (hi : 1 ≤ i) (hg : 1 ≤ g) (hk_abs : 20 * c.natAbs ≤ k) (hg_int : (g : ℤ) = (k : ℤ) - c) :
    Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
      Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) +
        100 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hk_pos_n : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_n
  have hsk_pos : 0 < s2 * (k : ℝ) := mul_pos s2_pos hk_pos
  have hgR : (g : ℝ) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
  have hc_abs : |(c : ℝ)| = (c.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h20c : 20 * |(c : ℝ)| ≤ (k : ℝ) := by rw [hc_abs]; exact_mod_cast hk_abs
  have hg_le_k : (g : ℝ) ≤ (21 / 20 : ℝ) * (k : ℝ) := by
    have hneg := neg_le_abs (c : ℝ)
    linarith
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have huv_lt : u0 * v0 < 1 / 4 := u0_mul_v0_lt_quarter
  have harg_eq : u0 * v0 * ((i : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 / ((i : ℝ) / (s2 * (k : ℝ))) =
      u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
    field_simp [hsk_pos.ne', hi_pos.ne', s2_pos.ne', hk_pos.ne']
  have hlog_nn : 0 ≤ Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) := by
    apply Real.log_nonneg
    have : 0 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)) := by positivity
    linarith
  have hshift : (i : ℝ) - s2 * (k : ℝ) = ((i : ℝ) - s2 * (g : ℝ)) - s2 * (c : ℝ) := by
    rw [hgR]; ring
  by_cases hsmall : |(i : ℝ) - s2 * (g : ℝ)| ≤ 10 * s2 * |(c : ℝ)|
  · -- Small deviation: `|i - √2 k| ≤ 11 √2 |c|` and `i ≥ (9/20) √2 k`, giving `≤ 100 c² / k²`!
    have hdiff_le : |(i : ℝ) - s2 * (k : ℝ)| ≤ 11 * s2 * |(c : ℝ)| := by
      rw [hshift]
      have h1 := abs_sub ((i : ℝ) - s2 * (g : ℝ)) (s2 * (c : ℝ))
      rw [abs_mul, abs_of_pos s2_pos] at h1
      linarith
    have hi_ge : (9 / 20 : ℝ) * (s2 * (k : ℝ)) ≤ (i : ℝ) := by
      have h1 := (abs_le.mp hdiff_le).1
      have h2 : 11 * s2 * |(c : ℝ)| ≤ (11 / 20 : ℝ) * (s2 * (k : ℝ)) := by nlinarith [s2_pos]
      linarith
    have hsq_le : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ 242 * (c : ℝ) ^ 2 := by
      have h1 : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (11 * s2 * |(c : ℝ)|) ^ 2 := by
        rw [← sq_abs ((i : ℝ) - s2 * (k : ℝ))]
        exact sq_le_sq' (by nlinarith [abs_nonneg ((i : ℝ) - s2 * (k : ℝ)), abs_nonneg (c : ℝ), s2_pos]) hdiff_le
      have h2 : (11 * s2 * |(c : ℝ)|) ^ 2 = 242 * (c : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, s2_sq, sq_abs]; ring
      linarith
    have hden_ge : (9 / 10 : ℝ) * (k : ℝ) ^ 2 ≤ s2 * (k : ℝ) * (i : ℝ) := by
      have h1 : (9 / 20 : ℝ) * (s2 * (k : ℝ)) * (s2 * (k : ℝ)) ≤ s2 * (k : ℝ) * (i : ℝ) := by
        nlinarith [hsk_pos]
      have h2 : (9 / 20 : ℝ) * (s2 * (k : ℝ)) * (s2 * (k : ℝ)) = (9 / 10 : ℝ) * (k : ℝ) ^ 2 := by
        nlinarith [s2_sq]
      linarith
    have hfrac : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) ≤
        100 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hsk_pos hi_pos) (sq_pos_of_pos hk_pos)]
      have hnum : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ 61 * (c : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((i : ℝ) - s2 * (k : ℝ)), sq_nonneg (c : ℝ)]
      have hc2_nn : 0 ≤ (c : ℝ) ^ 2 := sq_nonneg _
      have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
      nlinarith
    have hphi_le : Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
        u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
      unfold Phi
      rw [harg_eq]
      have hpos : 0 < 1 + u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
        have : 0 ≤ u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by positivity
        linarith
      linarith [Real.log_le_sub_one_of_pos hpos]
    linarith
  · -- Large deviation: `|i - √2 k| ≤ (11/10) |i - √2 g|` and `k ≥ (20/21) g`!
    push Not at hsmall
    have hdiff_le : |(i : ℝ) - s2 * (k : ℝ)| ≤ (11 / 10 : ℝ) * |(i : ℝ) - s2 * (g : ℝ)| := by
      rw [hshift]
      have h1 := abs_sub ((i : ℝ) - s2 * (g : ℝ)) (s2 * (c : ℝ))
      rw [abs_mul, abs_of_pos s2_pos] at h1
      linarith only [h1, hsmall]
    have hsq_le : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (121 / 100 : ℝ) * ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := by
      have h1 : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ ((11 / 10 : ℝ) * |(i : ℝ) - s2 * (g : ℝ)|) ^ 2 := by
        rw [← sq_abs ((i : ℝ) - s2 * (k : ℝ))]
        exact sq_le_sq' (by linarith only [abs_nonneg ((i : ℝ) - s2 * (k : ℝ)), abs_nonneg ((i : ℝ) - s2 * (g : ℝ))]) hdiff_le
      have h2 : ((11 / 10 : ℝ) * |(i : ℝ) - s2 * (g : ℝ)|) ^ 2 = (121 / 100 : ℝ) * ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      linarith only [h1, h2]
    have hsk_ge : (g : ℝ) ≤ s2 * (k : ℝ) := by
      have hgk : (20 / 21 : ℝ) * (g : ℝ) ≤ (k : ℝ) := by linarith only [hg_le_k]
      nlinarith only [hgk, s2_gt, hg_pos]
    have hfrac : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) ≤
        ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hsk_pos hi_pos) (mul_pos hg_pos hi_pos)]
      have hsq_nn : 0 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := sq_nonneg _
      have hnum : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := by
        have h1 : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * ((121 / 100 : ℝ) * ((i : ℝ) - s2 * (g : ℝ)) ^ 2) :=
          mul_le_mul huv_lt.le hsq_le (sq_nonneg _) (by norm_num)
        linarith only [h1, hsq_nn]
      have hden : (g : ℝ) * (i : ℝ) ≤ s2 * (k : ℝ) * (i : ℝ) :=
        mul_le_mul_of_nonneg_right hsk_ge hi_pos.le
      exact mul_le_mul hnum hden (mul_nonneg hg_pos.le hi_pos.le) hsq_nn
    have hphi_le : Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
        Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) := by
      unfold Phi
      rw [harg_eq]
      have hpos : 0 < 1 + u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
        have : 0 ≤ u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by positivity
        linarith only [this]
      exact Real.log_le_log hpos (by linarith only [hfrac])
    have htail_nn : 0 ≤ 100 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by positivity
    linarith only [hphi_le, htail_nn]

/-- Arithmetic progression upper bound: `∑_{k ∈ Icc 1 m} max 0 (s - √2 k) ≤ s² / (2 √2)` with ZERO error! -/
private lemma sum_max_sub_s2_le (s : ℝ) (hs : 0 ≤ s) (m : ℕ) :
    ∑ k ∈ Icc 1 m, max 0 (s - s2 * (k : ℝ)) ≤ s ^ 2 / (2 * s2) := by
  let m₀ : ℕ := min m ⌊s / s2⌋₊
  have hsub : ∑ k ∈ Icc 1 m, max 0 (s - s2 * (k : ℝ)) = ∑ k ∈ Icc 1 m₀, (s - s2 * (k : ℝ)) := by
    have hsplit : Icc 1 m = Icc 1 m₀ ∪ Icc (m₀ + 1) m := by
      ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 m₀) (Icc (m₀ + 1) m) := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have h1 : ∑ k ∈ Icc 1 m₀, max 0 (s - s2 * (k : ℝ)) = ∑ k ∈ Icc 1 m₀, (s - s2 * (k : ℝ)) := by
      apply sum_congr rfl; intro k hk
      have hk_le : k ≤ ⌊s / s2⌋₊ := le_trans (mem_Icc.mp hk).2 (min_le_right _ _)
      have hkR : (k : ℝ) ≤ s / s2 := le_trans (by exact_mod_cast hk_le) (Nat.floor_le (div_nonneg hs s2_pos.le))
      have hsk : s2 * (k : ℝ) ≤ s := by
        have := (le_div_iff₀ s2_pos).mp hkR; linarith
      exact max_eq_right (by linarith)
    have h2 : ∑ k ∈ Icc (m₀ + 1) m, max 0 (s - s2 * (k : ℝ)) = 0 := by
      apply sum_eq_zero; intro k hk
      have hkm := mem_Icc.mp hk
      have hlt : ⌊s / s2⌋₊ < k := by dsimp [m₀] at hkm; omega
      have hgt : s / s2 < (k : ℝ) := (Nat.floor_lt (div_nonneg hs s2_pos.le)).mp hlt
      have hsk : s < s2 * (k : ℝ) := by
        have := (div_lt_iff₀ s2_pos).mp hgt; linarith
      exact max_eq_left (by linarith)
    rw [h1, h2, add_zero]
  rw [hsub]
  have hsum_k : (∑ k ∈ Icc 1 m₀, (k : ℝ)) = (m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2 := by
    have h1 : ∑ k ∈ Icc 1 m₀, k = ∑ k ∈ range (m₀ + 1), k := by
      have : range (m₀ + 1) = insert 0 (Icc 1 m₀) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [this, sum_insert (by simp), zero_add]
    have h2 : 2 * (∑ k ∈ range (m₀ + 1), k) = m₀ * (m₀ + 1) := by
      have := Finset.sum_range_id_mul_two (m₀ + 1)
      simp only [Nat.add_sub_cancel] at this
      linarith
    have h3 : (2 : ℝ) * (∑ k ∈ Icc 1 m₀, (k : ℝ)) = (m₀ : ℝ) * ((m₀ : ℝ) + 1) := by
      have hcast : ((2 * ∑ k ∈ Icc 1 m₀, k : ℕ) : ℝ) = ((m₀ * (m₀ + 1) : ℕ) : ℝ) := by
        rw [h1, h2]
      push_cast at hcast; linarith
    linarith
  have heval : ∑ k ∈ Icc 1 m₀, (s - s2 * (k : ℝ)) =
      (m₀ : ℝ) * s - s2 * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2) := by
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum, hsum_k]
    have hcard : ((m₀ + 1 - 1 : ℕ) : ℝ) = (m₀ : ℝ) := by simp
    rw [hcard]
  rw [heval]
  have hid : s ^ 2 / (2 * s2) - ((m₀ : ℝ) * s - s2 * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2)) =
      (s - s2 * (m₀ : ℝ)) ^ 2 / (2 * s2) + s2 * (m₀ : ℝ) / 2 := by
    field_simp [s2_pos.ne']
    nlinarith [s2_sq]
  have hnn : 0 ≤ (s - s2 * (m₀ : ℝ)) ^ 2 / (2 * s2) + s2 * (m₀ : ℝ) / 2 := by
    have := s2_pos; positivity
  linarith

/-- Pure shift-free Cesàro-average early bound implies the exact `D(s) ≤ (A / √2 + 2) * s` upper bound
needed by the FTC telescoping integral! -/
private lemma D_upper_from_cesaro {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (C_ces : ℝ) (hCces_nn : 0 ≤ C_ces)
    (hces : ∀ s : ℕ, 2 ≤ s →
      (∑ i ∈ (range s).filter (fun i => i < r i),
        max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
        (Real.log (s : ℝ) / s2 + C_ces) * (s : ℝ)) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let K_ces : ℝ := s2 * (2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 4)
    ∀ (N : ℕ) (s : ℝ), 10 ≤ N → u0 * (N : ℝ) ≤ s → s ≤ (N : ℝ) →
      Hsum U s - s ^ 2 / (2 * s2) ≤ ((Real.log (N : ℝ) + K_ces) / s2 + 2) * s := by
  intro J C U K_ces N s hN10 hs_lo hs_hi
  let h (i : ℕ) : ℕ := r i + C - (i + J)
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs_ge2 : (2 : ℝ) ≤ s := by
    have hN10R : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
    have hu0 : (4 / 10 : ℝ) < u0 := by unfold u0; linarith [s2_gt_1414]
    nlinarith
  have hs_nn : 0 ≤ s := by linarith
  let n : ℕ := ⌊s⌋₊ + 1
  have hn_gt : ⌊s⌋₊ < n := by dsimp [n]; omega
  have hn_ge2 : 2 ≤ n := by
    have : 2 ≤ ⌊s⌋₊ := Nat.le_floor hs_ge2
    dsimp [n]; omega
  have hn_le_s1 : (n : ℝ) ≤ s + 1 := by
    dsimp [n]; push_cast; linarith [Nat.floor_le hs_nn]
  have hn_le_2s : (n : ℝ) ≤ 2 * s := by linarith
  have hH_eq := Hsum_eq_sum_range_max U hs_nn hn_gt
  -- Split `max 0 (s - i) ≤ max 0 (s - √2 h i) + max 0 (√2 h i - i)`
  have hpt (i : ℕ) : max 0 (s - (i : ℝ)) ≤ max 0 (s - s2 * (h i : ℝ)) + max 0 (s2 * (h i : ℝ) - (i : ℝ)) :=
    max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by linarith only [le_max_right (0 : ℝ) (s - s2 * (h i : ℝ)), le_max_right (0 : ℝ) (s2 * (h i : ℝ) - (i : ℝ))])
  have hsum_split : Hsum U s ≤
      (∑ i ∈ (range n).filter U, max 0 (s - s2 * (h i : ℝ))) +
      (∑ i ∈ (range n).filter U, max 0 (s2 * (h i : ℝ) - (i : ℝ))) := by
    rw [hH_eq, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => hpt i)
  -- First sum `≤ s² / (2 √2)` via injectivity of `h` and `sum_max_sub_s2_le`!
  have hsum1 : ∑ i ∈ (range n).filter U, max 0 (s - s2 * (h i : ℝ)) ≤ s ^ 2 / (2 * s2) := by
    let M : ℕ := ((range n).filter U).sup h
    have hsub : ((range n).filter U).image h ⊆ Icc 1 M := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      exact mem_Icc.mpr ⟨hh_pos i (mem_filter.mp hi).2, le_sup (f := h) hi⟩
    calc ∑ i ∈ (range n).filter U, max 0 (s - s2 * (h i : ℝ))
        = ∑ k ∈ ((range n).filter U).image h, max 0 (s - s2 * (k : ℝ)) := by
          rw [sum_image (fun i₁ hi₁ i₂ hi₂ heq =>
            hh_inj i₁ i₂ (mem_filter.mp hi₁).2 (mem_filter.mp hi₂).2 heq)]
      _ ≤ ∑ k ∈ Icc 1 M, max 0 (s - s2 * (k : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
      _ ≤ s ^ 2 / (2 * s2) := sum_max_sub_s2_le s hs_nn M
  -- Second sum: split `U` into `i < r i` (zero-cut) vs `r i ≤ i` (at most `C` elements with `h i ≤ C`)!
  let S_neg := (range n).filter (fun i => U i ∧ i < r i)
  let S_pos := (range n).filter (fun i => U i ∧ ¬ (i < r i))
  have hpart : (range n).filter U = S_neg ∪ S_pos := by
    ext i; simp only [S_neg, S_pos, mem_filter, mem_union]; tauto
  have hdisj : Disjoint S_neg S_pos := by
    rw [disjoint_left]; intro i h1 h2
    exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have hS_neg_bd : ∑ i ∈ S_neg, max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤
      (∑ i ∈ (range n).filter (fun i => i < r i), max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) +
      s2 * |(c : ℝ)| * (n : ℝ) := by
    have hpt_n (i : ℕ) (hi : i ∈ S_neg) :
        max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤
          max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ)) + s2 * |(c : ℝ)| := by
      have ⟨hUi, hilt⟩ := (mem_filter.mp hi).2
      have hhi : (h i : ℝ) = ((r i - i : ℕ) : ℝ) + (c : ℝ) := by
        have hint : ((h i : ℕ) : ℤ) = (((r i - i : ℕ) : ℤ)) + c := by
          dsimp [h, J, C, U] at hUi ⊢; omega
        exact_mod_cast hint
      rw [hhi]
      have hc_le : (c : ℝ) ≤ |(c : ℝ)| := le_abs_self _
      have hnn : 0 ≤ s2 * |(c : ℝ)| := mul_nonneg s2_pos.le (abs_nonneg _)
      exact max_le (by linarith [le_max_left (0 : ℝ) (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))])
        (by nlinarith [s2_pos, le_max_right (0 : ℝ) (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))])
    calc ∑ i ∈ S_neg, max 0 (s2 * (h i : ℝ) - (i : ℝ))
        ≤ ∑ i ∈ S_neg, (max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ)) + s2 * |(c : ℝ)|) :=
          sum_le_sum hpt_n
      _ = (∑ i ∈ S_neg, max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) + (S_neg.card : ℝ) * (s2 * |(c : ℝ)|) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ (∑ i ∈ (range n).filter (fun i => i < r i), max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) +
          (n : ℝ) * (s2 * |(c : ℝ)|) := by
          have hsub1 : S_neg ⊆ (range n).filter (fun i => i < r i) := fun i hi =>
            mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩
          have hle1 := sum_le_sum_of_subset_of_nonneg hsub1 (fun i _ _ => le_max_left (0 : ℝ) (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ)))
          have hcard : (S_neg.card : ℝ) ≤ (n : ℝ) := by
            have : S_neg.card ≤ (range n).card := card_le_card (filter_subset _ _)
            rw [card_range] at this; exact_mod_cast this
          have hnn : 0 ≤ s2 * |(c : ℝ)| := mul_nonneg s2_pos.le (abs_nonneg _)
          have hmul := mul_le_mul_of_nonneg_right hcard hnn
          linarith only [hle1, hmul]
      _ = _ := by ring
  have hS_pos_bd : ∑ i ∈ S_pos, max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤ s2 * (C : ℝ) ^ 2 := by
    have hcard_le : S_pos.card ≤ C := by
      have himg : S_pos.image h ⊆ Icc 1 C := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        have ⟨hUi, hnlt⟩ := (mem_filter.mp hi).2
        refine mem_Icc.mpr ⟨hh_pos i hUi, ?_⟩
        dsimp [h, U, J, C] at hUi hnlt ⊢; omega
      have h1 := card_le_card himg
      rw [card_image_of_injOn (fun i₁ hi₁ i₂ hi₂ heq =>
        hh_inj i₁ i₂ (mem_filter.mp hi₁).2.1 (mem_filter.mp hi₂).2.1 heq), Nat.card_Icc] at h1
      omega
    have hpt_p (i : ℕ) (hi : i ∈ S_pos) : max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤ s2 * (C : ℝ) := by
      have ⟨hUi, hnlt⟩ := (mem_filter.mp hi).2
      have hhiC : h i ≤ C := by dsimp [h, U, J, C] at hUi hnlt ⊢; omega
      have hhiR : (h i : ℝ) ≤ (C : ℝ) := by exact_mod_cast hhiC
      exact max_le (mul_nonneg s2_pos.le (Nat.cast_nonneg C)) (by nlinarith [s2_pos, Nat.cast_nonneg (α := ℝ) i])
    calc ∑ i ∈ S_pos, max 0 (s2 * (h i : ℝ) - (i : ℝ))
        ≤ ∑ _i ∈ S_pos, (s2 * (C : ℝ)) := sum_le_sum hpt_p
      _ = (S_pos.card : ℝ) * (s2 * (C : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (C : ℝ) * (s2 * (C : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (mul_nonneg s2_pos.le (Nat.cast_nonneg C))
      _ = s2 * (C : ℝ) ^ 2 := by ring
  -- Combine with `hces n hn_ge2`
  have hces_n := hces n hn_ge2
  have hlog_n : Real.log (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have hn_le_2N : (n : ℝ) ≤ 2 * (N : ℝ) := by
      have hN10R : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    calc Real.log (n : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_le_2N
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
      _ ≤ Real.log (N : ℝ) + 1 := by linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlogN_le_s : Real.log (N : ℝ) / s2 ≤ s := by
    have h1' : Real.log (N : ℝ) ≤ (N : ℝ) / 2 := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) / 2 by positivity)
      rw [Real.log_div hN_pos.ne' (by norm_num)] at h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have hu0s2 : (1 / 2 : ℝ) < u0 * s2 := by
      have : u0 * s2 = 2 - s2 := by unfold u0; nlinarith [s2_sq]
      linarith [s2_lt]
    have hsu : u0 * (N : ℝ) * s2 ≤ s * s2 := mul_le_mul_of_nonneg_right hs_lo s2_pos.le
    rw [div_le_iff₀ s2_pos]
    nlinarith only [hsu, h1', hu0s2, hN_pos]
  have hsum2 : ∑ i ∈ (range n).filter U, max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤
      ((Real.log (N : ℝ) + K_ces) / s2 + 2) * s := by
    rw [hpart, sum_union hdisj]
    have h1 : (Real.log (n : ℝ) / s2 + C_ces) * (n : ℝ) ≤
        (Real.log (N : ℝ) / s2 + 1 / s2 + C_ces) * (s + 1) := by
      have hdiv : Real.log (n : ℝ) / s2 ≤ (Real.log (N : ℝ) + 1) / s2 :=
        div_le_div_of_nonneg_right hlog_n s2_pos.le
      have hnn : 0 ≤ Real.log (N : ℝ) / s2 + 1 / s2 + C_ces := by have := s2_pos; positivity
      have hrew : (Real.log (N : ℝ) + 1) / s2 = Real.log (N : ℝ) / s2 + 1 / s2 := by ring
      exact mul_le_mul (by linarith only [hdiv, hrew]) hn_le_s1 (Nat.cast_nonneg n) hnn
    have h1_s2 : (1 / s2 : ℝ) ≤ 1 := by rw [div_le_one s2_pos]; linarith [s2_gt]
    have hK_eq : (Real.log (N : ℝ) + K_ces) / s2 + 2 =
        Real.log (N : ℝ) / s2 + 2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 6 := by
      dsimp [K_ces]; field_simp [s2_pos.ne']; ring
    rw [hK_eq]
    have h_c_extra : s2 * |(c : ℝ)| * (n : ℝ) ≤ 2 * s2 * |(c : ℝ)| * s := by
      have hnn : 0 ≤ s2 * |(c : ℝ)| := mul_nonneg s2_pos.le (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left hn_le_2s hnn
      linarith only [this]
    have h_C2_extra : s2 * (C : ℝ) ^ 2 ≤ s2 * (C : ℝ) ^ 2 * s := by
      have hnn : 0 ≤ s2 * (C : ℝ) ^ 2 := by have := s2_pos; positivity
      nlinarith only [hnn, hs_ge2]
    have h_exp : (Real.log (N : ℝ) / s2 + 1 / s2 + C_ces) * (s + 1) ≤
        (Real.log (N : ℝ) / s2 + 2 * C_ces + 4) * s := by
      nlinarith only [hlogN_le_s, h1_s2, hCces_nn, hs_ge2]
    have h_rem : (Real.log (N : ℝ) / s2 + 2 * C_ces + 4) * s + 2 * s2 * |(c : ℝ)| * s + s2 * (C : ℝ) ^ 2 * s ≤
        (Real.log (N : ℝ) / s2 + 2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 6) * s := by
      nlinarith only [hs_ge2]
    linarith only [hS_neg_bd, hS_pos_bd, hces_n, h1, h_c_extra, h_C2_extra, h_exp, h_rem]
  linarith

end Sec_CesaroHelpers

section Sec_CesaroLogCost

private lemma D_integral_tel_cesaro (U : ℕ → Prop) [DecidablePred U] (H₁ N : ℝ) (hH₁ : 1 ≤ H₁) (hHN : H₁ ≤ N)
    (A : ℝ) (_hA : 0 ≤ A)
    (hD_ub : ∀ s : ℝ, u0 * N ≤ s → s ≤ N → Hsum U s - s ^ 2 / (2 * s2) ≤ (A / s2 + 2) * s) :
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
      have hDu : D s ≤ (A / s2 + 2) * s := hD_ub s (by nlinarith [hc_ge, hs.1]) hs.2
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

theorem least_omission_log_cost_cesaro {v : ℕ} (r : ℕ → ℕ)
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
        (∀ s : ℝ, u0 * (N : ℝ) ≤ s → s ≤ (N : ℝ) → Hsum U s - s ^ 2 / (2 * s2) ≤ (A / s2 + 2) * s) →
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
  refine ⟨invH, K0, H₀, hinvH, fun N A hN hA hD_ub => ?_⟩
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
  have hD_bd := D_integral_tel_cesaro U (H₀ : ℝ) (N : ℝ) hH₀_ge1 hHN A hA hD_ub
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

end Sec_CesaroLogCost

section Sec_CesaroMain

/-- **UNCONDITIONAL CESÀRO + TWO-SIDED `Φ`-ENERGY REFUTATION FOR ANY `v ≥ 1`**:
Refutes any least omitted column `c` for any `v ≥ 1` using ONLY:
1. Shift-free Cesàro-average one-sided early bound (`∑_{i < s, i < r i} max 0 (√2(r i - i) - i) ≤ (log s / √2 + C_ces) * s`),
2. Constant-free, shift-free, upper-slope-free two-sided logarithmic `Φ`-energy (`o(log M)` along arbitrarily large `M`). -/
theorem least_omission_cesaro_phi_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (C_ces : ℝ) (hCces_nn : 0 ≤ C_ces)
    (hces : ∀ s : ℕ, 2 ≤ s →
      (∑ i ∈ (range s).filter (fun i => i < r i),
        max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
        (Real.log (s : ℝ) / s2 + C_ces) * (s : ℝ))
    (g₀ : ℕ) (x : ℕ → ℕ) (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (hphi_small : ∀ ε : ℝ, 0 < ε → ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
          (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
      (∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
        Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ)))) ≤
        ε * Real.log (M : ℝ)) :
    False := by
  let J := (-c).toNat
  let C := c.toNat
  let U (i : ℕ) := i + J < r i + C
  let h (i : ℕ) := r i + C - (i + J)
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  obtain ⟨invH, K0, H₀, hinvH, hmaster⟩ := least_omission_log_cost_cesaro r hr c mc hleft
  have hinv_eq (i : ℕ) (hUi : U i) : invH (h i) = i :=
    hh_inj _ _ (hinvH (h i) (hh_pos i hUi)).1 hUi (hinvH (h i) (hh_pos i hUi)).2
  have hD_ub_all := D_upper_from_cesaro r hr c C_ces hCces_nn hces
  let K_ces : ℝ := s2 * (2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 4)
  have hKces_nn : 0 ≤ K_ces := by dsimp [K_ces]; have := s2_pos; positivity
  let K_cut : ℕ := max g₀ (20 * c.natAbs + 1) + c.natAbs + 1
  let K_small : ℝ := ∑ i ∈ (Icc 1 K_cut).image invH,
    if 1 ≤ i then Phi ((i : ℝ) / (s2 * (h i : ℝ))) else 0
  have hKsmall_nn : 0 ≤ K_small := by
    apply sum_nonneg; intro i _; split_ifs with hi
    · exact Phi_nonneg (div_pos (by exact_mod_cast hi) (mul_pos s2_pos (by
        have : 1 ≤ h i := by
          obtain ⟨k, hk, rfl⟩ := mem_image.mp ‹_›
          have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
          exact hh_pos _ (hinvH k hk1).1
        exact_mod_cast this)))
    · exact le_rfl
  let K_tot : ℝ := (muLog / s2) * K_ces + K_small + 200 * (c : ℝ) ^ 2 + 1 + K0
  let N_min : ℕ := max (max H₀ 10) (max (c.natAbs + 1) (⌈Real.exp (200 * (|K_tot| + 1))⌉₊ + 1))
  obtain ⟨M, hM_ge, hM_phi⟩ := hphi_small (1 / 500 : ℝ) (by norm_num) (N_min + c.natAbs)
  let N : ℕ := M - c.natAbs
  have hN_ge : N_min ≤ N := by dsimp [N]; omega
  have hN_H0 : H₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
  have hN_10 : 10 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
  have hN_c : c.natAbs + 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
  have hM_eq : M = N + c.natAbs := by
    dsimp [N]
    exact (Nat.sub_add_cancel (le_trans (Nat.le_add_left c.natAbs N_min) hM_ge)).symm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hA_nn : 0 ≤ Real.log (N : ℝ) + K_ces := add_nonneg hlogN_nn hKces_nn
  have hmain := hmaster N (Real.log (N : ℝ) + K_ces) hN_H0 hA_nn
    (fun s hs_lo hs_hi => hD_ub_all N s hN_10 hs_lo hs_hi)
  -- Bound the truncated `Φ`-sum over `Active = (range N).filter U ∪ (Icc 1 N).image invH`!
  let Active : Finset ℕ := (range N).filter U ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U i := by
    rcases mem_union.mp hi with h1 | h2
    · exact (mem_filter.mp h1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let SmallK := Active.filter (fun i => h i < K_cut)
  let BigK := Active.filter (fun i => K_cut ≤ h i)
  have hpart1 : Active = SmallK ∪ BigK := by
    ext i; simp only [SmallK, BigK, mem_filter, mem_union]
    by_cases hk : h i < K_cut
    · simp [hk]
    · simp [hk, show K_cut ≤ h i by omega]
  have hdisj1 : Disjoint SmallK BigK := by
    rw [disjoint_left]; intro i h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hSmall_bd : (∑ i ∈ SmallK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤ K_small := by
    have hsub : SmallK ⊆ (Icc 1 K_cut).image invH := by
      intro i hi
      have hUi := hAct_U i (mem_filter.mp hi).1
      have hhi1 := hh_pos i hUi
      have hhilt := (mem_filter.mp hi).2
      exact mem_image.mpr ⟨h i, mem_Icc.mpr ⟨hhi1, le_of_lt hhilt⟩, hinv_eq i hUi⟩
    calc (∑ i ∈ SmallK, if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0)
        ≤ ∑ i ∈ SmallK, (if 1 ≤ i then Phi ((i : ℝ) / (s2 * (h i : ℝ))) else 0) := by
          apply sum_le_sum; intro i hi; split_ifs with hi1
          · exact Phi_zcut_le_Phi hi1 (hh_pos i (hAct_U i (mem_filter.mp hi).1))
          · exact le_rfl
      _ ≤ K_small := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro i hi _; split_ifs with hi1
          · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
            exact Phi_nonneg (div_pos (by exact_mod_cast hi1)
              (mul_pos s2_pos (by exact_mod_cast hh_pos _ (hinvH k (mem_Icc.mp hk).1).1)))
          · exact le_rfl
  -- Bound `BigK`: split `BigK` into `BigK1 = {i ∈ BigK | 1 ≤ i}` then `i < N` vs `N ≤ i`!
  let BigK1 := BigK.filter (fun i => 1 ≤ i)
  have hBig_eq : (∑ i ∈ BigK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) =
      ∑ i ∈ BigK1, Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) :=
    (Finset.sum_filter (fun i => 1 ≤ i) _).symm
  have hBig_pt (i : ℕ) (hi : i ∈ BigK1) :
      Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) ≤
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))) +
          100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2 := by
    have hi1 : 1 ≤ i := (mem_filter.mp hi).2
    have hBig_m := (mem_filter.mp hi).1
    have hUi := hAct_U i (mem_filter.mp hBig_m).1
    have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
    have hhi_abs : 20 * c.natAbs ≤ h i := by dsimp [K_cut] at hK_le; omega
    have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
    have hg1 : 1 ≤ r i - i := by omega
    have hg_int : ((r i - i : ℕ) : ℤ) = ((h i : ℕ) : ℤ) - c := by
      dsimp [h, U, J, C] at hUi ⊢; omega
    exact (Phi_zcut_le_Phi hi1 (hh_pos i hUi)).trans (phi_shift_free_two_sided hi1 hg1 hhi_abs hg_int)
  have hBig_tail : (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) ≤ 200 * (c : ℝ) ^ 2 := by
    let Mh : ℕ := BigK1.sup h
    have himg : BigK1.image h ⊆ Icc 2 Mh := by
      intro k hk; obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      have hK_le : K_cut ≤ h i := (mem_filter.mp (mem_filter.mp hi).1).2
      have hge2 : 2 ≤ h i := by dsimp [K_cut] at hK_le; omega
      exact mem_Icc.mpr ⟨hge2, le_sup (f := h) hi⟩
    have hrew : (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) =
        100 * (c : ℝ) ^ 2 * ∑ k ∈ BigK1.image h, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [sum_image (fun i₁ h₁ i₂ h₂ heq =>
        hh_inj i₁ i₂ (hAct_U i₁ (mem_filter.mp (mem_filter.mp h₁).1).1)
          (hAct_U i₂ (mem_filter.mp (mem_filter.mp h₂).1).1) heq), mul_sum]
      apply sum_congr rfl; intro i _; ring
    rw [hrew]
    have hsub_le := sum_le_sum_of_subset_of_nonneg himg (fun k _ _ => div_nonneg zero_le_one (sq_nonneg (k : ℝ)))
    have h2 := sum_inv_sq_le Mh
    have hinv_nn : (0 : ℝ) ≤ 1 / ((max 1 Mh : ℕ) : ℝ) := by positivity
    nlinarith [sq_nonneg (c : ℝ), hsub_le, h2, hinv_nn]
  -- Split `BigK1` into `BigK_lt` (`i < N`) and `BigK_ge` (`N ≤ i`, hence `h i ≤ N`)!
  let BigK_lt := BigK1.filter (fun i => i < N)
  let BigK_ge := BigK1.filter (fun i => ¬ (i < N))
  have hpart2 : BigK1 = BigK_lt ∪ BigK_ge := by
    ext i; simp only [BigK_lt, BigK_ge, mem_filter, mem_union]; tauto
  have hdisj2 : Disjoint BigK_lt BigK_ge := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hlog_nn (g i : ℕ) : 0 ≤ Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) := by
    apply Real.log_nonneg; have : 0 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)) := by positivity
    linarith
  have hlt_bd : (∑ i ∈ BigK_lt,
      Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) ≤
      ∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))) := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hlog_nn _ _)
    intro i hi
    have hi_lt : i < N := (mem_filter.mp hi).2
    have hi1 : 1 ≤ i := (mem_filter.mp (mem_filter.mp hi).1).2
    have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
    have hUi := hAct_U i (mem_filter.mp hBig_m).1
    have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
    have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hi1, hilt_r⟩
  have hge_bd : (∑ i ∈ BigK_ge,
      Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) ≤
      ∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
        Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) := by
    have hx_eq (i : ℕ) (hi : i ∈ BigK_ge) : x (r i - i) = i := by
      have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
      have hUi := hAct_U i (mem_filter.mp hBig_m).1
      have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
      have hg_ge : g₀ ≤ r i - i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      have hV := hx (r i - i) hg_ge
      have ha_x : a ((x (r i - i) + (r i - i)) * (x (r i - i) + (r i - i)) + x (r i - i)) = v := by
        unfold V at hV
        have heq : (((x (r i - i) + (r i - i) : ℕ) : ℤ) ^ 2 + ((x (r i - i) + (r i - i) : ℕ) : ℤ) +
            -((r i - i : ℕ) : ℤ)).toNat =
            (x (r i - i) + (r i - i)) * (x (r i - i) + (r i - i)) + x (r i - i) := by
          rw [sq]; omega
        rwa [heq] at hV
      have hr_x : r (x (r i - i)) = x (r i - i) + (r i - i) :=
        actual_left_injective (hr (x (r i - i))).1 (by omega) ((hr (x (r i - i))).2.trans ha_x.symm)
      have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      exact projection_inj_Y r hr (x (r i - i)) i (Or.inl (by omega))
    have hinj : Set.InjOn (fun i => r i - i) ↑BigK_ge := by
      intro i₁ h₁ i₂ h₂ heq
      dsimp only at heq
      rw [← hx_eq i₁ h₁, ← hx_eq i₂ h₂, heq]
    have himg : BigK_ge.image (fun i => r i - i) ⊆ (Icc g₀ M).filter (fun g => 1 ≤ x g) := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      have hnlt : ¬ (i < N) := (mem_filter.mp hi).2
      have hi1 : 1 ≤ i := (mem_filter.mp (mem_filter.mp hi).1).2
      have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
      have hAct_m := (mem_filter.mp hBig_m).1
      have hUi := hAct_U i hAct_m
      have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
      have hh_le_N : h i ≤ N := by
        rcases mem_union.mp hAct_m with h1 | h2
        · exact (hnlt (mem_range.mp (mem_filter.mp h1).1)).elim
        · obtain ⟨k, hk, rfl⟩ := mem_image.mp h2
          have hkeq : h (invH k) = k := (hinvH k (mem_Icc.mp hk).1).2
          rw [hkeq]
          exact (mem_Icc.mp hk).2
      have hg_ge : g₀ ≤ r i - i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      have hg_le : r i - i ≤ M := by dsimp [h, U, J, C] at hUi hh_le_N ⊢; omega
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hg_ge, hg_le⟩, ?_⟩
      rw [hx_eq i hi]; exact hi1
    calc (∑ i ∈ BigK_ge,
            Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))))
        = ∑ i ∈ BigK_ge,
            Real.log (1 + ((x (r i - i) : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
              (((r i - i : ℕ) : ℝ) * (x (r i - i) : ℝ))) := by
          apply sum_congr rfl; intro i hi; rw [hx_eq i hi]
      _ = ∑ g ∈ BigK_ge.image (fun i => r i - i),
            Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) := by
          rw [sum_image hinj]
      _ ≤ ∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
            Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) :=
          sum_le_sum_of_subset_of_nonneg himg (fun g _ _ => hlog_nn _ _)
  have hBig_bd : (∑ i ∈ BigK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (1 / 500 : ℝ) * Real.log (M : ℝ) + 200 * (c : ℝ) ^ 2 := by
    rw [hBig_eq]
    have h1 : (∑ i ∈ BigK1, Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))) ≤
        (∑ i ∈ BigK1, Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
        (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) := by
      rw [← sum_add_distrib]; exact sum_le_sum hBig_pt
    have hsplit_log : (∑ i ∈ BigK1,
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) =
        (∑ i ∈ BigK_lt,
          Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
        (∑ i ∈ BigK_ge,
          Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) := by
      rw [hpart2, sum_union hdisj2]
    linarith [h1, hsplit_log, hlt_bd, hge_bd, hM_phi, hBig_tail]
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show M ≤ 2 * N by omega)
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    calc Real.log (M : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hM_le_2N
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
      _ ≤ Real.log (N : ℝ) + 1 := by linarith
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      K_small + (1 / 500 : ℝ) * Real.log (N : ℝ) + 200 * (c : ℝ) ^ 2 + 1 := by
    rw [hpart1, sum_union hdisj1]
    linarith [hSmall_bd, hBig_bd, hlogM_le]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have hlogN_big : 200 * (|K_tot| + 1) < Real.log (N : ℝ) := by
    have h1 : Real.exp (200 * (|K_tot| + 1)) < (N : ℝ) := by
      have hceil : ⌈Real.exp (200 * (|K_tot| + 1))⌉₊ + 1 ≤ N :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
      have hceilR : (⌈Real.exp (200 * (|K_tot| + 1))⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hceil
      linarith [Nat.le_ceil (Real.exp (200 * (|K_tot| + 1)))]
    rw [Real.lt_log_iff_exp_lt hN_pos]; exact h1
  have hK_le : K_tot ≤ |K_tot| := le_abs_self K_tot
  dsimp [K_tot] at hlogN_big hK_le ⊢
  linarith [hmain, hphi_tot, hmu_log, hlogN_big, hK_le, abs_nonneg K_tot]

end Sec_CesaroMain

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


section Sec_CutFluxCesaro

/-- Unconditional Cesàro-average logarithmic `Φ`-cost bound at any cut `c` where every column `< c`
is covered and the cut-`c` flux satisfies `|F_c(n) - q * n| ≤ K` (`1 ≤ q`), with no omitted-column assumption. -/
theorem cut_flux_log_cost_cesaro {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (K : ℕ) (q : ℤ) (hq : 1 ≤ q)
    (hF : ∀ n : ℕ,
      let J := (-c).toNat
      let C := c.toNat
      let U (i : ℕ) := i + J < r i + C
      let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
      let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
      |((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) - q * n| ≤ K) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let h (i : ℕ) := r i + C - (i + J)
    ∃ (invH : ℕ → ℕ) (K : ℝ) (H₀ : ℕ),
      (∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k) ∧
      ∀ (N : ℕ) (A : ℝ), H₀ ≤ N → 0 ≤ A →
        (∀ s : ℝ, u0 * (N : ℝ) ≤ s → s ≤ (N : ℝ) → Hsum U s - s ^ 2 / (2 * s2) ≤ (A / s2 + 2) * s) →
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
  let H₁ : ℕ := 2
  let z₀ : ℤ := - (K : ℤ)
  have hline : ∀ t : ℝ, (H₁ : ℝ) ≤ t →
      t + (z₀ : ℝ) ≤ Hsum U t - Hsum M t - Hsum Y t := by
    intro t ht
    have ht0 : 0 ≤ t := by dsimp [H₁] at ht; linarith
    let n := ⌊t⌋₊
    let θ := t - (n : ℝ)
    have hθ0 : 0 ≤ θ := by dsimp [θ, n]; linarith [Nat.floor_le ht0]
    have hθ1 : 0 ≤ 1 - θ := by dsimp [θ, n]; linarith [Nat.lt_floor_add_one t]
    have hnat (m : ℕ) : (m : ℝ) + (z₀ : ℝ) ≤ Hsum U (m : ℝ) - Hsum M (m : ℝ) - Hsum Y (m : ℝ) := by
      have hmZ := (abs_le.mp (hF m)).1
      have hmR : (q : ℝ) * (m : ℝ) - (K : ℝ) ≤
          (∑ i ∈ (range m).filter U, ((m - i : ℕ) : ℝ)) -
          (∑ i ∈ (range m).filter M, ((m - i : ℕ) : ℝ)) -
          (∑ i ∈ (range m).filter Y, ((m - i : ℕ) : ℝ)) := by
        have hcast : (- (K : ℤ) : ℝ) ≤
            (((∑ i ∈ (range m).filter U, ((m - i : ℕ) : ℤ)) -
              (∑ i ∈ (range m).filter M, ((m - i : ℕ) : ℤ)) -
              (∑ i ∈ (range m).filter Y, ((m - i : ℕ) : ℤ))) - q * m : ℤ) := by
          exact_mod_cast hmZ
        push_cast at hcast
        linarith
      rw [Hsum_natCast U m, Hsum_natCast M m, Hsum_natCast Y m]
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      dsimp [z₀]; push_cast; nlinarith
    have h1 := hnat n
    have h2 := hnat (n + 1)
    have hU := Hsum_linear_interp U ht0
    have hM := Hsum_linear_interp M ht0
    have hY := Hsum_linear_interp Y ht0
    have hm1 := mul_le_mul_of_nonneg_left h1 hθ1
    have hm2 := mul_le_mul_of_nonneg_left h2 hθ0
    have hcomb : (1 - θ) * ((n : ℝ) + (z₀ : ℝ)) +
        θ * (((n + 1 : ℕ) : ℝ) + (z₀ : ℝ)) = t + (z₀ : ℝ) := by
      dsimp [θ]; push_cast; ring
    have hrhs : Hsum U t - Hsum M t - Hsum Y t =
        (1 - θ) * (Hsum U (n : ℝ) - Hsum M (n : ℝ) - Hsum Y (n : ℝ)) +
        θ * (Hsum U ((n + 1 : ℕ) : ℝ) - Hsum M ((n + 1 : ℕ) : ℝ) - Hsum Y ((n + 1 : ℕ) : ℝ)) := by
      rw [hU, hM, hY]; ring
    linarith [hm1, hm2, hcomb, hrhs]
  let H₀ : ℕ := max H₁ 2
  have hH₀_ge1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (show 1 ≤ H₀ by dsimp [H₀]; omega)
  let K0 : ℝ := (1 / 2 : ℝ) * Real.log (H₀ : ℝ) + |((z₀ : ℝ))| + (2 * muLog + 2 * (H₀ : ℝ) + 4) +
    (if U 0 then 3 * (h 0 : ℝ) else 0) + 1
  refine ⟨invH, K0, H₀, hinvH, fun N A hN hA hD_ub => ?_⟩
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
    have hL : t + (z₀ : ℝ) ≤ Hsum U t - Hsum M t - Hsum Y t := hline t ht_H1
    have hFJ1 := (FJ_approx (mul_nonneg u0_pos.le ht0)).1
    have hFJ2 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht0) (by norm_num : (0 : ℝ) ≤ 2))).1
    have hsum_tri : (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) =
        (Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t) +
        (Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t) := by
      rw [sum_add_distrib, hCA, hCB]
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
      nlinarith [hL, hFJ1, hFJ2, hquad, hlin, ht0]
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
  have hD_bd := D_integral_tel_cesaro U (H₀ : ℝ) (N : ℝ) hH₀_ge1 hHN A hA hD_ub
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


/-- Unconditional refutation of any cut-`c` positive integer flux `|F_c(n) - q * n| ≤ K` (`1 ≤ q`)
(when all columns `< c` are covered) from pure Cesàro early bound and upper-slope-free two-sided `Φ`-energy. -/
theorem cut_flux_cesaro_phi_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (K : ℕ) (q : ℤ) (hq : 1 ≤ q)
    (hF : ∀ n : ℕ,
      let J := (-c).toNat
      let C := c.toNat
      let U (i : ℕ) := i + J < r i + C
      let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
      let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
      |((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) - q * n| ≤ K)
    (C_ces : ℝ) (hCces_nn : 0 ≤ C_ces)
    (hces : ∀ s : ℕ, 2 ≤ s →
      (∑ i ∈ (range s).filter (fun i => i < r i),
        max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
        (Real.log (s : ℝ) / s2 + C_ces) * (s : ℝ))
    (g₀ : ℕ) (x : ℕ → ℕ) (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (hphi_small : ∀ ε : ℝ, 0 < ε → ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
          (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
      (∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
        Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ)))) ≤
        ε * Real.log (M : ℝ)) :
    False := by
  let J := (-c).toNat
  let C := c.toNat
  let U (i : ℕ) := i + J < r i + C
  let h (i : ℕ) := r i + C - (i + J)
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  obtain ⟨invH, K0, H₀, hinvH, hmaster⟩ := cut_flux_log_cost_cesaro r hr c hleft K q hq hF
  have hinv_eq (i : ℕ) (hUi : U i) : invH (h i) = i :=
    hh_inj _ _ (hinvH (h i) (hh_pos i hUi)).1 hUi (hinvH (h i) (hh_pos i hUi)).2
  have hD_ub_all := D_upper_from_cesaro r hr c C_ces hCces_nn hces
  let K_ces : ℝ := s2 * (2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 4)
  have hKces_nn : 0 ≤ K_ces := by dsimp [K_ces]; have := s2_pos; positivity
  let K_cut : ℕ := max g₀ (20 * c.natAbs + 1) + c.natAbs + 1
  let K_small : ℝ := ∑ i ∈ (Icc 1 K_cut).image invH,
    if 1 ≤ i then Phi ((i : ℝ) / (s2 * (h i : ℝ))) else 0
  have hKsmall_nn : 0 ≤ K_small := by
    apply sum_nonneg; intro i _; split_ifs with hi
    · exact Phi_nonneg (div_pos (by exact_mod_cast hi) (mul_pos s2_pos (by
        have : 1 ≤ h i := by
          obtain ⟨k, hk, rfl⟩ := mem_image.mp ‹_›
          have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
          exact hh_pos _ (hinvH k hk1).1
        exact_mod_cast this)))
    · exact le_rfl
  let K_tot : ℝ := (muLog / s2) * K_ces + K_small + 200 * (c : ℝ) ^ 2 + 1 + K0
  let N_min : ℕ := max (max H₀ 10) (max (c.natAbs + 1) (⌈Real.exp (200 * (|K_tot| + 1))⌉₊ + 1))
  obtain ⟨M, hM_ge, hM_phi⟩ := hphi_small (1 / 500 : ℝ) (by norm_num) (N_min + c.natAbs)
  let N : ℕ := M - c.natAbs
  have hN_ge : N_min ≤ N := by dsimp [N]; omega
  have hN_H0 : H₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
  have hN_10 : 10 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
  have hN_c : c.natAbs + 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
  have hM_eq : M = N + c.natAbs := by
    dsimp [N]
    exact (Nat.sub_add_cancel (le_trans (Nat.le_add_left c.natAbs N_min) hM_ge)).symm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hA_nn : 0 ≤ Real.log (N : ℝ) + K_ces := add_nonneg hlogN_nn hKces_nn
  have hmain := hmaster N (Real.log (N : ℝ) + K_ces) hN_H0 hA_nn
    (fun s hs_lo hs_hi => hD_ub_all N s hN_10 hs_lo hs_hi)
  -- Bound the truncated `Φ`-sum over `Active = (range N).filter U ∪ (Icc 1 N).image invH`!
  let Active : Finset ℕ := (range N).filter U ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U i := by
    rcases mem_union.mp hi with h1 | h2
    · exact (mem_filter.mp h1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let SmallK := Active.filter (fun i => h i < K_cut)
  let BigK := Active.filter (fun i => K_cut ≤ h i)
  have hpart1 : Active = SmallK ∪ BigK := by
    ext i; simp only [SmallK, BigK, mem_filter, mem_union]
    by_cases hk : h i < K_cut
    · simp [hk]
    · simp [hk, show K_cut ≤ h i by omega]
  have hdisj1 : Disjoint SmallK BigK := by
    rw [disjoint_left]; intro i h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hSmall_bd : (∑ i ∈ SmallK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤ K_small := by
    have hsub : SmallK ⊆ (Icc 1 K_cut).image invH := by
      intro i hi
      have hUi := hAct_U i (mem_filter.mp hi).1
      have hhi1 := hh_pos i hUi
      have hhilt := (mem_filter.mp hi).2
      exact mem_image.mpr ⟨h i, mem_Icc.mpr ⟨hhi1, le_of_lt hhilt⟩, hinv_eq i hUi⟩
    calc (∑ i ∈ SmallK, if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0)
        ≤ ∑ i ∈ SmallK, (if 1 ≤ i then Phi ((i : ℝ) / (s2 * (h i : ℝ))) else 0) := by
          apply sum_le_sum; intro i hi; split_ifs with hi1
          · exact Phi_zcut_le_Phi hi1 (hh_pos i (hAct_U i (mem_filter.mp hi).1))
          · exact le_rfl
      _ ≤ K_small := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro i hi _; split_ifs with hi1
          · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
            exact Phi_nonneg (div_pos (by exact_mod_cast hi1)
              (mul_pos s2_pos (by exact_mod_cast hh_pos _ (hinvH k (mem_Icc.mp hk).1).1)))
          · exact le_rfl
  -- Bound `BigK`: split `BigK` into `BigK1 = {i ∈ BigK | 1 ≤ i}` then `i < N` vs `N ≤ i`!
  let BigK1 := BigK.filter (fun i => 1 ≤ i)
  have hBig_eq : (∑ i ∈ BigK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) =
      ∑ i ∈ BigK1, Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) :=
    (Finset.sum_filter (fun i => 1 ≤ i) _).symm
  have hBig_pt (i : ℕ) (hi : i ∈ BigK1) :
      Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) ≤
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))) +
          100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2 := by
    have hi1 : 1 ≤ i := (mem_filter.mp hi).2
    have hBig_m := (mem_filter.mp hi).1
    have hUi := hAct_U i (mem_filter.mp hBig_m).1
    have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
    have hhi_abs : 20 * c.natAbs ≤ h i := by dsimp [K_cut] at hK_le; omega
    have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
    have hg1 : 1 ≤ r i - i := by omega
    have hg_int : ((r i - i : ℕ) : ℤ) = ((h i : ℕ) : ℤ) - c := by
      dsimp [h, U, J, C] at hUi ⊢; omega
    exact (Phi_zcut_le_Phi hi1 (hh_pos i hUi)).trans (phi_shift_free_two_sided hi1 hg1 hhi_abs hg_int)
  have hBig_tail : (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) ≤ 200 * (c : ℝ) ^ 2 := by
    let Mh : ℕ := BigK1.sup h
    have himg : BigK1.image h ⊆ Icc 2 Mh := by
      intro k hk; obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      have hK_le : K_cut ≤ h i := (mem_filter.mp (mem_filter.mp hi).1).2
      have hge2 : 2 ≤ h i := by dsimp [K_cut] at hK_le; omega
      exact mem_Icc.mpr ⟨hge2, le_sup (f := h) hi⟩
    have hrew : (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) =
        100 * (c : ℝ) ^ 2 * ∑ k ∈ BigK1.image h, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [sum_image (fun i₁ h₁ i₂ h₂ heq =>
        hh_inj i₁ i₂ (hAct_U i₁ (mem_filter.mp (mem_filter.mp h₁).1).1)
          (hAct_U i₂ (mem_filter.mp (mem_filter.mp h₂).1).1) heq), mul_sum]
      apply sum_congr rfl; intro i _; ring
    rw [hrew]
    have hsub_le := sum_le_sum_of_subset_of_nonneg himg (fun k _ _ => div_nonneg zero_le_one (sq_nonneg (k : ℝ)))
    have h2 := sum_inv_sq_le Mh
    have hinv_nn : (0 : ℝ) ≤ 1 / ((max 1 Mh : ℕ) : ℝ) := by positivity
    nlinarith [sq_nonneg (c : ℝ), hsub_le, h2, hinv_nn]
  -- Split `BigK1` into `BigK_lt` (`i < N`) and `BigK_ge` (`N ≤ i`, hence `h i ≤ N`)!
  let BigK_lt := BigK1.filter (fun i => i < N)
  let BigK_ge := BigK1.filter (fun i => ¬ (i < N))
  have hpart2 : BigK1 = BigK_lt ∪ BigK_ge := by
    ext i; simp only [BigK_lt, BigK_ge, mem_filter, mem_union]; tauto
  have hdisj2 : Disjoint BigK_lt BigK_ge := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hlog_nn (g i : ℕ) : 0 ≤ Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) := by
    apply Real.log_nonneg; have : 0 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)) := by positivity
    linarith
  have hlt_bd : (∑ i ∈ BigK_lt,
      Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) ≤
      ∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))) := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hlog_nn _ _)
    intro i hi
    have hi_lt : i < N := (mem_filter.mp hi).2
    have hi1 : 1 ≤ i := (mem_filter.mp (mem_filter.mp hi).1).2
    have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
    have hUi := hAct_U i (mem_filter.mp hBig_m).1
    have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
    have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hi1, hilt_r⟩
  have hge_bd : (∑ i ∈ BigK_ge,
      Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) ≤
      ∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
        Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) := by
    have hx_eq (i : ℕ) (hi : i ∈ BigK_ge) : x (r i - i) = i := by
      have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
      have hUi := hAct_U i (mem_filter.mp hBig_m).1
      have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
      have hg_ge : g₀ ≤ r i - i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      have hV := hx (r i - i) hg_ge
      have ha_x : a ((x (r i - i) + (r i - i)) * (x (r i - i) + (r i - i)) + x (r i - i)) = v := by
        unfold V at hV
        have heq : (((x (r i - i) + (r i - i) : ℕ) : ℤ) ^ 2 + ((x (r i - i) + (r i - i) : ℕ) : ℤ) +
            -((r i - i : ℕ) : ℤ)).toNat =
            (x (r i - i) + (r i - i)) * (x (r i - i) + (r i - i)) + x (r i - i) := by
          rw [sq]; omega
        rwa [heq] at hV
      have hr_x : r (x (r i - i)) = x (r i - i) + (r i - i) :=
        actual_left_injective (hr (x (r i - i))).1 (by omega) ((hr (x (r i - i))).2.trans ha_x.symm)
      have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      exact projection_inj_Y r hr (x (r i - i)) i (Or.inl (by omega))
    have hinj : Set.InjOn (fun i => r i - i) ↑BigK_ge := by
      intro i₁ h₁ i₂ h₂ heq
      dsimp only at heq
      rw [← hx_eq i₁ h₁, ← hx_eq i₂ h₂, heq]
    have himg : BigK_ge.image (fun i => r i - i) ⊆ (Icc g₀ M).filter (fun g => 1 ≤ x g) := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      have hnlt : ¬ (i < N) := (mem_filter.mp hi).2
      have hi1 : 1 ≤ i := (mem_filter.mp (mem_filter.mp hi).1).2
      have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
      have hAct_m := (mem_filter.mp hBig_m).1
      have hUi := hAct_U i hAct_m
      have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
      have hh_le_N : h i ≤ N := by
        rcases mem_union.mp hAct_m with h1 | h2
        · exact (hnlt (mem_range.mp (mem_filter.mp h1).1)).elim
        · obtain ⟨k, hk, rfl⟩ := mem_image.mp h2
          have hkeq : h (invH k) = k := (hinvH k (mem_Icc.mp hk).1).2
          rw [hkeq]
          exact (mem_Icc.mp hk).2
      have hg_ge : g₀ ≤ r i - i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      have hg_le : r i - i ≤ M := by dsimp [h, U, J, C] at hUi hh_le_N ⊢; omega
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hg_ge, hg_le⟩, ?_⟩
      rw [hx_eq i hi]; exact hi1
    calc (∑ i ∈ BigK_ge,
            Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))))
        = ∑ i ∈ BigK_ge,
            Real.log (1 + ((x (r i - i) : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
              (((r i - i : ℕ) : ℝ) * (x (r i - i) : ℝ))) := by
          apply sum_congr rfl; intro i hi; rw [hx_eq i hi]
      _ = ∑ g ∈ BigK_ge.image (fun i => r i - i),
            Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) := by
          rw [sum_image hinj]
      _ ≤ ∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
            Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) :=
          sum_le_sum_of_subset_of_nonneg himg (fun g _ _ => hlog_nn _ _)
  have hBig_bd : (∑ i ∈ BigK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (1 / 500 : ℝ) * Real.log (M : ℝ) + 200 * (c : ℝ) ^ 2 := by
    rw [hBig_eq]
    have h1 : (∑ i ∈ BigK1, Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))) ≤
        (∑ i ∈ BigK1, Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
        (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) := by
      rw [← sum_add_distrib]; exact sum_le_sum hBig_pt
    have hsplit_log : (∑ i ∈ BigK1,
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) =
        (∑ i ∈ BigK_lt,
          Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
        (∑ i ∈ BigK_ge,
          Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) := by
      rw [hpart2, sum_union hdisj2]
    linarith [h1, hsplit_log, hlt_bd, hge_bd, hM_phi, hBig_tail]
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show M ≤ 2 * N by omega)
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    calc Real.log (M : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hM_le_2N
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
      _ ≤ Real.log (N : ℝ) + 1 := by linarith
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      K_small + (1 / 500 : ℝ) * Real.log (N : ℝ) + 200 * (c : ℝ) ^ 2 + 1 := by
    rw [hpart1, sum_union hdisj1]
    linarith [hSmall_bd, hBig_bd, hlogM_le]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have hlogN_big : 200 * (|K_tot| + 1) < Real.log (N : ℝ) := by
    have h1 : Real.exp (200 * (|K_tot| + 1)) < (N : ℝ) := by
      have hceil : ⌈Real.exp (200 * (|K_tot| + 1))⌉₊ + 1 ≤ N :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
      have hceilR : (⌈Real.exp (200 * (|K_tot| + 1))⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hceil
      linarith [Nat.le_ceil (Real.exp (200 * (|K_tot| + 1)))]
    rw [Real.lt_log_iff_exp_lt hN_pos]; exact h1
  have hK_le : K_tot ≤ |K_tot| := le_abs_self K_tot
  dsimp [K_tot] at hlogN_big hK_le ⊢
  linarith [hmain, hphi_tot, hmu_log, hlogN_big, hK_le, abs_nonneg K_tot]


private lemma exists_least_omission_of_omission (v : ℕ) {t₀ : ℤ}
    (hmiss : ¬ ∃ n : ℕ, |t₀| ≤ n ∧ V n t₀ = v) :
    ∃ c₀ : ℤ, (¬ ∃ n : ℕ, |c₀| ≤ n ∧ V n c₀ = v) ∧
      (∀ t : ℤ, t < c₀ → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) := by
  obtain ⟨c₁, c₂, hcov2⟩ := all_but_two_Y v
  by_cases h1 : ¬ ∃ n : ℕ, |c₁| ≤ n ∧ V n c₁ = v
  · by_cases h2 : ¬ ∃ n : ℕ, |c₂| ≤ n ∧ V n c₂ = v
    · rcases le_total c₁ c₂ with hle | hle
      · refine ⟨c₁, h1, fun t ht => hcov2 t ht.ne (lt_of_lt_of_le ht hle).ne⟩
      · refine ⟨c₂, h2, fun t ht => hcov2 t (lt_of_lt_of_le ht hle).ne ht.ne⟩
    · push Not at h2
      refine ⟨c₁, h1, fun t ht => ?_⟩
      by_cases htc2 : t = c₂
      · subst htc2; exact h2
      · exact hcov2 t ht.ne htc2
  · push Not at h1
    by_cases h2 : ¬ ∃ n : ℕ, |c₂| ≤ n ∧ V n c₂ = v
    · refine ⟨c₂, h2, fun t ht => ?_⟩
      by_cases htc1 : t = c₁
      · subst htc1; exact h1
      · exact hcov2 t htc1 ht.ne
    · push Not at h2
      exfalso
      by_cases ht1 : t₀ = c₁
      · subst ht1; exact hmiss h1
      · by_cases ht2 : t₀ = c₂
        · subst ht2; exact hmiss h2
        · exact hmiss (hcov2 t₀ ht1 ht2)

end Sec_CutFluxCesaro

section Sec_R4H1Unified

/-- Hypothesis 1 (Pure Cesàro-Average Early Bound for `v ≥ 2` — Zero Pointwise Bound):
For every `v ≥ 2` whose smaller values `w < v` cover every column and every ray-row function `r`
for `v`, there exists `C : ℝ` such that for all `s ≥ 2`,
`∑_{i < s, i < r i} max 0 (√2 (r i - i) - i) ≤ (log s / √2 + C) * s`. -/
def H1 : Prop :=
  ∀ v : ℕ, 2 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
  ∃ C : ℝ, ∀ s : ℕ, 2 ≤ s →
    (∑ i ∈ (range s).filter (fun i => i < r i),
      max 0 (Real.sqrt 2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
      (Real.log (s : ℝ) / Real.sqrt 2 + C) * (s : ℝ)

/-- Hypothesis 2 (Constant-Free, Shift-Free, Upper-Slope-Free Two-Sided `Φ`-Energy for `v ≥ 2`):
For every `v ≥ 2` whose smaller values cover every column, every ray-row function `r` for `v`,
every `g₀ : ℕ` and negative-column position sequence `x` with `V (x g + g) (-g) = v` for `g ≥ g₀`,
and every `ε > 0`, arbitrarily large scales `M` satisfy
`(∑_{i < M, 1 ≤ i < r i} log(1 + (i - √2 (r i - i))² / ((r i - i) * i))) +
 (∑_{g ∈ Icc g₀ M, 1 ≤ x g} log(1 + (x g - √2 g)² / (g * x g))) ≤ ε * log M`. -/
def H2 : Prop :=
  ∀ v : ℕ, 2 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
  ∀ g₀ : ℕ, ∀ x : ℕ → ℕ, (∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v) →
  ∀ ε : ℝ, 0 < ε → ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
    (∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
      Real.log (1 + ((i : ℝ) - Real.sqrt 2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
        (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
    (∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
      Real.log (1 + ((x g : ℝ) - Real.sqrt 2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ)))) ≤
      ε * Real.log (M : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1_H2_R4.H1 := by
  intro h₁ h₂ v hv2 ih c _e _hce r hr
  dsimp only
  rintro ⟨_H, K, _s, q, _hd, hq, _, _, _, _, _, _, _, _, _, _, _, _, hF, _⟩
  obtain ⟨C_raw, hces_raw⟩ := h₁ v hv2 ih r hr
  let C_ces : ℝ := max 0 C_raw
  have hCces_nn : 0 ≤ C_ces := le_max_left 0 C_raw
  have hces (s : ℕ) (hs : 2 ≤ s) :
      (∑ i ∈ (range s).filter (fun i => i < r i),
        max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
        (Real.log (s : ℝ) / s2 + C_ces) * (s : ℝ) := by
    have h1 := hces_raw s hs
    have h2 : C_raw ≤ C_ces := le_max_right 0 C_raw
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    dsimp [s2]; nlinarith
  by_cases hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v
  · let g₀ : ℕ := (-c).toNat + 1
    have hx_ex (g : ℕ) : ∃ x : ℕ, g₀ ≤ g → V (x + g) (-(g : ℤ)) = v := by
      by_cases hg : g₀ ≤ g
      · have hlt_c : -(g : ℤ) < c := by dsimp [g₀] at hg; omega
        obtain ⟨n, hle, hV⟩ := hleft (-(g : ℤ)) hlt_c
        have hg_le_n : g ≤ n := by have habs := abs_le.mp hle; omega
        refine ⟨n - g, fun _ => ?_⟩
        rwa [Nat.sub_add_cancel hg_le_n]
      · exact ⟨0, fun h => False.elim (hg h)⟩
    choose x hx using hx_ex
    exact cut_flux_cesaro_phi_refuted r hr c hleft K q hq hF C_ces hCces_nn hces g₀ x hx
      (h₂ v hv2 ih r hr g₀ x hx)
  · push Not at hleft
    obtain ⟨t₀, _ht0, hmiss⟩ := hleft
    obtain ⟨c₀, mc₀, hleft₀⟩ := exists_least_omission_of_omission v (fun ⟨n, hn, hV⟩ => hmiss n hn hV)
    let g₀ : ℕ := (-c₀).toNat + 1
    have hx_ex (g : ℕ) : ∃ x : ℕ, g₀ ≤ g → V (x + g) (-(g : ℤ)) = v := by
      by_cases hg : g₀ ≤ g
      · have hlt_c : -(g : ℤ) < c₀ := by dsimp [g₀] at hg; omega
        obtain ⟨n, hle, hV⟩ := hleft₀ (-(g : ℤ)) hlt_c
        have hg_le_n : g ≤ n := by have habs := abs_le.mp hle; omega
        refine ⟨n - g, fun _ => ?_⟩
        rwa [Nat.sub_add_cancel hg_le_n]
      · exact ⟨0, fun h => False.elim (hg h)⟩
    choose x hx using hx_ex
    exact least_omission_cesaro_phi_refuted r hr c₀ mc₀ hleft₀ C_ces hCces_nn hces g₀ x hx
      (h₂ v hv2 ih r hr g₀ x hx)

end Sec_R4H1Unified

end OMA.R_oeis_a286297_R1_H2_R1_H2_R4_H1_R1
