import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H3

open OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2
open scoped ContDiff

noncomputable section

private def bump (a b c d t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a)) * Real.smoothTransition ((d - t) / (d - c))

private def Smax (M : ℕ) : ℝ := 20 * (M : ℝ) + 6
private def hSlope (M : ℕ) : ℝ := 4 * ((M : ℝ) + 2)
private def sOfU (M : ℕ) (u : ℝ) : ℝ := (Smax M / 2) * (u + 1)
private def tj {M : ℕ} (j : Fin M) (s : ℝ) : ℝ := s - (20 * (j.val : ℝ) + 2)

private def zp {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : ℝ :=
  hSlope M * (20 * (((c j).1.val : ℕ) : ℝ) + 2) + 4 * ((j.val : ℝ) + 1)

private def sw {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : ℝ :=
  if (c j).2 then 1 else -1

private def termX {M : ℕ} (j : Fin M) (s : ℝ) : ℝ :=
  8 * ((j.val : ℝ) + 1) *
      (bump 2 (7/2) (17/2) (46/5) (tj j s) + bump (54/5) (23/2) (33/2) 18 (tj j s)) +
    2 * bump (18/5) (39/10) (33/5) (71/10) (tj j s) +
    2 * bump (129/10) (67/5) (161/10) (82/5) (tj j s)

private def termZ {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ) : ℝ :=
  (zp c j - hSlope M * s) * bump (73/10) (41/5) (59/5) (127/10) (tj j s)

private def termW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ) : ℝ :=
  (10 * sw c j) * (tj j s - 10) * bump 4 (13/2) (27/2) 16 (tj j s)

private def termRSub {M : ℕ} (j : Fin M) (s : ℝ) : ℝ :=
  (9 / 10 : ℝ) * bump 2 (7/2) (33/2) 18 (tj j s)

private def xS (M : ℕ) (s : ℝ) : ℝ := ∑ j : Fin M, termX j s
private def zS {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (s : ℝ) : ℝ :=
  hSlope M * s + ∑ j : Fin M, termZ c j s
private def wS {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (s : ℝ) : ℝ := ∑ j : Fin M, termW c j s
private def rS (M : ℕ) (s : ℝ) : ℝ := 1 - ∑ j : Fin M, termRSub j s

private def scaleU (M : ℕ) (u : ℝ) : ℝ :=
  1 + (1 / Real.sqrt (1 - u ^ 2) - 1) *
    bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)

private def profX (M : ℕ) (u : ℝ) : ℝ := xS M (sOfU M u)
private def profY (_ : ℕ) (_ : ℝ) : ℝ := 0
private def profZ {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (u : ℝ) : ℝ := zS c (sOfU M u)
private def profW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (u : ℝ) : ℝ := wS c (sOfU M u)
private def profR (M : ℕ) (u : ℝ) : ℝ := rS M (sOfU M u) * scaleU M u

private lemma bump_contDiff (a b c d : ℝ) : ContDiff ℝ ∞ (bump a b c d) := by
  unfold bump
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (t - a) / (b - a)) :=
    (contDiff_id.sub contDiff_const).div_const (b - a)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => (d - t) / (d - c)) :=
    (contDiff_const.sub contDiff_id).div_const (d - c)
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

private lemma bump_nonneg (a b c d t : ℝ) : 0 ≤ bump a b c d t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bump_le_one (a b c d t : ℝ) : bump a b c d t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

private lemma bump_eq_zero_of_le {a b c d t : ℝ} (hab : a < b) (ht : t ≤ a) :
    bump a b c d t = 0 := by
  unfold bump
  have h1 : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private lemma bump_eq_zero_of_ge {a b c d t : ℝ} (hcd : c < d) (ht : d ≤ t) :
    bump a b c d t = 0 := by
  unfold bump
  have h2 : (d - t) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

private lemma bump_eq_one {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (hbt : b ≤ t) (htc : t ≤ c) :
    bump a b c d t = 1 := by
  unfold bump
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  have h2 : 1 ≤ (d - t) / (d - c) := (one_le_div (by linarith)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma bump_pos {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (hat : a < t) (htd : t < d) :
    0 < bump a b c d t := by
  unfold bump
  have h1 : 0 < (t - a) / (b - a) := div_pos (by linarith) (by linarith)
  have h2 : 0 < (d - t) / (d - c) := div_pos (by linarith) (by linarith)
  exact mul_pos (Real.smoothTransition.pos_of_pos h1) (Real.smoothTransition.pos_of_pos h2)

private lemma sw_ne_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : sw c j ≠ 0 := by
  unfold sw; split_ifs <;> norm_num

private lemma abs_sw {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) : |sw c j| = 1 := by
  unfold sw; split_ifs <;> norm_num

private lemma sum_eq_single_of_window {M : ℕ} {s : ℝ} (f : Fin M → ℝ)
    (hzero : ∀ k : Fin M, tj k s ≤ 2 ∨ 18 ≤ tj k s → f k = 0)
    (j : Fin M) (hlo : 0 ≤ tj j s) (hhi : tj j s ≤ 20) :
    ∑ k : Fin M, f k = f j := by
  apply Finset.sum_eq_single j
  · intro k _ hkj
    apply hzero k
    have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      have h1 : (1 : ℝ) ≤ (j.val : ℝ) - (k.val : ℝ) := by
        have : k.val + 1 ≤ j.val := hlt
        have : ((k.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast this
        linarith
      unfold tj at hlo ⊢
      nlinarith
    · left
      have h1 : (1 : ℝ) ≤ (k.val : ℝ) - (j.val : ℝ) := by
        have : j.val + 1 ≤ k.val := hgt
        have : ((j.val : ℝ) + 1) ≤ (k.val : ℝ) := by exact_mod_cast this
        linarith
      unfold tj at hhi ⊢
      nlinarith
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma exists_window_or_outside {M : ℕ} (s : ℝ) :
    (∀ k : Fin M, tj k s ≤ 2 ∨ 18 ≤ tj k s) ∨ (∃ j : Fin M, 2 < tj j s ∧ tj j s < 18) := by
  by_cases h : ∃ j : Fin M, 2 < tj j s ∧ tj j s < 18
  · exact Or.inr h
  · left
    intro k
    by_contra hnk
    exact h ⟨k, lt_of_not_ge fun h1 => hnk (Or.inl h1), lt_of_not_ge fun h2 => hnk (Or.inr h2)⟩

private lemma termX_zero {M : ℕ} (k : Fin M) (s : ℝ) (h : tj k s ≤ 2 ∨ 18 ≤ tj k s) : termX k s = 0 := by
  unfold termX
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle,
        bump_eq_zero_of_le (by norm_num) (by linarith),
        bump_eq_zero_of_le (by norm_num) (by linarith),
        bump_eq_zero_of_le (by norm_num) (by linarith)]
    ring
  · rw [bump_eq_zero_of_ge (by norm_num) (by linarith),
        bump_eq_zero_of_ge (by norm_num) hge,
        bump_eq_zero_of_ge (by norm_num) (by linarith),
        bump_eq_zero_of_ge (by norm_num) (by linarith)]
    ring

private lemma termZ_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (k : Fin M) (s : ℝ)
    (h : tj k s ≤ 73/10 ∨ 127/10 ≤ tj k s) : termZ c k s = 0 := by
  unfold termZ
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle, mul_zero]
  · rw [bump_eq_zero_of_ge (by norm_num) hge, mul_zero]

private lemma termW_zero {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (k : Fin M) (s : ℝ)
    (h : tj k s ≤ 4 ∨ 16 ≤ tj k s) : termW c k s = 0 := by
  unfold termW
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle, mul_zero]
  · rw [bump_eq_zero_of_ge (by norm_num) hge, mul_zero]

private lemma termRSub_zero {M : ℕ} (k : Fin M) (s : ℝ) (h : tj k s ≤ 2 ∨ 18 ≤ tj k s) :
    termRSub k s = 0 := by
  unfold termRSub
  rcases h with hle | hge
  · rw [bump_eq_zero_of_le (by norm_num) hle, mul_zero]
  · rw [bump_eq_zero_of_ge (by norm_num) hge, mul_zero]

private lemma xS_eq_termX {M : ℕ} (j : Fin M) (s : ℝ) (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    xS M s = termX j s :=
  sum_eq_single_of_window (fun k => termX k s) (fun k hk => termX_zero k s hk) j h0 h20

private lemma zS_eq_single {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ)
    (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    zS c s = hSlope M * s + termZ c j s := by
  unfold zS
  congr 1
  exact sum_eq_single_of_window (fun k => termZ c k s)
    (fun k hk => termZ_zero c k s (hk.imp (fun h => by linarith) (fun h => by linarith))) j h0 h20

private lemma wS_eq_termW {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) (j : Fin M) (s : ℝ)
    (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    wS c s = termW c j s :=
  sum_eq_single_of_window (fun k => termW c k s)
    (fun k hk => termW_zero c k s (hk.imp (fun h => by linarith) (fun h => by linarith))) j h0 h20

private lemma rS_eq_single {M : ℕ} (j : Fin M) (s : ℝ) (h0 : 0 ≤ tj j s) (h20 : tj j s ≤ 20) :
    rS M s = 1 - termRSub j s := by
  unfold rS
  congr 1
  exact sum_eq_single_of_window (fun k => termRSub k s) (fun k hk => termRSub_zero k s hk) j h0 h20

private lemma rS_bounds (M : ℕ) (s : ℝ) : 1 / 10 ≤ rS M s ∧ rS M s ≤ 1 := by
  rcases exists_window_or_outside (M := M) s with hout | ⟨j, hj1, hj2⟩
  · have hsum : ∑ k : Fin M, termRSub k s = 0 :=
      Finset.sum_eq_zero fun k _ => termRSub_zero k s (hout k)
    unfold rS; rw [hsum]; constructor <;> norm_num
  · rw [rS_eq_single j s (by linarith) (by linarith)]
    unfold termRSub
    have hb0 := bump_nonneg 2 (7/2) (33/2) 18 (tj j s)
    have hb1 := bump_le_one 2 (7/2) (33/2) 18 (tj j s)
    constructor <;> linarith

private lemma scaleU_ge_one (M : ℕ) (hM : 4 ≤ M) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    1 ≤ scaleU M u := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  unfold scaleU
  set b := bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)
  by_cases hend : u = -1 ∨ u = 1
  · rcases hend with rfl | rfl
    · have hs0 : sOfU M (-1) = 0 := by unfold sOfU; ring
      have hb0 : b = 0 := by
        dsimp only [b]; rw [hs0]; exact bump_eq_zero_of_le (by norm_num) (by norm_num)
      rw [hb0, mul_zero, add_zero]
    · have hs1 : sOfU M 1 = Smax M := by unfold sOfU; ring
      have hb0 : b = 0 := by
        dsimp only [b]; rw [hs1]; exact bump_eq_zero_of_ge (by linarith) (by linarith)
      rw [hb0, mul_zero, add_zero]
  · have hlt1 : -1 < u := lt_of_le_of_ne hu.1 (fun h => hend (Or.inl h.symm))
    have hlt2 : u < 1 := lt_of_le_of_ne hu.2 (fun h => hend (Or.inr h))
    have h1 : 0 < 1 - u ^ 2 := by nlinarith
    have h2 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1
    have hsq_le : Real.sqrt (1 - u ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - u ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h2
        _ = 1 := Real.sqrt_one
    have hinv : 1 ≤ 1 / Real.sqrt (1 - u ^ 2) := (one_le_div hsq_pos).mpr hsq_le
    have hb_nn : 0 ≤ b := bump_nonneg _ _ _ _ _
    nlinarith

private lemma rho_le_rS (M : ℕ) {u : ℝ} (_hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    profR M u * Real.sqrt (1 - u ^ 2) ≤ rS M (sOfU M u) := by
  unfold profR scaleU
  set b := bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)
  set sq := Real.sqrt (1 - u ^ 2)
  have hr_nn : 0 ≤ rS M (sOfU M u) := by linarith [(rS_bounds M (sOfU M u)).1]
  by_cases hsq0 : sq = 0
  · rw [hsq0, mul_zero]; exact hr_nn
  · have hsq_pos : 0 < sq := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsq0)
    have hsq_le : sq ≤ 1 := by
      calc Real.sqrt (1 - u ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
        _ = 1 := Real.sqrt_one
    have hb_le : b ≤ 1 := bump_le_one _ _ _ _ _
    have hcalc : (1 + (1 / sq - 1) * b) * sq = sq + (1 - sq) * b := by
      field_simp [hsq0]
    have hle1 : (1 + (1 / sq - 1) * b) * sq ≤ 1 := by
      rw [hcalc]; nlinarith
    calc rS M (sOfU M u) * (1 + (1 / sq - 1) * b) * sq
        = rS M (sOfU M u) * ((1 + (1 / sq - 1) * b) * sq) := by ring
      _ ≤ rS M (sOfU M u) * 1 := mul_le_mul_of_nonneg_left hle1 hr_nn
      _ = rS M (sOfU M u) := mul_one _

private lemma rho_eq_rS_of_mid (M : ℕ) (hM : 4 ≤ M) {u : ℝ}
    (hs1 : 3 / 2 ≤ sOfU M u) (hs2 : sOfU M u ≤ Smax M - 3 / 2) :
    profR M u * Real.sqrt (1 - u ^ 2) = rS M (sOfU M u) := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hu1 : -1 < u := by
    unfold sOfU at hs1
    by_contra hle
    have hle' : u ≤ -1 := le_of_not_gt hle
    have : (Smax M / 2) * (u + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hS]) (by linarith only [hle'])
    linarith only [hs1, this]
  have hu2 : u < 1 := by
    unfold sOfU at hs2
    by_contra hge
    have hge' : 1 ≤ u := le_of_not_gt hge
    have : Smax M ≤ (Smax M / 2) * (u + 1) := by nlinarith only [hS, hge']
    linarith only [hs2, this]
  have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith only [hu1, hu2])
  unfold profR scaleU
  rw [bump_eq_one (by norm_num) (by linarith only [hS]) hs1 hs2, mul_one, add_sub_cancel]
  field_simp [ne_of_gt hsq_pos]

private lemma scaleU_contDiff (M : ℕ) (hM : 4 ≤ M) : ContDiff ℝ ∞ (scaleU M) := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hs_cd : ContDiff ℝ ∞ (sOfU M) :=
    contDiff_const.mul (contDiff_id.add contDiff_const)
  have hb_cd : ContDiff ℝ ∞ (fun u => bump (1/2) (3/2) (Smax M - 3/2) (Smax M - 1/2) (sOfU M u)) :=
    (bump_contDiff _ _ _ _).comp hs_cd
  rw [contDiff_iff_contDiffAt]
  intro u₀
  by_cases hmid : |u₀| < 1 - 1 / (2 * Smax M)
  · have hpos_eps : 0 < 1 / (2 * Smax M) := by positivity
    have hu_lt1 : |u₀| < 1 := lt_trans hmid (by linarith only [hpos_eps])
    have hbounds1 := abs_lt.mp hu_lt1
    have h1_pos : 0 < 1 - u₀ ^ 2 := by nlinarith only [hbounds1.1, hbounds1.2]
    have h1 : 1 - u₀ ^ 2 ≠ 0 := ne_of_gt h1_pos
    have hpoly : ContDiffAt ℝ ∞ (fun u : ℝ => 1 - u ^ 2) u₀ :=
      contDiffAt_const.sub (contDiffAt_id.pow 2)
    have hsqrt : ContDiffAt ℝ ∞ (fun u : ℝ => Real.sqrt (1 - u ^ 2)) u₀ :=
      (Real.contDiffAt_sqrt h1).comp u₀ hpoly
    have hsqrt_ne : Real.sqrt (1 - u₀ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1_pos)
    have hinv : ContDiffAt ℝ ∞ (fun u : ℝ => 1 / Real.sqrt (1 - u ^ 2) - 1) u₀ :=
      (contDiffAt_const.div hsqrt hsqrt_ne).sub contDiffAt_const
    exact contDiffAt_const.add (hinv.mul hb_cd.contDiffAt)
  · have hmid' : 1 - 1 / (2 * Smax M) ≤ |u₀| := le_of_not_gt hmid
    have h_ev : (fun _ : ℝ => (1 : ℝ)) =ᶠ[nhds u₀] scaleU M := by
      rcases le_or_gt (1 - 1 / (2 * Smax M)) u₀ with hhi | hlo
      · have hopen : IsOpen {u : ℝ | 1 - 1 / Smax M < u} := isOpen_lt continuous_const continuous_id
        have hu₀_in : u₀ ∈ {u : ℝ | 1 - 1 / Smax M < u} := by
          change 1 - 1 / Smax M < u₀
          have : 1 / (2 * Smax M) < 1 / Smax M :=
            div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
          linarith
        filter_upwards [hopen.mem_nhds hu₀_in] with u hu
        change 1 - 1 / Smax M < u at hu
        have hge : Smax M - 1 / 2 ≤ sOfU M u := by
          unfold sOfU
          have hmul : (Smax M / 2) * (2 - 1 / Smax M) < (Smax M / 2) * (u + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by linarith)
          have hsimp : (Smax M / 2) * (2 - 1 / Smax M) = Smax M - 1 / 2 := by
            field_simp [show Smax M ≠ 0 by linarith]
          linarith
        change (1 : ℝ) = 1 + (1 / Real.sqrt (1 - u ^ 2) - 1) *
          bump (1 / 2) (3 / 2) (Smax M - 3 / 2) (Smax M - 1 / 2) (sOfU M u)
        rw [bump_eq_zero_of_ge (by linarith) hge, mul_zero, add_zero]
      · have hle : u₀ ≤ -(1 - 1 / (2 * Smax M)) := by
          rcases abs_cases u₀ with ⟨hueq, _⟩ | ⟨hueq, _⟩ <;> linarith only [hmid', hlo, hueq]
        have hopen : IsOpen {u : ℝ | u < -1 + 1 / Smax M} := isOpen_lt continuous_id continuous_const
        have hu₀_in : u₀ ∈ {u : ℝ | u < -1 + 1 / Smax M} := by
          change u₀ < -1 + 1 / Smax M
          have : 1 / (2 * Smax M) < 1 / Smax M :=
            div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
          linarith
        filter_upwards [hopen.mem_nhds hu₀_in] with u hu
        change u < -1 + 1 / Smax M at hu
        have hle' : sOfU M u ≤ 1 / 2 := by
          unfold sOfU
          have hmul : (Smax M / 2) * (u + 1) < (Smax M / 2) * (1 / Smax M) :=
            mul_lt_mul_of_pos_left (by linarith) (by linarith)
          have hsimp : (Smax M / 2) * (1 / Smax M) = 1 / 2 := by
            field_simp [show Smax M ≠ 0 by linarith]
          linarith
        change (1 : ℝ) = 1 + (1 / Real.sqrt (1 - u ^ 2) - 1) *
          bump (1 / 2) (3 / 2) (Smax M - 3 / 2) (Smax M - 1 / 2) (sOfU M u)
        rw [bump_eq_zero_of_le (by norm_num) hle', mul_zero, add_zero]
    exact contDiffAt_const.congr_of_eventuallyEq h_ev.symm

private lemma prof_contDiff (M : ℕ) (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool) :
    ContDiff ℝ ∞ (profX M) ∧ ContDiff ℝ ∞ (profY M) ∧ ContDiff ℝ ∞ (profZ c) ∧
      ContDiff ℝ ∞ (profW c) ∧ ContDiff ℝ ∞ (profR M) := by
  have hs : ContDiff ℝ ∞ (sOfU M) := contDiff_const.mul (contDiff_id.add contDiff_const)
  have htj : ∀ j : Fin M, ContDiff ℝ ∞ (fun u => tj j (sOfU M u)) :=
    fun j => hs.sub contDiff_const
  refine ⟨?_, contDiff_const, ?_, ?_, ?_⟩
  · unfold profX xS termX
    apply ContDiff.sum; intro j _
    exact ((contDiff_const.mul (((bump_contDiff _ _ _ _).comp (htj j)).add
      ((bump_contDiff _ _ _ _).comp (htj j)))).add
      (contDiff_const.mul ((bump_contDiff _ _ _ _).comp (htj j)))).add
      (contDiff_const.mul ((bump_contDiff _ _ _ _).comp (htj j)))
  · unfold profZ zS termZ
    refine (contDiff_const.mul hs).add (ContDiff.sum fun j _ => ?_)
    exact (contDiff_const.sub (contDiff_const.mul hs)).mul ((bump_contDiff _ _ _ _).comp (htj j))
  · unfold profW wS termW
    apply ContDiff.sum; intro j _
    exact (contDiff_const.mul ((htj j).sub contDiff_const)).mul ((bump_contDiff _ _ _ _).comp (htj j))
  · unfold profR rS termRSub
    refine (contDiff_const.sub (ContDiff.sum fun j _ => ?_)).mul (scaleU_contDiff M hM)
    exact contDiff_const.mul ((bump_contDiff _ _ _ _).comp (htj j))

private lemma profR_pos (M : ℕ) (hM : 4 ≤ M) (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 < profR M u := by
  unfold profR
  have hr := (rS_bounds M (sOfU M u)).1
  have hs := scaleU_ge_one M hM hu
  nlinarith

private lemma deriv_profZ_or_profW (M : ℕ) (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (u₀ : ℝ) (_ : u₀ ∈ Set.Icc (-1 : ℝ) 1) :
    deriv (profZ c) u₀ ≠ 0 ∨ deriv (profW c) u₀ ≠ 0 := by
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hH : (24 : ℝ) ≤ hSlope M := by
    unfold hSlope
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  by_cases hw : ∃ j : Fin M, 13 / 2 < tj j (sOfU M u₀) ∧ tj j (sOfU M u₀) < 27 / 2
  · right
    rcases hw with ⟨j, hj1, hj2⟩
    let U : Set ℝ := {u | 13 / 2 < tj j (sOfU M u) ∧ tj j (sOfU M u) < 27 / 2}
    have hct : Continuous (fun u => tj j (sOfU M u)) := by
      unfold tj sOfU; continuity
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const hct).inter (isOpen_lt hct continuous_const)
    let cW : ℝ := (Smax M / 2) - (20 * (j.val : ℝ) + 12)
    let linW : ℝ → ℝ := fun u => (10 * sw c j) * ((Smax M / 2) * u + cW)
    have hev : profW c =ᶠ[nhds u₀] linW := by
      filter_upwards [hUopen.mem_nhds ⟨hj1, hj2⟩] with u ⟨hu1, hu2⟩
      change wS c (sOfU M u) = linW u
      rw [wS_eq_termW c j (sOfU M u) (by linarith) (by linarith)]
      unfold termW
      rw [bump_eq_one (by norm_num) (by norm_num) (le_of_lt hu1) (le_of_lt hu2), mul_one]
      dsimp only [linW, cW]; unfold tj sOfU; ring
    have hder_lin : HasDerivAt linW ((10 * sw c j) * (Smax M / 2)) u₀ := by
      dsimp only [linW]
      have h1 : HasDerivAt (fun u : ℝ => (Smax M / 2) * u + cW) (Smax M / 2) u₀ := by
        simpa using ((hasDerivAt_id u₀).const_mul (Smax M / 2)).add_const cW
      simpa [mul_assoc] using h1.const_mul (10 * sw c j)
    have hder : HasDerivAt (profW c) ((10 * sw c j) * (Smax M / 2)) u₀ :=
      hder_lin.congr_of_eventuallyEq hev
    rw [hder.deriv]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sw_ne_zero c j)) (by linarith)
  · left
    let U : Set ℝ := ⋂ j : Fin M, {u | tj j (sOfU M u) < 73 / 10 ∨ 127 / 10 < tj j (sOfU M u)}
    have hUopen : IsOpen U := by
      apply isOpen_iInter_of_finite; intro j
      have hct : Continuous (fun u => tj j (sOfU M u)) := by unfold tj sOfU; continuity
      exact (isOpen_lt hct continuous_const).union (isOpen_lt continuous_const hct)
    have hu₀U : u₀ ∈ U := by
      rw [Set.mem_iInter]; intro j
      change tj j (sOfU M u₀) < 73 / 10 ∨ 127 / 10 < tj j (sOfU M u₀)
      by_contra hnj
      apply hw
      exact ⟨j, by linarith [not_or.mp hnj], by linarith [not_or.mp hnj]⟩
    let cZ : ℝ := hSlope M * (Smax M / 2)
    let linZ : ℝ → ℝ := fun u => cZ * u + cZ
    have hev : profZ c =ᶠ[nhds u₀] linZ := by
      filter_upwards [hUopen.mem_nhds hu₀U] with u hu
      rw [Set.mem_iInter] at hu
      change hSlope M * sOfU M u + ∑ j : Fin M, termZ c j (sOfU M u) = linZ u
      have hsum : ∑ j : Fin M, termZ c j (sOfU M u) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        apply termZ_zero
        rcases hu j with h1 | h2
        · exact Or.inl (le_of_lt h1)
        · exact Or.inr (le_of_lt h2)
      rw [hsum, add_zero]
      dsimp only [linZ, cZ]; unfold sOfU; ring
    have hder_lin : HasDerivAt linZ cZ u₀ := by
      dsimp only [linZ]
      simpa using ((hasDerivAt_id u₀).const_mul cZ).add_const cZ
    have hder : HasDerivAt (profZ c) cZ u₀ :=
      hder_lin.congr_of_eventuallyEq hev
    rw [hder.deriv]
    dsimp only [cZ]; positivity

private lemma zp_injective {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : Function.Injective (zp c) := by
  intro j₁ j₂ heq
  unfold zp at heq
  have hH : 4 * ((M : ℝ) + 2) = hSlope M := rfl
  have hj1_lt : 4 * ((j₁.val : ℝ) + 1) < hSlope M := by
    have : (j₁.val : ℝ) < (M : ℝ) := by exact_mod_cast j₁.isLt
    linarith
  have hj2_lt : 4 * ((j₂.val : ℝ) + 1) < hSlope M := by
    have : (j₂.val : ℝ) < (M : ℝ) := by exact_mod_cast j₂.isLt
    linarith
  have hv_eq : (c j₁).1.val = (c j₂).1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (((c j₁).1.val : ℕ) : ℝ) + 1 ≤ (((c j₂).1.val : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      nlinarith
    · have h1 : (((c j₂).1.val : ℕ) : ℝ) + 1 ≤ (((c j₁).1.val : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hgt)
      nlinarith
  rw [hv_eq] at heq
  have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hval)

private lemma wS_ne_zero_window {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) {s : ℝ} (hw : wS c s ≠ 0) :
    ∃ j : Fin M, 4 < tj j s ∧ tj j s < 16 ∧ tj j s ≠ 10 := by
  by_contra hall
  apply hw
  unfold wS
  apply Finset.sum_eq_zero; intro j _
  by_cases h416 : 4 < tj j s ∧ tj j s < 16
  · have h10 : tj j s = 10 := by
      by_contra hne
      exact hall ⟨j, h416.1, h416.2, hne⟩
    unfold termW; rw [h10]; ring
  · apply termW_zero
    by_contra hnot
    exact h416 ⟨lt_of_not_ge fun h1 => hnot (Or.inl h1), lt_of_not_ge fun h2 => hnot (Or.inr h2)⟩

private lemma wS_eq_zero_cases {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) {s : ℝ} (hw : wS c s = 0) :
    (∀ j : Fin M, tj j s ≤ 4 ∨ 16 ≤ tj j s) ∨ (∃ j : Fin M, tj j s = 10) := by
  by_cases hex : ∃ j : Fin M, 4 < tj j s ∧ tj j s < 16
  · right
    rcases hex with ⟨j, hj1, hj2⟩
    refine ⟨j, ?_⟩
    rw [wS_eq_termW c j s (by linarith) (by linarith)] at hw
    unfold termW at hw
    have hb : 0 < bump 4 (13/2) (27/2) 16 (tj j s) :=
      bump_pos (by norm_num) (by norm_num) hj1 hj2
    have hsw : 10 * sw c j ≠ 0 := mul_ne_zero (by norm_num) (sw_ne_zero c j)
    rcases mul_eq_zero.mp hw with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact (hsw h1a).elim
      · linarith
    · linarith
  · left
    intro j
    by_contra hnot
    exact hex ⟨j, lt_of_not_ge fun h1 => hnot (Or.inl h1), lt_of_not_ge fun h2 => hnot (Or.inr h2)⟩

private lemma ribbon_nested_eval {M : ℕ} (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    {u_bal u_pl : ℝ} (j : Fin M)
    (hbal_out : ∀ k : Fin M, tj k (sOfU M u_bal) ≤ 4 ∨ 16 ≤ tj k (sOfU M u_bal))
    (hpl : tj j (sOfU M u_pl) = 10)
    (hz : zS c (sOfU M u_bal) = zS c (sOfU M u_pl)) :
    profX M u_bal = 0 ∧ profX M u_pl = 0 ∧
      profR M u_bal * Real.sqrt (1 - u_bal ^ 2) = 1 ∧
      profR M u_pl * Real.sqrt (1 - u_pl ^ 2) = 1 / 10 := by
  let s_bal := sOfU M u_bal
  let s_pl := sOfU M u_pl
  have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
  have hz_bal : zS c s_bal = hSlope M * s_bal := by
    unfold zS
    have hsum : ∑ k : Fin M, termZ c k s_bal = 0 :=
      Finset.sum_eq_zero fun k _ => termZ_zero c k s_bal
        ((hbal_out k).imp (fun h => by linarith) (fun h => by linarith))
    rw [hsum, add_zero]
  have hz_pl : zS c s_pl = zp c j := by
    rw [zS_eq_single c j s_pl (by linarith) (by linarith)]
    unfold termZ
    rw [hpl, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have hs_bal_eq : hSlope M * s_bal = zp c j := by linarith
  have hj_pos : 0 < 4 * ((j.val : ℝ) + 1) := by positivity
  have hj_lt : 4 * ((j.val : ℝ) + 1) < hSlope M := by
    unfold hSlope
    have : (j.val : ℝ) < (M : ℝ) := by exact_mod_cast j.isLt
    linarith
  have hs_bal_lo : 20 * (((c j).1.val : ℕ) : ℝ) + 2 < s_bal := by
    unfold zp at hs_bal_eq; nlinarith
  have hs_bal_hi : s_bal < 20 * (((c j).1.val : ℕ) : ℝ) + 3 := by
    unfold zp at hs_bal_eq; nlinarith
  have hbal_218 : ∀ k : Fin M, tj k s_bal ≤ 2 ∨ 18 ≤ tj k s_bal := by
    intro k
    unfold tj
    by_cases hlt : k.val < (c j).1.val
    · right
      have : ((k.val : ℝ) + 1) ≤ (((c j).1.val : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    · left
      have : (((c j).1.val : ℕ) : ℝ) ≤ (k.val : ℝ) := by
        exact_mod_cast (Nat.le_of_not_lt hlt)
      linarith
  have hx_bal : profX M u_bal = 0 := by
    change ∑ k : Fin M, termX k s_bal = 0
    exact Finset.sum_eq_zero fun k _ => termX_zero k s_bal (hbal_218 k)
  have hr_bal : rS M s_bal = 1 := by
    unfold rS
    have h0 : ∑ k : Fin M, termRSub k s_bal = 0 :=
      Finset.sum_eq_zero fun k _ => termRSub_zero k s_bal (hbal_218 k)
    rw [h0, sub_zero]
  have hx_pl : profX M u_pl = 0 := by
    change xS M s_pl = 0
    rw [xS_eq_termX j s_pl (by linarith) (by linarith)]
    unfold termX
    rw [hpl,
        bump_eq_zero_of_ge (by norm_num) (by norm_num : (46/5 : ℝ) ≤ 10),
        bump_eq_zero_of_le (by norm_num) (by norm_num : (10 : ℝ) ≤ 54/5),
        bump_eq_zero_of_ge (by norm_num) (by norm_num : (71/10 : ℝ) ≤ 10),
        bump_eq_zero_of_le (by norm_num) (by norm_num : (10 : ℝ) ≤ 129/10)]
    ring
  have hr_pl : rS M s_pl = 1 / 10 := by
    rw [rS_eq_single j s_pl (by linarith) (by linarith)]
    unfold termRSub
    rw [hpl, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hv_le : (((c j).1.val : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Nat.le_of_lt_succ (c j).1.isLt)
  have hj_le : (j.val : ℝ) + 1 ≤ (M : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  have hρ_bal : profR M u_bal * Real.sqrt (1 - u_bal ^ 2) = 1 := by
    rw [rho_eq_rS_of_mid M hM (by linarith) (by unfold Smax; linarith), hr_bal]
  have hs_pl_val : s_pl = 20 * (j.val : ℝ) + 12 := by unfold tj at hpl; linarith
  have hρ_pl : profR M u_pl * Real.sqrt (1 - u_pl ^ 2) = 1 / 10 := by
    rw [rho_eq_rS_of_mid M hM (by linarith) (by unfold Smax; linarith), hr_pl]
  exact ⟨hx_bal, hx_pl, hρ_bal, hρ_pl⟩

private lemma outer_x_bounds {M : ℕ} (j : Fin M) {s : ℝ}
    (h416 : 4 < tj j s ∧ tj j s < 16) (hnot : ¬ (17 / 2 ≤ tj j s ∧ tj j s ≤ 23 / 2)) :
    8 * ((j.val : ℝ) + 1) ≤ xS M s ∧ xS M s ≤ 8 * ((j.val : ℝ) + 1) + 2 := by
  rw [xS_eq_termX j s (by linarith) (by linarith)]
  unfold termX
  set t := tj j s
  have hb3_0 := bump_nonneg (18/5) (39/10) (33/5) (71/10) t
  have hb3_1 := bump_le_one (18/5) (39/10) (33/5) (71/10) t
  have hb4_0 := bump_nonneg (129/10) (67/5) (161/10) (82/5) t
  have hb4_1 := bump_le_one (129/10) (67/5) (161/10) (82/5) t
  by_cases hleft : t < 17 / 2
  · rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (le_of_lt hleft),
        bump_eq_zero_of_le (by norm_num) (by linarith : t ≤ 54 / 5),
        bump_eq_zero_of_le (by norm_num) (by linarith : t ≤ 129 / 10)]
    constructor <;> linarith
  · have hright : 23 / 2 < t := lt_of_not_ge fun h2 => hnot ⟨le_of_not_gt hleft, h2⟩
    rw [bump_eq_zero_of_ge (by norm_num) (by linarith : (46 / 5 : ℝ) ≤ t),
        bump_eq_one (by norm_num) (by norm_num) (le_of_lt hright) (by linarith),
        bump_eq_zero_of_ge (by norm_num) (by linarith : (71 / 10 : ℝ) ≤ t)]
    constructor <;> linarith

private lemma no_outer_mid_clash {M : ℕ} (c : Fin M → Fin (M + 1) × Bool)
    (j₁ j₂ : Fin M) {s₁ s₂ : ℝ}
    (h1_416 : 4 < tj j₁ s₁ ∧ tj j₁ s₁ < 16)
    (h1_out : ¬ (17 / 2 ≤ tj j₁ s₁ ∧ tj j₁ s₁ ≤ 23 / 2))
    (h2_mid : 17 / 2 ≤ tj j₂ s₂ ∧ tj j₂ s₂ ≤ 23 / 2)
    (hz : zS c s₁ = zS c s₂) (hw : wS c s₁ = wS c s₂) : False := by
  have hz2 : zS c s₂ = zp c j₂ := by
    rw [zS_eq_single c j₂ s₂ (by linarith) (by linarith)]
    unfold termZ
    rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]
    ring
  have hw2_abs : |wS c s₂| ≤ 15 := by
    rw [wS_eq_termW c j₂ s₂ (by linarith) (by linarith)]
    unfold termW
    rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
    have : |tj j₂ s₂ - 10| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  by_cases h1_zlin : tj j₁ s₁ ≤ 73 / 10 ∨ 127 / 10 ≤ tj j₁ s₁
  · have hz1 : zS c s₁ = hSlope M * s₁ := by
      rw [zS_eq_single c j₁ s₁ (by linarith) (by linarith), termZ_zero c j₁ s₁ h1_zlin, add_zero]
    have hs1_lo : 20 * (j₁.val : ℝ) + 6 < s₁ := by unfold tj at h1_416; linarith
    have hs1_hi : s₁ < 20 * (j₁.val : ℝ) + 18 := by unfold tj at h1_416; linarith
    have hH_pos : 0 < hSlope M := by unfold hSlope; positivity
    have hj2_pos : 0 < 4 * ((j₂.val : ℝ) + 1) := by positivity
    have hj2_lt : 4 * ((j₂.val : ℝ) + 1) < hSlope M := by
      unfold hSlope
      have : (j₂.val : ℝ) < (M : ℝ) := by exact_mod_cast j₂.isLt
      linarith
    have heq : hSlope M * s₁ = zp c j₂ := by linarith
    unfold zp at heq
    rcases lt_trichotomy j₁.val (c j₂).1.val with hlt | hveq | hgt
    · have : ((j₁.val : ℝ) + 1) ≤ (((c j₂).1.val : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      nlinarith
    · have : (j₁.val : ℝ) = (((c j₂).1.val : ℕ) : ℝ) := by exact_mod_cast hveq
      nlinarith
    · have : ((((c j₂).1.val : ℕ) : ℝ) + 1) ≤ (j₁.val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hgt)
      nlinarith
  · have h1_in : 73 / 10 < tj j₁ s₁ ∧ tj j₁ s₁ < 127 / 10 :=
      ⟨lt_of_not_ge fun h => h1_zlin (Or.inl h), lt_of_not_ge fun h => h1_zlin (Or.inr h)⟩
    have hw1_abs : 15 < |wS c s₁| := by
      rw [wS_eq_termW c j₁ s₁ (by linarith) (by linarith)]
      unfold termW
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), mul_one,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_sw, mul_one]
      have hgt : 3 / 2 < |tj j₁ s₁ - 10| := by
        by_cases hlt : tj j₁ s₁ < 17 / 2
        · rw [abs_of_neg (by linarith)]; linarith
        · have : 23 / 2 < tj j₁ s₁ := lt_of_not_ge fun h2 => h1_out ⟨le_of_not_gt hlt, h2⟩
          rw [abs_of_pos (by linarith)]; linarith
      linarith
    rw [hw] at hw1_abs
    linarith

private lemma prof_circle_sep (M : ℕ) (hM : 4 ≤ M) (c : Fin M → Fin (M + 1) × Bool)
    (u₁ : ℝ) (hu₁ : u₁ ∈ Set.Icc (-1 : ℝ) 1)
    (u₂ : ℝ) (hu₂ : u₂ ∈ Set.Icc (-1 : ℝ) 1)
    (hlt : u₁ < u₂) (hz : profZ c u₁ = profZ c u₂) (hw : profW c u₁ = profW c u₂) :
    let ρ₁ := profR M u₁ * Real.sqrt (1 - u₁ ^ 2)
    let ρ₂ := profR M u₂ * Real.sqrt (1 - u₂ ^ 2)
    (ρ₁ + ρ₂) ^ 2 < (profX M u₁ - profX M u₂) ^ 2 + (profY M u₁ - profY M u₂) ^ 2 ∨
    (profX M u₁ - profX M u₂) ^ 2 + (profY M u₁ - profY M u₂) ^ 2 < (ρ₁ - ρ₂) ^ 2 := by
  dsimp only
  let s₁ := sOfU M u₁
  let s₂ := sOfU M u₂
  have hS : (86 : ℝ) ≤ Smax M := by
    unfold Smax
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hs_lt : s₁ < s₂ := by
    dsimp only [s₁, s₂]; unfold sOfU; nlinarith
  have hy0 : (profY M u₁ - profY M u₂) ^ 2 = 0 := by unfold profY; norm_num
  by_cases hw0 : wS c s₁ = 0
  · have hw2 : wS c s₂ = 0 := by
      change profW c u₂ = 0; rw [← hw]; exact hw0
    rcases wS_eq_zero_cases c hw0 with h1_out | ⟨j₁, hj₁⟩ <;>
      rcases wS_eq_zero_cases c hw2 with h2_out | ⟨j₂, hj₂⟩
    · exfalso
      have hz1 : zS c s₁ = hSlope M * s₁ := by
        unfold zS
        rw [Finset.sum_eq_zero fun k _ => termZ_zero c k s₁
          ((h1_out k).imp (fun h => by linarith) (fun h => by linarith)), add_zero]
      have hz2 : zS c s₂ = hSlope M * s₂ := by
        unfold zS
        rw [Finset.sum_eq_zero fun k _ => termZ_zero c k s₂
          ((h2_out k).imp (fun h => by linarith) (fun h => by linarith)), add_zero]
      have hH : 0 < hSlope M := by unfold hSlope; positivity
      have heq : zS c s₁ = zS c s₂ := hz
      nlinarith only [hz1, hz2, hH, heq, hs_lt]
    · right
      obtain ⟨hx1, hx2, hρ1, hρ2⟩ := ribbon_nested_eval hM c j₂ h1_out hj₂ hz
      rw [hy0, hx1, hx2, hρ1, hρ2]; norm_num
    · right
      obtain ⟨hx2, hx1, hρ2, hρ1⟩ := ribbon_nested_eval hM c j₁ h2_out hj₁ hz.symm
      rw [hy0, hx1, hx2, hρ1, hρ2]; norm_num
    · exfalso
      have hz1 : zS c s₁ = zp c j₁ := by
        rw [zS_eq_single c j₁ s₁ (by linarith) (by linarith)]
        unfold termZ
        rw [hj₁, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
      have hz2 : zS c s₂ = zp c j₂ := by
        rw [zS_eq_single c j₂ s₂ (by linarith) (by linarith)]
        unfold termZ
        rw [hj₂, bump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
      have hz' : zS c s₁ = zS c s₂ := hz
      have hj_eq : j₁ = j₂ := zp_injective c (by linarith only [hz', hz1, hz2])
      subst hj_eq
      unfold tj at hj₁ hj₂
      linarith
  · left
    have hw2 : wS c s₂ ≠ 0 := by
      change profW c u₂ ≠ 0; rw [← hw]; exact hw0
    obtain ⟨j₁, h1_lo, h1_hi, h1_ne⟩ := wS_ne_zero_window c hw0
    obtain ⟨j₂, h2_lo, h2_hi, h2_ne⟩ := wS_ne_zero_window c hw2
    have hρ1_nn : 0 ≤ profR M u₁ * Real.sqrt (1 - u₁ ^ 2) :=
      mul_nonneg (le_of_lt (profR_pos M hM u₁ hu₁)) (Real.sqrt_nonneg _)
    have hρ2_nn : 0 ≤ profR M u₂ * Real.sqrt (1 - u₂ ^ 2) :=
      mul_nonneg (le_of_lt (profR_pos M hM u₂ hu₂)) (Real.sqrt_nonneg _)
    have hr1 : rS M s₁ = 1 / 10 := by
      rw [rS_eq_single j₁ s₁ (by linarith) (by linarith)]
      unfold termRSub
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
    have hr2 : rS M s₂ = 1 / 10 := by
      rw [rS_eq_single j₂ s₂ (by linarith) (by linarith)]
      unfold termRSub
      rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
    have hρ1_le : profR M u₁ * Real.sqrt (1 - u₁ ^ 2) ≤ 1 / 10 := by
      calc profR M u₁ * Real.sqrt (1 - u₁ ^ 2) ≤ rS M s₁ := rho_le_rS M hu₁
        _ = 1 / 10 := hr1
    have hρ2_le : profR M u₂ * Real.sqrt (1 - u₂ ^ 2) ≤ 1 / 10 := by
      calc profR M u₂ * Real.sqrt (1 - u₂ ^ 2) ≤ rS M s₂ := rho_le_rS M hu₂
        _ = 1 / 10 := hr2
    suffices hgap : 1 ≤ (profX M u₁ - profX M u₂) ^ 2 by
      rw [hy0, add_zero]; nlinarith only [hρ1_nn, hρ2_nn, hρ1_le, hρ2_le, hgap]
    by_cases hjeq : j₁ = j₂
    · subst hjeq
      have ht_lt : tj j₁ s₁ < tj j₁ s₂ := by unfold tj; linarith
      have hw_rel : (tj j₁ s₁ - 10) * bump 4 (13/2) (27/2) 16 (tj j₁ s₁) =
          (tj j₁ s₂ - 10) * bump 4 (13/2) (27/2) 16 (tj j₁ s₂) := by
        have hweq : wS c s₁ = wS c s₂ := hw
        rw [wS_eq_termW c j₁ s₁ (by linarith) (by linarith),
            wS_eq_termW c j₁ s₂ (by linarith) (by linarith)] at hweq
        unfold termW at hweq
        have hsw : 10 * sw c j₁ ≠ 0 := mul_ne_zero (by norm_num) (sw_ne_zero c j₁)
        have hweq' : (10 * sw c j₁) * ((tj j₁ s₁ - 10) * bump 4 (13/2) (27/2) 16 (tj j₁ s₁)) =
            (10 * sw c j₁) * ((tj j₁ s₂ - 10) * bump 4 (13/2) (27/2) 16 (tj j₁ s₂)) := by
          linarith
        exact mul_left_cancel₀ hsw hweq'
      have hb1_pos : 0 < bump 4 (13/2) (27/2) 16 (tj j₁ s₁) :=
        bump_pos (by norm_num) (by norm_num) h1_lo h1_hi
      have hb2_pos : 0 < bump 4 (13/2) (27/2) 16 (tj j₁ s₂) :=
        bump_pos (by norm_num) (by norm_num) h2_lo h2_hi
      rcases lt_or_gt_of_ne h1_ne with ht1_lt10 | ht1_gt10
      · have ht2_lt10 : tj j₁ s₂ < 10 := by
          rcases lt_or_gt_of_ne h2_ne with h | h
          · exact h
          · exfalso; nlinarith only [ht1_lt10, h, hb1_pos, hb2_pos, hw_rel]
        have ht1_lt65 : tj j₁ s₁ < 13 / 2 := by
          by_contra hge
          have hge' : 13 / 2 ≤ tj j₁ s₁ := le_of_not_gt hge
          rw [bump_eq_one (by norm_num) (by norm_num) hge' (by linarith only [ht1_lt10]),
              bump_eq_one (by norm_num) (by norm_num) (by linarith only [hge', ht_lt])
                (by linarith only [ht2_lt10])] at hw_rel
          linarith only [ht_lt, hw_rel]
        have ht2_gt73 : 73 / 10 < tj j₁ s₂ := by
          by_contra hle
          have hle' : tj j₁ s₂ ≤ 73 / 10 := le_of_not_gt hle
          have hz1 : zS c s₁ = hSlope M * s₁ := by
            rw [zS_eq_single c j₁ s₁ (by linarith only [h1_lo]) (by linarith only [h1_hi]),
                termZ_zero c j₁ s₁ (Or.inl (by linarith only [ht1_lt65])), add_zero]
          have hz2 : zS c s₂ = hSlope M * s₂ := by
            rw [zS_eq_single c j₁ s₂ (by linarith only [h2_lo]) (by linarith only [h2_hi]),
                termZ_zero c j₁ s₂ (Or.inl hle'), add_zero]
          have hH : 0 < hSlope M := by unfold hSlope; positivity
          have heq : zS c s₁ = zS c s₂ := hz
          nlinarith only [hz1, hz2, hH, heq, hs_lt]
        have hx1 : profX M u₁ = 8 * ((j₁.val : ℝ) + 1) + 2 := by
          change xS M s₁ = _
          rw [xS_eq_termX j₁ s₁ (by linarith) (by linarith)]
          unfold termX
          rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith),
              bump_eq_zero_of_le (by norm_num) (by linarith),
              bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith),
              bump_eq_zero_of_le (by norm_num) (by linarith)]
          ring
        have hx2 : profX M u₂ ≤ 8 * ((j₁.val : ℝ) + 1) := by
          change xS M s₂ ≤ _
          rw [xS_eq_termX j₁ s₂ (by linarith) (by linarith)]
          unfold termX
          rw [bump_eq_zero_of_le (by norm_num) (by linarith : tj j₁ s₂ ≤ 54 / 5),
              bump_eq_zero_of_ge (by norm_num) (by linarith : (71 / 10 : ℝ) ≤ tj j₁ s₂),
              bump_eq_zero_of_le (by norm_num) (by linarith : tj j₁ s₂ ≤ 129 / 10)]
          have hb_le := bump_le_one 2 (7/2) (17/2) (46/5) (tj j₁ s₂)
          have hpos : 0 < 8 * ((j₁.val : ℝ) + 1) := by positivity
          nlinarith only [hb_le, hpos]
        have hdiff : 2 ≤ profX M u₁ - profX M u₂ := by linarith only [hx1, hx2]
        nlinarith only [hdiff]
      · have ht2_gt10 : 10 < tj j₁ s₂ := by linarith only [ht1_gt10, ht_lt]
        have ht2_gt135 : 27 / 2 < tj j₁ s₂ := by
          by_contra hle
          have hle' : tj j₁ s₂ ≤ 27 / 2 := le_of_not_gt hle
          rw [bump_eq_one (by norm_num) (by norm_num) (by linarith only [ht1_gt10])
                (by linarith only [ht_lt, hle']),
              bump_eq_one (by norm_num) (by norm_num) (by linarith only [ht2_gt10]) hle'] at hw_rel
          linarith only [ht_lt, hw_rel]
        have ht1_lt127 : tj j₁ s₁ < 127 / 10 := by
          by_contra hge
          have hge' : 127 / 10 ≤ tj j₁ s₁ := le_of_not_gt hge
          have hz1 : zS c s₁ = hSlope M * s₁ := by
            rw [zS_eq_single c j₁ s₁ (by linarith only [h1_lo]) (by linarith only [h1_hi]),
                termZ_zero c j₁ s₁ (Or.inr hge'), add_zero]
          have hz2 : zS c s₂ = hSlope M * s₂ := by
            rw [zS_eq_single c j₁ s₂ (by linarith only [h2_lo]) (by linarith only [h2_hi]),
                termZ_zero c j₁ s₂ (Or.inr (by linarith only [ht2_gt135])), add_zero]
          have hH : 0 < hSlope M := by unfold hSlope; positivity
          have heq : zS c s₁ = zS c s₂ := hz
          nlinarith only [hz1, hz2, hH, heq, hs_lt]
        have hx2 : profX M u₂ = 8 * ((j₁.val : ℝ) + 1) + 2 := by
          change xS M s₂ = _
          rw [xS_eq_termX j₁ s₂ (by linarith only [h2_lo]) (by linarith only [h2_hi])]
          unfold termX
          rw [bump_eq_zero_of_ge (by norm_num) (by linarith only [ht2_gt135]),
              bump_eq_one (by norm_num) (by norm_num) (by linarith only [ht2_gt135])
                (by linarith only [h2_hi]),
              bump_eq_zero_of_ge (by norm_num) (by linarith only [ht2_gt135]),
              bump_eq_one (by norm_num) (by norm_num) (by linarith only [ht2_gt135])
                (by linarith only [h2_hi])]
          ring
        have hx1 : profX M u₁ ≤ 8 * ((j₁.val : ℝ) + 1) := by
          change xS M s₁ ≤ _
          rw [xS_eq_termX j₁ s₁ (by linarith only [h1_lo]) (by linarith only [h1_hi])]
          unfold termX
          rw [bump_eq_zero_of_ge (by norm_num) (by linarith only [ht1_gt10] : (46 / 5 : ℝ) ≤ tj j₁ s₁),
              bump_eq_zero_of_ge (by norm_num) (by linarith only [ht1_gt10] : (71 / 10 : ℝ) ≤ tj j₁ s₁),
              bump_eq_zero_of_le (by norm_num) (by linarith only [ht1_lt127] : tj j₁ s₁ ≤ 129 / 10)]
          have hb_le := bump_le_one (54/5) (23/2) (33/2) 18 (tj j₁ s₁)
          have hpos : 0 < 8 * ((j₁.val : ℝ) + 1) := by positivity
          nlinarith only [hb_le, hpos]
        have hdiff : 2 ≤ profX M u₂ - profX M u₁ := by linarith only [hx1, hx2]
        nlinarith only [hdiff]
    · by_cases hm1 : 17 / 2 ≤ tj j₁ s₁ ∧ tj j₁ s₁ ≤ 23 / 2 <;>
        by_cases hm2 : 17 / 2 ≤ tj j₂ s₂ ∧ tj j₂ s₂ ≤ 23 / 2
      · exfalso
        have hz1 : zS c s₁ = zp c j₁ := by
          rw [zS_eq_single c j₁ s₁ (by linarith) (by linarith)]
          unfold termZ
          rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
        have hz2 : zS c s₂ = zp c j₂ := by
          rw [zS_eq_single c j₂ s₂ (by linarith) (by linarith)]
          unfold termZ
          rw [bump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)]; ring
        have hz' : zS c s₁ = zS c s₂ := hz
        exact hjeq (zp_injective c (by linarith only [hz', hz1, hz2]))
      · exact (no_outer_mid_clash c j₂ j₁ ⟨h2_lo, h2_hi⟩ hm2 hm1 hz.symm hw.symm).elim
      · exact (no_outer_mid_clash c j₁ j₂ ⟨h1_lo, h1_hi⟩ hm1 hm2 hz hw).elim
      · have hx1 := outer_x_bounds j₁ ⟨h1_lo, h1_hi⟩ hm1
        have hx2 := outer_x_bounds j₂ ⟨h2_lo, h2_hi⟩ hm2
        change 1 ≤ (xS M s₁ - xS M s₂) ^ 2
        rcases lt_or_gt_of_ne (fun h : j₁.val = j₂.val => hjeq (Fin.ext h)) with hlt' | hgt'
        · have hle_j : ((j₁.val : ℝ) + 1) ≤ (j₂.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt')
          have hdiff : 6 ≤ xS M s₂ - xS M s₁ := by linarith only [hx1.1, hx1.2, hx2.1, hx2.2, hle_j]
          nlinarith only [hdiff]
        · have hle_j : ((j₂.val : ℝ) + 1) ≤ (j₁.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt')
          have hdiff : 6 ≤ xS M s₁ - xS M s₂ := by linarith only [hx1.1, hx1.2, hx2.1, hx2.2, hle_j]
          nlinarith only [hdiff]

private theorem ribbon_profile_isValid :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H3 := by
  intro M c hM _
  obtain ⟨hcdX, hcdY, hcdZ, hcdW, hcdR⟩ := prof_contDiff M hM c
  exact ⟨hcdX, hcdY, hcdZ, hcdW, hcdR, profR_pos M hM, deriv_profZ_or_profW M hM c,
    prof_circle_sep M hM c⟩

end

end OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H3

theorem OMA.solution :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H3 :=
  OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H3.ribbon_profile_isValid
