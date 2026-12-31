import OMAReductions.R_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1_H1

open OMA.S_segment_number_three_nontrivial_knots
open OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1
open OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1

/-! Vector algebra helpers for `Space` -/

private lemma space_ext {u w : Space} (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2) :
    u = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private noncomputable def cross3 (u w : Space) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

private lemma cross3_ne_zero_of_not_collinear {a b c : Space}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set Space)) :
    cross3 (b - a) (c - a) ≠ 0 := by
  intro h
  apply hnc
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Space))]
  by_cases hba : b - a = 0
  · refine ⟨c - a, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [sub_eq_zero.mp hba]⟩
    · exact ⟨1, by simp⟩
  · refine ⟨b - a, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · -- cross3 (b - a) (p - a) = 0 and b - a ≠ 0 implies p - a = t • (b - a)
      let u := b - a
      let w := p - a
      have h0 : u 1 * w 2 - u 2 * w 1 = 0 := by
        simpa [cross3, u, w] using congrArg (fun x : Space => x 0) h
      have h1 : u 2 * w 0 - u 0 * w 2 = 0 := by
        simpa [cross3, u, w] using congrArg (fun x : Space => x 1) h
      have h2 : u 0 * w 1 - u 1 * w 0 = 0 := by
        simpa [cross3, u, w] using congrArg (fun x : Space => x 2) h
      have heq_t : ∃ t : ℝ, w = t • u := by
        by_cases hu0 : u 0 ≠ 0
        · refine ⟨w 0 / u 0, space_ext ?_ ?_ ?_⟩ <;>
            simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hu0] <;> linarith
        · push Not at hu0
          by_cases hu1 : u 1 ≠ 0
          · refine ⟨w 1 / u 1, space_ext ?_ ?_ ?_⟩ <;>
              simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hu1] <;> linarith
          · push Not at hu1
            have hu2 : u 2 ≠ 0 := fun hu2 => hba (space_ext hu0 hu1 hu2)
            refine ⟨w 2 / u 2, space_ext ?_ ?_ ?_⟩ <;>
              simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hu2] <;> linarith
      obtain ⟨t, ht⟩ := heq_t
      refine ⟨t, ?_⟩
      change p = t • u +ᵥ a
      rw [vadd_eq_add, ← ht]
      dsimp only [w]
      abel

private def dot3 (u w : Space) : ℝ :=
  u 0 * w 0 + u 1 * w 1 + u 2 * w 2

private lemma dot3_self_pos {u : Space} (hu : u ≠ 0) : 0 < dot3 u u := by
  by_contra h
  push Not at h
  apply hu
  apply space_ext <;> simp only [PiLp.zero_apply]
  · simp only [dot3] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  · simp only [dot3] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  · simp only [dot3] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma cross3_zero (u w : Space) : cross3 u w 0 = u 1 * w 2 - u 2 * w 1 := rfl
private lemma cross3_one (u w : Space) : cross3 u w 1 = u 2 * w 0 - u 0 * w 2 := rfl
private lemma cross3_two (u w : Space) : cross3 u w 2 = u 0 * w 1 - u 1 * w 0 := rfl

private lemma cross3_uv_ne_zero {a b c : Space}
    (hnc : cross3 (b - a) (c - a) ≠ 0) :
    cross3 ((1 / 2 : ℝ) • (c - a)) (b - (1 / 2 : ℝ) • (a + c)) ≠ 0 := by
  intro h
  apply hnc
  apply space_ext
  · have h0 := congrArg (fun p : Space => p 0) h
    simp only [cross3_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h0 ⊢
    linarith
  · have h1 := congrArg (fun p : Space => p 1) h
    simp only [cross3_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h1 ⊢
    linarith
  · have h2 := congrArg (fun p : Space => p 2) h
    simp only [cross3_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h2 ⊢
    linarith

private lemma dot3_continuous (w : Space) : Continuous (fun r : Space => dot3 r w) := by
  unfold dot3
  have hc : ∀ i : Fin 3, Continuous (fun r : Space => r i) := fun i =>
    (EuclideanSpace.proj i).continuous
  exact (((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).add
    ((hc 2).mul continuous_const)

/-! Standard `l1`-ball ambient isotopy on `ℝ × ℝ × ℝ` -/

private noncomputable def stdPushTo (y0 : ℝ) (t : unitInterval) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 + (t : ℝ) * y0 * max 0 (1 - |p.1| - |p.2.1| - |p.2.2|), p.2.2)

private noncomputable def stdPushInv (y0 : ℝ) (t : unitInterval) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let s : ℝ := (t : ℝ) * y0
  let L : ℝ := max 0 (1 - |q.1| - |q.2.2|)
  let w : ℝ := q.2.1
  (q.1, min w (max ((w - s * L) / (1 - s)) ((w - s * L) / (1 + s))), q.2.2)

private lemma stdPushInv_eq_cases {y0 : ℝ} (hy0 : 0 < y0) (hy1 : y0 < 1)
    (t : unitInterval) (q : ℝ × ℝ × ℝ) :
    let s : ℝ := (t : ℝ) * y0
    let L : ℝ := max 0 (1 - |q.1| - |q.2.2|)
    let w : ℝ := q.2.1
    (stdPushInv y0 t q).2.1 =
      if L ≤ |w| then w
      else if s * L ≤ w then (w - s * L) / (1 - s)
      else (w - s * L) / (1 + s) := by
  rcases q with ⟨x, w, z⟩
  dsimp only [stdPushInv]
  set s : ℝ := (t : ℝ) * y0
  set L : ℝ := max 0 (1 - |x| - |z|)
  have hs0 : 0 ≤ s := mul_nonneg t.2.1 (le_of_lt hy0)
  have hs1 : s < 1 := by have ht1 : (t : ℝ) ≤ 1 := t.2.2; nlinarith
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hL0 : 0 ≤ L := le_max_left _ _
  by_cases hsw : s * L ≤ w
  · have hmax : max ((w - s * L) / (1 - s)) ((w - s * L) / (1 + s)) = (w - s * L) / (1 - s) := by
      apply max_eq_left
      rw [div_le_div_iff₀ h1ps h1ms]
      nlinarith
    rw [hmax]
    by_cases hLw : L ≤ |w|
    · rw [if_pos hLw]
      have hwL : L ≤ w := by
        have hw0 : 0 ≤ w := le_trans (mul_nonneg hs0 hL0) hsw
        rwa [abs_of_nonneg hw0] at hLw
      apply min_eq_left
      rw [le_div_iff₀ h1ms]
      nlinarith
    · rw [if_neg hLw, if_pos hsw]
      have hwL : w < L := (abs_lt.mp (lt_of_not_ge hLw)).2
      apply min_eq_right
      rw [div_le_iff₀ h1ms]
      nlinarith
  · push Not at hsw
    have hmax : max ((w - s * L) / (1 - s)) ((w - s * L) / (1 + s)) = (w - s * L) / (1 + s) := by
      apply max_eq_right
      rw [div_le_div_iff₀ h1ms h1ps]
      nlinarith
    rw [hmax]
    by_cases hLw : L ≤ |w|
    · rw [if_pos hLw]
      have hwmL : w ≤ -L := by
        rcases le_or_gt 0 w with hw0 | hw0
        · rw [abs_of_nonneg hw0] at hLw
          have : s * L ≤ L := by nlinarith
          linarith
        · rw [abs_of_neg hw0] at hLw; linarith
      apply min_eq_left
      rw [le_div_iff₀ h1ps]
      nlinarith
    · rw [if_neg hLw, if_neg (not_le.mpr hsw)]
      have hwmL : -L < w := (abs_lt.mp (lt_of_not_ge hLw)).1
      apply min_eq_right
      rw [div_le_iff₀ h1ps]
      nlinarith

private lemma stdPush_left_inv {y0 : ℝ} (hy0 : 0 < y0) (hy1 : y0 < 1)
    (t : unitInterval) (p : ℝ × ℝ × ℝ) :
    stdPushInv y0 t (stdPushTo y0 t p) = p := by
  rcases p with ⟨x, y, z⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only [stdPushTo]
  rw [stdPushInv_eq_cases hy0 hy1]
  dsimp only
  set s : ℝ := (t : ℝ) * y0
  set L0 : ℝ := 1 - |x| - |z|
  set L : ℝ := max 0 L0
  have hs0 : 0 ≤ s := mul_nonneg t.2.1 (le_of_lt hy0)
  have hs1 : s < 1 := by have ht1 : (t : ℝ) ≤ 1 := t.2.2; nlinarith
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hsub : 1 - |x| - |y| - |z| = L0 - |y| := by ring
  simp only [hsub]
  by_cases hLy : L ≤ |y|
  · have hL0y : L0 ≤ |y| := le_trans (le_max_right _ _) hLy
    simp only [max_eq_left (show L0 - |y| ≤ 0 by linarith), mul_zero, add_zero, if_pos hLy]
  · push Not at hLy
    have hLpos : 0 < L := lt_of_le_of_lt (abs_nonneg y) hLy
    have hL_eq : L = L0 := by
      have : 0 < L0 := by
        by_contra hle; push Not at hle
        have : L = 0 := max_eq_left hle
        linarith
      exact max_eq_right (le_of_lt this)
    have hmax_eq : max 0 (L0 - |y|) = L - |y| := by rw [← hL_eq, max_eq_right (by linarith)]
    simp only [hmax_eq]
    set w : ℝ := y + s * (L - |y|)
    have hw_lt : |w| < L := by
      rw [abs_lt]
      dsimp only [w]
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy] at hLy ⊢
        constructor <;> nlinarith
      · rw [abs_of_neg hy] at hLy ⊢
        constructor <;> nlinarith
    rw [if_neg (not_le.mpr hw_lt)]
    rcases le_or_gt 0 y with hy | hy
    · have hw_ge : s * L ≤ w := by
        change s * L ≤ y + s * (L - |y|); rw [abs_of_nonneg hy]; nlinarith
      rw [if_pos hw_ge]
      change (y + s * (L - |y|) - s * L) / (1 - s) = y
      rw [abs_of_nonneg hy]; field_simp [ne_of_gt h1ms]; ring
    · have hw_lt_s : ¬ (s * L ≤ w) := by
        push Not; change y + s * (L - |y|) < s * L; rw [abs_of_neg hy]; nlinarith
      rw [if_neg hw_lt_s]
      change (y + s * (L - |y|) - s * L) / (1 + s) = y
      rw [abs_of_neg hy]; field_simp [ne_of_gt h1ps]; ring

private lemma stdPush_right_inv {y0 : ℝ} (hy0 : 0 < y0) (hy1 : y0 < 1)
    (t : unitInterval) (q : ℝ × ℝ × ℝ) :
    stdPushTo y0 t (stdPushInv y0 t q) = q := by
  rcases q with ⟨x, w, z⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have hcases := stdPushInv_eq_cases hy0 hy1 t (x, w, z)
  dsimp only [stdPushTo]
  change (stdPushInv y0 t (x, w, z)).2.1 +
    (t : ℝ) * y0 * max 0 (1 - |x| - |(stdPushInv y0 t (x, w, z)).2.1| - |z|) = w
  rw [hcases]
  set s : ℝ := (t : ℝ) * y0
  set L0 : ℝ := 1 - |x| - |z|
  set L : ℝ := max 0 L0
  have hs0 : 0 ≤ s := mul_nonneg t.2.1 (le_of_lt hy0)
  have hs1 : s < 1 := by have ht1 : (t : ℝ) ≤ 1 := t.2.2; nlinarith
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  by_cases hLw : L ≤ |w|
  · rw [if_pos hLw]
    have hL0w : L0 ≤ |w| := le_trans (le_max_right _ _) hLw
    have hle : 1 - |x| - |w| - |z| ≤ 0 := by linarith
    rw [max_eq_left hle, mul_zero, add_zero]
  · rw [if_neg hLw]
    push Not at hLw
    have hLpos : 0 < L := lt_of_le_of_lt (abs_nonneg w) hLw
    have hL_eq : L = L0 := by
      have : 0 < L0 := by
        by_contra hle; push Not at hle
        have : L = 0 := max_eq_left hle
        linarith
      exact max_eq_right (le_of_lt this)
    have hw_bounds := abs_lt.mp hLw
    by_cases hsw : s * L ≤ w
    · rw [if_pos hsw]
      set y : ℝ := (w - s * L) / (1 - s)
      have hy0' : 0 ≤ y := div_nonneg (by linarith) (le_of_lt h1ms)
      have hyL : y < L := by rw [div_lt_iff₀ h1ms]; nlinarith
      have hsub : 1 - |x| - |y| - |z| = L - y := by rw [abs_of_nonneg hy0', hL_eq]; ring
      rw [hsub, max_eq_right (by linarith)]
      change (w - s * L) / (1 - s) + s * (L - (w - s * L) / (1 - s)) = w
      field_simp [ne_of_gt h1ms]; ring
    · rw [if_neg hsw]
      push Not at hsw
      set y : ℝ := (w - s * L) / (1 + s)
      have hy0' : y < 0 := div_neg_of_neg_of_pos (by linarith) h1ps
      have hyL : -L < y := by rw [lt_div_iff₀ h1ps]; nlinarith
      have hsub : 1 - |x| - |y| - |z| = L + y := by rw [abs_of_neg hy0', hL_eq]; ring
      rw [hsub, max_eq_right (by linarith)]
      change (w - s * L) / (1 + s) + s * (L + (w - s * L) / (1 + s)) = w
      field_simp [ne_of_gt h1ps]; ring

private noncomputable def stdPushHomeo {y0 : ℝ} (hy0 : 0 < y0) (hy1 : y0 < 1) :
    (unitInterval × (ℝ × ℝ × ℝ)) ≃ₜ (unitInterval × (ℝ × ℝ × ℝ)) where
  toFun := fun p => (p.1, stdPushTo y0 p.1 p.2)
  invFun := fun q => (q.1, stdPushInv y0 q.1 q.2)
  left_inv := fun ⟨t, p⟩ => Prod.ext rfl (stdPush_left_inv hy0 hy1 t p)
  right_inv := fun ⟨t, q⟩ => Prod.ext rfl (stdPush_right_inv hy0 hy1 t q)
  continuous_toFun := by
    unfold stdPushTo
    fun_prop
  continuous_invFun := by
    unfold stdPushInv
    have hs1 : ∀ p : unitInterval × (ℝ × ℝ × ℝ), 1 - (p.1 : ℝ) * y0 ≠ 0 := by
      intro ⟨t, _⟩; have ht1 : (t : ℝ) ≤ 1 := t.2.2; nlinarith
    have hs2 : ∀ p : unitInterval × (ℝ × ℝ × ℝ), 1 + (p.1 : ℝ) * y0 ≠ 0 := by
      intro ⟨t, _⟩; have ht0 : (0 : ℝ) ≤ t := t.2.1; nlinarith
    have hc_t : Continuous (fun p : unitInterval × (ℝ × ℝ × ℝ) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_x : Continuous (fun p : unitInterval × (ℝ × ℝ × ℝ) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hc_w : Continuous (fun p : unitInterval × (ℝ × ℝ × ℝ) => p.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hc_z : Continuous (fun p : unitInterval × (ℝ × ℝ × ℝ) => p.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hc_s : Continuous (fun p : unitInterval × (ℝ × ℝ × ℝ) => (p.1 : ℝ) * y0) :=
      hc_t.mul continuous_const
    have hc_L : Continuous (fun p : unitInterval × (ℝ × ℝ × ℝ) => max 0 (1 - |p.2.1| - |p.2.2.2|)) :=
      continuous_const.max ((continuous_const.sub hc_x.abs).sub hc_z.abs)
    have hc_num : Continuous (fun p : unitInterval × (ℝ × ℝ × ℝ) =>
        p.2.2.1 - (p.1 : ℝ) * y0 * max 0 (1 - |p.2.1| - |p.2.2.2|)) :=
      hc_w.sub (hc_s.mul hc_L)
    have hc_d1 : Continuous (fun p : unitInterval × (ℝ × ℝ × ℝ) =>
        (p.2.2.1 - (p.1 : ℝ) * y0 * max 0 (1 - |p.2.1| - |p.2.2.2|)) / (1 - (p.1 : ℝ) * y0)) :=
      hc_num.div (continuous_const.sub hc_s) hs1
    have hc_d2 : Continuous (fun p : unitInterval × (ℝ × ℝ × ℝ) =>
        (p.2.2.1 - (p.1 : ℝ) * y0 * max 0 (1 - |p.2.1| - |p.2.2.2|)) / (1 + (p.1 : ℝ) * y0)) :=
      hc_num.div (continuous_const.add hc_s) hs2
    exact continuous_fst.prodMk (hc_x.prodMk ((hc_w.min (hc_d1.max hc_d2)).prodMk hc_z))

/-! Asymmetric scaling homeomorphism `(x, y, z) ↦ (x, scaleY y, z / δ)` -/

private noncomputable def scaleY (ε δ : ℝ) (y : ℝ) : ℝ :=
  min (y / (1 + ε)) (y / δ)

private noncomputable def scaleYInv (ε δ : ℝ) (Y : ℝ) : ℝ :=
  max (Y * (1 + ε)) (Y * δ)

-- Note: for 0 < δ ≤ 1 + ε, if y ≥ 0 then y/(1+ε) ≤ y/δ so min = y/(1+ε);
-- if y ≤ 0 then y/δ ≤ y/(1+ε) so min = y/δ!
private lemma scaleY_of_nonneg {ε δ y : ℝ} (hδ : 0 < δ) (hle : δ ≤ 1 + ε) (hy : 0 ≤ y) :
    scaleY ε δ y = y / (1 + ε) := by
  unfold scaleY
  apply min_eq_left
  have h1 : 0 < 1 + ε := lt_of_lt_of_le hδ hle
  rw [div_le_div_iff₀ h1 hδ]; nlinarith

private lemma scaleY_of_nonpos {ε δ y : ℝ} (hδ : 0 < δ) (hle : δ ≤ 1 + ε) (hy : y ≤ 0) :
    scaleY ε δ y = y / δ := by
  unfold scaleY
  apply min_eq_right
  have h1 : 0 < 1 + ε := lt_of_lt_of_le hδ hle
  rw [div_le_div_iff₀ hδ h1]; nlinarith

private lemma scaleYInv_of_nonneg {ε δ Y : ℝ} (hle : δ ≤ 1 + ε) (hY : 0 ≤ Y) :
    scaleYInv ε δ Y = Y * (1 + ε) := by
  unfold scaleYInv
  apply max_eq_left; nlinarith

private lemma scaleYInv_of_nonpos {ε δ Y : ℝ} (hle : δ ≤ 1 + ε) (hY : Y ≤ 0) :
    scaleYInv ε δ Y = Y * δ := by
  unfold scaleYInv
  apply max_eq_right; nlinarith

private noncomputable def scaleHomeo {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hle : δ ≤ 1 + ε) :
    (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun := fun p => (p.1, scaleY ε δ p.2.1, p.2.2 / δ)
  invFun := fun q => (q.1, scaleYInv ε δ q.2.1, q.2.2 * δ)
  left_inv := fun ⟨x, y, z⟩ => by
    have h1 : 0 < 1 + ε := by linarith
    refine Prod.ext rfl (Prod.ext ?_ (div_mul_cancel₀ z (ne_of_gt hδ)))
    dsimp only
    rcases le_or_gt 0 y with hy | hy
    · rw [scaleY_of_nonneg hδ hle hy, scaleYInv_of_nonneg hle (div_nonneg hy (le_of_lt h1)),
        div_mul_cancel₀ y (ne_of_gt h1)]
    · rw [scaleY_of_nonpos hδ hle (le_of_lt hy),
        scaleYInv_of_nonpos hle (div_nonpos_of_nonpos_of_nonneg (le_of_lt hy) (le_of_lt hδ)),
        div_mul_cancel₀ y (ne_of_gt hδ)]
  right_inv := fun ⟨X, Y, Z⟩ => by
    have h1 : 0 < 1 + ε := by linarith
    refine Prod.ext rfl (Prod.ext ?_ (mul_div_cancel_right₀ Z (ne_of_gt hδ)))
    dsimp only
    rcases le_or_gt 0 Y with hY | hY
    · rw [scaleYInv_of_nonneg hle hY, scaleY_of_nonneg hδ hle (mul_nonneg hY (le_of_lt h1)),
        mul_div_cancel_right₀ Y (ne_of_gt h1)]
    · rw [scaleYInv_of_nonpos hle (le_of_lt hY),
        scaleY_of_nonpos hδ hle (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hY) (le_of_lt hδ)),
        mul_div_cancel_right₀ Y (ne_of_gt hδ)]
  continuous_toFun := by
    unfold scaleY; fun_prop
  continuous_invFun := by
    unfold scaleYInv; fun_prop

/-! Affine frame homeomorphism adapted to a non-collinear triangle `(a, b, c)` -/

private noncomputable def frameHomeo (a b c : Space) (hnc : cross3 (b - a) (c - a) ≠ 0) :
    Space ≃ₜ (ℝ × ℝ × ℝ) :=
  let m : Space := (1 / 2 : ℝ) • (a + c)
  let u : Space := (1 / 2 : ℝ) • (c - a)
  let v : Space := b - m
  let w : Space := cross3 u v
  let D : ℝ := dot3 w w
  have hw_ne : w ≠ 0 := cross3_uv_ne_zero hnc
  have hD_pos : 0 < D := dot3_self_pos hw_ne
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  {
    toFun := fun p =>
      let r := p - m
      (dot3 r (cross3 v w) / D, dot3 r (cross3 w u) / D, dot3 r w / D)
    invFun := fun q => m + q.1 • u + q.2.1 • v + q.2.2 • w
    left_inv := fun p => by
      dsimp only
      apply space_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hD_ne]
        simp only [dot3, cross3_zero, cross3_one, cross3_two, PiLp.sub_apply, w, D]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hD_ne]
        simp only [dot3, cross3_zero, cross3_one, cross3_two, PiLp.sub_apply, w, D]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hD_ne]
        simp only [dot3, cross3_zero, cross3_one, cross3_two, PiLp.sub_apply, w, D]
        ring
    right_inv := fun ⟨x, y, z⟩ => by
      dsimp only
      apply Prod.ext
      · rw [div_eq_iff hD_ne]
        simp only [dot3, cross3_zero, cross3_one, cross3_two, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, w, D]
        ring
      apply Prod.ext
      · rw [div_eq_iff hD_ne]
        simp only [dot3, cross3_zero, cross3_one, cross3_two, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, w, D]
        ring
      · rw [div_eq_iff hD_ne]
        simp only [dot3, cross3_zero, cross3_one, cross3_two, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, w, D]
        ring
    continuous_toFun := by
      have hc_sub : Continuous (fun p : Space => p - m) := continuous_id.sub continuous_const
      exact (((dot3_continuous _).comp hc_sub).div_const D).prodMk
        ((((dot3_continuous _).comp hc_sub).div_const D).prodMk
          (((dot3_continuous _).comp hc_sub).div_const D))
    continuous_invFun := by
      fun_prop
  }

/-! Disjointness of asymmetric octahedron from the rest of the polygon -/

private def triSet : Set (ℝ × ℝ × ℝ) :=
  {q | q.2.2 = 0 ∧ 0 ≤ q.2.1 ∧ |q.1| + q.2.1 ≤ 1}

private def octSet (ε δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | |q.1| + |scaleY ε δ q.2.1| + |q.2.2 / δ| ≤ 1}

private lemma frameHomeo_symm_tri_subset (a b c : Space) (hnc : cross3 (b - a) (c - a) ≠ 0) :
    (frameHomeo a b c hnc).symm '' triSet ⊆ convexHull ℝ ({a, b, c} : Set Space) := by
  rintro _ ⟨⟨x, y, z⟩, ⟨hz, hy0, hxy⟩, rfl⟩
  subst hz
  have h1 : 0 ≤ (1 - x - y) / 2 := by
    have := (abs_le.mp (le_trans (le_add_of_nonneg_right hy0) hxy))
    have : x + y ≤ 1 := by linarith [le_abs_self x]
    linarith
  have h2 : 0 ≤ y := hy0
  have h3 : 0 ≤ (1 + x - y) / 2 := by
    have : -x + y ≤ 1 := by linarith [neg_le_abs x]
    linarith
  have hsum : (1 - x - y) / 2 + y + (1 + x - y) / 2 = 1 := by ring
  have hcomb : (frameHomeo a b c hnc).symm (x, y, 0) =
      ((1 - x - y) / 2) • a + y • b + ((1 + x - y) / 2) • c := by
    change (1 / 2 : ℝ) • (a + c) + x • ((1 / 2 : ℝ) • (c - a)) +
      y • (b - (1 / 2 : ℝ) • (a + c)) + (0 : ℝ) • _ = _
    rw [zero_smul, add_zero]
    apply space_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [hcomb]
  have hmem_a : a ∈ convexHull ℝ ({a, b, c} : Set Space) :=
    subset_convexHull ℝ _ (by simp)
  have hmem_b : b ∈ convexHull ℝ ({a, b, c} : Set Space) :=
    subset_convexHull ℝ _ (by simp)
  have hmem_c : c ∈ convexHull ℝ ({a, b, c} : Set Space) :=
    subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({a, b, c} : Set Space)
  by_cases h13 : (1 - x - y) / 2 + (1 + x - y) / 2 = 0
  · have ha0 : (1 - x - y) / 2 = 0 := by linarith
    have hc0 : (1 + x - y) / 2 = 0 := by linarith
    have hb1 : y = 1 := by linarith
    rw [ha0, hc0, hb1, zero_smul, zero_smul, one_smul, zero_add, add_zero]
    exact hmem_b
  · set s : ℝ := (1 - x - y) / 2 + (1 + x - y) / 2 with hs_def
    have hs_pos : 0 < s := lt_of_le_of_ne (by linarith) (Ne.symm h13)
    have hac : ((1 - x - y) / 2 / s) • a + ((1 + x - y) / 2 / s) • c ∈
        convexHull ℝ ({a, b, c} : Set Space) := by
      refine hconv hmem_a hmem_c (div_nonneg h1 (le_of_lt hs_pos)) (div_nonneg h3 (le_of_lt hs_pos)) ?_
      rw [← add_div, div_self (ne_of_gt hs_pos)]
    have hfin := hconv hac hmem_b (le_of_lt hs_pos) h2 (by linarith)
    have heq : s • (((1 - x - y) / 2 / s) • a + ((1 + x - y) / 2 / s) • c) + y • b =
        ((1 - x - y) / 2) • a + y • b + ((1 + x - y) / 2) • c := by
      apply space_ext <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp [ne_of_gt hs_pos] <;> ring
    rwa [← heq]

private lemma frameHomeo_symm_seg_ac (a b c : Space) (hnc : cross3 (b - a) (c - a) ≠ 0) (x : ℝ) :
    (frameHomeo a b c hnc).symm (x, 0, 0) =
      AffineMap.lineMap a c ((x + 1) / 2) := by
  change (1 / 2 : ℝ) • (a + c) + x • ((1 / 2 : ℝ) • (c - a)) +
    (0 : ℝ) • _ + (0 : ℝ) • _ = _
  simp only [AffineMap.lineMap_apply_module, zero_smul, add_zero]
  apply space_ext <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma frameHomeo_symm_seg_ab_bc (a b c : Space) (hnc : cross3 (b - a) (c - a) ≠ 0)
    (x : ℝ) (hx : |x| ≤ 1) :
    (frameHomeo a b c hnc).symm (x, 1 - |x|, 0) ∈ segment ℝ a b ∪ segment ℝ b c := by
  have hx' := abs_le.mp hx
  rcases le_or_gt x 0 with hle | hgt
  · left
    rw [abs_of_nonpos hle]
    refine ⟨-x, 1 + x, by linarith, by linarith, by ring, ?_⟩
    change (-x) • a + (1 + x) • b =
      (1 / 2 : ℝ) • (a + c) + x • ((1 / 2 : ℝ) • (c - a)) +
      (1 - -x) • (b - (1 / 2 : ℝ) • (a + c)) + (0 : ℝ) • _
    apply space_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · right
    rw [abs_of_pos hgt]
    refine ⟨1 - x, x, by linarith, by linarith, by ring, ?_⟩
    change (1 - x) • b + x • c =
      (1 / 2 : ℝ) • (a + c) + x • ((1 / 2 : ℝ) • (c - a)) +
      (1 - x) • (b - (1 / 2 : ℝ) • (a + c)) + (0 : ℝ) • _
    apply space_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma frameHomeo_apply_lineMap (a b c : Space) (hnc : cross3 (b - a) (c - a) ≠ 0)
    (p₀ p₁ : Space) (t : ℝ) :
    let F := frameHomeo a b c hnc
    F (AffineMap.lineMap p₀ p₁ t) =
      ((1 - t) * (F p₀).1 + t * (F p₁).1,
       (1 - t) * (F p₀).2.1 + t * (F p₁).2.1,
       (1 - t) * (F p₀).2.2 + t * (F p₁).2.2) := by
  dsimp only [frameHomeo]
  set m : Space := (1 / 2 : ℝ) • (a + c)
  set u : Space := (1 / 2 : ℝ) • (c - a)
  set v : Space := b - m
  set w : Space := cross3 u v
  set D : ℝ := dot3 w w
  have hD : D ≠ 0 := ne_of_gt (dot3_self_pos (cross3_uv_ne_zero hnc))
  have hlin : ∀ z : Space,
      dot3 (AffineMap.lineMap p₀ p₁ t - m) z / D =
        (1 - t) * (dot3 (p₀ - m) z / D) + t * (dot3 (p₁ - m) z / D) := by
    intro z
    simp only [dot3, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hD]; ring
  exact Prod.ext (hlin (cross3 v w)) (Prod.ext (hlin (cross3 w u)) (hlin w))

private lemma exists_oct_disjoint_ray_pos (dx dy dz : ℝ)
    (hnot : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 + t * dx, t * dy, t * dz) ∉ triSet) :
    ∃ ε > 0, ∃ δ > 0, ∀ ε' δ', 0 < ε' → ε' ≤ ε → 0 < δ' → δ' ≤ δ → δ' ≤ 1 + ε' →
      ∀ t : ℝ, 0 < t → t ≤ 1 → (1 + t * dx, t * dy, t * dz) ∉ octSet ε' δ' := by
  have hcase : 0 < dx ∨ dz ≠ 0 ∨ dy < 0 ∨ (dx ≤ 0 ∧ -dx < dy) := by
    by_contra h
    push Not at h
    rcases h with ⟨hdx0, hdz0, hdy0, hle⟩
    have hdy_le : dy ≤ -dx := hle hdx0
    by_cases hdx_zero : dx = 0
    · have hdy_zero : dy = 0 := by linarith
      exact hnot 1 (by norm_num) (by norm_num) ⟨by simp [hdz0], by simp [hdy_zero], by simp [hdx_zero, hdy_zero]⟩
    · have hdx_neg : dx < 0 := lt_of_le_of_ne hdx0 hdx_zero
      let t0 : ℝ := min 1 (1 / (-dx))
      have ht0_pos : 0 < t0 := lt_min (by norm_num) (div_pos (by norm_num) (by linarith))
      have ht0_le1 : t0 ≤ 1 := min_le_left _ _
      have ht0_dx : t0 * (-dx) ≤ 1 := by
        have h1 : t0 ≤ 1 / (-dx) := min_le_right _ _
        calc t0 * (-dx) ≤ (1 / (-dx)) * (-dx) := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = 1 := by field_simp [ne_of_gt (show 0 < -dx by linarith)]
      apply hnot t0 ht0_pos ht0_le1
      refine ⟨by simp [hdz0], mul_nonneg (le_of_lt ht0_pos) hdy0, ?_⟩
      have hx_nonneg : 0 ≤ 1 + t0 * dx := by linarith
      rw [abs_of_nonneg hx_nonneg]
      nlinarith
  rcases hcase with hdx | hdz | hdy | ⟨hdx0, hdy_gt⟩
  · refine ⟨1, by norm_num, 1, by norm_num, fun ε' δ' _ _ _ _ _ t ht _ hmem => ?_⟩
    have hle_oct : |1 + t * dx| + |scaleY ε' δ' (t * dy)| + |t * dz / δ'| ≤ 1 := hmem
    have h1 : |1 + t * dx| ≤ 1 := by
      linarith [abs_nonneg (scaleY ε' δ' (t * dy)), abs_nonneg (t * dz / δ')]
    have := (abs_le.mp h1).2
    nlinarith
  · have habs : 0 < |dz| := abs_pos.mpr hdz
    refine ⟨1, by norm_num, |dz| / (|dx| + 1), div_pos habs (by positivity),
      fun ε' δ' _ _ hδ0 hδle _ t ht _ hmem => ?_⟩
    have hle_oct : |1 + t * dx| + |scaleY ε' δ' (t * dy)| + |t * dz / δ'| ≤ 1 := hmem
    have h1 : |1 + t * dx| + |t * dz / δ'| ≤ 1 := by
      linarith [abs_nonneg (scaleY ε' δ' (t * dy))]
    have h2 : 1 - t * |dx| ≤ |1 + t * dx| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) (-(t * dx))
      rw [sub_neg_eq_add, abs_one, abs_neg, abs_mul, abs_of_pos ht] at this
      linarith
    have h3 : |t * dz / δ'| = t * |dz| / δ' := by
      rw [abs_div, abs_mul, abs_of_pos ht, abs_of_pos hδ0]
    rw [h3] at h1
    have h4 : |dx| + 1 ≤ |dz| / δ' := by
      rw [le_div_iff₀ hδ0, mul_comm]
      have := mul_le_mul_of_nonneg_right hδle (show 0 ≤ |dx| + 1 by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h5 : t * (|dx| + 1) ≤ t * (|dz| / δ') := mul_le_mul_of_nonneg_left h4 (le_of_lt ht)
    have h6 : t * (|dz| / δ') = t * |dz| / δ' := by ring
    linarith
  · have hmdy : 0 < -dy := by linarith
    refine ⟨1, by norm_num, (-dy) / (|dx| + 1), div_pos hmdy (by positivity),
      fun ε' δ' _ _ hδ0 hδle hle t ht _ hmem => ?_⟩
    have hle_oct : |1 + t * dx| + |scaleY ε' δ' (t * dy)| + |t * dz / δ'| ≤ 1 := hmem
    have h1 : |1 + t * dx| + |scaleY ε' δ' (t * dy)| ≤ 1 := by
      linarith [abs_nonneg (t * dz / δ')]
    have hsy : scaleY ε' δ' (t * dy) = (t * dy) / δ' :=
      scaleY_of_nonpos hδ0 hle (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (le_of_lt hdy))
    rw [hsy, abs_div, abs_of_pos hδ0, abs_mul, abs_of_pos ht, abs_of_neg hdy] at h1
    have h2 : 1 - t * |dx| ≤ |1 + t * dx| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) (-(t * dx))
      rw [sub_neg_eq_add, abs_one, abs_neg, abs_mul, abs_of_pos ht] at this
      linarith
    have h4 : |dx| + 1 ≤ (-dy) / δ' := by
      rw [le_div_iff₀ hδ0, mul_comm]
      have := mul_le_mul_of_nonneg_right hδle (show 0 ≤ |dx| + 1 by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h5 : t * (|dx| + 1) ≤ t * ((-dy) / δ') := mul_le_mul_of_nonneg_left h4 (le_of_lt ht)
    have h6 : t * ((-dy) / δ') = t * (-dy) / δ' := by ring
    linarith
  · have hgap : 0 < dy + dx := by linarith
    have hdy_pos : 0 < dy := by linarith
    refine ⟨(dy + dx) / (2 * (-dx) + 2), div_pos hgap (by linarith), 1, by norm_num,
      fun ε' δ' hε0 hεle hδ0 _ hle t ht _ hmem => ?_⟩
    have hle_oct : |1 + t * dx| + |scaleY ε' δ' (t * dy)| + |t * dz / δ'| ≤ 1 := hmem
    have h1 : |1 + t * dx| + |scaleY ε' δ' (t * dy)| ≤ 1 := by
      linarith [abs_nonneg (t * dz / δ')]
    have hsy : scaleY ε' δ' (t * dy) = (t * dy) / (1 + ε') :=
      scaleY_of_nonneg hδ0 hle (mul_nonneg (le_of_lt ht) (le_of_lt hdy_pos))
    rw [hsy, abs_of_nonneg (div_nonneg (mul_nonneg (le_of_lt ht) (le_of_lt hdy_pos)) (by linarith))] at h1
    have h2 : 1 + t * dx ≤ |1 + t * dx| := le_abs_self _
    have h3 : t * dy / (1 + ε') ≤ t * (-dx) := by linarith
    have h4 : dy / (1 + ε') ≤ -dx := by
      have hmul : t * (dy / (1 + ε')) ≤ t * (-dx) := by rwa [← mul_div_assoc]
      exact le_of_mul_le_mul_left hmul ht
    have h5 : dy ≤ (-dx) * (1 + ε') := (div_le_iff₀ (by linarith)).mp h4
    have h6 : ε' * (2 * (-dx) + 2) ≤ dy + dx := by
      have := mul_le_mul_of_nonneg_right hεle (show 0 ≤ 2 * (-dx) + 2 by linarith)
      rwa [div_mul_cancel₀ _ (by linarith)] at this
    nlinarith

private lemma exists_oct_disjoint_ray_neg (dx dy dz : ℝ)
    (hnot : ∀ t : ℝ, 0 < t → t ≤ 1 → (-1 + t * dx, t * dy, t * dz) ∉ triSet) :
    ∃ ε > 0, ∃ δ > 0, ∀ ε' δ', 0 < ε' → ε' ≤ ε → 0 < δ' → δ' ≤ δ → δ' ≤ 1 + ε' →
      ∀ t : ℝ, 0 < t → t ≤ 1 → (-1 + t * dx, t * dy, t * dz) ∉ octSet ε' δ' := by
  have hnot' : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 + t * (-dx), t * dy, t * dz) ∉ triSet := by
    intro t ht1 ht2 hmem
    apply hnot t ht1 ht2
    refine ⟨hmem.1, hmem.2.1, ?_⟩
    have heq : |-1 + t * dx| = |1 + t * (-dx)| := by
      rw [← abs_neg]; congr 1; ring
    rw [heq]; exact hmem.2.2
  obtain ⟨ε, hε, δ, hδ, h⟩ := exists_oct_disjoint_ray_pos (-dx) dy dz hnot'
  refine ⟨ε, hε, δ, hδ, fun ε' δ' h1 h2 h3 h4 h5 t ht1 ht2 hmem => ?_⟩
  apply h ε' δ' h1 h2 h3 h4 h5 t ht1 ht2
  change |1 + t * -dx| + |scaleY ε' δ' (t * dy)| + |t * dz / δ'| ≤ 1
  have heq : |1 + t * (-dx)| = |-1 + t * dx| := by
    rw [← abs_neg]; congr 1; ring
  rw [heq]; exact hmem

private lemma exists_oct_disjoint_polygon (P : Polygon) (i : Fin P.n) (b : Space)
    (hnc : cross3 (b - P.vertex i) (P.vertex (finRotate P.n i) - P.vertex i) ≠ 0)
    (hinter : convexHull ℝ ({P.vertex i, b, P.vertex (finRotate P.n i)} : Set Space) ∩ P.carrier =
      segment ℝ (P.vertex i) (P.vertex (finRotate P.n i))) :
    ∃ ε > 0, ∃ δ > 0, δ ≤ 1 + ε ∧
      ∀ p : P.Position,
        frameHomeo (P.vertex i) b (P.vertex (finRotate P.n i)) hnc (P.point p) ∈ octSet ε δ →
        P.point p ∈ segment ℝ (P.vertex i) (P.vertex (finRotate P.n i)) := by
  let a := P.vertex i
  let c := P.vertex (finRotate P.n i)
  let F := frameHomeo a b c hnc
  have hFa : F a = (-1, 0, 0) := by
    have h1 : F.symm (-1, 0, 0) = a := by
      rw [frameHomeo_symm_seg_ac]; norm_num
    rw [← h1, Homeomorph.apply_symm_apply]
  have hFc : F c = (1, 0, 0) := by
    have h1 : F.symm (1, 0, 0) = c := by
      rw [frameHomeo_symm_seg_ac]; norm_num
    rw [← h1, Homeomorph.apply_symm_apply]
  have htri_only_seg : ∀ x ∈ P.carrier, F x ∈ triSet → x ∈ segment ℝ a c := by
    intro x hx hxt
    have hx_hull : x ∈ convexHull ℝ ({a, b, c} : Set Space) := by
      have : F.symm (F x) ∈ F.symm '' triSet := ⟨F x, hxt, rfl⟩
      rw [Homeomorph.symm_apply_apply] at this
      exact frameHomeo_symm_tri_subset a b c hnc this
    have : x ∈ convexHull ℝ ({a, b, c} : Set Space) ∩ P.carrier := ⟨hx_hull, hx⟩
    rwa [hinter] at this
  have hpt_seg_iff : ∀ p : P.Position, P.point p ∈ segment ℝ a c ↔
      p.1 = i ∨ (p.1 = finRotate P.n i ∧ (p.2 : ℝ) = 0) := by
    intro p
    constructor
    · intro hmem
      rcases hmem with ⟨s, t, hs, ht, hst, heq⟩
      by_cases ht1 : t = 1
      · have hs0 : s = 0 := by linarith
        rw [hs0, ht1, zero_smul, one_smul, zero_add] at heq
        have hp_eq : P.point p = P.point (finRotate P.n i, ⟨0, by norm_num, by norm_num⟩) := by
          rw [← heq]; simp only [Polygon.point, AffineMap.lineMap_apply_zero, c]
        have heq_pos := P.embedded hp_eq
        right
        exact ⟨congrArg Prod.fst heq_pos, congrArg (fun q : P.Position => (q.2 : ℝ)) heq_pos⟩
      · have ht_lt : t < 1 := lt_of_le_of_ne (by linarith) ht1
        have hp_eq : P.point p = P.point (i, ⟨t, ht, ht_lt⟩) := by
          rw [← heq]
          simp only [Polygon.point, AffineMap.lineMap_apply_module]
          have : 1 - t = s := by linarith
          rw [this]
        have heq_pos := P.embedded hp_eq
        left
        exact congrArg Prod.fst heq_pos
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨1 - (p.2 : ℝ), (p.2 : ℝ), by linarith [p.2.2.2], p.2.2.1, by ring, by
          simp only [Polygon.point, AffineMap.lineMap_apply_module, a, c]⟩
      · have hp : p = (finRotate P.n i, ⟨0, by norm_num, by norm_num⟩) :=
          Prod.ext h1 (Subtype.ext h2)
        rw [hp]
        exact ⟨0, 1, by norm_num, by norm_num, by ring, by
          simp only [Polygon.point, AffineMap.lineMap_apply_zero, zero_smul, one_smul, zero_add, c]⟩
  -- For each edge j : Fin P.n, find ε_j > 0, δ_j > 0
  have hedge : ∀ j : Fin P.n, ∃ ε > 0, ∃ δ > 0,
      ∀ ε' δ', 0 < ε' → ε' ≤ ε → 0 < δ' → δ' ≤ δ → δ' ≤ 1 + ε' →
      ∀ t : Set.Ico (0 : ℝ) 1, F (P.point (j, t)) ∈ octSet ε' δ' →
      P.point (j, t) ∈ segment ℝ a c := by
    intro j
    by_cases hji : j = i
    · refine ⟨1, by norm_num, 1, by norm_num, fun _ _ _ _ _ _ _ t _ => ?_⟩
      exact (hpt_seg_iff (j, t)).mpr (Or.inl hji)
    · by_cases hj_next : j = finRotate P.n i
      · -- Edge starting at c = P.vertex (finRotate P.n i)
        let d := (F (P.vertex (finRotate P.n j)) - F c)
        have hray : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 + t * d.1, t * d.2.1, t * d.2.2) ∉ triSet := by
          intro t ht1 ht2 hmem
          by_cases ht_eq1 : t = 1
          · subst ht_eq1
            have hpt_eq : (1 + 1 * d.1, 1 * d.2.1, 1 * d.2.2) = F (P.vertex (finRotate P.n j)) := by
              have hFc' := hFc
              dsimp only [d]; ext <;> simp [hFc']
            rw [hpt_eq] at hmem
            have hv : P.point (finRotate P.n j, ⟨0, by norm_num, by norm_num⟩) =
                P.vertex (finRotate P.n j) := by
              simp only [Polygon.point, AffineMap.lineMap_apply_zero]
            have hseg := htri_only_seg (P.point (finRotate P.n j, ⟨0, by norm_num, by norm_num⟩))
              ⟨(finRotate P.n j, ⟨0, by norm_num, by norm_num⟩), rfl⟩ (by rwa [hv])
            have hcases := (hpt_seg_iff (finRotate P.n j, ⟨0, by norm_num, by norm_num⟩)).mp hseg
            rcases hcases with h1 | ⟨h1, _⟩
            · -- finRotate P.n j = i means P.n = 2, impossible for embedded Polygon!
              have hj2 : finRotate P.n (finRotate P.n i) = i := hj_next ▸ h1
              have hp1 : P.point (i, ⟨1 / 2, by norm_num, by norm_num⟩) =
                  P.point (finRotate P.n i, ⟨1 / 2, by norm_num, by norm_num⟩) := by
                simp only [Polygon.point, AffineMap.lineMap_apply_module, hj2]
                apply space_ext <;>
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
              have heq := congrArg Prod.fst (P.embedded hp1)
              exact hji (hj_next.trans heq.symm)
            · exact hji ((finRotate P.n).injective h1)
          · have ht_lt1 : t < 1 := lt_of_le_of_ne ht2 ht_eq1
            have hpt_eq : F (P.point (j, ⟨t, le_of_lt ht1, ht_lt1⟩)) =
                (1 + t * d.1, t * d.2.1, t * d.2.2) := by
              change F (AffineMap.lineMap (P.vertex j) (P.vertex (finRotate P.n j)) t) = _
              rw [frameHomeo_apply_lineMap, hj_next]
              dsimp only [d, F]
              rw [show frameHomeo a b c hnc c = (1, 0, 0) from hFc]
              apply Prod.ext <;> [simp only [Prod.fst_sub, hj_next]; apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, hj_next]] <;> ring
            rw [← hpt_eq] at hmem
            have hseg := htri_only_seg _ ⟨_, rfl⟩ hmem
            rcases (hpt_seg_iff (j, ⟨t, le_of_lt ht1, ht_lt1⟩)).mp hseg with h1 | ⟨_, h2⟩
            · exact hji h1
            · linarith
        obtain ⟨ε, hε, δ, hδ, h⟩ := exists_oct_disjoint_ray_pos d.1 d.2.1 d.2.2 hray
        refine ⟨ε, hε, δ, hδ, fun ε' δ' h1 h2 h3 h4 h5 t hmem => ?_⟩
        by_cases ht0 : (t : ℝ) = 0
        · exact (hpt_seg_iff (j, t)).mpr (Or.inr ⟨hj_next, ht0⟩)
        · exfalso
          have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have hpt_eq : F (P.point (j, t)) = (1 + (t : ℝ) * d.1, (t : ℝ) * d.2.1, (t : ℝ) * d.2.2) := by
            change F (AffineMap.lineMap (P.vertex j) (P.vertex (finRotate P.n j)) (t : ℝ)) = _
            rw [frameHomeo_apply_lineMap, hj_next]
            dsimp only [d, F]; rw [show frameHomeo a b c hnc c = (1, 0, 0) from hFc]
            apply Prod.ext <;> [simp only [Prod.fst_sub, hj_next]; apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, hj_next]] <;> ring
          rw [hpt_eq] at hmem
          exact h ε' δ' h1 h2 h3 h4 h5 (t : ℝ) ht_pos (le_of_lt t.2.2) hmem
      · by_cases hj_prev : finRotate P.n j = i
        · -- Edge ending at a = P.vertex i
          let d := (F (P.vertex j) - F a)
          have hray : ∀ s : ℝ, 0 < s → s ≤ 1 → (-1 + s * d.1, s * d.2.1, s * d.2.2) ∉ triSet := by
            intro s hs1 hs2 hmem
            let t : ℝ := 1 - s
            have ht0 : 0 ≤ t := by linarith
            have ht1 : t < 1 := by linarith
            have hpt_eq : F (P.point (j, ⟨t, ht0, ht1⟩)) =
                (-1 + s * d.1, s * d.2.1, s * d.2.2) := by
              change F (AffineMap.lineMap (P.vertex j) (P.vertex (finRotate P.n j)) t) = _
              rw [frameHomeo_apply_lineMap, hj_prev]
              dsimp only [d, t, F]; rw [show frameHomeo a b c hnc a = (-1, 0, 0) from hFa]
              apply Prod.ext <;> [simp only [Prod.fst_sub]; apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub]] <;> ring
            rw [← hpt_eq] at hmem
            have hseg := htri_only_seg _ ⟨_, rfl⟩ hmem
            rcases (hpt_seg_iff (j, ⟨t, ht0, ht1⟩)).mp hseg with h1 | ⟨h1, _⟩
            · exact hji h1
            · exact hj_next h1
          obtain ⟨ε, hε, δ, hδ, h⟩ := exists_oct_disjoint_ray_neg d.1 d.2.1 d.2.2 hray
          refine ⟨ε, hε, δ, hδ, fun ε' δ' h1 h2 h3 h4 h5 t hmem => ?_⟩
          exfalso
          let s : ℝ := 1 - (t : ℝ)
          have hs_pos : 0 < s := by linarith [t.2.2]
          have hs_le1 : s ≤ 1 := by linarith [t.2.1]
          have hpt_eq : F (P.point (j, t)) = (-1 + s * d.1, s * d.2.1, s * d.2.2) := by
            change F (AffineMap.lineMap (P.vertex j) (P.vertex (finRotate P.n j)) (t : ℝ)) = _
            rw [frameHomeo_apply_lineMap, hj_prev]
            dsimp only [d, s, F]; rw [show frameHomeo a b c hnc a = (-1, 0, 0) from hFa]
            apply Prod.ext <;> [simp only [Prod.fst_sub]; apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub]] <;> ring
          rw [hpt_eq] at hmem
          exact h ε' δ' h1 h2 h3 h4 h5 s hs_pos hs_le1 hmem
        · -- Non-adjacent edge: compact and disjoint from triSet!
          let γ : ℝ → ℝ × ℝ × ℝ := fun t =>
            F (AffineMap.lineMap (P.vertex j) (P.vertex (finRotate P.n j)) t)
          let g : ℝ × ℝ × ℝ → ℝ := fun q =>
            max (|q.1| - 1) (max (-q.2.1) (max (|q.1| + q.2.1 - 1) |q.2.2|))
          have hg_cont : Continuous (fun t : ℝ => g (γ t)) := by
            have hγ : Continuous γ := by
              refine F.continuous.comp ?_
              change Continuous (fun t : ℝ => AffineMap.lineMap (P.vertex j) (P.vertex (finRotate P.n j)) t)
              have hlm : (fun t : ℝ => AffineMap.lineMap (P.vertex j) (P.vertex (finRotate P.n j)) t) =
                  fun t => (1 - t) • P.vertex j + t • P.vertex (finRotate P.n j) := by
                funext t; exact AffineMap.lineMap_apply_module _ _ _
              rw [hlm]
              fun_prop
            have hg : Continuous g := by unfold g; fun_prop
            exact hg.comp hγ
          have hK_comp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
          have hK_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
          obtain ⟨t0, ht0_mem, ht0_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
          have hpos : 0 < g (γ t0) := by
            by_contra hle
            push Not at hle
            have hmem_tri : γ t0 ∈ triSet := by
              dsimp only [g] at hle
              have h1 : |((γ t0).1)| - 1 ≤ 0 := le_trans (le_max_left _ _) hle
              have h2 : -(γ t0).2.1 ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
              have h3 : |(γ t0).1| + (γ t0).2.1 - 1 ≤ 0 :=
                le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hle
              have h4 : |(γ t0).2.2| ≤ 0 :=
                le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hle
              exact ⟨abs_nonpos_iff.mp h4, by linarith, by linarith⟩
            by_cases ht1 : t0 = 1
            · subst ht1
              have hpt : AffineMap.lineMap (P.vertex j) (P.vertex (finRotate P.n j)) (1 : ℝ) =
                  P.point (finRotate P.n j, ⟨0, by norm_num, by norm_num⟩) := by
                simp [Polygon.point]
              have hmem_tri' : F (P.point (finRotate P.n j, ⟨0, by norm_num, by norm_num⟩)) ∈ triSet := by
                rw [← hpt]; exact hmem_tri
              have hseg := htri_only_seg _ ⟨_, rfl⟩ hmem_tri'
              rcases (hpt_seg_iff (finRotate P.n j, ⟨0, by norm_num, by norm_num⟩)).mp hseg with h1 | ⟨h1, _⟩
              · exact hj_prev h1
              · exact hji ((finRotate P.n).injective h1)
            · have ht_lt1 : t0 < 1 := lt_of_le_of_ne ht0_mem.2 ht1
              have hseg := htri_only_seg _ ⟨(j, ⟨t0, ht0_mem.1, ht_lt1⟩), rfl⟩ hmem_tri
              rcases (hpt_seg_iff (j, ⟨t0, ht0_mem.1, ht_lt1⟩)).mp hseg with h1 | ⟨h1, _⟩
              · exact hji h1
              · exact hj_next h1
          let r : ℝ := g (γ t0) / 2
          refine ⟨r, by dsimp [r]; linarith, r, by dsimp [r]; linarith, fun ε' δ' hε0 hεle hδ0 hδle hle t hmem => ?_⟩
          exfalso
          have hge : g (γ t0) ≤ g (γ (t : ℝ)) := ht0_min ⟨t.2.1, le_of_lt t.2.2⟩
          -- For any q ∈ octSet ε' δ', g q ≤ max ε' δ' ≤ r < g (γ t0)
          have hq_le : g (γ (t : ℝ)) ≤ max ε' δ' := by
            set q := γ (t : ℝ)
            have hq : |q.1| + |scaleY ε' δ' q.2.1| + |q.2.2 / δ'| ≤ 1 := hmem
            have hq1 : |q.1| - 1 ≤ max ε' δ' := by
              have : |q.1| ≤ 1 := by linarith [abs_nonneg (scaleY ε' δ' q.2.1), abs_nonneg (q.2.2 / δ')]
              linarith [le_max_left ε' δ']
            have hq4 : |q.2.2| ≤ max ε' δ' := by
              have h1 : |q.2.2 / δ'| ≤ 1 := by linarith [abs_nonneg q.1, abs_nonneg (scaleY ε' δ' q.2.1)]
              rw [abs_div, abs_of_pos hδ0, div_le_one hδ0] at h1
              exact le_trans h1 (le_max_right ε' δ')
            have hq2 : -q.2.1 ≤ max ε' δ' := by
              rcases le_or_gt 0 q.2.1 with hy | hy
              · linarith [le_max_right ε' δ']
              · have h1 : |scaleY ε' δ' q.2.1| ≤ 1 := by linarith [abs_nonneg q.1, abs_nonneg (q.2.2 / δ')]
                rw [scaleY_of_nonpos hδ0 hle (le_of_lt hy), abs_div, abs_of_pos hδ0, abs_of_neg hy,
                  div_le_one hδ0] at h1
                exact le_trans h1 (le_max_right ε' δ')
            have hq3 : |q.1| + q.2.1 - 1 ≤ max ε' δ' := by
              rcases le_or_gt 0 q.2.1 with hy | hy
              · have h1 : |q.1| + |scaleY ε' δ' q.2.1| ≤ 1 := by linarith [abs_nonneg (q.2.2 / δ')]
                rw [scaleY_of_nonneg hδ0 hle hy, abs_of_nonneg (div_nonneg hy (by linarith))] at h1
                have h2 : q.2.1 ≤ (1 + ε') * (1 - |q.1|) := by
                  rw [← div_le_iff₀' (by linarith)]; linarith
                have h3 : 1 - |q.1| ≤ 1 := by linarith [abs_nonneg q.1]
                have h4 : |q.1| + q.2.1 - 1 ≤ ε' * (1 - |q.1|) := by linarith
                have h5 : ε' * (1 - |q.1|) ≤ ε' := by nlinarith
                exact le_trans (le_trans h4 h5) (le_max_left ε' δ')
              · have : |q.1| ≤ 1 := by linarith [abs_nonneg (scaleY ε' δ' q.2.1), abs_nonneg (q.2.2 / δ')]
                linarith [le_max_left ε' δ']
            dsimp only [g]
            exact max_le hq1 (max_le hq2 (max_le hq3 hq4))
          have : max ε' δ' ≤ r := max_le hεle hδle
          have hr : r = g (γ t0) / 2 := rfl
          linarith
  choose εf hεf δf hδf hf using hedge
  have huniv : (Finset.univ : Finset (Fin P.n)).Nonempty :=
    ⟨i, Finset.mem_univ i⟩
  let ε : ℝ := (Finset.univ.image εf).min' (huniv.image _)
  let δ0 : ℝ := (Finset.univ.image δf).min' (huniv.image _)
  let δ : ℝ := min δ0 1
  have hε_pos : 0 < ε := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem _ (huniv.image εf))
    change 0 < (Finset.univ.image εf).min' (huniv.image _)
    rw [← hj]; exact hεf j
  have hδ0_pos : 0 < δ0 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem _ (huniv.image δf))
    change 0 < (Finset.univ.image δf).min' (huniv.image _)
    rw [← hj]; exact hδf j
  have hδ_pos : 0 < δ := lt_min hδ0_pos (by norm_num)
  have hδ_le : δ ≤ 1 + ε := le_trans (min_le_right _ _) (by linarith)
  refine ⟨ε, hε_pos, δ, hδ_pos, hδ_le, fun p hmem => ?_⟩
  have hε_le : ε ≤ εf p.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hδ_le' : δ ≤ δf p.1 := le_trans (min_le_left _ _)
    (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  exact hf p.1 ε δ hε_pos hε_le hδ_pos hδ_le' hδ_le p.2 hmem

/-! Proof of elementary triangle move → `AmbientIsotopic` -/

private lemma ambientIsotopic_of_triangle (P Q : Polygon) (i : Fin P.n) (b : Space)
    (hnc : cross3 (b - P.vertex i) (P.vertex (finRotate P.n i) - P.vertex i) ≠ 0)
    (hinter : convexHull ℝ ({P.vertex i, b, P.vertex (finRotate P.n i)} : Set Space) ∩ P.carrier =
      segment ℝ (P.vertex i) (P.vertex (finRotate P.n i)))
    (hcar : Q.carrier =
      (P.carrier \ openSegment ℝ (P.vertex i) (P.vertex (finRotate P.n i))) ∪
      segment ℝ (P.vertex i) b ∪ segment ℝ b (P.vertex (finRotate P.n i))) :
    AmbientIsotopic P.carrier Q.carrier := by
    let a := P.vertex i
    let c := P.vertex (finRotate P.n i)
    obtain ⟨ε, hε, δ, hδ, hδle, hoct⟩ := exists_oct_disjoint_polygon P i b hnc hinter
    let F : Space ≃ₜ (ℝ × ℝ × ℝ) := frameHomeo a b c hnc
    let S : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) := scaleHomeo hε hδ hδle
    let Ψ : Space ≃ₜ (ℝ × ℝ × ℝ) := F.trans S
    let y0 : ℝ := 1 / (1 + ε)
    have hy0 : 0 < y0 := div_pos (by norm_num) (by linarith)
    have hy1 : y0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let K : (unitInterval × (ℝ × ℝ × ℝ)) ≃ₜ (unitInterval × (ℝ × ℝ × ℝ)) := stdPushHomeo hy0 hy1
    let Φ : (unitInterval × Space) ≃ₜ (unitInterval × (ℝ × ℝ × ℝ)) :=
      Homeomorph.prodCongr (Homeomorph.refl unitInterval) Ψ
    let H : (unitInterval × Space) ≃ₜ (unitInterval × Space) := (Φ.trans K).trans Φ.symm
    refine ⟨H, ?_, ?_, ?_⟩
    · intro ⟨t, x⟩; rfl
    · intro x
      change (0, Ψ.symm (stdPushTo y0 0 (Ψ x))) = (0, x)
      refine Prod.ext rfl ?_
      have hstd0 : stdPushTo y0 0 (Ψ x) = Ψ x := by
        rcases Ψ x with ⟨X, Y, Z⟩
        simp [stdPushTo]
      rw [hstd0, Homeomorph.symm_apply_apply]
    · rw [hcar]
      ext z
      constructor
      · rintro ⟨x, hxP, rfl⟩
        change Ψ.symm (stdPushTo y0 1 (Ψ x)) ∈ _
        by_cases hx_seg : x ∈ segment ℝ a c
        · rcases hx_seg with ⟨s, t, hs, ht, hst, hxeq⟩
          let x0 : ℝ := 2 * t - 1
          have hx0_le : |x0| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          have hFx : F x = (x0, 0, 0) := by
            have h1 : F.symm (x0, 0, 0) = x := by
              rw [frameHomeo_symm_seg_ac]
              have : (x0 + 1) / 2 = t := by dsimp [x0]; ring
              rw [this, ← hxeq]
              simp only [AffineMap.lineMap_apply_module]
              have : 1 - t = s := by linarith
              rw [this]
            rw [← h1, Homeomorph.apply_symm_apply]
          have hΨx : Ψ x = (x0, 0, 0) := by
            change S (F x) = (x0, 0, 0)
            rw [hFx]
            change (x0, scaleY ε δ 0, 0 / δ) = (x0, 0, 0)
            rw [scaleY_of_nonneg hδ hδle (le_refl 0), zero_div, zero_div]
          have hpush : stdPushTo y0 1 (Ψ x) = (x0, y0 * (1 - |x0|), 0) := by
            rw [hΨx]
            change (x0, 0 + (1 : ℝ) * y0 * max 0 (1 - |x0| - |0| - |0|), 0) = _
            rw [abs_zero, sub_zero, sub_zero, one_mul, zero_add, max_eq_right (by linarith)]
          have hres : Ψ.symm (stdPushTo y0 1 (Ψ x)) = F.symm (x0, 1 - |x0|, 0) := by
            rw [hpush]
            change F.symm (S.symm (x0, y0 * (1 - |x0|), 0)) = _
            congr 1
            change (x0, scaleYInv ε δ (y0 * (1 - |x0|)), 0 * δ) = (x0, 1 - |x0|, 0)
            rw [zero_mul, scaleYInv_of_nonneg hδle (mul_nonneg (le_of_lt hy0) (by linarith))]
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            dsimp only [y0]; field_simp [show (1 + ε) ≠ 0 by linarith]
          rw [hres]
          have hmem_ab_bc := frameHomeo_symm_seg_ab_bc a b c hnc x0 hx0_le
          rcases hmem_ab_bc with hab | hbc
          · exact Or.inl (Or.inr hab)
          · exact Or.inr hbc
        · -- x ∈ P.carrier \ segment ℝ a c, so F x ∉ octSet ε δ, so stdPushTo fixes Ψ x!
          obtain ⟨p, rfl⟩ := hxP
          have hnot_oct : F (P.point p) ∉ octSet ε δ := fun hmem => hx_seg (hoct p hmem)
          have hL : 1 - |(Ψ (P.point p)).1| - |(Ψ (P.point p)).2.1| - |(Ψ (P.point p)).2.2| ≤ 0 := by
            have hnot_le : ¬ (|(F (P.point p)).1| + |scaleY ε δ (F (P.point p)).2.1| +
                |(F (P.point p)).2.2 / δ| ≤ 1) := hnot_oct
            change 1 - |(F (P.point p)).1| - |scaleY ε δ (F (P.point p)).2.1| -
              |(F (P.point p)).2.2 / δ| ≤ 0
            linarith [lt_of_not_ge hnot_le]
          have hfix : stdPushTo y0 1 (Ψ (P.point p)) = Ψ (P.point p) := by
            rcases hΨ : Ψ (P.point p) with ⟨X, Y, Z⟩
            rw [hΨ] at hL
            simp only [stdPushTo, max_eq_left hL, mul_zero, add_zero]
          rw [hfix, Homeomorph.symm_apply_apply]
          have hnot_open : P.point p ∉ openSegment ℝ a c :=
            fun h => hx_seg (openSegment_subset_segment ℝ a c h)
          exact Or.inl (Or.inl ⟨⟨p, rfl⟩, hnot_open⟩)
      · intro hz
        rcases hz with (⟨hxP, hnot_open⟩ | hab) | hbc
        · by_cases hx_seg : z ∈ segment ℝ a c
          · -- z must be a or c!
            have hac : z = a ∨ z = c := by
              rcases hx_seg with ⟨s, t, hs, ht, hst, hzeq⟩
              by_cases ht0 : t = 0
              · left; rw [ht0, zero_smul, add_zero, show s = 1 by linarith, one_smul] at hzeq; exact hzeq.symm
              · by_cases hs0 : s = 0
                · right; rw [hs0, zero_smul, zero_add, show t = 1 by linarith, one_smul] at hzeq; exact hzeq.symm
                · exfalso; exact hnot_open ⟨s, t, lt_of_le_of_ne hs (Ne.symm hs0),
                    lt_of_le_of_ne ht (Ne.symm ht0), hst, hzeq⟩
            refine ⟨z, hxP, ?_⟩
            change Ψ.symm (stdPushTo y0 1 (Ψ z)) = z
            rcases hac with rfl | rfl
            · have hFa : F a = (-1, 0, 0) := by
                have h1 : F.symm (-1, 0, 0) = a := by rw [frameHomeo_symm_seg_ac]; norm_num
                rw [← h1, Homeomorph.apply_symm_apply]
              have hΨa : Ψ a = (-1, 0, 0) := by
                change S (F a) = _; rw [hFa]
                change (-1, scaleY ε δ 0, 0 / δ) = _
                rw [scaleY_of_nonneg hδ hδle (le_refl 0), zero_div, zero_div]
              have hfix : stdPushTo y0 1 (Ψ a) = Ψ a := by rw [hΨa]; simp [stdPushTo]
              rw [hfix, Homeomorph.symm_apply_apply]
            · have hFc : F c = (1, 0, 0) := by
                have h1 : F.symm (1, 0, 0) = c := by rw [frameHomeo_symm_seg_ac]; norm_num
                rw [← h1, Homeomorph.apply_symm_apply]
              have hΨc : Ψ c = (1, 0, 0) := by
                change S (F c) = _; rw [hFc]
                change (1, scaleY ε δ 0, 0 / δ) = _
                rw [scaleY_of_nonneg hδ hδle (le_refl 0), zero_div, zero_div]
              have hfix : stdPushTo y0 1 (Ψ c) = Ψ c := by rw [hΨc]; simp [stdPushTo]
              rw [hfix, Homeomorph.symm_apply_apply]
          · refine ⟨z, hxP, ?_⟩
            obtain ⟨p, rfl⟩ := hxP
            have hnot_oct : F (P.point p) ∉ octSet ε δ := fun hmem => hx_seg (hoct p hmem)
            have hL : 1 - |(Ψ (P.point p)).1| - |(Ψ (P.point p)).2.1| - |(Ψ (P.point p)).2.2| ≤ 0 := by
              have hnot_le : ¬ (|(F (P.point p)).1| + |scaleY ε δ (F (P.point p)).2.1| +
                  |(F (P.point p)).2.2 / δ| ≤ 1) := hnot_oct
              change 1 - |(F (P.point p)).1| - |scaleY ε δ (F (P.point p)).2.1| -
                |(F (P.point p)).2.2 / δ| ≤ 0
              linarith [lt_of_not_ge hnot_le]
            change Ψ.symm (stdPushTo y0 1 (Ψ (P.point p))) = P.point p
            have hfix : stdPushTo y0 1 (Ψ (P.point p)) = Ψ (P.point p) := by
              rcases hΨ : Ψ (P.point p) with ⟨X, Y, Z⟩
              rw [hΨ] at hL
              simp only [stdPushTo, max_eq_left hL, mul_zero, add_zero]
            rw [hfix, Homeomorph.symm_apply_apply]
        · -- z ∈ segment ℝ a b: preimage is on [a, m] ⊆ segment ℝ a c ⊆ P.carrier!
          rcases hab with ⟨s, t, hs, ht, hst, hzeq⟩
          let x0 : ℝ := -s
          have hx0_le : |x0| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          let pre : Space := F.symm (x0, 0, 0)
          have hpre_P : pre ∈ P.carrier := by
            have hseg : pre ∈ segment ℝ a c := by
              dsimp only [pre]; rw [frameHomeo_symm_seg_ac]
              exact ⟨1 - (x0 + 1) / 2, (x0 + 1) / 2, by linarith, by linarith, by ring, by
                simp [AffineMap.lineMap_apply_module]⟩
            have hsub : segment ℝ a c ⊆ P.carrier := by
              rw [← hinter]; exact Set.inter_subset_right
            exact hsub hseg
          refine ⟨pre, hpre_P, ?_⟩
          change Ψ.symm (stdPushTo y0 1 (Ψ pre)) = z
          have hΨpre : Ψ pre = (x0, 0, 0) := by
            change S (F (F.symm (x0, 0, 0))) = _
            rw [Homeomorph.apply_symm_apply]
            change (x0, scaleY ε δ 0, 0 / δ) = _
            rw [scaleY_of_nonneg hδ hδle (le_refl 0), zero_div, zero_div]
          have hpush : stdPushTo y0 1 (Ψ pre) = (x0, y0 * (1 - |x0|), 0) := by
            rw [hΨpre]
            change (x0, 0 + (1 : ℝ) * y0 * max 0 (1 - |x0| - |0| - |0|), 0) = _
            rw [abs_zero, sub_zero, sub_zero, one_mul, zero_add, max_eq_right (by linarith)]
          rw [hpush]
          change F.symm (S.symm (x0, y0 * (1 - |x0|), 0)) = z
          have hS : S.symm (x0, y0 * (1 - |x0|), 0) = (x0, 1 - |x0|, 0) := by
            change (x0, scaleYInv ε δ (y0 * (1 - |x0|)), 0 * δ) = _
            rw [zero_mul, scaleYInv_of_nonneg hδle (mul_nonneg (le_of_lt hy0) (by linarith))]
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            dsimp only [y0]; field_simp [show (1 + ε) ≠ 0 by linarith]
          rw [hS, ← hzeq]
          have habs : |x0| = s := by dsimp [x0]; rw [abs_neg, abs_of_nonneg hs]
          rw [habs]
          have ht_eq : t = 1 - s := by linarith
          rw [ht_eq]
          change (1 / 2 : ℝ) • (a + c) + (-s) • ((1 / 2 : ℝ) • (c - a)) +
            (1 - s) • (b - (1 / 2 : ℝ) • (a + c)) + (0 : ℝ) • _ = s • a + (1 - s) • b
          apply space_ext <;>
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
            ring
        · -- z ∈ segment ℝ b c: preimage is on [m, c] ⊆ segment ℝ a c ⊆ P.carrier!
          rcases hbc with ⟨s, t, hs, ht, hst, hzeq⟩
          let x0 : ℝ := t
          have hx0_le : |x0| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          let pre : Space := F.symm (x0, 0, 0)
          have hpre_P : pre ∈ P.carrier := by
            have hseg : pre ∈ segment ℝ a c := by
              dsimp only [pre]; rw [frameHomeo_symm_seg_ac]
              exact ⟨1 - (x0 + 1) / 2, (x0 + 1) / 2, by linarith, by linarith, by ring, by
                simp [AffineMap.lineMap_apply_module]⟩
            have hsub : segment ℝ a c ⊆ P.carrier := by
              rw [← hinter]; exact Set.inter_subset_right
            exact hsub hseg
          refine ⟨pre, hpre_P, ?_⟩
          change Ψ.symm (stdPushTo y0 1 (Ψ pre)) = z
          have hΨpre : Ψ pre = (x0, 0, 0) := by
            change S (F (F.symm (x0, 0, 0))) = _
            rw [Homeomorph.apply_symm_apply]
            change (x0, scaleY ε δ 0, 0 / δ) = _
            rw [scaleY_of_nonneg hδ hδle (le_refl 0), zero_div, zero_div]
          have hpush : stdPushTo y0 1 (Ψ pre) = (x0, y0 * (1 - |x0|), 0) := by
            rw [hΨpre]
            change (x0, 0 + (1 : ℝ) * y0 * max 0 (1 - |x0| - |0| - |0|), 0) = _
            rw [abs_zero, sub_zero, sub_zero, one_mul, zero_add, max_eq_right (by linarith)]
          rw [hpush]
          change F.symm (S.symm (x0, y0 * (1 - |x0|), 0)) = z
          have hS : S.symm (x0, y0 * (1 - |x0|), 0) = (x0, 1 - |x0|, 0) := by
            change (x0, scaleYInv ε δ (y0 * (1 - |x0|)), 0 * δ) = _
            rw [zero_mul, scaleYInv_of_nonneg hδle (mul_nonneg (le_of_lt hy0) (by linarith))]
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            dsimp only [y0]; field_simp [show (1 + ε) ≠ 0 by linarith]
          rw [hS, ← hzeq]
          have habs : |x0| = t := by dsimp [x0]; exact abs_of_nonneg ht
          rw [habs]
          have hs_eq : s = 1 - t := by linarith
          rw [hs_eq]
          change (1 / 2 : ℝ) • (a + c) + t • ((1 / 2 : ℝ) • (c - a)) +
            (1 - t) • (b - (1 / 2 : ℝ) • (a + c)) + (0 : ℝ) • _ = (1 - t) • b + t • c
          apply space_ext <;>
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
            ring

end OMA.P_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1.H1 := by
  intro P Q i b hnc hinter hcar
  exact OMA.P_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1_H1.ambientIsotopic_of_triangle
    P Q i b
    (OMA.P_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1_H1.cross3_ne_zero_of_not_collinear hnc)
    hinter hcar
