import OMAStatements.S_mo_391898_c2
import Mathlib

namespace MK391
open OMA.S_mo_391898_c2

/-- Dot product. -/
def dot (p q : Pt) : ℝ := p.1 * q.1 + p.2 * q.2

theorem nsq_nonneg (p : Pt) : 0 ≤ nsq p := by unfold nsq; positivity

theorem nsq_pos {p : Pt} (h : p ≠ 0) : 0 < nsq p := by
  unfold nsq
  contrapose! h
  ext <;> simp <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem ne_zero_left {b c : Pt} (hd : det2 b c ≠ 0) : b ≠ 0 := by
  rintro rfl; simp [det2] at hd

theorem ne_zero_right {b c : Pt} (hd : det2 b c ≠ 0) : c ≠ 0 := by
  rintro rfl; simp [det2] at hd

theorem center_spec {b c : Pt} (hd : det2 b c ≠ 0) :
    2 * dot (center b c) b = nsq b ∧ 2 * dot (center b c) c = nsq c := by
  have h2 : 2 * det2 b c ≠ 0 := mul_ne_zero two_ne_zero hd
  constructor <;>
  · simp only [dot, center, nsq]
    field_simp
    unfold det2
    ring

/-- `F - E = λ (D - E)` gives collinearity and the length ratio `|λ|`. -/
theorem lam {D E F : Pt} {l : ℝ} (h : F - E = l • (D - E)) :
    det2 (E - D) (F - D) = 0 ∧ len E F = |l| * len E D := by
  obtain rfl : F = E + l • (D - E) := by rw [← h]; abel
  have e : nsq (E - (E + l • (D - E))) = l ^ 2 * nsq (E - D) := by simp [nsq]; ring
  refine ⟨by simp [det2]; ring, ?_⟩
  unfold len
  rw [e, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq_eq_abs]

/-- `det2 u v = 0` with `u ≠ 0` makes `v` a multiple of `u`. -/
theorem par {u v : Pt} (hu : u ≠ 0) (h : det2 u v = 0) : ∃ m : ℝ, v = m • u := by
  have := (nsq_pos hu).ne'
  unfold det2 at h
  refine ⟨dot u v / nsq u, Prod.ext ?_ ?_⟩ <;> simp [dot] <;> field_simp <;> unfold nsq
  · linear_combination (-u.2) * h
  · linear_combination u.1 * h

/-- Bounds for the chord in direction `b - e c`, and its second point on the circle. -/
theorem chord {b c : Pt} (hd : det2 b c ≠ 0) {n e r : ℝ} (hn : 1 < n)
    (he : e = nsq b / (n * (nsq b + nsq c))) (hr : r = (nsq b - e * nsq c) / nsq (b - e • c)) :
    0 < e ∧ 0 < r ∧ r * (n - 1) ≤ n ∧ r * e * (n - 1) < 1 ∧
      nsq (r • (b - e • c)) = r * nsq b + -(r * e) * nsq c := by
  have hB := nsq_pos (ne_zero_left hd)
  have hC := nsq_pos (ne_zero_right hd)
  have hn0 : 0 < n := by linarith
  have he0 : 0 < e := by rw [he]; positivity
  have he' : e * (n * (nsq b + nsq c)) = nsq b := by rw [he, div_mul_cancel₀]; positivity
  have hen : e * n < 1 := lt_of_mul_lt_mul_right (a := nsq b + nsq c) (by linarith) (by positivity)
  have hQ : nsq b * (n - 1) ≤ nsq (b - e • c) * n := by
    have h1 : 0 ≤ n * e * nsq (b - c) := mul_nonneg (by positivity) (nsq_nonneg _)
    have h2 : 0 ≤ n * e ^ 2 * nsq c := by positivity
    simp [nsq] at he' h1 h2 ⊢
    linear_combination h1 + h2 + he'
  have hQpos : 0 < nsq (b - e • c) :=
    pos_of_mul_pos_left ((mul_pos hB (sub_pos.2 hn)).trans_le hQ) hn0.le
  have heC := mul_pos (mul_pos he0 hC) (sub_pos.2 hn)
  have hnum : 0 < nsq b - e * nsq c := by
    linarith [mul_pos (mul_pos he0 hn0) hB]
  have h3 : r * (n - 1) ≤ n := by
    rw [hr, div_mul_eq_mul_div, div_le_iff₀ hQpos]
    linarith
  have hrQ : r * nsq (b - e • c) = nsq b - e * nsq c := by rw [hr, div_mul_cancel₀ _ hQpos.ne']
  refine ⟨he0, hr ▸ div_pos hnum hQpos, h3, by linarith [mul_le_mul_of_nonneg_left h3 he0.le], ?_⟩
  simp [nsq] at hrQ ⊢
  linear_combination r * hrQ

/-- Both constructions: `D = A + w` on the circle, `E, F` on the sides, `F - E = l (D - E)`. -/
theorem assemble {A B C D E F w : Pt} {k l x y s t : ℝ} (hd : det2 (B - A) (C - A) ≠ 0)
    (hD : D = A + w) (hE : E = A + s • (B - A)) (hF : F = A + t • (C - A))
    (hw : w = x • (B - A) + y • (C - A)) (hc : nsq w = x * nsq (B - A) + y * nsq (C - A))
    (hk : |l| = k) (hl0 : l ≠ 0) (hl1 : l ≠ 1) (hy : y ≠ 0) (hs : l * (x - s) = -s) (ht : l * y = t)
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    IsSol A B C k D E F ∧ InOpenSeg A B E ∧ InOpenSeg A C F ∧ F - E = l • (D - E) := by
  have hcirc : OnCircum A B C D := by
    obtain ⟨hb2, hc2⟩ := center_spec hd
    refine ⟨A + center (B - A) (C - A), ?_⟩
    subst hD hw
    simp [dot, nsq] at hc hb2 hc2 ⊢
    exact ⟨by linear_combination hb2, by linear_combination hc2,
      by linear_combination hc - x * hb2 - y * hc2⟩
  have hDEw : D - E = (x - s) • (B - A) + y • (C - A) := by rw [hD, hE, hw]; module
  have hFE : F - E = l • (D - E) := by
    rw [hDEw, smul_add, smul_smul, smul_smul, hs, ht, hF, hE]; module
  have hDE : D ≠ E := fun h => mul_ne_zero hy hd <| by
    have : det2 (B - A) (D - E) = y * det2 (B - A) (C - A) := by
      rw [hDEw]; simp [det2]; ring
    rw [← this, h]; simp [det2]
  have hdiff := sub_ne_zero.2 hDE
  obtain ⟨hcol, hlen⟩ := lam hFE
  refine ⟨⟨hcirc, ⟨s, hs0.le, hs1.le, hE⟩, ⟨t, ht0.le, ht1.le, hF⟩, hDE, fun h => ?_, fun h => ?_,
    hcol, hk ▸ hlen⟩, ⟨s, hs0, hs1, hE⟩, ⟨t, ht0, ht1, hF⟩, hFE⟩
  · exact smul_ne_zero (sub_ne_zero.2 hl1.symm) hdiff (by rw [sub_smul, one_smul, ← hFE, h, sub_self])
  · exact smul_ne_zero hl0 hdiff (by rw [← hFE, h, sub_self])

theorem first (A B C : Pt) (k : ℝ) (hd : det2 (B - A) (C - A) ≠ 0) (hk : 0 < k) :
    IsSol A B C k (D1 A B C k) (E1 A B C k) (F1 A B C k) ∧
      InOpenSeg A B (E1 A B C k) ∧ InOpenSeg A C (F1 A B C k) ∧
      F1 A B C k - E1 A B C k = (-k) • (D1 A B C k - E1 A B C k) := by
  unfold D1 E1 F1
  set e := e1 (B - A) (C - A) k with he
  set r := r1 (B - A) (C - A) k with hr
  have hn : 1 < 4 * (1 + k) := by linarith
  have hk1 : 0 < 1 + k := by positivity
  obtain ⟨he0, hr0, h1, h2, hc⟩ := chord hd hn he hr
  have hs : k * r < 1 + k := lt_of_mul_lt_mul_right (a := 4 * (1 + k) - 1)
    (by linarith [mul_le_mul_of_nonneg_left h1 hk.le]) (by linarith)
  have ht : k * r * e < 1 := lt_of_mul_lt_mul_right (a := 4 * (1 + k) - 1)
    (by linarith [mul_lt_mul_of_pos_left h2 hk]) (by linarith)
  exact assemble (x := r) (y := -(r * e)) (l := -k) hd rfl rfl rfl (by module) hc
    (by rw [abs_neg, abs_of_pos hk]) (neg_ne_zero.2 hk.ne') (by linarith : -k < 1).ne
    (neg_ne_zero.2 (mul_pos hr0 he0).ne') (by field_simp; ring) (by ring) (by positivity)
    ((div_lt_one hk1).2 hs) (by positivity) ht

theorem second (A B C : Pt) (k : ℝ) (hd : det2 (B - A) (C - A) ≠ 0) (hk : 0 < k) (hk1 : k < 1) :
    IsSol A B C k (D2 A B C k) (E2 A B C k) (F2 A B C k) ∧
      InOpenSeg A B (E2 A B C k) ∧ InOpenSeg A C (F2 A B C k) ∧
      F2 A B C k - E2 A B C k = k • (D2 A B C k - E2 A B C k) := by
  unfold D2 E2 F2
  set e := e2 (B - A) (C - A) k with he
  set r := r2 (B - A) (C - A) k with hr
  set n : ℝ := 4 / (1 - k) with hn
  have hk1' : 0 < 1 - k := by linarith
  have hn1 : 1 < n := by rw [hn, lt_div_iff₀ hk1']; linarith
  have hnk : n * (1 - k) = 4 := by rw [hn]; field_simp
  have hd' : det2 (C - A) (B - A) ≠ 0 := by
    intro h0; apply hd; unfold det2 at h0 ⊢; linarith
  obtain ⟨he0, hr0, h1, h2, hc⟩ := chord (e := e) hd' hn1 (by rw [he, e2, hn]; field_simp; ring) hr
  have ht : k * r < 1 := lt_of_mul_lt_mul_right (a := n - 1)
    (by linarith [mul_le_mul_of_nonneg_left h1 hk.le]) (by linarith)
  have hs : k * r * e < 1 - k := lt_of_mul_lt_mul_right (a := n - 1)
    (by linarith [mul_lt_mul_of_pos_left h2 hk]) (by linarith)
  exact assemble (x := -(r * e)) (y := r) (l := k) hd rfl rfl rfl (by module)
    (hc.trans (add_comm _ _)) (abs_of_pos hk) hk.ne' hk1.ne hr0.ne' (by field_simp; ring) rfl
    (by positivity) ((div_lt_one hk1').2 hs) (by positivity) ht

theorem seg (X Y O : Pt) (s : ℝ) : nsq (X + s • (Y - X) - O) =
    (1 - s) * nsq (X - O) + s * nsq (Y - O) - s * (1 - s) * nsq (Y - X) := by
  simp [nsq]; ring

theorem classify (A B C : Pt) (k : ℝ) (hk : 0 < k) (D E F : Pt) (h : IsSol A B C k D E F) :
    F - E = (-k) • (D - E) ∨ (k < 1 ∧ F - E = k • (D - E)) := by
  obtain ⟨⟨O, hAB, hAC, hDO⟩, ⟨s, hs0, hs1, hE⟩, ⟨t, ht0, ht1, hF⟩, hDE, hDF, hEF, hcol, hlen⟩ := h
  have hED : E - D ≠ 0 := sub_ne_zero.mpr (Ne.symm hDE)
  obtain ⟨m, hm⟩ := par hED hcol
  have hFE : F - E = (1 - m) • (D - E) := by
    rw [← sub_add_sub_cancel F D E, hm]; module
  have habs : |1 - m| = k := mul_right_cancel₀ (Real.sqrt_pos.mpr (nsq_pos hED)).ne'
    ((lam hFE).2.symm.trans hlen)
  rcases (abs_eq hk.le).mp habs with h1 | h1
  · right
    rw [h1] at hFE
    refine ⟨lt_of_not_ge fun hc => ?_, hFE⟩
    rcases hc.eq_or_lt with rfl | h2
    · exact hDF (by simpa using hFE.symm)
    · -- D lies strictly between E and F
      have hEO : nsq (E - O) ≤ nsq (A - O) := by
        rw [hE, seg, ← hAB]
        linarith [mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) (nsq_nonneg (B - A))]
      have hFO : nsq (F - O) ≤ nsq (A - O) := by
        rw [hF, seg, ← hAC]
        linarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (nsq_nonneg (C - A))]
      have hDeq : D = E + k⁻¹ • (F - E) := by
        rw [hFE, inv_smul_smul₀ hk.ne']; abel
      have hi0 : 0 < k⁻¹ := inv_pos.mpr hk
      have hi1 : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
      rw [hDeq, seg] at hDO
      linarith [mul_le_mul_of_nonneg_left hEO (sub_nonneg.2 hi1.le),
        mul_le_mul_of_nonneg_left hFO hi0.le,
        mul_pos (mul_pos hi0 (sub_pos.2 hi1)) (nsq_pos (sub_ne_zero.mpr hEF.symm))]
  · left; rw [hFE, h1]

theorem final_thm : ∀ (A B C : Pt) (k : ℝ), det2 (B - A) (C - A) ≠ 0 → 0 < k →
    (IsSol A B C k (D1 A B C k) (E1 A B C k) (F1 A B C k) ∧
      InOpenSeg A B (E1 A B C k) ∧ InOpenSeg A C (F1 A B C k) ∧
      F1 A B C k - E1 A B C k = (-k) • (D1 A B C k - E1 A B C k)) ∧
    (k < 1 →
      IsSol A B C k (D2 A B C k) (E2 A B C k) (F2 A B C k) ∧
      InOpenSeg A B (E2 A B C k) ∧ InOpenSeg A C (F2 A B C k) ∧
      F2 A B C k - E2 A B C k = k • (D2 A B C k - E2 A B C k)) ∧
    (∀ D E F : Pt, IsSol A B C k D E F →
      F - E = (-k) • (D - E) ∨ (k < 1 ∧ F - E = k • (D - E))) :=
  fun A B C k hd hk => ⟨first A B C k hd hk, second A B C k hd hk, classify A B C k hk⟩

end MK391

theorem OMA.solution : type_of% @OMA.S_mo_391898_c2.main := MK391.final_thm
