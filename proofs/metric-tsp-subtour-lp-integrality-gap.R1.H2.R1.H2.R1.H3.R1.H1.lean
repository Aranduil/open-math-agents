import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1

/-!
# Shared denominators up to reflection

Credit: @yi908478-oss. Folded problem and reduction by @iKzN.
Use the pigeonhole proof of Dirichlet's simultaneous approximation
theorem. Only one bin is needed per distinct positive distance to an
endpoint. Reflect an integer approximant along with the coordinate.
-/

open Finset

private theorem simultaneous (s : Finset ℝ) (L : ℕ) (hl : 0 < L) :
    ∃ d : ℕ, 0 < d ∧ d ≤ L ^ s.card ∧
      ∀ y ∈ s, ∃ b : ℤ, |(b : ℝ) - d * y| < 1 / (L : ℝ) := by
  classical
  have hL : (0 : ℝ) < L := by exact_mod_cast hl
  let N := L ^ s.card
  let box : Fin (N + 1) → (↥s → Fin L) := fun k y =>
    ⟨⌊Int.fract ((k.val : ℝ) * y.val) * L⌋₊, by
      apply (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hL.le)).2
      exact mul_lt_of_lt_one_left hL (Int.fract_lt_one _)⟩
  have small : Fintype.card (↥s → Fin L) < Fintype.card (Fin (N+1)) := by
    simp [N]
  obtain ⟨i, j, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt box small
  have pair : ∃ a c : Fin (N + 1), a < c ∧ box a = box c := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  obtain ⟨a,c,h,eq⟩ := pair
  have ha : a.val < c.val := h
  have hc : c.val ≤ N := Nat.le_of_lt_succ c.isLt
  refine ⟨c.val - a.val, Nat.sub_pos_of_lt ha, le_trans (Nat.sub_le _ _) hc, ?_⟩
  intro y hy
  let u := Int.fract ((a.val : ℝ) * y)
  let v := Int.fract ((c.val : ℝ) * y)
  have same : ⌊u * L⌋₊ = ⌊v * L⌋₊ := congrArg Fin.val (congrFun eq ⟨y,hy⟩)
  have au : (⌊u * L⌋₊ : ℝ) ≤ u * L := Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hL.le)
  have av : (⌊v * L⌋₊ : ℝ) ≤ v * L := Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hL.le)
  have bu := Nat.lt_floor_add_one (u * L)
  have bv := Nat.lt_floor_add_one (v * L)
  rw [same] at au bu
  have err : |u - v| < 1 / (L : ℝ) := by
    rw [lt_div_iff₀ hL, ← abs_of_pos hL, ← abs_mul, abs_lt]
    constructor <;> linarith
  refine ⟨⌊(c.val : ℝ) * y⌋ - ⌊(a.val : ℝ) * y⌋, ?_⟩
  rw [Int.cast_sub, Nat.cast_sub ha.le]
  have hdiff : (⌊(c.val : ℝ) * y⌋ : ℝ) - ⌊(a.val : ℝ) * y⌋ -
      ((c.val : ℝ) - a.val) * y = u - v := by
    unfold u v Int.fract
    ring
  rwa [hdiff]

theorem OMA.solution :
    OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro ι _ L hl x hx
  let S := (univ.image fun i => min (x i) (1 - x i)).erase 0
  obtain ⟨d,hd,hd',h⟩ := simultaneous S L hl
  refine ⟨d,hd,hd',?_⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast hl
  have one : 1 / (L : ℝ) ≤ 1 := (div_le_one hL).mpr (by exact_mod_cast hl)
  have pt (i : ι) : ∃ k : ℕ, |(k : ℝ) - d * x i| < 1 / (L : ℝ) := by
    let y := min (x i) (1 - x i)
    have hy : ∃ b : ℤ, |(b : ℝ) - d * y| < 1 / (L : ℝ) := by
      by_cases hz : y = 0
      · refine ⟨0, ?_⟩
        simpa [hz] using (one_div_pos.mpr hL)
      · exact h y (mem_erase.mpr ⟨hz, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩)
    obtain ⟨b,hb⟩ := hy
    have hz : ∃ z : ℤ, |(z : ℝ) - d * x i| < 1 / (L : ℝ) := by
      rcases le_total (x i) (1 - x i) with hu | hu
      · exact ⟨b, by simpa [y, min_eq_left hu] using hb⟩
      · refine ⟨(d : ℤ) - b, ?_⟩
        rw [Int.cast_sub, Int.cast_natCast]
        have hr : (d : ℝ) - b - d * x i = -((b : ℝ) - d * y) := by
          rw [show y = 1 - x i from min_eq_right hu]
          ring
        rwa [hr, abs_neg]
    obtain ⟨z,hz⟩ := hz
    have h0 : (0 : ℝ) ≤ d * x i := mul_nonneg (Nat.cast_nonneg _) (hx i).1
    have h1 : (-1 : ℝ) < (z : ℝ) := by linarith [(abs_lt.mp hz).1]
    have h2 : (-1 : ℤ) < z := by exact_mod_cast h1
    refine ⟨z.toNat, ?_⟩
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg (show 0 ≤ z by omega)]
  choose f hf using pt
  exact ⟨f,hf⟩
