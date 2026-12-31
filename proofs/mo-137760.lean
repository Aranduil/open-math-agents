import OMAStatements.S_mo_137760
import Mathlib

namespace OMA_mo_137760_aux

open OMA.S_mo_137760 Finset

variable {D : Finset (ℕ × ℕ)} (hD : IsYoungDiagram D)

def Y : YoungDiagram := ⟨D, fun _ _ h hp => hD _ _ _ _ hp h.1 h.2⟩

include hD

theorem row (b : ℕ) : D.filter (·.2 = b) = range (rowLen D b) ×ˢ {b} := by
  have := (Y hD).col_eq_prod (j := b)
  rwa [(Y hD).colLen_eq_card] at this

theorem col (a : ℕ) : D.filter (·.1 = a) = {a} ×ˢ range (colLen D a) := by
  have := (Y hD).row_eq_prod (i := a)
  rwa [(Y hD).rowLen_eq_card] at this

theorem mem_row (a b : ℕ) : (a, b) ∈ D ↔ a < rowLen D b := by
  simpa using Finset.ext_iff.1 (row hD b) (a, b)

theorem mem_col (a b : ℕ) : (a, b) ∈ D ↔ b < colLen D a := by
  simpa using Finset.ext_iff.1 (col hD a) (a, b)

theorem Q {a₀ b₀ : ℕ} (hr : rowLen D b₀ = a₀) (hc : colLen D a₀ = b₀) (x y : ℂ) :
    (1 - x) * (1 - y) * ∑ p ∈ D, x ^ p.1 * y ^ p.2 =
      1 - x ^ a₀ * y ^ b₀ - (1 - x) * ∑ a ∈ range a₀, x ^ a * y ^ colLen D a -
        (1 - y) * ∑ b ∈ range b₀, x ^ rowLen D b * y ^ b := by
  have e1 : (1 - y) * ∑ p ∈ D with p.1 < a₀, x ^ p.1 * y ^ p.2 =
      ∑ a ∈ range a₀, (x ^ a - x ^ a * y ^ colLen D a) := by
    rw [sum_finset_product _ (range a₀) (fun a => range (colLen D a))
      (by simp [← mem_col hD, and_comm]), mul_sum]
    exact sum_congr rfl fun a _ => by
      dsimp only
      rw [← mul_sum, mul_left_comm, mul_neg_geom_sum, mul_sub, mul_one]
  have e2 : (1 - x) * ∑ p ∈ D with ¬p.1 < a₀, x ^ p.1 * y ^ p.2 =
      ∑ b ∈ range b₀, (x ^ a₀ * y ^ b - x ^ rowLen D b * y ^ b) := by
    rw [sum_finset_product_right _ (range b₀) (fun b => Ico a₀ (rowLen D b)), mul_sum]
    · refine sum_congr rfl fun b hb => ?_
      have : a₀ < rowLen D b := (mem_row hD _ _).1 ((mem_col hD _ _).2 (hc ▸ mem_range.1 hb))
      dsimp only
      rw [← sum_mul, ← mul_assoc, mul_comm (1 - x), geom_sum_Ico_mul_neg x this.le, sub_mul]
    intro p
    have hn : (a₀, b₀) ∉ D := by simp [mem_row hD, hr]
    have : p ∈ D → a₀ ≤ p.1 → p.2 < b₀ := fun hp h => lt_of_not_ge fun hb => hn (hD _ _ _ _ hp h hb)
    simp [← mem_row hD]
    tauto
  simp only [sum_sub_distrib, ← mul_sum] at e1 e2
  rw [← sum_filter_add_sum_filter_not D (·.1 < a₀)]
  linear_combination (1 - x) * e1 + (1 - y) * e2 + mul_neg_geom_sum x a₀ +
    x ^ a₀ * mul_neg_geom_sum y b₀

end OMA_mo_137760_aux

open OMA_mo_137760_aux OMA.S_mo_137760 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_137760.main := by
  intro D hD x y hx hy
  let F (D : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : ℂ :=
    x ^ ((rowLen D p.2 : ℤ) - p.1) * y ^ ((p.2 : ℤ) - colLen D p.1 + 1) +
      x ^ ((p.1 : ℤ) - rowLen D p.2 + 1) * y ^ ((colLen D p.1 : ℤ) - p.2)
  change _ = ∑ p ∈ D, F D p
  simp only [zpow_neg, zpow_natCast, ← inv_pow]
  induction D using induction_on_max_value (fun p : ℕ × ℕ => p.1 + p.2) with
  | empty => simp
  | insert c E hnot hmax ih =>
    obtain ⟨a₀, b₀⟩ := c
    have hE : IsYoungDiagram E := fun a b a' b' h ha hb =>
      (mem_insert.1 (hD a b a' b' (mem_insert_of_mem h) ha hb)).resolve_left fun e => by
        have : a + b ≤ a₀ + b₀ := hmax _ h
        cases e
        exact hnot (by convert h using 3 <;> omega)
    have hrow : ∀ b, rowLen (insert (a₀, b₀) E) b = rowLen E b + if b = b₀ then 1 else 0 :=
      fun b => by simp only [rowLen, card_filter, sum_insert hnot, add_comm, @eq_comm _ b₀]
    have hcol : ∀ a, colLen (insert (a₀, b₀) E) a = colLen E a + if a = a₀ then 1 else 0 :=
      fun a => by simp only [colLen, card_filter, sum_insert hnot, add_comm, @eq_comm _ a₀]
    have hr : rowLen E b₀ = a₀ := by
      have h1 := (mem_row hD a₀ b₀).1 (mem_insert_self _ _)
      have := mt (mem_row hE a₀ b₀).2 hnot
      simp [hrow] at h1
      omega
    have hc : colLen E a₀ = b₀ := by
      have h1 := (mem_col hD a₀ b₀).1 (mem_insert_self _ _)
      have := mt (mem_col hE a₀ b₀).2 hnot
      simp [hcol] at h1
      omega
    have h : ∀ p ∈ E, F (insert (a₀, b₀) E) p = F E p +
        (if p.2 = b₀ then (x - 1) * y * (x ^ a₀ * y ^ b₀) * (x⁻¹ ^ p.1 * y⁻¹ ^ colLen E p.1) +
          (1 - x) * (x⁻¹ ^ a₀ * y⁻¹ ^ b₀) * (x ^ p.1 * y ^ colLen E p.1) else 0) +
        (if p.1 = a₀ then (y - 1) * x * (x ^ a₀ * y ^ b₀) * (x⁻¹ ^ rowLen E p.2 * y⁻¹ ^ p.2) +
          (1 - y) * (x⁻¹ ^ a₀ * y⁻¹ ^ b₀) * (x ^ rowLen E p.2 * y ^ p.2) else 0) := by
      rintro ⟨a, b⟩ hp
      simp only [F, hrow, hcol]
      split_ifs with h h' h'
      · subst h h'
        exact absurd hp hnot
      all_goals simp [h, h', hr, hc, hx, hy, zpow_add₀, zpow_sub₀] <;> field_simp <;> ring
    have h0 : F (insert (a₀, b₀) E) (a₀, b₀) = x + y := by simp [F, hrow, hcol, hr, hc]
    simp only [sum_insert hnot, h0, sum_congr rfl h, sum_add_distrib, ← sum_filter, row hE, col hE,
      hr, hc, sum_product, sum_singleton, ← mul_sum]
    linear_combination (norm := (simp only [inv_pow]; field_simp; ring)) ih hE - x⁻¹ ^ a₀ * y⁻¹ ^ b₀ * Q hE hr hc x y -
      x * y * (x ^ a₀ * y ^ b₀) * Q hE hr hc x⁻¹ y⁻¹
