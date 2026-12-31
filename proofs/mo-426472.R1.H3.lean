import OMAReductions.R_mo_426472_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
open Filter Finset Topology

/-- Dropping the primality restriction in the product of the smaller
local factors gives a telescoping product over consecutive integers. -/
theorem OMA.solution : OMA.R_mo_426472_R1.H3 := by
  intro z n
  let f : ℕ → ℝ := fun p => 1 - 1 / ((p:ℝ)-1)^2
  have cancel (k : ℕ) (hk : 2 ≤ k) :
      2 * (∏ p ∈ Icc 3 k, f p) = (k:ℝ)/((k:ℝ)-1) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h : (2:ℝ) ≤ k := by exact_mod_cast hk
      rw [prod_Icc_succ_top (by omega), ← mul_assoc, ih]
      dsimp [f]
      push_cast
      rw [add_sub_cancel_right]
      have h' : (k:ℝ)-1 ≠ 0 := by linarith
      have hk' : (k:ℝ) ≠ 0 := by linarith
      field_simp
      ring
  have pos (p : ℕ) (hp : p ∈ Icc 3 z) : 0 ≤ f p := by
    have h : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    dsimp [f]
    have h2 : (1:ℝ) ≤ ((p:ℝ)-1)^2 := by nlinarith
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < ((p:ℝ)-1)^2)).mpr h2)
  have lo : 1 ≤ 2 * (∏ p ∈ Icc 3 z, f p) := by
    by_cases hz : 2 ≤ z
    · rw [cancel z hz]
      have h : (2:ℝ) ≤ z := by exact_mod_cast hz
      rw [one_le_div (by linarith : (0:ℝ) < z-1)]
      linarith
    · rw [Icc_eq_empty_of_lt (by omega : z < 3)]
      norm_num
  calc
    _ ≤ _ := lo
    _ ≤ 2 * ∏ p ∈ (Icc 3 z).filter Nat.Prime, f p := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact prod_le_prod_of_subset_of_le_one (filter_subset _ _) pos
        (by intros; dsimp [f]; exact sub_le_self _ (by positivity))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply prod_le_prod (fun p hp => pos p (mem_filter.mp hp).1)
      intro p hp
      have h : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
      split_ifs
      · apply le_trans (show f p ≤ 1 from sub_le_self _ (by positivity))
        rw [one_le_div (by linarith : (0:ℝ) < p-1)]
        linarith
      · exact le_rfl
