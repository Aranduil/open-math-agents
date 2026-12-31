import OMAReductions.R_mo_289840_R1

-- Step mo-289840.R1.H2: hypothesis H2 of reduction mo-289840.R1
-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/289840
-- The reduction by @Aranduil suggests using FLT for exponent four.
-- We keep the second-order error to get separation approaching 1/4.

private lemma scaled_bound {r c : ℝ} (hr : 0 ≤ r) (hc : 2 ≤ c)
    (size : r^4 ≤ 2*c^4) (gap : 1 ≤ |r^4-c^4|) :
    2*c^4 ≤ 8*(|r-c| * c^3)*c^4 + 1 := by
  have cp : 0 < c := by linarith
  have top : r ≤ 5 / 4 * c := by
    apply (pow_le_pow_iff_left₀ hr (by positivity : 0 ≤ 5 / 4 * c) (by decide : 4 ≠ 0)).mp
    linarith [show 0 ≤ c^4 by positivity]
  have quad : r^2 + 2*r*c + 3*c^2 ≤ 8*c^2 := by
    calc
      _ ≤ (5/4*c)^2 + 2*(5/4*c)*c + 3*c^2 := by gcongr
      _ ≤ _ := by linarith [sq_nonneg c]
  have prod : (r+c)*(r^2+c^2) ≤ 4*c^3 + |r-c| * (8*c^2) := by
    calc
      _ = 4*c^3 + (r-c)*(r^2+2*r*c+3*c^2) := by ring
      _ ≤ _ := by
        exact add_le_add le_rfl (mul_le_mul (le_abs_self _) quad (by positivity) (abs_nonneg _))
  rw [show r^4-c^4 = (r-c)*((r+c)*(r^2+c^2)) by ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (r+c)*(r^2+c^2))] at gap
  have bound : c^4 ≤ 4*(|r-c| * c^3)*c^4 + 8*(|r-c| * c^3)^2 := by
    have q := gap.trans (mul_le_mul_of_nonneg_left prod (abs_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right q (show 0 ≤ c^4 by positivity)]
  rcases le_total (|r-c| * c^3) (1/4) with small|big
  · have b := pow_le_pow_left₀ (by positivity) small 2
    linarith only [b,bound]
  · linarith only [mul_le_mul_of_nonneg_right big (show 0 ≤ c^4 by positivity)]

private lemma separation (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (ac : a < c) (bc : b < c)
    (r : ℝ) (hr : 0 ≤ r) (he : r^4 = (a : ℝ)^4+(b : ℝ)^4) :
    31 ≤ 128*(|r-c| * (c : ℝ)^3) := by
  have h : (2:ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  have size : r^4 ≤ 2*(c:ℝ)^4 := by
    rw [he,two_mul]
    exact_mod_cast Nat.add_le_add (Nat.pow_le_pow_left ac.le 4) (Nat.pow_le_pow_left bc.le 4)
  have ne := fermatLastTheoremFour a b c ha.ne' hb.ne' (by omega)
  have gap : 1 ≤ |r^4-(c:ℝ)^4| := by
    rw [he,le_abs]
    rcases lt_or_gt_of_ne ne with lo|hi
    · right
      have v : (a:ℝ)^4+(b:ℝ)^4+1 ≤ (c:ℝ)^4 := by exact_mod_cast Nat.succ_le_of_lt lo
      linarith
    · left
      have v : (c:ℝ)^4+1 ≤ (a:ℝ)^4+(b:ℝ)^4 := by exact_mod_cast Nat.succ_le_of_lt hi
      linarith
  have z := scaled_bound hr h size gap
  have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 4
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (c:ℝ)^4)
  linarith only [z,t]

theorem OMA.solution : OMA.R_mo_289840_R1.H2 := by
  intro a b c ha hb ac bc r hr he
  linarith only [separation a b c ha hb ac bc r hr he]
