import OMAReductions.R_mo_504306_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Source: https://mathoverflow.net/questions/504306
-- The radical of a nonzero square divides its square root. A zero
-- contributes 1, and taking the product costs eleven powers of the
-- coefficient height.

private theorem square_rad_le (z : ℤ) (h : ∃ y : ℤ, y^2 = z) :
    (∏ p ∈ z.natAbs.primeFactors, p)^2 ≤ max 1 z.natAbs := by
  obtain ⟨y,rfl⟩ := h
  by_cases hy : y = 0
  · simp [hy]
  rw [Int.natAbs_pow, Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd (Int.natAbs_pos.mpr hy)
    (Nat.prod_primeFactors_dvd y.natAbs)) 2).trans (le_max_right _ _)

private theorem eval_upper (t : ℕ) (c d e : ℤ) :
    max 1 ((t:ℤ)^3+c*t^2+d*t+e).natAbs ≤
      (t^3+t^2+t+1)*(1+c.natAbs+d.natAbs+e.natAbs) := by
  apply max_le
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ (((t:ℤ)^3+c*t^2+d*t).natAbs + e.natAbs) := Int.natAbs_add_le _ _
    _ ≤ (((t:ℤ)^3+c*t^2).natAbs + (d*t).natAbs) + e.natAbs :=
      Nat.add_le_add_right (Int.natAbs_add_le _ _) _
    _ ≤ (((t:ℤ)^3).natAbs + (c*t^2).natAbs + (d*t).natAbs) + e.natAbs :=
      Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _
    _ ≤ _ := by
      simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      let m := 1+c.natAbs+d.natAbs+e.natAbs
      rw [add_mul,add_mul,add_mul,one_mul]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.le_mul_of_pos_right _ (by positivity))
        (by rw [mul_comm c.natAbs]; exact Nat.mul_le_mul_left _ (by omega)))
        (by rw [mul_comm d.natAbs]; exact Nat.mul_le_mul_left _ (by omega))) (by omega)

theorem OMA.solution : OMA.R_mo_504306_R1_H2_R1.H2 := by
  intro S hs
  refine ⟨∏ t ∈ S, (t^3+t^2+t+1), ?_⟩
  intro c d e hy
  have hu := Finset.prod_le_prod' (s := S) (fun t ht =>
    (square_rad_le _ (hy t ht)).trans (eval_upper t c d e))
  rw [Finset.prod_mul_distrib, Finset.prod_const, hs, Finset.prod_pow] at hu
  exact hu
